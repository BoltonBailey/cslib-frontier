/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.Internal
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Unit-Exact Norm-Sum Extremals for Katz's and Ax's Theorems

Constructs explicit disjoint finite-field norm-sum polynomial systems over every finite field `F`
attaining the exact `q`-adic valuation of Katz's theorem (1971) and Ax's theorem (1964) for every
`n`, every `r ≥ 1`, and every positive degree profile `d : Fin r → ℕ`, strictly without `Real` or
`p`-adic completion imports.

## Main results

* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_katz_valuation`: unit-exact norm-sum
  extremal attaining Katz's `q`-adic valuation `μ = (n - ∑ i, d i + D - 1) / D`.

## References

* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964), 255–261.
* N. M. Katz, *On a theorem of Ax*, Amer. J. Math. 93 (1971), 485–499.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

section KatzExtremalHelpers

private theorem ncard_common_zeros_rename_equiv {K : Type*} [CommSemiring K]
    {r m n : ℕ} (e : Fin m ≃ Fin n) (P : Fin r → MvPolynomial (Fin m) K) :
    Set.ncard {z : Fin n → K | ∀ i : Fin r, eval z (MvPolynomial.rename e (P i)) = 0} =
      Set.ncard {y : Fin m → K | ∀ i : Fin r, eval y (P i) = 0} := by
  refine ncard_setOf_congr_equiv (Equiv.arrowCongr e.symm (Equiv.refl K)) fun z =>
    forall_congr' fun i => ?_
  change eval z (MvPolynomial.rename e (P i)) = 0 ↔ eval (z ∘ e) (P i) = 0
  rw [MvPolynomial.eval_rename]

/-- Fiber recurrence for adding a norm form `N_s` on `Fin s` to a disjoint polynomial `G'` on
`Fin m`. -/
private theorem fiber_card_norm_add {K : Type*} [Field K] [Fintype K] {s m u_s : ℕ}
    (N_s : MvPolynomial (Fin s) K) (G' : MvPolynomial (Fin m) K)
    (hNs_zero : ∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0)
    (hNs_fiber : ∀ a : K, a ≠ 0 → Set.ncard {y : Fin s → K | eval y N_s = a} = u_s) (c : K) :
    let G : MvPolynomial (Fin (s + m)) K :=
      MvPolynomial.rename (Fin.castAdd m) N_s + MvPolynomial.rename (Fin.natAdd s) G'
    (Set.ncard {x : Fin (s + m) → K | eval x G = c} : ℤ) =
      (u_s : ℤ) * (Fintype.card K : ℤ) ^ m +
        (1 - (u_s : ℤ)) * (Set.ncard {v : Fin m → K | eval v G' = c} : ℤ) := by
  classical
  intro G
  have hNs0 : (univ.filter fun u : Fin s → K => eval u N_s = 0).card = 1 := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    exact ncard_setOf_eq_one hNs_zero
  have hNsf (a : K) (ha : a ≠ 0) :
      (univ.filter fun u : Fin s → K => eval u N_s = a).card = u_s := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    exact hNs_fiber a ha
  have hcard_prod : Set.ncard {x : Fin (s + m) → K | eval x G = c} =
      ∑ v : Fin m → K, (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card := by
    have h1 : Set.ncard {x : Fin (s + m) → K | eval x G = c} =
        Set.ncard {p : (Fin s → K) × (Fin m → K) | eval p.fst N_s = c - eval p.snd G'} :=
      ncard_setOf_congr_equiv (finAddArrowEquiv s m K) fun x => by
        dsimp only [G, finAddArrowEquiv]
        rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
        exact eq_sub_iff_add_eq.symm
    rw [h1, ← Finset.coe_filter_univ, Set.ncard_coe_finset, Finset.card_filter,
      Fintype.sum_prod_type_right]
    simp_rw [← Finset.card_filter]
  rw [hcard_prod, ← Finset.sum_filter_add_sum_filter_not univ (fun v => eval v G' = c)]
  set S_eq := univ.filter fun v : Fin m → K => eval v G' = c
  set S_ne := univ.filter fun v : Fin m → K => eval v G' ≠ c
  have hpart_V : (S_eq.card : ℤ) + (S_ne.card : ℤ) = (Fintype.card K : ℤ) ^ m := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → K)))
      (fun v => eval v G' = c)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  have hsum_eq :
      (∑ v ∈ S_eq, (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card) =
        S_eq.card := by
    rw [Finset.sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).right, sub_self, hNs0],
      sum_const, smul_eq_mul, mul_one]
  have hsum_ne :
      (∑ v ∈ S_ne, (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card) =
        S_ne.card * u_s := by
    rw [Finset.sum_congr rfl fun v hv =>
          hNsf _ (sub_ne_zero.mpr (Ne.symm (mem_filter.mp hv).right)),
      sum_const, smul_eq_mul]
  rw [hsum_eq, hsum_ne, show Set.ncard {v : Fin m → K | eval v G' = c} = S_eq.card by
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]]
  push_cast
  linear_combination (u_s : ℤ) * hpart_V

private theorem exists_normSum_exact_valuation_galoisField (p f : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ}
    (hleB : ∀ s ∈ L, s ≤ B) :
    ∃ (G : MvPolynomial (Fin L.sum) (GaloisField p f)) (z u : ℕ),
      G.totalDegree ≤ B ∧
      (eval 0 G = 0) ∧
      Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} = z ∧
      (∀ a : GaloisField p f, a ≠ 0 →
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = a} = u) ∧
      ((z : ℤ) - (u : ℤ) =
        ∏ j ∈ range L.length,
          (-((p ^ f : ℕ) : ℤ) * ∑ m ∈ range (L.getD j 0 - 1), ((p ^ f : ℕ) : ℤ) ^ m)) := by
  classical
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  set q := p ^ f
  revert hL hge2 hleB
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons s L' ih =>
    intro _ hge2 hleB
    have hs2 : 2 ≤ s := hge2 s List.mem_cons_self
    have hsB : s ≤ B := hleB s List.mem_cons_self
    obtain ⟨N_s, hNs_deg, hNs_zero, hNs_fiber_nc⟩ :=
      exists_normPoly_galoisField p f s hf (by omega)
    have h1_sub_us : (1 : ℤ) - ((∑ m ∈ range s, q ^ m : ℕ) : ℤ) =
        -(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m := by
      have hcast : ((∑ m ∈ range s, q ^ m : ℕ) : ℤ) =
          (q : ℤ) * (∑ m ∈ range (s - 1), (q : ℤ) ^ m) + 1 := by
        rw [Nat.cast_sum, ← geom_sum_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
        simp only [Nat.cast_pow]
      rw [hcast]
      ring
    by_cases hL'_nil : L' = []
    · subst hL'_nil
      simp only [List.length_singleton, range_one, prod_singleton, List.getD_cons_zero]
      refine ⟨N_s, 1, ∑ m ∈ range s, q ^ m, hNs_deg.trans hsB, (hNs_zero 0).mpr rfl,
        ncard_setOf_eq_one hNs_zero, hNs_fiber_nc, by simpa only [Nat.cast_one] using h1_sub_us⟩
    · obtain ⟨G', z', u', hG'_deg, hG'_0, hz'_nc, hu'_nc, hdiff'⟩ :=
        ih hL'_nil (fun x hx => hge2 x (List.mem_cons_of_mem s hx))
          (fun x hx => hleB x (List.mem_cons_of_mem s hx))
      let G : MvPolynomial (Fin (s + L'.sum)) K :=
        MvPolynomial.rename (Fin.castAdd L'.sum) N_s + MvPolynomial.rename (Fin.natAdd s) G'
      have hG_0 : eval 0 G = 0 := by
        dsimp only [G]
        rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
        change eval 0 N_s + eval 0 G' = 0
        rw [(hNs_zero 0).mpr rfl, hG'_0, add_zero]
      have hfib (c : K) := fiber_card_norm_add N_s G' hNs_zero hNs_fiber_nc c
      set z := Set.ncard {x : Fin (s + L'.sum) → K | eval x G = 0}
      set u := Set.ncard {x : Fin (s + L'.sum) → K | eval x G = 1}
      refine ⟨G, z, u, by total_degree, hG_0, rfl, fun a ha => Int.ofNat_inj.mp <| by
          have h1 := hfib a
          have h2 := hfib 1
          rw [hu'_nc a ha] at h1
          rw [hu'_nc 1 one_ne_zero] at h2
          exact h1.trans h2.symm, ?_⟩
      have hz_eq := hfib 0
      have hu_eq := hfib 1
      rw [hz'_nc] at hz_eq
      rw [hu'_nc 1 one_ne_zero] at hu_eq
      rw [show (z : ℤ) - (u : ℤ) =
          (-(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m) * ((z' : ℤ) - (u' : ℤ)) by
          rw [hz_eq, hu_eq, ← h1_sub_us]; ring,
        hdiff', List.length_cons, Finset.prod_range_succ', List.getD_cons_zero, mul_comm]
      simp only [List.getD_cons_succ]

private theorem exact_q_valuation_of_normSum_diff {q S t z u : ℕ} {A_odd : ℤ} (hq : 2 ≤ q)
    (hpart : z + (q - 1) * u = q ^ S) (hS : t + 2 ≤ S)
    (hdiff : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd) (hcop : (q : ℤ) ∣ A_odd - 1) :
    q ^ t ∣ z ∧ ¬ q ^ (t + 1) ∣ z := by
  have hp_z : (z : ℤ) + ((q : ℤ) - 1) * (u : ℤ) = (q : ℤ) ^ S := by
    have := congrArg (Nat.cast (R := ℤ)) hpart
    push_cast [Int.ofNat_sub (by omega : 1 ≤ q)] at this
    exact this
  set Q_quo : ℤ := (q : ℤ) ^ (S - (t + 1)) + ((q : ℤ) - 1) * (-1 : ℤ) ^ (t + 1) * A_odd
  have hz_closed : (z : ℤ) = (q : ℤ) ^ t * Q_quo := by
    apply mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0)
    have hS_split : (q : ℤ) ^ S = (q : ℤ) * ((q : ℤ) ^ t * (q : ℤ) ^ (S - (t + 1))) := by
      rw [← mul_assoc, ← pow_succ', ← pow_add, show t + 1 + (S - (t + 1)) = S by omega]
    have hneg_pow : (-(q : ℤ)) ^ (t + 1) = (q : ℤ) * ((q : ℤ) ^ t * (-1 : ℤ) ^ (t + 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
      ring
    dsimp only [Q_quo]
    linear_combination hp_z + ((q : ℤ) - 1) * hdiff + hS_split + ((q : ℤ) - 1) * A_odd * hneg_pow
  refine ⟨Int.ofNat_dvd.mp ⟨Q_quo, by push_cast; exact hz_closed⟩, fun hqt1 => ?_⟩
  obtain ⟨k, hk⟩ := Int.ofNat_dvd.mpr hqt1
  rw [Nat.cast_pow, pow_succ, mul_assoc] at hk
  have hQ_eq : Q_quo = (q : ℤ) * k :=
    mul_left_cancel₀ (pow_ne_zero t (by positivity : (q : ℤ) ≠ 0)) (hz_closed.symm.trans hk)
  obtain ⟨cA, hcA⟩ := hcop
  obtain ⟨cP, hcP⟩ := dvd_pow_self (q : ℤ) (by omega : S - (t + 1) ≠ 0)
  have hunit_dvd : (q : ℤ) ∣ (-1 : ℤ) ^ (t + 1) :=
    ⟨cP + (-1 : ℤ) ^ (t + 1) * (A_odd - cA) - k, by
      dsimp only [Q_quo] at hQ_eq
      linear_combination -hQ_eq + hcP - (-1 : ℤ) ^ (t + 1) * hcA⟩
  have hle1 : q ≤ 1 :=
    Nat.le_of_dvd zero_lt_one (by simpa using Int.natAbs_dvd_natAbs.mpr hunit_dvd)
  omega

private theorem exists_unique_common_zero_of_le_sum (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    ∀ (r n : ℕ) (d : Fin r → ℕ), n ≤ ∑ i : Fin r, d i →
      ∃ P : Fin r → MvPolynomial (Fin n) (GaloisField p f),
        (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
        (∀ x : Fin n → GaloisField p f, (∀ i : Fin r, eval x (P i) = 0) ↔ x = 0) := by
  let K := GaloisField p f
  intro r
  induction r with
  | zero =>
    intro n d hn
    simp only [univ_eq_empty, sum_empty, Nat.le_zero] at hn
    subst hn
    exact ⟨Fin.elim0, fun i => Fin.elim0 i,
      fun x => ⟨fun _ => Subsingleton.elim x 0, fun _ i => Fin.elim0 i⟩⟩
  | succ r ih =>
    intro n d hn
    rw [Fin.sum_univ_succ] at hn
    let s₀ := min n (d 0)
    let n' := n - s₀
    have hn_eq : s₀ + n' = n := by omega
    obtain ⟨P₀, hP₀_deg, hP₀_zero⟩ :
        ∃ P₀ : MvPolynomial (Fin s₀) K,
          P₀.totalDegree ≤ d 0 ∧ (∀ y : Fin s₀ → K, eval y P₀ = 0 ↔ y = 0) := by
      by_cases hs₀0 : s₀ = 0
      · have : Subsingleton (Fin s₀ → K) := by rw [hs₀0]; infer_instance
        exact ⟨0, by simp, fun y => ⟨fun _ => Subsingleton.elim y 0, fun _ => map_zero _⟩⟩
      · obtain ⟨N_s, hN_deg, hN_zero, _⟩ := exists_normPoly_galoisField p f s₀ hf (by omega)
        exact ⟨N_s, hN_deg.trans (Nat.min_le_right _ _), hN_zero⟩
    obtain ⟨P', hP'_deg, hP'_zero⟩ := ih n' (fun j => d j.succ) (by omega)
    let Q : Fin (r + 1) → MvPolynomial (Fin (s₀ + n')) K :=
      Fin.cases (MvPolynomial.rename (Fin.castAdd n') P₀)
        (fun j => MvPolynomial.rename (Fin.natAdd s₀) (P' j))
    let P : Fin (r + 1) → MvPolynomial (Fin n) K :=
      fun i => MvPolynomial.rename (finCongr hn_eq) (Q i)
    refine ⟨P, fun i => (MvPolynomial.totalDegree_rename_le _ _).trans <|
      Fin.cases ((MvPolynomial.totalDegree_rename_le _ _).trans hP₀_deg)
        (fun j => (MvPolynomial.totalDegree_rename_le _ _).trans (hP'_deg j)) i, fun x => ?_⟩
    refine ⟨fun hall => ?_, fun hx i => ?_⟩
    · have h0 : (x ∘ finCongr hn_eq) ∘ Fin.castAdd n' = 0 := by
        simpa only [P, Q, Fin.cases_zero, MvPolynomial.eval_rename, hP₀_zero] using hall 0
      have h1 : (x ∘ finCongr hn_eq) ∘ Fin.natAdd s₀ = 0 := (hP'_zero _).mp fun j => by
        simpa only [P, Q, Fin.cases_succ, MvPolynomial.eval_rename] using hall j.succ
      funext v
      have := congrFun ((finAddArrowEquiv s₀ n' K).injective (Prod.ext h0 h1 :
        finAddArrowEquiv s₀ n' K (x ∘ finCongr hn_eq) = finAddArrowEquiv s₀ n' K 0))
        ((finCongr hn_eq).symm v)
      simpa using this
    · subst hx
      dsimp only [P, Q]
      rw [MvPolynomial.eval_rename]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cases_zero, MvPolynomial.eval_rename]
        exact (hP₀_zero 0).mpr rfl
      · rw [Fin.cases_succ, MvPolynomial.eval_rename]
        exact (hP'_zero 0).mpr rfl j

private theorem exists_normSum_exact_q_dvd_galoisField (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ} (hleB : ∀ s ∈ L, s ≤ B)
    (hS : L.length + 1 ≤ L.sum) :
    ∃ G : MvPolynomial (Fin L.sum) (GaloisField p f),
      G.totalDegree ≤ B ∧
      1 ≤ Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      (p ^ f) ^ (L.length - 1) ∣ Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      ¬ (p ^ f) ^ L.length ∣ Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hcard_K : Fintype.card K = p ^ f :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p f (by omega))
  set q := p ^ f
  have hq2 : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨G, z, u, hG_deg, hG_0, hz_nc, hu_nc, hdiff⟩ :=
    exists_normSum_exact_valuation_galoisField p f hf L hL hge2 hleB
  have hlen_pos : 1 ≤ L.length := List.length_pos_iff.mpr hL
  set t := L.length - 1
  have ht1 : t + 1 = L.length := by omega
  have hz_pos : 1 ≤ z := by
    rw [← hz_nc, ← Finset.coe_filter_univ, Set.ncard_coe_finset]
    exact Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hG_0⟩⟩
  have hpart : z + (q - 1) * u = q ^ L.sum :=
    hz_nc ▸ hcard_K ▸ card_zero_add_card_sub_one_mul_eq_pow G hu_nc
  let f_odd (j : ℕ) : ℤ := ∑ m ∈ range (L.getD j 0 - 1), (q : ℤ) ^ m
  set A_odd : ℤ := ∏ j ∈ range L.length, f_odd j
  have hdiff_fact : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd := by
    rw [hdiff, ht1, Finset.prod_mul_distrib, prod_const, card_range]
  have hcop : (q : ℤ) ∣ A_odd - 1 := by
    refine prod_sub_one_dvd (range L.length) (q : ℤ) f_odd fun j hj => ?_
    have hj_lt : j < L.length := mem_range.mp hj
    have hs2 : 2 ≤ L.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      exact hge2 _ (List.getElem_mem hj_lt)
    dsimp only [f_odd]
    rw [show L.getD j 0 - 1 = (L.getD j 0 - 2) + 1 by omega, geom_sum_succ, add_sub_cancel_right]
    exact dvd_mul_right _ _
  obtain ⟨hdvd_t, hndvd_t1⟩ :=
    exact_q_valuation_of_normSum_diff hq2 hpart (by omega : t + 2 ≤ L.sum) hdiff_fact hcop
  rw [ht1] at hndvd_t1
  exact ⟨G, hG_deg, hz_nc ▸ ⟨hz_pos, hdvd_t, hndvd_t1⟩⟩

private theorem exists_single_poly_exact_q_dvd_galoisField (p f D m : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (hD2 : 2 ≤ D) (hm_ge : D + 1 ≤ m) :
    let K := GaloisField p f
    let q := p ^ f
    let μ := (m - 1) / D
    ∃ G_m : MvPolynomial (Fin m) K,
      G_m.totalDegree ≤ D ∧
      1 ≤ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
      q ^ μ ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
      ¬ q ^ (μ + 1) ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hcard_K : Fintype.card K = p ^ f :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card p f (by omega))
  set q := p ^ f
  have hq2 : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  set μ := (m - 1) / D
  have hμ_ge1 : 1 ≤ μ := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by omega)
  have hdiv_mod : μ * D + (m - 1) % D = m - 1 := by
    simpa [μ, mul_comm] using Nat.div_add_mod (m - 1) D
  have hmod_lt : (m - 1) % D < D := Nat.mod_lt _ (by omega)
  set ρ := (m - 1) % D + 1
  have hm_decomp : μ * D + ρ = m := by omega
  have h2μ : 2 * μ ≤ μ * D := mul_comm 2 μ ▸ Nat.mul_le_mul_left μ hD2
  by_cases hρ1 : ρ = 1
  · let L := List.replicate μ D
    have hL_sum : L.sum = μ * D := List.sum_replicate_nat
    obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
      exists_normSum_exact_q_dvd_galoisField p f hf L (by simp [L]; omega)
        (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact hD2)
        (fun s hs => by rw [List.eq_of_mem_replicate hs])
        (by rw [List.length_replicate, hL_sum]; omega)
    rw [List.length_replicate] at hG_dvd hG_ndvd
    have hm_len : L.sum + 1 = m := by omega
    let G_m : MvPolynomial (Fin m) K :=
      MvPolynomial.rename (finCongr hm_len) (MvPolynomial.rename (Fin.castAdd 1) G)
    have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
        q * Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
      have h1 := ncard_common_zeros_rename_equiv (finCongr hm_len)
        (fun _ : Fin 1 => MvPolynomial.rename (Fin.castAdd 1) G)
      have h2 := ncard_common_zeros_castAdd (k := 1) (fun _ : Fin 1 => G)
      simp only [Fin.forall_fin_one, pow_one] at h1 h2
      rw [h1, h2, hcard_K]
    refine ⟨G_m, by total_degree, hGm_ncard ▸ ⟨le_trans (by simp)
      (Nat.mul_le_mul (by omega : 1 ≤ q) hG_pos), ?_, fun hdvd1 =>
      hG_ndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp (pow_succ' q μ ▸ hdvd1))⟩⟩
    rw [show q ^ μ = q * q ^ (μ - 1) by rw [← pow_succ', Nat.sub_add_cancel hμ_ge1]]
    exact mul_dvd_mul_left q hG_dvd
  · let L := List.replicate μ D ++ [ρ]
    have hL_sum : L.sum = m := by
      simp only [L, List.sum_append, List.sum_replicate_nat, List.sum_singleton, hm_decomp]
    have hmem (s : ℕ) (hs : s ∈ L) : 2 ≤ s ∧ s ≤ D := by
      rcases List.mem_append.mp hs with hrep | hsing
      · rw [List.eq_of_mem_replicate hrep]
        exact ⟨hD2, le_rfl⟩
      · have := List.mem_singleton.mp hsing
        omega
    obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
      exists_normSum_exact_q_dvd_galoisField p f hf L (by simp [L])
        (fun s hs => (hmem s hs).left) (fun s hs => (hmem s hs).right)
        (by simp only [L, List.length_append, List.length_replicate, List.length_singleton,
          hL_sum]; omega)
    simp only [L, List.length_append, List.length_replicate, List.length_singleton,
      Nat.add_sub_cancel] at hG_dvd hG_ndvd
    let G_m : MvPolynomial (Fin m) K := MvPolynomial.rename (finCongr hL_sum) G
    have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
        Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
      simpa only [Fin.forall_fin_one] using
        ncard_common_zeros_rename_equiv (finCongr hL_sum) (fun _ : Fin 1 => G)
    exact ⟨G_m, (MvPolynomial.totalDegree_rename_le _ _).trans hG_deg,
      hGm_ncard ▸ ⟨hG_pos, hG_dvd, hG_ndvd⟩⟩

private theorem ncard_common_zeros_glue_max {K : Type*} [CommSemiring K] [Finite K]
    {r S_other m : ℕ} (i_max : Fin r)
    (P_other : Fin r → MvPolynomial (Fin S_other) K) (G_m : MvPolynomial (Fin m) K)
    (hPo_zero : ∀ y : Fin S_other → K, (∀ i : Fin r, eval y (P_other i) = 0) ↔ y = 0)
    (hPo_deg_max : (P_other i_max).totalDegree = 0) :
    let Q_comb : Fin r → MvPolynomial (Fin (S_other + m)) K := fun i =>
      if i = i_max then MvPolynomial.rename (Fin.natAdd S_other) G_m
      else MvPolynomial.rename (Fin.castAdd m) (P_other i)
    Set.ncard {x : Fin (S_other + m) → K | ∀ i : Fin r, eval x (Q_comb i) = 0} =
      Set.ncard {z : Fin m → K | eval z G_m = 0} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  intro Q_comb
  have hPo_max_zero (y : Fin S_other → K) : eval y (P_other i_max) = 0 := by
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hPo_deg_max
    have hev0 : eval 0 (P_other i_max) = 0 := (hPo_zero 0).mpr rfl i_max
    rw [hC, eval_C] at hev0 ⊢
    exact hev0
  have h1 : Set.ncard {x : Fin (S_other + m) → K | ∀ i : Fin r, eval x (Q_comb i) = 0} =
      Set.ncard {p : (Fin S_other → K) × (Fin m → K) | p.fst = 0 ∧ eval p.snd G_m = 0} := by
    refine ncard_setOf_congr_equiv (finAddArrowEquiv S_other m K) fun x => ?_
    refine ⟨fun hx => ⟨(hPo_zero _).mp fun i => ?_, ?_⟩, fun ⟨hy0, hG⟩ i => ?_⟩
    · by_cases hi : i = i_max
      · exact hi ▸ hPo_max_zero _
      · simpa only [Q_comb, finAddArrowEquiv, Equiv.coe_fn_mk, ite_eq_right hi,
          MvPolynomial.eval_rename] using hx i
    · simpa only [Q_comb, finAddArrowEquiv, Equiv.coe_fn_mk, ite_eq_left rfl,
        MvPolynomial.eval_rename] using hx i_max
    · dsimp only [Q_comb]
      by_cases hi : i = i_max
      · rw [ite_eq_left hi, MvPolynomial.eval_rename]
        exact hG
      · rw [ite_eq_right hi, MvPolynomial.eval_rename]
        change eval (finAddArrowEquiv S_other m K x).fst (P_other i) = 0
        rw [hy0]
        exact (hPo_zero 0).mpr rfl i
  rw [h1, ← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset,
    show (univ.filter fun p : (Fin S_other → K) × (Fin m → K) => p.fst = 0 ∧ eval p.snd G_m = 0) =
      ({0} : Finset (Fin S_other → K)) ×ˢ (univ.filter fun z : Fin m → K => eval z G_m = 0) by
      ext ⟨y, z⟩; simp [and_comm, eq_comm],
    card_product, card_singleton, one_mul]

end KatzExtremalHelpers

/-! ### Unit-exact optimality of Katz's theorem (1971) -/

/-- **Unit-exact optimality of Katz's theorem (1971) and Ax's theorem (1964):** for every finite
field `F`, every `n : ℕ`, every `r ≥ 1`, and every positive degree tuple `d : Fin r → ℕ`, there
exists an explicit norm-sum system `P` with `(P i).totalDegree ≤ d i`, nonempty zero set, and
exact `q`-adic valuation `μ = (n - ∑ i, d i + D - 1) / D` (`q ^ μ ∣ #Z`, `¬ q ^ (μ + 1) ∣ #Z`). -/
theorem exists_common_zeros_exact_katz_valuation (F : Type u) [Field F] [Fintype F]
    (n r : ℕ) (hr : 1 ≤ r) (d : Fin r → ℕ) (hd : ∀ i : Fin r, 1 ≤ d i) :
    let D := univ.sup d
    let μ := (n - ∑ i : Fin r, d i + D - 1) / D
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      Fintype.card F ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ Fintype.card F ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f_pn, hp, hcard⟩ := FiniteField.card F p
  set f : ℕ := (f_pn : ℕ)
  have hf : 1 ≤ f := f_pn.pos
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := galoisFieldRingEquiv F hcard
  have hcard_K : Fintype.card K = p ^ f := (Fintype.card_congr e.toEquiv).symm.trans hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  set D := univ.sup d
  set S_d := ∑ i : Fin r, d i
  set μ := (n - S_d + D - 1) / D
  have hD_ge1 : 1 ≤ D := (hd ⟨0, hr⟩).trans (Finset.le_sup (f := d) (mem_univ _))
  suffices hK : ∃ P_K : Fin r → MvPolynomial (Fin n) K,
      (∀ i : Fin r, (P_K i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      q ^ μ ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      ¬ q ^ (μ + 1) ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} by
    obtain ⟨P_K, hdeg_K, h1, hdvd, hndvd⟩ := hK
    refine ⟨fun i => (P_K i).map e.symm.toRingHom,
      fun i => (MvPolynomial.totalDegree_map_le _ _).trans (hdeg_K i), ?_⟩
    dsimp only
    rw [← common_zeros_congr_ringEquiv e.symm P_K, hcard]
    exact ⟨h1, hdvd, hndvd⟩
  rcases le_or_gt n S_d with hn_le | hn_gt
  · have hμ0 : μ = 0 := by
      dsimp only [μ]
      rw [Nat.sub_eq_zero_of_le hn_le, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    obtain ⟨P_K, hdeg_K, hzero_K⟩ := exists_unique_common_zero_of_le_sum p f hf r n d hn_le
    refine ⟨P_K, hdeg_K, ?_⟩
    rw [ncard_setOf_eq_one hzero_K, hμ0]
    exact ⟨le_rfl, by simp, fun hdvd1 => by
      have := Nat.le_of_dvd zero_lt_one (by simpa using hdvd1)
      omega⟩
  · by_cases hD1 : D = 1
    · have hd_eq1 (i : Fin r) : d i = 1 :=
        le_antisymm ((Finset.le_sup (f := d) (mem_univ i)).trans hD1.le) (hd i)
      have hμ_eq : μ = n - r := by simp [μ, S_d, hd_eq1, hD1]
      have hrn : r + (n - r) = n := by
        simp only [S_d, hd_eq1, sum_const, card_fin, smul_eq_mul, mul_one] at hn_gt
        omega
      let P_K : Fin r → MvPolynomial (Fin n) K := fun i =>
        MvPolynomial.rename (finCongr hrn) (MvPolynomial.rename (Fin.castAdd (n - r)) (X i))
      have hncard_eq : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
          q ^ (n - r) := by
        rw [ncard_common_zeros_rename_equiv (finCongr hrn),
          ncard_common_zeros_castAdd (fun i : Fin r => (X i : MvPolynomial (Fin r) K)), hcard_K,
          ncard_setOf_eq_one (a := (0 : Fin r → K)) (fun y => by simp [funext_iff]), mul_one]
      refine ⟨P_K, fun i => by rw [hd_eq1 i]; total_degree, hncard_eq ▸ hμ_eq ▸
        ⟨Nat.one_le_pow _ _ (by omega), dvd_rfl, fun hdvd1 => by
          have := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hdvd1
          omega⟩⟩
    · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup univ ⟨⟨0, hr⟩, mem_univ _⟩ d
      let d_other : Fin r → ℕ := fun i => if i = i_max then 0 else d i
      set S_other := ∑ i : Fin r, d_other i
      have hS_split : S_other + D = S_d := by
        dsimp only [S_other, S_d, D]
        rw [← Finset.add_sum_erase univ d (mem_univ i_max),
          ← Finset.add_sum_erase univ d_other (mem_univ i_max), hi_max,
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)]
        simp [d_other, add_comm]
      set m := n - S_other
      have hm_eq : S_other + m = n := by omega
      obtain ⟨G_m, hGm_deg, hGm_pos, hGm_dvd, hGm_ndvd⟩ :=
        exists_single_poly_exact_q_dvd_galoisField p f D m hf (by omega) (by omega)
      obtain ⟨P_other, hPo_deg, hPo_zero⟩ :=
        exists_unique_common_zero_of_le_sum p f hf r S_other d_other le_rfl
      let Q_comb : Fin r → MvPolynomial (Fin (S_other + m)) K := fun i =>
        if i = i_max then MvPolynomial.rename (Fin.natAdd S_other) G_m
        else MvPolynomial.rename (Fin.castAdd m) (P_other i)
      refine ⟨fun i => MvPolynomial.rename (finCongr hm_eq) (Q_comb i), fun i =>
        (MvPolynomial.totalDegree_rename_le _ _).trans <| by
          dsimp only [Q_comb]
          split_ifs with hi
          · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hi ▸ hi_max ▸ hGm_deg)
          · exact (MvPolynomial.totalDegree_rename_le _ _).trans
              (by simpa only [d_other, ite_eq_right hi] using hPo_deg i), ?_⟩
      rw [(ncard_common_zeros_rename_equiv (finCongr hm_eq) Q_comb).trans
        (ncard_common_zeros_glue_max i_max P_other G_m hPo_zero
          (Nat.eq_zero_of_le_zero (by simpa only [d_other, ite_eq_left rfl] using hPo_deg i_max))),
        show μ = (m - 1) / D by dsimp only [μ]; rw [show n - S_d + D - 1 = m - 1 by omega]]
      exact ⟨hGm_pos, hGm_dvd, hGm_ndvd⟩

end Cslib.FieldTheory.Finite
