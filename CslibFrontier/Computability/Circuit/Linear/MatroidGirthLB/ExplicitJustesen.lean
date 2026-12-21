/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.ColumnSupportMatrix
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.LinarithCast
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Square `F₂` Punctured-Justesen Linear Girth Family

Proves that for every block length `n = 15 * j * 2^(3*j - 3)` (`j ≥ 25`) there is a square binary
matrix `M ∈ F₂^{n × n}` with systematic matroid girth `g(M_M) ≥ (7 / 600) * n` (hence `> n / 90`),
by a punctured rate-`1/2` binary Justesen concatenation [Justesen1972] of a systematic
Reed–Solomon outer code over `GF(2^(3j))` with punctured Wozencraft inner blocks. Combined with
the field-independent depth-2 and depth-3 wire lower bounds, this gives superlinear wire lower
bounds for these matrices [GalHansenKouckyPudlakViola2013].

Explicitness is not certified: the statement is a bare existential, and its proof picks the field
basis and evaluation points by `Classical.choice` (`GaloisField 2 k`, `LinearEquiv.ofFinrankEq`,
`Function.Embedding.nonempty_of_card_le`), so no computable or polynomial-time matrix
construction is provided (#13376).

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.exists_punctured_justesen_girth`: for every `j ≥ 25` and
  `n = 15 * j * 2^(3*j - 3)`, there exists a square binary matrix `M ∈ F₂^{n × n}` with
  `(7 * n) / 600 ≤ g(M_M)`.

## References

* [J. Justesen, *Class of Constructive Asymptotically Good Algebraic Codes*][Justesen1972]
* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

private noncomputable def polyOfCoeff {F : Type*} [Field F] (K : ℕ) :
    (Fin K → F) →ₗ[F] Polynomial F where
  toFun a := ∑ t : Fin K, Polynomial.C (a t) * Polynomial.X ^ t.val
  map_add' a b := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Polynomial.smul_eq_C_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

private noncomputable def polyEvalMap {F : Type*} [Field F] {ι : Type*} (K : ℕ) (pts : ι → F) :
    (Fin K → F) →ₗ[F] (ι → F) where
  toFun a i := (polyOfCoeff K a).eval (pts i)
  map_add' _ _ := funext fun _ => by simp only [map_add, Polynomial.eval_add, Pi.add_apply]
  map_smul' _ _ := funext fun _ => by
    simp only [map_smul, Polynomial.eval_smul, Pi.smul_apply, RingHom.id_apply]

private lemma card_zmod2_hammingWeight_le (m r : ℕ) :
    (Finset.univ.filter fun u : Fin m → ZMod 2 => hammingWeight u ≤ r).card =
      ∑ w ∈ Finset.range (r + 1), m.choose w := by
  simp_rw [← card_vectors_of_weight]
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.range (r + 1)) hammingWeight).symm

private lemma justesen_base_const :
    (10 : ℝ) ≤ (2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3 := by
  have h15 : (42 / 125 : ℝ) ≤ (93 / 100 : ℝ) ^ 15 := by norm_num
  have h93 : (42 / 125 : ℝ) ^ 6 * (93 / 100 : ℝ) ^ 3 ≤ ((93 / 100 : ℝ) ^ 31) ^ 3 := by
    calc _ ≤ ((93 / 100 : ℝ) ^ 15) ^ 6 * (93 / 100 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h15 6) (by norm_num)
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_left h93
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7)
  have hnum : (10 : ℝ) ≤
      (2 : ℝ) ^ 40 * (7 / 100 : ℝ) ^ 7 * ((42 / 125 : ℝ) ^ 6 * (93 / 100 : ℝ) ^ 3) := by norm_num
  linarith

private lemma zmod2_small_weight_card_lt {j : ℕ} (hj : 25 ≤ j) :
    (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j).card <
      2 ^ (2 * j - 4) := by
  classical
  set r : ℕ := (7 * j - 1) / 20
  set c : ℝ := (7 / 100 : ℝ) ^ 7 * ((93 / 100 : ℝ) ^ 31) ^ 3
  have hfilt :
      (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j) =
        (Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => hammingWeight u ≤ r) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
    omega
  have hcard_le :
      ((Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 =>
          20 * hammingWeight u < 7 * j).card : ℝ) ≤
        Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) := by
    rw [hfilt, card_zmod2_hammingWeight_le, Nat.cast_sum]
    exact Cslib.sum_choose_le_exp_mul_binEntropy (by norm_num) (by norm_num)
      (by cast_linarith [show 20 * r ≤ 7 * j by omega])
  have hexp20 :
      (Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100))) ^ 20 = (c ^ j)⁻¹ := by
    rw [← Real.exp_natCast_mul]
    have harg : (20 : ℕ) * (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) = -Real.log (c ^ j) := by
      dsimp only [c]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      norm_num
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
  have hpow_gt : (16 : ℝ) ^ 20 < ((2 : ℝ) ^ 40 * c) ^ j := by
    calc (16 : ℝ) ^ 20 < (10 : ℝ) ^ 25 := by norm_num
      _ ≤ (10 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
      _ ≤ ((2 : ℝ) ^ 40 * c) ^ j :=
          pow_le_pow_left₀ (by norm_num) (by simpa only [c, mul_assoc] using justesen_base_const) j
  have h2pow : ((2 : ℝ) ^ (2 * j - 4)) ^ 20 * (16 : ℝ) ^ 20 = (2 : ℝ) ^ (40 * j) := by
    rw [← mul_pow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_mul]
    congr 1
    omega
  have hexp_lt :
      Real.exp (((5 * j : ℕ) : ℝ) * Real.binEntropy (7 / 100)) < (2 : ℝ) ^ (2 * j - 4) := by
    refine lt_of_pow_lt_pow_left₀ 20 (by positivity) ?_
    rw [hexp20, inv_lt_iff_one_lt_mul₀' (by positivity), mul_comm]
    refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ 20)
    rw [mul_one, ← mul_assoc, mul_comm ((16 : ℝ) ^ 20), h2pow, pow_mul, ← mul_pow]
    exact hpow_gt
  exact_mod_cast lt_of_le_of_lt hcard_le hexp_lt

private lemma hammingWeight_eq_sum_equiv {m : ℕ} {α : Type*} [Fintype α]
    {F : Type*} [Zero F] [DecidableEq F] (e : Fin m ≃ α) (v : Fin m → F) :
    hammingWeight v = ∑ p : α, if v (e.symm p) ≠ 0 then 1 else 0 := by
  rw [hammingWeight_eq_card_filter, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ fun r => by simp only [Equiv.symm_apply_apply]

private lemma zmod2_proj_fiber_card {k b : ℕ} (hbk : b ≤ k) (w : Fin b → ZMod 2) :
    (Finset.univ.filter fun y : Fin k → ZMod 2 =>
      (fun t : Fin b => y ⟨t.val, lt_of_lt_of_le t.isLt hbk⟩) = w).card = 2 ^ (k - b) := by
  classical
  let e : (Fin (k - b) → ZMod 2) → (Fin k → ZMod 2) := fun z t =>
    if h : t.val < b then w ⟨t.val, h⟩ else z ⟨t.val - b, by omega⟩
  have hcard : (Finset.univ : Finset (Fin (k - b) → ZMod 2)).card =
      (Finset.univ.filter fun y : Fin k → ZMod 2 =>
        (fun t : Fin b => y ⟨t.val, lt_of_lt_of_le t.isLt hbk⟩) = w).card := by
    refine Finset.card_bij (fun z _ => e z)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun t => by simp [e, t.isLt]⟩)
      (fun z₁ _ z₂ _ h => funext fun r => by
        have hr := congr_fun h ⟨b + r.val, by omega⟩
        simp only [e, show ¬ (b + r.val < b) by omega, ↓reduceDIte] at hr
        rwa [show (⟨b + r.val - b, by omega⟩ : Fin (k - b)) = r from
          Fin.ext (Nat.add_sub_cancel_left b r.val)] at hr)
      (fun y hy => ⟨fun r => y ⟨b + r.val, by omega⟩, Finset.mem_univ _, funext fun t => by
        dsimp only [e]
        split_ifs with ht
        · simpa only [Fin.eta] using (congr_fun (Finset.mem_filter.mp hy).2 ⟨t.val, ht⟩).symm
        · exact congr_arg y (Fin.ext (Nat.add_sub_of_le (not_lt.mp ht)))⟩)
  rw [← hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma polyOfCoeff_coeff {F : Type*} [Field F] {K : ℕ} (a : Fin K → F) (m : ℕ) :
    (polyOfCoeff K a).coeff m = if h : m < K then a ⟨m, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply,
    show polyOfCoeff K a = ∑ t : Fin K, Polynomial.C (a t) * Polynomial.X ^ t.val from rfl, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp only [↓reduceIte, mul_one]
    · intro t _ ht
      simp only [show m ≠ t.val from fun h => ht (Fin.ext h.symm), ↓reduceIte, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun t _ => by
      simp only [show m ≠ t.val by omega, ↓reduceIte, mul_zero]

private lemma polyOfCoeff_injective {F : Type*} [Field F] (K : ℕ) :
    Function.Injective (polyOfCoeff (F := F) K) := by
  intro a b h
  funext t
  have hc := congr_arg (fun p : Polynomial F => p.coeff t.val) h
  simpa only [polyOfCoeff_coeff, t.isLt, ↓reduceDIte, Fin.eta] using hc

private lemma polyOfCoeff_natDegree_lt {F : Type*} [Field F] {K : ℕ}
    {a : Fin K → F} (ha : a ≠ 0) :
    (polyOfCoeff K a).natDegree < K := by
  have hp : polyOfCoeff K a ≠ 0 := fun h =>
    ha (polyOfCoeff_injective K (by simpa only [map_zero] using h))
  by_contra hge
  exact Polynomial.leadingCoeff_ne_zero.mpr hp
    (by rw [Polynomial.leadingCoeff, polyOfCoeff_coeff, dite_eq_right (by omega)])

private lemma card_polyOfCoeff_eval_eq_zero_lt {F : Type*} [Field F] [DecidableEq F]
    {ι : Type*} [Fintype ι] {K : ℕ} (α : ι → F) (hα : Function.Injective α)
    {a : Fin K → F} (ha : a ≠ 0) :
    (Finset.univ.filter fun i : ι => (polyOfCoeff K a).eval (α i) = 0).card < K := by
  have hp0 : polyOfCoeff K a ≠ 0 := fun h =>
    ha (polyOfCoeff_injective K (h.trans (map_zero _).symm))
  exact (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hp0 hα.injOn
    fun _ hi => (Finset.mem_filter.mp hi).2).trans_lt (polyOfCoeff_natDegree_lt ha)

/-- **Square `F₂` Punctured-Justesen Girth Bound:** For every `j ≥ 25`, setting
`n = 15 * j * 2^(3*j - 3)`, there exists a square binary matrix `M ∈ F₂^{n × n}` with
`g(M_M) ≥ (7 / 600) * n` (and finite girth, since `n > 0`). The witness is a punctured Justesen
code built through `Classical.choice`; explicitness (a computable construction) is not certified
(#13376). -/
theorem exists_punctured_justesen_girth {j : ℕ} (hj : 25 ≤ j) :
    let n := 15 * j * 2 ^ (3 * j - 3)
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      (7 * (n : ℝ)) / 600 ≤ ((matroidGirth M).toNat : ℝ) := by
  classical
  dsimp only
  set k : ℕ := 3 * j
  set b : ℕ := 2 * j
  set N : ℕ := 6 * 2 ^ (3 * j - 3)
  set K_dim : ℕ := 5 * 2 ^ (3 * j - 3)
  set n : ℕ := 15 * j * 2 ^ (3 * j - 3)
  have hK_le_N : K_dim ≤ N := Nat.mul_le_mul_right _ (by decide)
  have hN_sub_K : N - K_dim = 2 ^ (3 * j - 3) := by omega
  have hn_in : K_dim * k = n := show 5 * 2 ^ (3 * j - 3) * (3 * j) = _ by ring
  have hn_out : (N - K_dim) * k + N * b = n := by
    rw [hN_sub_K]
    exact show 2 ^ (3 * j - 3) * (3 * j) + 6 * 2 ^ (3 * j - 3) * (2 * j) = _ by ring
  have hN_le_pow : N ≤ 2 ^ k - 1 := by
    have hpow : 2 ^ k = 8 * 2 ^ (3 * j - 3) := by
      rw [show k = 3 + (3 * j - 3) by omega, pow_add]
      norm_num
    have := Nat.one_le_two_pow (n := 3 * j - 3)
    omega
  -- Finite field `F := GaloisField 2 k` of size `2^k` and `ZMod 2`-dimension `k`
  let F := GaloisField 2 k
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 k (by omega))
  have hfinrankF : Module.finrank (ZMod 2) F = k :=
    (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
      simpa only [hcardF, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := F))).symm
  let eF : F ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearEquiv.ofFinrankEq F (Fin k → ZMod 2) (by rw [hfinrankF, Module.finrank_fin_fun])
  -- Choose `N` distinct nonzero evaluation points `α : Fin N → F`
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := {a : F // a ≠ 0})
    (by simpa only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      hcardF] using hN_le_pow)
  let α : Fin N → F := fun i => (emb i).val
  have hα_inj : Function.Injective α := fun _ _ h => emb.injective (Subtype.ext h)
  let αK : Fin K_dim → F := fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩
  have hαK_inj : Function.Injective αK := fun _ _ h =>
    Fin.ext (by simpa only [Fin.val_mk] using congr_arg Fin.val (hα_inj h))
  -- Reed–Solomon systematic interpolation `rsEval : (Fin K_dim → F) →ₗ[F] (Fin N → F)`
  let evalK := polyEvalMap K_dim αK
  have hevalK_inj : Function.Injective evalK :=
    (injective_iff_map_eq_zero _).mpr fun a ha => by_contra fun hane => by
      have hlt := card_polyOfCoeff_eval_eq_zero_lt αK hαK_inj hane
      rw [Finset.filter_true_of_mem (p := fun i : Fin K_dim =>
          (polyOfCoeff K_dim a).eval (αK i) = 0) fun i _ => congr_fun ha i,
        Finset.card_univ, Fintype.card_fin] at hlt
      omega
  let interpEquiv : (Fin K_dim → F) ≃ₗ[F] (Fin K_dim → F) :=
    LinearEquiv.ofBijective evalK ⟨hevalK_inj, LinearMap.injective_iff_surjective.mp hevalK_inj⟩
  let rsEval := (polyEvalMap K_dim α).comp interpEquiv.symm.toLinearMap
  have hrs_sys (x : Fin K_dim → F) (i : Fin K_dim) :
      rsEval x ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩ = x i :=
    congr_fun (interpEquiv.apply_symm_apply x) i
  have hrs_wt (x : Fin K_dim → F) (hx : x ≠ 0) :
      2 ^ (3 * j - 3) + 1 ≤ (Finset.univ.filter fun i : Fin N => rsEval x i ≠ 0).card := by
    have hax : interpEquiv.symm x ≠ 0 := fun h =>
      hx (by rw [← interpEquiv.apply_symm_apply x, h, map_zero])
    have hzero : (Finset.univ.filter fun i : Fin N => rsEval x i = 0).card < K_dim :=
      card_polyOfCoeff_eval_eq_zero_lt α hα_inj hax
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N))) (p := fun i => rsEval x i = 0)
    simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hpart
    omega
  -- Bit-level equivalences for input `Fin n` and output `Fin n`
  let eIn : Fin n ≃ Fin K_dim × Fin k := (finProdFinEquiv.trans (finCongr hn_in)).symm
  let eOut : Fin n ≃ (Fin (N - K_dim) × Fin k) ⊕ (Fin N × Fin b) :=
    (((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
      (finCongr hn_out)).symm
  let projB : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v t => v ⟨t.val, lt_of_lt_of_le t.isLt (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let decodeIn : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin K_dim → F) :=
    { toFun := fun x i => eF.symm (fun t => x (eIn.symm (i, t)))
      map_add' := fun _ _ => funext fun _ => map_add eF.symm _ _
      map_smul' := fun c _ => funext fun _ => map_smul eF.symm c _ }
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x r =>
        let c := rsEval (decodeIn x)
        match eOut r with
        | Sum.inl (i_tail, t) => eF (c ⟨K_dim + i_tail.val, by omega⟩) t
        | Sum.inr (i, t) => projB (eF (α i * c i)) t
      map_add' := fun _ _ => funext fun r => by
        dsimp only [Pi.add_apply]
        cases eOut r with
        | inl _ => simp only [map_add, Pi.add_apply]
        | inr _ => simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun s _ => funext fun r => by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        have hsmul_rs (v : Fin K_dim → F) : rsEval (s • v) = s • rsEval v :=
          (rsEval.restrictScalars (ZMod 2)).map_smul s v
        cases eOut r with
        | inl _ => simp only [map_smul, hsmul_rs, Pi.smul_apply]
        | inr _ => simp only [map_smul, hsmul_rs, Pi.smul_apply, mul_smul_comm] }
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' T
  refine ⟨M, ?_⟩
  have hpow2 : 2 ^ (3 * j - 3) = 2 * 2 ^ (3 * j - 4) := by
    rw [show 3 * j - 3 = (3 * j - 4) + 1 by omega, pow_succ, mul_comm]
  -- Prove `7 * n ≤ 600 * (wt(x) + wt(M x))` for every nonzero `x`
  have hwt_lower (x : Fin n → ZMod 2) (hx : x ≠ 0) :
      7 * n ≤ 600 * (hammingWeight x + hammingWeight (M.mulVec x)) := by
    rw [LinearMap.toMatrix'_mulVec T x]
    let xF : Fin K_dim → F := decodeIn x
    have hxF_ne : xF ≠ 0 := fun h0 => hx <| funext fun r => by
      have hi := congr_arg eF (congr_fun h0 (eIn r).1)
      dsimp only [xF, decodeIn, LinearMap.coe_mk, AddHom.coe_mk] at hi
      rw [LinearEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at hi
      simpa only [Prod.mk.eta, Equiv.symm_apply_apply, Pi.zero_apply] using congr_fun hi (eIn r).2
    let c : Fin N → F := rsEval xF
    let eBlock : Fin (5 * j) ≃ Fin k ⊕ Fin b :=
      (finSumFinEquiv.trans (finCongr (by omega : k + b = 5 * j))).symm
    let blockVec : Fin N → (Fin (5 * j) → ZMod 2) := fun i r =>
      match eBlock r with
      | Sum.inl t => eF (c i) t
      | Sum.inr t => projB (eF (α i * c i)) t
    -- Express `wt(x) + wt(T x)` as the sum of `N` punctured Wozencraft block weights
    have htotal_wt :
        hammingWeight x + hammingWeight (T x) = ∑ i : Fin N, hammingWeight (blockVec i) := by
      let eN : Fin K_dim ⊕ Fin (N - K_dim) ≃ Fin N :=
        finSumFinEquiv.trans (finCongr (by omega : K_dim + (N - K_dim) = N))
      have hwt_x : hammingWeight x =
          ∑ i : Fin K_dim, hammingWeight (eF (c ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩)) := by
        rw [hammingWeight_eq_sum_equiv eIn, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c, hrs_sys, xF, decodeIn, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.apply_symm_apply, hammingWeight_eq_card_filter, Finset.card_filter]
      have hwt_Tx : hammingWeight (T x) =
          (∑ i_tail : Fin (N - K_dim), hammingWeight (eF (c ⟨K_dim + i_tail.val, by omega⟩))) +
          (∑ i : Fin N, hammingWeight (projB (eF (α i * c i)))) := by
        rw [hammingWeight_eq_sum_equiv eOut, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        simp only [T, c, xF, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
          hammingWeight_eq_card_filter, Finset.card_filter]
      have hsum_N :
          (∑ i : Fin K_dim, hammingWeight (eF (c ⟨i.val, lt_of_lt_of_le i.isLt hK_le_N⟩))) +
          (∑ i_tail : Fin (N - K_dim), hammingWeight (eF (c ⟨K_dim + i_tail.val, by omega⟩))) =
          ∑ i : Fin N, hammingWeight (eF (c i)) := by
        rw [← Equiv.sum_comp eN, Fintype.sum_sum_type]
        rfl
      rw [hwt_x, hwt_Tx, ← add_assoc, hsum_N, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hammingWeight_eq_sum_equiv eBlock, Fintype.sum_sum_type]
      simp only [blockVec, Equiv.apply_symm_apply, hammingWeight_eq_card_filter, Finset.card_filter]
    -- Fiber bound: at most `2^j` indices `i ∈ I_pos` share the same `blockVec i`
    let I_pos := Finset.univ.filter fun i : Fin N => c i ≠ 0
    have hIpos_ge : 2 ^ (3 * j - 3) + 1 ≤ I_pos.card := hrs_wt xF hxF_ne
    have hfiber (u : Fin (5 * j) → ZMod 2) :
        (I_pos.filter fun i => blockVec i = u).card ≤ 2 ^ j := by
      let w : Fin b → ZMod 2 := fun t => u (eBlock.symm (Sum.inr t))
      have hFib_card : (Finset.univ.filter fun y : Fin k → ZMod 2 => projB y = w).card = 2 ^ j := by
        dsimp only [projB, LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [show k - b = j by omega] using zmod2_proj_fiber_card (show b ≤ k by omega) w
      rw [← hFib_card]
      refine Finset.card_le_card_of_injOn (fun i => eF (α i * c i)) (fun i hi => ?_)
        (fun i₁ hi₁ i₂ hi₂ hmap => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, funext fun t => ?_⟩
        simpa only [blockVec, w, Equiv.apply_symm_apply] using
          congr_fun hi.2 (eBlock.symm (Sum.inr t))
      · simp only [Finset.mem_coe, Finset.mem_filter, I_pos, Finset.mem_univ, true_and] at hi₁ hi₂
        have hci : c i₁ = c i₂ := eF.injective <| funext fun t => by
          simpa only [blockVec, Equiv.apply_symm_apply] using
            (congr_fun hi₁.2 (eBlock.symm (Sum.inl t))).trans
              (congr_fun hi₂.2 (eBlock.symm (Sum.inl t))).symm
        have hmul : α i₁ * c i₁ = α i₂ * c i₂ := eF.injective hmap
        rw [hci] at hmul
        exact hα_inj (mul_right_cancel₀ hi₂.1 hmul)
    -- Count bad blocks in `I_pos`
    let S_bad := Finset.univ.filter fun u : Fin (5 * j) → ZMod 2 => 20 * hammingWeight u < 7 * j
    let I_bad := I_pos.filter fun i => 20 * hammingWeight (blockVec i) < 7 * j
    have hIbad_le : I_bad.card ≤ 2 ^ (3 * j - 4) := by
      calc I_bad.card = ∑ u ∈ S_bad, (I_pos.filter fun i => blockVec i = u).card := by
            simpa only [I_bad, S_bad, Finset.mem_filter, Finset.mem_univ, true_and] using
              (Finset.sum_card_fiberwise_eq_card_filter I_pos S_bad blockVec).symm
        _ ≤ S_bad.card * 2 ^ j := (Finset.sum_le_sum fun u _ => hfiber u).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
        _ ≤ 2 ^ (2 * j - 4) * 2 ^ j :=
            Nat.mul_le_mul_right _ (le_of_lt (zmod2_small_weight_card_lt hj))
        _ = 2 ^ (3 * j - 4) := by
            rw [← pow_add]
            congr 1
            omega
    let I_good := I_pos \ I_bad
    have hIgood_ge : 2 ^ (3 * j - 4) ≤ I_good.card := by
      have : I_good.card = I_pos.card - I_bad.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    have h20 : 2 ^ (3 * j - 4) * (7 * j) ≤ 20 * (hammingWeight x + hammingWeight (T x)) := by
      rw [htotal_wt, Finset.mul_sum]
      calc 2 ^ (3 * j - 4) * (7 * j) ≤ I_good.card * (7 * j) := Nat.mul_le_mul_right _ hIgood_ge
        _ = ∑ _i ∈ I_good, 7 * j := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I_good, 20 * hammingWeight (blockVec i) := Finset.sum_le_sum fun i hi => by
            simp only [I_good, I_bad, Finset.mem_sdiff, Finset.mem_filter] at hi
            exact Nat.le_of_not_lt fun hlt => hi.2 ⟨hi.1, hlt⟩
        _ ≤ ∑ i : Fin N, 20 * hammingWeight (blockVec i) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hn_eq : 7 * n = 30 * (2 ^ (3 * j - 4) * (7 * j)) := by
      have : n = 15 * j * 2 ^ (3 * j - 3) := rfl
      rw [this, hpow2]
      ring
    omega
  obtain ⟨x_min, hx_ne, hx_eq⟩ :=
    matroidGirth_mem_of_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) M
  rw [div_le_iff₀ (by norm_num), ← hx_eq, ENat.toNat_natCast, mul_comm _ (600 : ℝ)]
  exact_mod_cast hwt_lower x_min hx_ne

end Cslib.Circuits.Linear.MatroidGirthLB

end
