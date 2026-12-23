/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Basic
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Internal.TruncatedWalk
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Order Moment Martingale for Significant Vertices (Internal)

Internal Layer-A machinery proving the significant-vertex reach-probability bound
`WalkConfig.vProb_le_of_isSigVert` of [GargRazTal2018, §4]:

* Perspective-Jensen inequality (`perspective_pow_sum_le`) and affine recurrence bound
  (`recurrence_le_succ_mul_pow`).
* Incoming-layer uniform `L_∞` posterior bound `post_succ_le`: every vertex at layer `t + 1`
  obeys `post (t + 1) s' x ≤ 4 * 2 ^ ℓ₁ / |X|`.
* `k`-th moment progress potential `momentPot` tracking `∑_s vProb t s * ⟨post t s, f⟩ ^ k`,
  its single-step growth bound via `IsL2Extractor`, and the resulting significant-vertex bound
  `WalkConfig.vProb_le_of_isSigVert`.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
-/

public section

namespace Cslib.BranchingPrograms.Learning.Internal

open Finset Cslib.BitString

/-! ### Elementary scalar and perspective-Jensen inequalities -/

private theorem mul_div_pow_eq_div_pow_pred {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : b ≠ 0) :
    b * (a / b) ^ k = a ^ k / b ^ (k - 1) := by
  rw [div_pow, ← mul_pow_sub_one (by omega : k ≠ 0) b]
  field_simp [hb]

private theorem perspective_pow_sum_le {ι : Type*} (s : Finset ι) (p y : ι → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hp : ∀ i ∈ s, 0 ≤ p i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hzero : ∀ i ∈ s, p i = 0 → y i = 0) (hP : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, y i) ^ k / (∑ i ∈ s, p i) ^ (k - 1) ≤
      ∑ i ∈ s, if p i = 0 then 0 else y i ^ k / p i ^ (k - 1) := by
  set P := ∑ i ∈ s, p i
  let w : ι → ℝ := fun i => p i / P
  let z : ι → ℝ := fun i => if p i = 0 then 0 else y i / p i
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi => div_nonneg (hp i hi) hP.le
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hP.ne'
  have hz0 : ∀ i ∈ s, z i ∈ Set.Ici (0 : ℝ) := fun i hi => by
    dsimp only [z, Set.mem_Ici]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hy i hi) (hp i hi)
  have hjensen := (convexOn_pow k).map_sum_le hw0 hw1 hz0
  simp only [smul_eq_mul] at hjensen
  have hlin : ∑ i ∈ s, w i * z i = (∑ i ∈ s, y i) / P := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [w, z]
    split_ifs with hpi
    · rw [hzero i hi hpi, hpi]
      ring
    · field_simp [hpi, hP.ne']
  rw [hlin] at hjensen
  have hrhs : P * ∑ i ∈ s, w i * z i ^ k =
      ∑ i ∈ s, if p i = 0 then 0 else y i ^ k / p i ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w, z]
    split_ifs with hpi
    · simp [hpi]
    · rw [← mul_assoc, mul_div_cancel₀ _ hP.ne']
      exact mul_div_pow_eq_div_pow_pred hk hpi
  rw [← mul_div_pow_eq_div_pow_pred hk hP.ne', ← hrhs]
  exact mul_le_mul_of_nonneg_left hjensen hP.le

private theorem recurrence_le_succ_mul_pow {Z : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (h0 : Z 0 ≤ 1) {t₀ : ℕ} (hstep : ∀ t < t₀, Z (t + 1) ≤ R + R * Z t) :
    ∀ t ≤ t₀, Z t ≤ (t + 1 : ℝ) * R ^ t := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using h0
  | succ t ih =>
    intro ht
    have hZ := ih (Nat.le_of_succ_le ht)
    have hR_le : R ≤ R * R ^ t := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hR)
    calc Z (t + 1) ≤ R + R * Z t := hstep t (Nat.lt_of_succ_le ht)
      _ ≤ R * R ^ t + R * ((t + 1 : ℝ) * R ^ t) := by
          have : R * Z t ≤ R * ((t + 1 : ℝ) * R ^ t) := mul_le_mul_of_nonneg_left hZ (by linarith)
          linarith
      _ = ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) := by
          push_cast
          rw [pow_succ']
          ring

private theorem neg_abs_le_signVal_mul (b : Bool) (z : ℝ) : -|z| ≤ signVal b * z := by
  simpa only [abs_mul, abs_signVal, one_mul] using neg_abs_le (signVal b * z)

private theorem half_add_sub_pow_le {S D : ℝ} (hD : |D| ≤ S) (k : ℕ) :
    ((S + D) ^ k + (S - D) ^ k) / 2 ≤ (S + |D|) ^ k := by
  have hp1 : (S + D) ^ k ≤ (S + |D|) ^ k :=
    pow_le_pow_left₀ (by linarith [neg_abs_le D]) (by linarith [le_abs_self D]) k
  have hp2 : (S - D) ^ k ≤ (S + |D|) ^ k :=
    pow_le_pow_left₀ (by linarith [le_abs_self D]) (by linarith [neg_abs_le D]) k
  linarith

private theorem one_le_l2StepConst (r' k' : ℝ) (k : ℕ) :
    1 ≤ (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') := by
  linarith [one_le_pow₀ (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-r')))
    (n := k), show (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - k') by positivity]

/-- The `L₂`-extractor step multiplier `((1 + 2 ^ (-r')) ^ k + 2 ^ (k - k')) / (1 - δ) ^ (k - 1)`
is at least `1` whenever `0 ≤ δ < 1`. -/
theorem one_le_l2MomentRatio {δ r' k' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) :
    1 ≤ ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_le1 : (1 - δ) ^ (k - 1) ≤ 1 := pow_le_one₀ h1δ_pos.le (by linarith)
  rw [le_div_iff₀ (pow_pos h1δ_pos _)]
  linarith [one_le_l2StepConst r' k' k]

namespace WalkConfig

variable {m : ℕ} {S A X : Type*} [Fintype S] [Fintype A] [Fintype X]
variable (cfg : WalkConfig m S A X)

/-! ### Exact edge identities and incoming-layer `L_∞` posterior bound -/

private theorem edgeInner_eq_half_sum (t : ℕ) (s : S) (a : A) (b : Bool) (f : X → ℝ)
    (hns : ¬ cfg.isSigVert t s) (hgood : ¬ cfg.isBadEdge t s a) :
    ∑ x : X, cfg.edgeMass t s a b x * f x =
      (cfg.vProb t s / Fintype.card A) *
        ((∑ x : X, cfg.truncPost t s x * f x +
          signVal b * ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)) / 2) := by
  classical
  simp only [edgeMass, hgood, not_false_eq_true, true_and]
  have hpt (x : X) :
      (if cfg.matrix a x = b then cfg.truncMass t s x / Fintype.card A else 0) * f x =
        (cfg.vProb t s / Fintype.card A) *
          (cfg.truncPost t s x * f x * ((1 + signVal b * signVal (cfg.matrix a x)) / 2)) := by
    rw [cfg.truncMass_eq_vProb_mul_truncPost t s x hns]
    cases cfg.matrix a x <;> cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, signVal] <;> ring
  simp_rw [hpt, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem edgeProb_eq_half_sum (t : ℕ) (s : S) (a : A) (b : Bool)
    (hns : ¬ cfg.isSigVert t s) (hgood : ¬ cfg.isBadEdge t s a) :
    cfg.edgeProb t s a b =
      (cfg.vProb t s / Fintype.card A) *
        ((∑ x : X, cfg.truncPost t s x +
          signVal b * ∑ x : X, cfg.truncPost t s x * signVal (cfg.matrix a x)) / 2) := by
  simpa only [edgeProb, mul_one] using cfg.edgeInner_eq_half_sum t s a b (fun _ => 1) hns hgood

private theorem truncPost_signed_sum_ge (t : ℕ) (s : S) (a : A) (b : Bool)
    (hpos : 0 < cfg.vProb t s) (hns : ¬ cfg.isSigVert t s) (hgood : ¬ cfg.isBadEdge t s a) :
    1 - cfg.δ ≤ ∑ y : X, cfg.truncPost t s y +
      signVal b * ∑ y : X, cfg.truncPost t s y * signVal (cfg.matrix a y) := by
  have hα := cfg.sum_truncPost_ge t s hpos hns
  have hβ : |∑ y : X, cfg.truncPost t s y * signVal (cfg.matrix a y)| ≤ (2 : ℝ) ^ (-cfg.r') :=
    not_lt.mp hgood
  have hsb := neg_abs_le_signVal_mul b (∑ y : X, cfg.truncPost t s y * signVal (cfg.matrix a y))
  dsimp only [WalkConfig.δ]
  linarith

private theorem post_succ_le (hδ : cfg.δ ≤ 1 / 2)
    {t : ℕ} (ht : t < m) (s' : S) (x : X) :
    cfg.post (t + 1) s' x ≤ 4 * (2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X := by
  classical
  dsimp only [post]
  split_ifs with h0
  · positivity
  · have hpos : 0 < cfg.vProb (t + 1) s' :=
      lt_of_le_of_ne (cfg.vProb_nonneg (t + 1) s') (Ne.symm h0)
    rw [div_le_iff₀ hpos, cfg.walkMass_succ_eq_sum_edgeMass ht,
      cfg.vProb_succ_eq_sum_edgeProb ht, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨s, a, b⟩ _ => ?_
    dsimp only
    split_ifs with hstep
    · by_cases hstop : cfg.isBadEdge t s a ∨ cfg.isSigVert t s ∨ cfg.vProb t s = 0
      · simp [cfg.edgeMass_eq_zero_of_stopped hstop, cfg.edgeProb_eq_zero_of_stopped hstop]
      · push Not at hstop
        obtain ⟨hgood, hsig, hvp0⟩ := hstop
        have hvp_pos : 0 < cfg.vProb t s := lt_of_le_of_ne (cfg.vProb_nonneg t s) (Ne.symm hvp0)
        have hep_ge : (cfg.vProb t s / Fintype.card A) * (1 / 4 : ℝ) ≤ cfg.edgeProb t s a b := by
          rw [cfg.edgeProb_eq_half_sum t s a b hsig hgood]
          exact mul_le_mul_of_nonneg_left
            (by linarith [cfg.truncPost_signed_sum_ge t s a b hvp_pos hsig hgood]) (by positivity)
        have hem_le : cfg.edgeMass t s a b x ≤
            (cfg.vProb t s / Fintype.card A) * ((2 : ℝ) ^ cfg.ℓ₁ / Fintype.card X) := by
          dsimp only [edgeMass]
          split_ifs
          · rw [cfg.truncMass_eq_vProb_mul_truncPost t s x hsig, mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left (cfg.truncPost_le_bound t s x) (by positivity)
          · positivity
        exact (hem_le.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hep_ge (by positivity))
    · simp

/-! ### Moment potential and single-step perspective-Jensen bound -/

/-- `k`-th moment progress function `Z_t(f) = ∑_s vProb(t, s) * ⟨post(t, s), f⟩ ^ k`. -/
private noncomputable def momentPot (f : X → ℝ) (k t : ℕ) : ℝ :=
  ∑ s : S, cfg.vProb t s * (∑ x : X, cfg.post t s x * f x) ^ k

private theorem momentPot_zero {f : X → ℝ}
    (hf_avg : (∑ x : X, f x) / Fintype.card X = 1) (k : ℕ) :
    cfg.momentPot f k 0 = 1 := by
  classical
  have : Nonempty X := not_isEmpty_iff.mp fun _ => by simp at hf_avg
  have hterm (s : S) : cfg.vProb 0 s * (∑ x : X, cfg.post 0 s x * f x) ^ k =
      if s = cfg.prog.start then 1 else 0 := by
    rw [cfg.vProb_zero_eq]
    split_ifs with hs
    · subst hs
      have hinner : ∑ x : X, cfg.post 0 cfg.prog.start x * f x = 1 := by
        simp only [cfg.post_zero_start, one_div_mul_eq_div, ← Finset.sum_div, hf_avg]
      rw [one_mul, hinner, one_pow]
    · rw [zero_mul]
  simp [momentPot, hterm]

private theorem edge_pow_ratio_cancel {c num den : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hc : c ≠ 0) (hden : den ≠ 0) :
    (c * (num / 2)) ^ k / (c * (den / 2)) ^ (k - 1) = c * (num ^ k / (2 * den ^ (k - 1))) := by
  have hk0 : k ≠ 0 := by omega
  rw [mul_pow, mul_pow, div_pow, div_pow, ← mul_pow_sub_one hk0 c, ← mul_pow_sub_one hk0 (2 : ℝ)]
  field_simp [hc, hden]

private noncomputable def edgePotTerm (f : X → ℝ) (k t : ℕ) (s : S) (a : A) (b : Bool) : ℝ :=
  if cfg.edgeProb t s a b = 0 then 0
  else (∑ x : X, cfg.edgeMass t s a b x * f x) ^ k / cfg.edgeProb t s a b ^ (k - 1)

private theorem edgePotTerm_nonneg {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (k t : ℕ) (s : S) (a : A) (b : Bool) : 0 ≤ cfg.edgePotTerm f k t s a b := by
  dsimp only [edgePotTerm]
  split_ifs
  · exact le_rfl
  · exact div_nonneg
      (pow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (cfg.edgeMass_nonneg t s a b x) (hf0 x))
        k)
      (pow_nonneg (cfg.edgeProb_nonneg t s a b) _)

open Classical in
private theorem momentPot_vertex_le_sum_incoming {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m) (s' : S) :
    cfg.vProb (t + 1) s' * (∑ x : X, cfg.post (t + 1) s' x * f x) ^ k ≤
      ∑ e : S × A × Bool, match e with
        | (s, a, b) =>
          if cfg.prog.step ⟨t, ht⟩ s (a, b) = s' then cfg.edgePotTerm f k t s a b else 0 := by
  by_cases hvp0 : cfg.vProb (t + 1) s' = 0
  · rw [hvp0, zero_mul]
    exact Finset.sum_nonneg fun ⟨s, a, b⟩ _ => by
      dsimp only
      split_ifs
      · exact cfg.edgePotTerm_nonneg hf0 k t s a b
      · exact le_rfl
  · have hvp_pos : 0 < cfg.vProb (t + 1) s' :=
      lt_of_le_of_ne (cfg.vProb_nonneg (t + 1) s') (Ne.symm hvp0)
    set E := Finset.univ.filter fun e : S × A × Bool => cfg.prog.step ⟨t, ht⟩ e.1 e.2 = s'
    let pE : S × A × Bool → ℝ := fun ⟨s, a, b⟩ => cfg.edgeProb t s a b
    let yE : S × A × Bool → ℝ := fun ⟨s, a, b⟩ => ∑ x : X, cfg.edgeMass t s a b x * f x
    have hP_eq : ∑ e ∈ E, pE e = cfg.vProb (t + 1) s' := by
      rw [cfg.vProb_succ_eq_sum_edgeProb ht, Finset.sum_filter]
    have hY_eq : ∑ e ∈ E, yE e = ∑ x : X, cfg.walkMass (t + 1) s' x * f x := by
      rw [cfg.sum_walkMass_succ_mul ht s' f, Finset.sum_filter]
    have hlhs_eq : cfg.vProb (t + 1) s' * (∑ x : X, cfg.post (t + 1) s' x * f x) ^ k =
        (∑ e ∈ E, yE e) ^ k / (∑ e ∈ E, pE e) ^ (k - 1) := by
      rw [hP_eq, hY_eq]
      have hpost_sum : ∑ x : X, cfg.post (t + 1) s' x * f x =
          (∑ x : X, cfg.walkMass (t + 1) s' x * f x) / cfg.vProb (t + 1) s' := by
        simp only [post, hvp0, ↓reduceIte, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hpost_sum]
      exact mul_div_pow_eq_div_pow_pred hk1 hvp0
    rw [hlhs_eq]
    have hj := perspective_pow_sum_le E pE yE hk1
      (fun ⟨s, a, b⟩ _ => cfg.edgeProb_nonneg t s a b)
      (fun ⟨s, a, b⟩ _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (cfg.edgeMass_nonneg t s a b x) (hf0 x))
      (fun ⟨s, a, b⟩ _ hpe => by simp [yE, cfg.edgeMass_eq_zero_of_edgeProb_eq_zero hpe])
      (hP_eq.symm ▸ hvp_pos)
    simpa only [E, Finset.sum_filter, edgePotTerm, pE, yE] using hj

private theorem momentPot_succ_le_sum_edges {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m) :
    cfg.momentPot f k (t + 1) ≤ ∑ s : S, ∑ a : A, ∑ b : Bool, cfg.edgePotTerm f k t s a b := by
  classical
  calc cfg.momentPot f k (t + 1)
      ≤ ∑ s' : S, ∑ e : S × A × Bool, match e with
          | (s, a, b) =>
            if cfg.prog.step ⟨t, ht⟩ s (a, b) = s' then cfg.edgePotTerm f k t s a b else 0 :=
        Finset.sum_le_sum fun s' _ => cfg.momentPot_vertex_le_sum_incoming hf0 hk1 ht s'
    _ = ∑ e : S × A × Bool, match e with | (s, a, b) => cfg.edgePotTerm f k t s a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ⟨s, a, b⟩ _ => by simp
    _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => Fintype.sum_prod_type _

private theorem abs_sum_truncPost_mul_signVal_le {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (t : ℕ) (s : S) (a : A) :
    |∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)| ≤
      ∑ x : X, cfg.truncPost t s x * f x := by
  calc _ ≤ ∑ x : X, |cfg.truncPost t s x * f x * signVal (cfg.matrix a x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, cfg.truncPost t s x * f x := Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_signVal, mul_one,
          abs_of_nonneg (mul_nonneg (cfg.truncPost_nonneg t s x) (hf0 x))]

private theorem sum_bool_edgePotTerm_le (hδ : cfg.δ ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) (s : S)
    (hvp_pos : 0 < cfg.vProb t s) (hsig : ¬ cfg.isSigVert t s) (a : A) :
    let S_u := ∑ x : X, cfg.truncPost t s x * f x
    let D_u := ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)
    ∑ b : Bool, cfg.edgePotTerm f k t s a b ≤
      (cfg.vProb t s / Fintype.card A) *
        (((S_u + D_u) ^ k + (S_u - D_u) ^ k) / 2 / (1 - cfg.δ) ^ (k - 1)) := by
  classical
  have : Nonempty A := ⟨a⟩
  intro S_u D_u
  have h1δ_pos : 0 < 1 - cfg.δ := by linarith
  have hDu_le : |D_u| ≤ S_u := cfg.abs_sum_truncPost_mul_signVal_le hf0 t s a
  by_cases hbad : cfg.isBadEdge t s a
  · simp only [edgePotTerm, cfg.edgeProb_eq_zero_of_stopped (Or.inl hbad), ↓reduceIte,
      Finset.sum_const_zero]
    have hSD1 : 0 ≤ S_u + D_u := by linarith [neg_abs_le D_u, hDu_le]
    have hSD2 : 0 ≤ S_u - D_u := by linarith [le_abs_self D_u, hDu_le]
    positivity
  · have hper_b (b : Bool) : cfg.edgePotTerm f k t s a b ≤
        (cfg.vProb t s / Fintype.card A) *
          ((S_u + signVal b * D_u) ^ k / (2 * (1 - cfg.δ) ^ (k - 1))) := by
      have hden_b := cfg.truncPost_signed_sum_ge t s a b hvp_pos hsig hbad
      have hden_pos : 0 < ∑ y : X, cfg.truncPost t s y +
          signVal b * ∑ y : X, cfg.truncPost t s y * signVal (cfg.matrix a y) :=
        lt_of_lt_of_le h1δ_pos hden_b
      have hep_eq := cfg.edgeProb_eq_half_sum t s a b hsig hbad
      have hep_pos : 0 < cfg.edgeProb t s a b := by
        rw [hep_eq]
        positivity
      rw [edgePotTerm, ite_eq_right hep_pos.ne', hep_eq,
        cfg.edgeInner_eq_half_sum t s a b f hsig hbad,
        edge_pow_ratio_cancel hk1 (by positivity) hden_pos.ne']
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left
          (pow_nonneg (by linarith [neg_abs_le_signVal_mul b D_u, hDu_le]) k) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1δ_pos.le hden_b _) zero_le_two))
        (by positivity)
    rw [Fintype.sum_bool]
    exact (add_le_add (hper_b true) (hper_b false)).trans_eq (by
      simp only [signVal_true, signVal_false]
      ring)

/-! ### `L₂`-extractor moment-step bound -/

private theorem l2_truncPost_mul_le {ℓ_def : ℝ}
    (hℓ1_def : 2 * cfg.ℓ₁ + 3 ≤ ℓ_def) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_ub : ∀ x, f x ≤ 4 * (2 : ℝ) ^ cfg.ℓ₁) (t : ℕ) (s : S)
    (hSu_gt : (1 / 2 : ℝ) < ∑ x : X, cfg.truncPost t s x * f x) :
    let S_u := ∑ x : X, cfg.truncPost t s x * f x
    ∑ x : X, (cfg.truncPost t s x * f x / S_u) ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X := by
  have : Nonempty X := not_isEmpty_iff.mp fun _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hSu_gt
    norm_num at hSu_gt
  intro S_u
  have hSu_pos : 0 < S_u := by linarith
  have hpt_le (x : X) : cfg.truncPost t s x * f x ≤ 4 * (2 : ℝ) ^ (2 * cfg.ℓ₁) / Fintype.card X :=
    (mul_le_mul (cfg.truncPost_le_bound t s x) (hf_ub x) (hf0 x) (by positivity)).trans_eq
      (by real_log)
  have hnum : ∑ x : X, (cfg.truncPost t s x * f x) ^ 2 ≤
      (4 * (2 : ℝ) ^ (2 * cfg.ℓ₁) / Fintype.card X) * S_u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hpt_le x) (mul_nonneg (cfg.truncPost_nonneg t s x) (hf0 x))
  calc ∑ x : X, (cfg.truncPost t s x * f x / S_u) ^ 2
      = (∑ x : X, (cfg.truncPost t s x * f x) ^ 2) / S_u ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
    _ ≤ ((4 * (2 : ℝ) ^ (2 * cfg.ℓ₁) / Fintype.card X) * S_u) / S_u ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg S_u)
    _ = (4 * (2 : ℝ) ^ (2 * cfg.ℓ₁) / Fintype.card X) / S_u := by
        rw [sq, mul_div_mul_right _ _ hSu_pos.ne']
    _ ≤ (4 * (2 : ℝ) ^ (2 * cfg.ℓ₁) / Fintype.card X) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hSu_gt.le
    _ ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X := by real_log [hℓ1_def]

private theorem avg_pow_one_add_bias_le_of_isL2Extractor [Nonempty A] [Nonempty X]
    {M : A → X → Bool} {k' ℓ' r' : ℝ} (hExt : IsL2Extractor M k' ℓ' r')
    {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : X, q x = 1)
    (hq2 : ∑ x : X, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') / Fintype.card X) (k : ℕ) :
    (∑ a : A, (1 + |∑ x : X, q x * signVal (M a x)|) ^ k) / Fintype.card A ≤
      (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') := by
  classical
  let bias : A → ℝ := fun a => |∑ x : X, q x * signVal (M a x)|
  set B := Finset.univ.filter fun a : A => (2 : ℝ) ^ (-r') ≤ bias a
  have hApos : (0 : ℝ) < Fintype.card A := by positivity
  have hle1 (a : A) : bias a ≤ 1 := by
    calc bias a ≤ ∑ x : X, |q x * signVal (M a x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, q x := Finset.sum_congr rfl fun x _ => by
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (hq0 x)]
      _ = 1 := hq1
  have hB_sum : ∑ a ∈ B, (1 + bias a) ^ k ≤ (B.card : ℝ) * (2 : ℝ) ^ k :=
    (Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (by positivity) (show 1 + bias a ≤ 2 by linarith [hle1 a]) k).trans_eq
      (by simp)
  have hG_sum : ∑ a ∈ Bᶜ, (1 + bias a) ^ k ≤ (Fintype.card A : ℝ) * (1 + (2 : ℝ) ^ (-r')) ^ k := by
    have hpt : ∑ a ∈ Bᶜ, (1 + bias a) ^ k ≤ (Bᶜ.card : ℝ) * (1 + (2 : ℝ) ^ (-r')) ^ k :=
      (Finset.sum_le_sum fun a ha => by
        have hlt : bias a < (2 : ℝ) ^ (-r') :=
          not_le.mp (Finset.mem_filter.not.mp (Finset.mem_compl.mp ha) ∘ fun h =>
            ⟨Finset.mem_univ a, h⟩)
        exact pow_le_pow_left₀ (by positivity)
          (show 1 + bias a ≤ 1 + (2 : ℝ) ^ (-r') by linarith) k).trans_eq (by simp)
    exact hpt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Bᶜ)
      (by positivity))
  have hdiv : (∑ a : A, (1 + bias a) ^ k) / Fintype.card A ≤
      (B.card : ℝ) / Fintype.card A * (2 : ℝ) ^ k + (1 + (2 : ℝ) ^ (-r')) ^ k := by
    rw [← Finset.sum_add_sum_compl B, add_div]
    refine add_le_add ?_ ?_
    · rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hB_sum hApos.le
    · rw [div_le_iff₀ hApos, mul_comm]
      exact hG_sum
  exact (hdiv.trans (add_le_add (mul_le_mul_of_nonneg_right
    (isL2Extractor_iff.mp hExt q hq0 hq1 hq2) (pow_nonneg zero_le_two k)) le_rfl)).trans_eq
    (by rw [show (2 : ℝ) ^ (-k') * (2 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) - k') by real_log, add_comm])

private theorem avg_half_add_sub_pow_le_of_isL2Extractor [Nonempty A] [Nonempty X] {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r') (hℓ1_def : 2 * cfg.ℓ₁ + 3 ≤ 2 * ℓ')
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf_ub : ∀ x, f x ≤ 4 * (2 : ℝ) ^ cfg.ℓ₁)
    (k t : ℕ) (s : S) :
    let S_u := ∑ x : X, cfg.truncPost t s x * f x
    let D_u : A → ℝ := fun a => ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)
    (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
      1 + ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k := by
  intro S_u D_u
  have hApos : (0 : ℝ) < Fintype.card A := by positivity
  have hSu0 : 0 ≤ S_u :=
    Finset.sum_nonneg fun x _ => mul_nonneg (cfg.truncPost_nonneg t s x) (hf0 x)
  have hDu_le (a : A) : |D_u a| ≤ S_u := cfg.abs_sum_truncPost_mul_signVal_le hf0 t s a
  by_cases hsmall : S_u ≤ 1 / 2
  · have havg1 : (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤ 1 := by
      rw [div_le_one hApos]
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun a _ =>
        (half_add_sub_pow_le (hDu_le a) k).trans
          (pow_le_one₀ (by positivity) (by linarith [hDu_le a]))).trans_eq (by simp)
    linarith [show 0 ≤ ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k by
      positivity]
  · have hSu_pos : 0 < S_u := by linarith
    let q : X → ℝ := fun x => cfg.truncPost t s x * f x / S_u
    have hq0 : ∀ x, 0 ≤ q x := fun x =>
      div_nonneg (mul_nonneg (cfg.truncPost_nonneg t s x) (hf0 x)) hSu_pos.le
    have hq1 : ∑ x : X, q x = 1 := by
      rw [← Finset.sum_div]
      exact div_self hSu_pos.ne'
    have hpt (a : A) : ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2 ≤
        S_u ^ k * (1 + |∑ x : X, q x * signVal (cfg.matrix a x)|) ^ k := by
      have hsc : D_u a = S_u * ∑ x : X, q x * signVal (cfg.matrix a x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [q]
        field_simp [hSu_pos.ne']
      refine (half_add_sub_pow_le (hDu_le a) k).trans_eq ?_
      rw [hsc, abs_mul, abs_of_pos hSu_pos, ← mul_one_add, mul_pow]
    have havg := avg_pow_one_add_bias_le_of_isL2Extractor hExt hq0 hq1
      (cfg.l2_truncPost_mul_le hℓ1_def hf0 hf_ub t s (not_le.mp hsmall)) k
    have hbound : (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k := by
      calc _ ≤ (∑ a : A, S_u ^ k * (1 + |∑ x : X, q x * signVal (cfg.matrix a x)|) ^ k) /
              Fintype.card A :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hApos.le
        _ = S_u ^ k * ((∑ a : A, (1 + |∑ x : X, q x * signVal (cfg.matrix a x)|) ^ k) /
              Fintype.card A) := by
            rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right havg (pow_nonneg hSu0 k)
    linarith

private theorem sum_edges_from_vertex_le {C_step : ℝ}
    (hC1 : 1 ≤ C_step) (hδ : cfg.δ ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) (s : S)
    (hAvg :
      let S_u := ∑ x : X, cfg.truncPost t s x * f x
      let D_u : A → ℝ := fun a => ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)
      (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        1 + C_step * S_u ^ k) :
    let R := C_step / (1 - cfg.δ) ^ (k - 1)
    ∑ a : A, ∑ b : Bool, cfg.edgePotTerm f k t s a b ≤
      cfg.vProb t s * (R + R * (∑ x : X, cfg.post t s x * f x) ^ k) := by
  classical
  intro R
  have hR_den_pos : 0 < (1 - cfg.δ) ^ (k - 1) := pow_pos (by linarith) _
  have hC0 : 0 ≤ C_step := by linarith
  by_cases hstop : cfg.isSigVert t s ∨ cfg.vProb t s = 0
  · simp only [edgePotTerm, cfg.edgeProb_eq_zero_of_stopped (Or.inr hstop), ↓reduceIte,
      Finset.sum_const_zero]
    exact mul_nonneg (cfg.vProb_nonneg t s) (add_nonneg (div_nonneg hC0 hR_den_pos.le)
      (mul_nonneg (div_nonneg hC0 hR_den_pos.le)
        (pow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (cfg.post_nonneg t s x) (hf0 x)) k)))
  · push Not at hstop
    obtain ⟨hsig, hvp0⟩ := hstop
    have hvp_pos : 0 < cfg.vProb t s := lt_of_le_of_ne (cfg.vProb_nonneg t s) (Ne.symm hvp0)
    set S_u := ∑ x : X, cfg.truncPost t s x * f x
    set D_u : A → ℝ := fun a => ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)
    have hSu0 : 0 ≤ S_u :=
      Finset.sum_nonneg fun x _ => mul_nonneg (cfg.truncPost_nonneg t s x) (hf0 x)
    have hSu_le : S_u ≤ ∑ x : X, cfg.post t s x * f x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cfg.truncPost_le_post t s x) (hf0 x)
    calc ∑ a : A, ∑ b : Bool, cfg.edgePotTerm f k t s a b
        ≤ ∑ a : A, (cfg.vProb t s / Fintype.card A) *
            (((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2 / (1 - cfg.δ) ^ (k - 1)) :=
          Finset.sum_le_sum fun a _ => cfg.sum_bool_edgePotTerm_le hδ hf0 hk1 t s hvp_pos hsig a
      _ = cfg.vProb t s * (((∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) /
            Fintype.card A) / (1 - cfg.δ) ^ (k - 1)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          ring
      _ ≤ cfg.vProb t s * ((1 + C_step * S_u ^ k) / (1 - cfg.δ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAvg hR_den_pos.le) hvp_pos.le
      _ ≤ cfg.vProb t s * (R + R * (∑ x : X, cfg.post t s x * f x) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ hvp_pos.le
          rw [add_div, mul_div_right_comm]
          exact add_le_add (div_le_div_of_nonneg_right hC1 hR_den_pos.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSu0 hSu_le k)
              (div_nonneg hC0 hR_den_pos.le))

private theorem momentPot_succ_le {C_step : ℝ}
    (hC1 : 1 ≤ C_step) (hδ : cfg.δ ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m)
    (hAvg : ∀ s : S,
      let S_u := ∑ x : X, cfg.truncPost t s x * f x
      let D_u : A → ℝ := fun a => ∑ x : X, cfg.truncPost t s x * f x * signVal (cfg.matrix a x)
      (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        1 + C_step * S_u ^ k) :
    let R := C_step / (1 - cfg.δ) ^ (k - 1)
    cfg.momentPot f k (t + 1) ≤ R + R * cfg.momentPot f k t := by
  intro R
  have hR0 : 0 ≤ R := div_nonneg (by linarith) (pow_nonneg (by linarith) _)
  calc cfg.momentPot f k (t + 1)
      ≤ ∑ s : S, cfg.vProb t s * (R + R * (∑ x : X, cfg.post t s x * f x) ^ k) :=
        (cfg.momentPot_succ_le_sum_edges hf0 hk1 ht).trans
          (Finset.sum_le_sum fun s _ => cfg.sum_edges_from_vertex_le hC1 hδ hf0 hk1 t s (hAvg s))
    _ = R * (∑ s : S, cfg.vProb t s) + R * cfg.momentPot f k t := by
        simp only [mul_add, Finset.sum_add_distrib, momentPot, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ R * 1 + R * cfg.momentPot f k t :=
        add_le_add (mul_le_mul_of_nonneg_left (cfg.sum_vProb_le_one t) hR0) le_rfl
    _ = R + R * cfg.momentPot f k t := by rw [mul_one]

/-- Reach probability of any fixed significant vertex `(t₀, sStar)` is bounded by
`(t₀ + 1) * R ^ t₀ * 2 ^ (-k * ℓ₀)` via the `k`-th moment progress martingale. -/
theorem vProb_le_of_isSigVert [Nonempty A] [Nonempty X] {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r') (hℓ1_def : 2 * cfg.ℓ₁ + 3 ≤ 2 * ℓ')
    (hδ : cfg.δ ≤ 1 / 2) {k : ℕ} (hk1 : 1 ≤ k)
    {t₀ : ℕ} {sStar : S} (hsig : cfg.isSigVert t₀ sStar) :
    let R := ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - cfg.δ) ^ (k - 1)
    cfg.vProb t₀ sStar ≤ (t₀ + 1 : ℝ) * R ^ t₀ * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) := by
  intro R
  have hR1 : 1 ≤ R := one_le_l2MomentRatio cfg.δ_nonneg (by linarith) k
  wlog ht₀ : t₀ ≤ m generalizing t₀
  · have hv : cfg.vProb t₀ sStar = cfg.vProb (min t₀ m) sStar :=
      Finset.sum_congr rfl fun x _ => cfg.walkMass_eq_min t₀ sStar x
    have hp (y : X) : cfg.post t₀ sStar y = cfg.post (min t₀ m) sStar y := by
      simp only [post, hv, cfg.walkMass_eq_min t₀]
    have hsig' : cfg.isSigVert (min t₀ m) sStar := by simpa only [isSigVert, hv, hp] using hsig
    have hmin : min t₀ m ≤ t₀ := min_le_left t₀ m
    calc cfg.vProb t₀ sStar = cfg.vProb (min t₀ m) sStar := hv
      _ ≤ ((min t₀ m : ℕ) + 1 : ℝ) * R ^ (min t₀ m) * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) :=
          this hsig' (min_le_right t₀ m)
      _ ≤ (t₀ + 1 : ℝ) * R ^ t₀ * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast Nat.succ_le_succ hmin)
            (pow_le_pow_right₀ hR1 hmin) (by positivity) (by positivity)) (by positivity)
  rcases t₀ with _ | t
  · by_cases hℓ₀ : 0 ≤ cfg.ℓ₀
    · exact absurd hsig (cfg.not_isSigVert_zero hℓ₀ sStar)
    · simpa using ((Finset.single_le_sum (fun s _ => cfg.vProb_nonneg 0 s)
        (Finset.mem_univ sStar)).trans (cfg.sum_vProb_le_one 0)).trans
        (Real.one_le_rpow (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have ht_lt : t < m := Nat.lt_of_succ_le ht₀
  let f : X → ℝ := fun x => (Fintype.card X : ℝ) * cfg.post (t + 1) sStar x
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg hXpos.le (cfg.post_nonneg (t + 1) sStar x)
  have hf_ub (x : X) : f x ≤ 4 * (2 : ℝ) ^ cfg.ℓ₁ :=
    (mul_le_mul_of_nonneg_left (cfg.post_succ_le hδ ht_lt sStar x) hXpos.le).trans_eq
      (mul_div_cancel₀ _ hXpos.ne')
  have hf_avg : (∑ x : X, f x) / Fintype.card X = 1 := by
    simp only [f, ← Finset.mul_sum, cfg.sum_post_eq_one (t + 1) sStar hsig.1, mul_one]
    exact div_self hXpos.ne'
  have hZ_ub : cfg.momentPot f k (t + 1) ≤ ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) :=
    recurrence_le_succ_mul_pow hR1 (cfg.momentPot_zero hf_avg k).le
      (fun j hj => cfg.momentPot_succ_le (one_le_l2StepConst cfg.r' k' k) hδ hf0 hk1
        (lt_of_lt_of_le hj ht₀)
        (cfg.avg_half_add_sub_pow_le_of_isL2Extractor hExt hℓ1_def hf0 hf_ub k j))
      (t + 1) le_rfl
  have hinner_ge : (2 : ℝ) ^ cfg.ℓ₀ ≤ ∑ x : X, cfg.post (t + 1) sStar x * f x := by
    have hrew : ∑ x : X, cfg.post (t + 1) sStar x * f x =
        (Fintype.card X : ℝ) * ∑ x : X, cfg.post (t + 1) sStar x ^ 2 := by
      simp_rw [f, mul_left_comm, ← sq, ← Finset.mul_sum]
    linarith [(div_lt_iff₀ hXpos).mp hsig.2]
  have hZ_lb : cfg.vProb (t + 1) sStar * (2 : ℝ) ^ ((k : ℝ) * cfg.ℓ₀) ≤
      cfg.momentPot f k (t + 1) :=
    (mul_le_mul_of_nonneg_left ((by rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast] : (2 : ℝ) ^ ((k : ℝ) * cfg.ℓ₀) = ((2 : ℝ) ^ cfg.ℓ₀) ^ k).le.trans
      (pow_le_pow_left₀ (by positivity) hinner_ge k)) hsig.1.le).trans
      (Finset.single_le_sum (fun s _ => mul_nonneg (cfg.vProb_nonneg (t + 1) s) (pow_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg (cfg.post_nonneg (t + 1) s x) (hf0 x)) k))
        (Finset.mem_univ sStar))
  exact (((le_div_iff₀ (by positivity)).mpr hZ_lb).trans
    (div_le_div_of_nonneg_right hZ_ub (by positivity))).trans_eq
    (by rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul])

end WalkConfig

end Cslib.BranchingPrograms.Learning.Internal
