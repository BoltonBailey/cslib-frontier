/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Means
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Window
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random
import CslibFrontier.Tactic.LinarithCast

/-!
# Prices are nonpositively curved: the CN inequality

Theorem C.1 of *VP ≠ VNP over every field* [AnthropicVPVNP2026]. Let `x, v, m, z` be points of a
price `w` with `w(x, m), w(v, m) ≤ D` and `w(x, v) = 2D`. Then
`w(z, m)² ≤ ½ w(z, x)² + ½ w(z, v)² - D²` (`isPrice_sq_le_of_mid`).

The proof follows the paper. A *fan* adds to the price two sheets of new points between `x` and
`v`, built with random points (Proposition A.8); its distances form prices `W n` on two sheets of
`ℤ²` that are Lipschitz on each sheet. The mean norm `N` of these prices satisfies the
parallelogram law (Lemma C.2, `meanNorm_parallelogram`), and the four claims (i) to (iv) of the
paper bound `N` at the directions of the fan; letting `θ = 1/T` tend to `0` gives the inequality.
The two sheets are indexed by `Bool`; `x true` and `x false` are the paper's `x` and `v`.

## Main results

* `isPrice_sq_le_of_mid`: Theorem C.1.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem C.1 of the paper; module `Paper.Fan` (`thm_cn`)
-/

namespace Cslib.Circuits.Arithmetic.Separation.Curvature

open Finset Filter Topology Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation
    Cslib.Circuits.Arithmetic.Separation.WindowFn

variable {K : Type} [Field K] {Y : Type} {w : Y → Y → ℝ}

/-- Points at distance 0 have the same distances from all points. -/
theorem dist_congr_of_zero (hw : IsPrice K w) {a b : Y} (h : w a b = 0) (c : Y) :
    w a c = w b c := by
  linarith [hw.triangle a b c, hw.symm b a ▸ hw.triangle b a c]

/-- New points on segments, by Proposition A.8: for every `q` the point `(q, j)`, `0 ≤ j ≤ M`, is
placed at `b q` with probability `j / M` and otherwise at `a q`, with one random number for all. -/
theorem thm_cn_segments (hw : IsPrice K w) {Q : Type} (a b : Q → Y) {M : ℕ} (hM : 0 < M) :
    ∃ w' : Y ⊕ (Q × ℕ) → Y ⊕ (Q × ℕ) → ℝ, IsPrice K w' ∧
      (∀ y y', w' (.inl y) (.inl y') = w y y') ∧
      (∀ q q' j, j ≤ M → w' (.inr (q, j)) (.inr (q', j)) ≤
        (1 - j / M) * w (a q) (a q') + j / M * w (b q) (b q')) ∧
      (∀ q j j', j ≤ M → j' ≤ M → w' (.inr (q, j)) (.inr (q, j')) ≤
        |(j : ℝ) - j'| / M * w (a q) (b q)) ∧
      (∀ q, w' (.inl (a q)) (.inr (q, 0)) = 0) ∧
      (∀ q, w' (.inl (b q)) (.inr (q, M)) = 0) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨w', h1, h2, h3⟩ := IsPrice.exists_extend_of_weights hw (Λ := Fin M)
    (fun _ => 1 / (M : ℝ)) (fun _ => by positivity) (by simp [hM'.ne'])
    (fun l (κ : Q × ℕ) => if (l : ℕ) < κ.2 then b κ.1 else a κ.1)
  refine ⟨w', h1, h2, fun q q' j hj => (h3 _ _).trans_eq ?_, fun q j j' hj hj' => ?_,
    fun q => le_antisymm ((h3 _ _).trans_eq (by simp [hw.self])) (h1.nonneg _ _),
    fun q => le_antisymm ((h3 _ _).trans_eq (by simp [Fin.is_lt, hw.self])) (h1.nonneg _ _)⟩
  · simp only [Sum.elim_inr, ← Finset.mul_sum, apply_ite₂ w, sum_fin_ite_lt hj]
    field_simp
    ring
  · wlog hjj : j ≤ j' generalizing j j'
    · rw [h1.symm, abs_sub_comm]
      exact this j' j hj' hj (le_of_not_ge hjj)
    have h4 := Finset.sum_le_sum fun (l : Fin M) (_ : l ∈ univ) => show
        w (if (l : ℕ) < j then b q else a q) (if (l : ℕ) < j' then b q else a q) ≤
          (if (l : ℕ) < j' then w (a q) (b q) else 0) -
            if (l : ℕ) < j then w (a q) (b q) else 0 by
      split_ifs <;> first | rw [hw.self, sub_self] | omega | rw [sub_zero]
    rw [Finset.sum_sub_distrib, sum_fin_ite_lt hj, sum_fin_ite_lt hj'] at h4
    refine (h3 _ _).trans ?_
    simp only [Sum.elim_inr, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast hjj))]
    field_simp
    ring

/-! ### The fan -/

/-- The points of the fan: the old points, `γ_i`, and `G(i, j)` on both sheets. -/
abbrev FanPts (Y : Type) : Type := (Y ⊕ (Bool × ℕ)) ⊕ ((Bool × ℕ) × ℕ)

namespace FanPts
def old (y : Y) : FanPts Y := .inl (.inl y)
def γ (b : Bool) (i : ℕ) : FanPts Y := .inl (.inr (b, i))
def G (b : Bool) (i j : ℕ) : FanPts Y := .inr ((b, i), j)
end FanPts

open FanPts

/-- The fan for a given `n`, with `θ = 1 / T`, `L_i = |z γ_i|` and `ρ = 1 - j θ / n²`. -/
structure IsFan (K : Type) [Field K] (w : Y → Y → ℝ) (x : Bool → Y) (m z : Y) (D : ℝ) (T n : ℕ)
    (d : FanPts Y → FanPts Y → ℝ) : Prop where
  price : IsPrice K d
  D_nonneg : 0 ≤ D
  base : ∀ a b, d (old a) (old b) = w a b
  γ_zero : ∀ b, d (γ b 0) (old (x b)) = 0
  γ_last : ∀ b, d (γ b (n ^ 2)) (old m) = 0
  γ_le : ∀ b i i', i ≤ n ^ 2 → i' ≤ n ^ 2 → (n : ℝ) ^ 2 * d (γ b i) (γ b i') ≤ |(i : ℝ) - i'| * D
  z_G : ∀ b i j,
    j ≤ n ^ 2 * T → d (old z) (G b i j) = (1 - j / (n ^ 2 * T)) * d (old z) (γ b i)
  G_j_le : ∀ b i j j', j ≤ n ^ 2 * T → j' ≤ n ^ 2 * T →
    (n : ℝ) ^ 2 * d (G b i j) (G b i j') ≤ |(j : ℝ) - j'| / T * d (old z) (γ b i)
  G_i_le : ∀ b i i' j, i ≤ n ^ 2 → i' ≤ n ^ 2 → j ≤ n ^ 2 * T →
    (n : ℝ) ^ 2 * d (G b i j) (G b i' j) ≤ (1 - j / (n ^ 2 * T)) * (|(i : ℝ) - i'| * D)
  G_γ : ∀ b i j, j ≤ n ^ 2 * T → d (G b i j) (γ b i) ≤ j / (n ^ 2 * T) * d (old z) (γ b i)
  G_last : ∀ j, j ≤ n ^ 2 * T → d (G true (n ^ 2) j) (G false (n ^ 2) j) = 0

/-- **The fan** of the proof of Theorem C.1, built by two applications of Proposition A.8. -/
theorem thm_cn_fan (hw : IsPrice K w) (x : Bool → Y) (m z : Y) {D : ℝ} (hD : ∀ b, w (x b) m ≤ D)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    ∃ d : FanPts Y → FanPts Y → ℝ, IsFan K w x m z D T n d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨w1, hw1, e1, -, a2, hx, hm⟩ :=
    thm_cn_segments hw x (fun _ : Bool => m) (by positivity : 0 < n ^ 2)
  obtain ⟨w2, hw2, e2, b1, b2, g0, gM⟩ := thm_cn_segments hw1
    (fun q : Bool × ℕ => (Sum.inr q : Y ⊕ (Bool × ℕ))) (fun _ => Sum.inl z)
    (by positivity : 0 < n ^ 2 * T)
  push_cast at a2 b1 b2
  have hγ (b i i') (hi : i ≤ n ^ 2) (hi' : i' ≤ n ^ 2) :
      (n : ℝ) ^ 2 * w1 (.inr (b, i)) (.inr (b, i')) ≤ |(i : ℝ) - i'| * D :=
    (mul_le_mul_of_nonneg_left ((a2 b i i' hi hi').trans
      (mul_le_mul_of_nonneg_left (hD b) (by positivity))) (by positivity)).trans_eq (by field_simp)
  have hGγ (b i j) (hj : j ≤ n ^ 2 * T) :
      w2 (G b i j) (γ b i) ≤ (j : ℝ) / (n ^ 2 * T) * w2 (old z) (γ b i) := by
    have h := b2 (b, i) 0 j (Nat.zero_le _) hj
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), hw1.symm] at h
    rwa [G, γ, old, e2, hw2.symm (.inr _), dist_congr_of_zero hw2 (g0 (b, i))]
  refine ⟨w2, hw2, (hw.nonneg _ _).trans (hD true), fun a b => by rw [old, old, e2, e1],
    fun b => by rw [γ, old, e2, hw1.symm, hx], fun b => by rw [γ, old, e2, hw1.symm, hm],
    fun b i i' hi hi' => by simpa only [γ, e2] using hγ b i i' hi hi',
    fun b i j hj => le_antisymm ?_
      (by linarith [hw2.triangle (old z) (G b i j) (γ b i), hGγ b i j hj]),
    fun b i j j' hj hj' => (mul_le_mul_of_nonneg_left (b2 (b, i) j j' hj hj')
      (by positivity)).trans_eq (by rw [old, γ, e2, hw1.symm]; field_simp),
    fun b i i' j hi hi' hj => ?_, hGγ, fun j hj => ?_⟩
  · have h := b2 (b, i) (n ^ 2 * T) j le_rfl hj
    rw [Nat.cast_mul, Nat.cast_pow, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hj)),
      sub_div, div_self (by positivity), hw1.symm] at h
    simpa only [G, γ, old, e2, dist_congr_of_zero hw2 (gM (b, i))] using h
  · have h1 := mul_le_mul_of_nonneg_left (b1 (b, i) (b, i') j hj) (sq_nonneg (n : ℝ))
    rw [hw1.self, mul_zero, add_zero, mul_left_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hγ b i i' hi hi')
      (sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast hj))))
  · have h := b1 (true, n ^ 2) (false, n ^ 2) j hj
    exact le_antisymm (by
      simpa only [G, hw1.self, dist_congr_of_zero hw1 (hw1.symm _ _ ▸ hm true), hm false,
        mul_zero, add_zero] using h) (hw2.nonneg _ _)

/-! ### The fan in the coordinates of the windows -/

def fanPt (T n : ℕ) : Bool × ℤ × ℤ → FanPts Y
  | (b, i, k) => G b (clamp (n ^ 2) i) (clamp (n ^ 2 * T) (i + k + n))

def fanDist (d : FanPts Y → FanPts Y → ℝ) (T n : ℕ) (P P' : Bool × ℤ × ℤ) : ℝ :=
  (n : ℝ) ^ 2 * d (fanPt T n P) (fanPt T n P')

def fanLen (d : FanPts Y → FanPts Y → ℝ) (z : Y) (n : ℕ) (b : Bool) (i : ℤ) : ℝ :=
  d (old z) (γ b (clamp (n ^ 2) i))

def fanPot (d : FanPts Y → FanPts Y → ℝ) (x : Bool → Y) (T n : ℕ) (b : Bool) (P : ℤ × ℤ) : ℝ :=
  d (old (x b)) (fanPt T n (b, P))

namespace IsFan

variable {x : Bool → Y} {m z : Y} {D : ℝ} {T n : ℕ} {d : FanPts Y → FanPts Y → ℝ}

theorem z_γ_zero (F : IsFan K w x m z D T n d) (b : Bool) : d (old z) (γ b 0) = w z (x b) := by
  rw [F.price.symm, dist_congr_of_zero F.price (F.γ_zero b), F.price.symm, F.base]

theorem z_γ_last (F : IsFan K w x m z D T n d) (b : Bool) : d (old z) (γ b (n ^ 2)) = w z m := by
  rw [F.price.symm, dist_congr_of_zero F.price (F.γ_last b), F.price.symm, F.base]

theorem z_γ_le (F : IsFan K w x m z D T n d) (hn : 0 < n) (b : Bool) (i : ℕ) (hi : i ≤ n ^ 2) :
    d (old z) (γ b i) ≤ D + w z m := by
  have h2 : |((n ^ 2 : ℕ) : ℝ) - i| ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hi))]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h3 := (F.γ_le b (n ^ 2) i le_rfl hi).trans (mul_le_mul_of_nonneg_right h2 F.D_nonneg)
  nlinarith [F.z_γ_last b ▸ F.price.triangle (old z) (γ b (n ^ 2)) (γ b i),
    sq_pos_of_pos (Nat.cast_pos.2 hn : (0 : ℝ) < n)]

/-- `W_n` is Lipschitz with constant `Λ = 2 D + |z m|`. -/
theorem lipschitz (F : IsFan K w x m z D T n d) (hT : 0 < T) (hn : 0 < n) (b : Bool)
    (P h : ℤ × ℤ) :
    fanDist d T n (b, P) (b, P + h) ≤ (2 * D + w z m) * (|(h.1 : ℝ)| + |(h.2 : ℝ)|) := by
  set c1 := clamp (n ^ 2) P.1
  set c1' := clamp (n ^ 2) (P + h).1
  set c2 := clamp (n ^ 2 * T) (P.1 + P.2 + n)
  set c2' := clamp (n ^ 2 * T) ((P + h).1 + (P + h).2 + n)
  have h5 : |(c1 : ℝ) - c1'| ≤ |(h.1 : ℝ)| := by
    simpa [c1, c1', Prod.fst_add, abs_neg] using abs_clamp_sub_le (n ^ 2) P.1 (P + h).1
  have h8 : |(c2 : ℝ) - c2'| ≤ |(h.1 : ℝ)| + |(h.2 : ℝ)| := (abs_clamp_sub_le _ _ _).trans <| by
    have heq : ((P.1 + P.2 + n : ℤ) : ℝ) - (((P + h).1 + (P + h).2 + n : ℤ) : ℝ) =
        -((h.1 : ℝ) + h.2) := by push_cast [Prod.fst_add, Prod.snd_add]; ring
    simpa only [heq, abs_neg] using abs_add_le (h.1 : ℝ) h.2
  have h9 := F.G_i_le b c1 c1' c2 (clamp_le _ _) (clamp_le _ _) (clamp_le _ _)
  have h10 := (F.G_j_le b c1' c2 c2' (clamp_le _ _) (clamp_le _ _)).trans
    (mul_le_mul ((div_le_self (abs_nonneg _) (by exact_mod_cast hT : (1 : ℝ) ≤ T)).trans h8)
      (F.z_γ_le hn b c1' (clamp_le _ _)) (F.price.nonneg _ _) (by positivity))
  change (n : ℝ) ^ 2 * d (G b c1 c2) (G b c1' c2') ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (F.price.triangle (G b c1 c2) (G b c1' c2) (G b c1' c2'))
      (sq_nonneg (n : ℝ)), mul_le_mul_of_nonneg_right h5 F.D_nonneg,
    mul_nonneg (abs_nonneg ((c1 : ℝ) - c1')) F.D_nonneg,
    mul_nonneg (abs_nonneg (h.2 : ℝ)) F.D_nonneg, show 0 ≤ (c2 : ℝ) / (n ^ 2 * T) by positivity]

/-- The distance from `z` gives a lower bound for `W_n`. -/
theorem from_z (F : IsFan K w x m z D T n d) (b : Bool) (i k i' k' : ℤ) (h0 : 0 ≤ i + k + n)
    (h1 : i + k + n ≤ n ^ 2 * T) (h0' : 0 ≤ i' + k' + n) (h1' : i' + k' + n ≤ n ^ 2 * T) :
    (n : ℝ) ^ 2 * ((1 - (i + k + n) / (n ^ 2 * T)) * fanLen d z n b i
      - (1 - (i' + k' + n) / (n ^ 2 * T)) * fanLen d z n b i') ≤
      fanDist d T n (b, (i, k)) (b, (i', k')) := by
  have h6 := F.price.triangle (old z) (fanPt T n (b, (i', k'))) (fanPt T n (b, (i, k)))
  rw [fanPt, fanPt, F.z_G _ _ _ (clamp_le _ _), F.z_G _ _ _ (clamp_le _ _),
    clamp_window h0 h1, clamp_window h0' h1'] at h6
  rw [fanDist, fanLen, fanLen, fanPt, fanPt, F.price.symm (G b _ _) (G b _ _)]
  gcongr
  linarith

end IsFan

/-! ### The sequence of fans and its seminorm -/

section Claims

variable {x : Bool → Y} {m z : Y} {D : ℝ} {T : ℕ} {d : ℕ → FanPts Y → FanPts Y → ℝ}

def fanW (d : ℕ → FanPts Y → FanPts Y → ℝ) (T n : ℕ) : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ :=
  fanDist (d n) T (max n 1)

def fanWs (d : ℕ → FanPts Y → FanPts Y → ℝ) (T n : ℕ) (b : Bool) (P P' : ℤ × ℤ) : ℝ :=
  fanW d T n (b, P) (b, P')

def fanL (d : ℕ → FanPts Y → FanPts Y → ℝ) (z : Y) (n : ℕ) (b : Bool) (i : ℤ) : ℝ :=
  fanLen (d n) z (max n 1) b i

def fanP (d : ℕ → FanPts Y → FanPts Y → ℝ) (x : Bool → Y) (T n : ℕ) (b : Bool) (P : ℤ × ℤ) : ℝ :=
  fanPot (d n) x T (max n 1) b P

noncomputable def fanΛ₂ (d : ℕ → FanPts Y → FanPts Y → ℝ) (z : Y) : ℝ :=
  mean ((fun n b i _ => fanL d z n b i : WindowFn) * (fun n b i _ => fanL d z n b i : WindowFn))

theorem fanW_price (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) :
    IsPrice K (fanW d T n) :=
  ((hd n).price.comp (fanPt T (max n 1))).smul (by positivity)

theorem fanWs_lip (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 0 < T) :
    CrossingMetrics (fanWs d T) (2 * D + w z m) :=
  crossingMetrics_sheetMetrics (fanW_price hd) fun n b P g => (hd n).lipschitz hT (by simp) b P g

theorem fanL_bd (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) :
    WindowFn.Bounded fun n b i _ => fanL d z n b i :=
  ⟨D + w z m, fun n b i _ => (abs_of_nonneg ((hd n).price.nonneg _ _)).trans_le
    ((hd n).z_γ_le (by simp) b _ (clamp_le _ _))⟩

/-- `Λ₂ ≤ (D + |z m|)²`. -/
theorem thm_cn_Λ₂_le (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) :
    fanΛ₂ d z ≤ (D + w z m) ^ 2 :=
  (mean_le ((fanL_bd hd).mul (fanL_bd hd)) (WindowFn.Bounded.const ((D + w z m) ^ 2)) fun n b i _ =>
    (mul_self_le_mul_self ((hd n).price.nonneg _ _)
      ((hd n).z_γ_le (by simp) b _ (clamp_le _ _))).trans_eq (sq _).symm).trans_eq (mean_const _)

theorem fan_at (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) {n : ℕ} (e : max n 1 = n) :
    IsFan K w x m z D T n (d n) := by
  have h := hd n
  rwa [e] at h

theorem fanP_sub_le (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool)
    (P P' : ℤ × ℤ) :
    (n : ℝ) ^ 2 * (fanP d x T n b P - fanP d x T n b P') ≤ fanWs d T n b P P' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [fanWs] using (fanW_price hd 0).nonneg (b, P) (b, P')
  · have e : max n 1 = n := max_eq_left hn
    have hF := fan_at hd e
    have h := hF.price.symm (fanPt T n (b, P')) (fanPt T n (b, P)) ▸
      hF.price.triangle (old (x b)) (fanPt T n (b, P')) (fanPt T n (b, P))
    simp only [fanP, fanPot, fanWs, fanW, fanDist, e]
    nlinarith [sq_nonneg (n : ℝ)]

/-- **Claim (i)** of the proof of Theorem C.1: `N(1, 0) ≥ D`. -/
theorem thm_cn_i (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T)
    (hxx : w (x true) (x false) = 2 * D) : D ≤ meanNorm (fanW d T) (1, 0) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have H := fanWs_lip hd (by omega)
  have hw0 (a b : Y) : 0 ≤ w a b := (hd 0).base a b ▸ (hd 0).price.nonneg _ _
  have hX : WindowFn.Bounded fun n b i k =>
      (n : ℝ) ^ 2 * (fanP d x T n b (i + 1, k) - fanP d x T n b (i, k)) :=
    ⟨2 * D + w z m, fun n b i k => by
      have hl : fanWs d T n b (i, k) (i + 1, k) ≤ 2 * D + w z m := by
        simpa using H.lipschitz n b (i, k) (1, 0)
      exact abs_le.2 ⟨by linarith [fanP_sub_le hd n b (i, k) (i + 1, k)],
        by linarith [H.symm n b (i + 1, k) (i, k) ▸ fanP_sub_le hd n b (i + 1, k) (i, k)]⟩⟩
  have h2 := le_mean_tele (F := fun n b i k => fanP d x T n b (i, k)) hX
    (by simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul
      (2 * (w z (x true) + w z (x false)) / T)).const_sub (2 * D)) (by
    filter_upwards [eventually_large hT 0] with n hn k hk
    rcases hn with ⟨e, hn1, -, hn2, -⟩
    have hF := fan_at hd e
    have g1 : 2 * D ≤ fanP d x T n true ((n ^ 2 : ℕ), k) + fanP d x T n false ((n ^ 2 : ℕ), k) := by
      have ht := hF.price.triangle (old (x true))
        (G true (n ^ 2) (clamp (n ^ 2 * T) ((n : ℤ) ^ 2 + k + n))) (old (x false))
      rw [hF.base, hxx, dist_congr_of_zero hF.price (hF.G_last _ (clamp_le _ _)),
        hF.price.symm (G false _ _)] at ht
      simpa only [fanP, fanPot, fanPt, e, Nat.cast_pow, clamp_sq] using ht
    have g0 (b : Bool) : fanP d x T n b (0, k) ≤ ((k : ℝ) + n) / (n ^ 2 * T) * w z (x b) := by
      have h6 := hF.G_γ b 0 _ (clamp_le (n ^ 2 * T) (0 + (k : ℤ) + n))
      rw [clamp_window (by positivity) (by exact_mod_cast (by omega : 0 + k + n ≤ n ^ 2 * T)),
        hF.z_γ_zero, Int.cast_zero, zero_add, zero_add, Int.cast_natCast] at h6
      rwa [fanP, fanPot, fanPt, e, clamp_zero, zero_add,
        dist_congr_of_zero hF.price (hF.price.symm _ _ ▸ hF.γ_zero b), hF.price.symm]
    have g4 : ((k : ℝ) + n) / (n ^ 2 * T) ≤ 2 / T * (1 / n) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      cast_nlinarith [mul_nonneg hT'.le (Nat.cast_nonneg (α := ℝ) n)]
    rw [Fintype.sum_bool]
    linarith [g0 true, g0 false, mul_le_mul_of_nonneg_right g4 (hw0 z (x true)),
      mul_le_mul_of_nonneg_right g4 (hw0 z (x false)),
      show 2 * (w z (x true) + w z (x false)) / T * (n : ℝ)⁻¹ =
        2 / T * (1 / n) * w z (x true) + 2 / T * (1 / n) * w z (x false) by ring])
  refine le_meanNorm _ _ fun S _ => ?_
  obtain ⟨h3, h4⟩ := mean_steps (F := fun n b i k => fanP d x T n b (i, k)) hX S
  have h5 : D * S ≤
      mean fun n b i k => ↑n ^ 2 * (fanP d x T n b (i + ↑S, k) - fanP d x T n b (i, k)) := by
    rw [h4]
    nlinarith [Nat.cast_nonneg (α := ℝ) S]
  exact (h5.trans (mean_le h3 (H.bounded 0 (S • (1, 0))) fun n b i k => by
    simpa [translateDist, Prod.mk_add_mk, H.symm, sheetMetrics] using
      fanP_sub_le hd n b (i + S, k) (i, k))).trans (mean_le_rms (H.bounded 0 (S • (1, 0))))

/-- **Claim (ii)** of the proof of Theorem C.1: `N(1, -1)² ≤ D² (1 - θ + θ²)`. -/
theorem thm_cn_ii (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) :
    meanNorm (fanW d T) (1, -1) ^ 2 ≤ D ^ 2 * (1 - 1 / T + (1 / T : ℝ) ^ 2) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hD0 := (hd 0).D_nonneg
  have H := fanWs_lip hd (by omega)
  set θ : ℝ := 1 / T with hθ
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hT']; cast_linarith
  set f : WindowFn := fun n b i k => D * (1 - θ * windowPlace n b i k)
  have hg : f.Bounded := ⟨D, fun n b i k => by
    have h0 := windowPlace_nonneg n b i k
    have h1 := windowPlace_le_one n b i k
    have hθ0 : 0 ≤ θ := by positivity
    rw [abs_of_nonneg (mul_nonneg hD0 (by nlinarith))]
    nlinarith [mul_nonneg hθ0 h0]⟩
  have h1 : meanLength (fanW d T) (1, -1) ≤ rms f := by
    refine rms_mono (H.bounded _ _) hg (fun _ _ _ _ => H.nonneg _ _ _ _) ?_
    filter_upwards [eventually_large hT 0] with n hn b i hi k hk
    rcases hn with ⟨e, hn1, -, hn2, -⟩
    have hF := fan_at hd e
    have hgi := hF.G_i_le b (clamp (n ^ 2) i) (clamp (n ^ 2) (i + 1))
      (clamp (n ^ 2 * T) ((i : ℤ) + k + n)) (clamp_le _ _) (clamp_le _ _) (clamp_le _ _)
    rw [clamp_window (by positivity) (by exact_mod_cast (by omega : i + k + n ≤ n ^ 2 * T))] at hgi
    push_cast at hgi
    simp only [translateDist, Prod.fst_zero, Prod.snd_zero, add_zero,
      ← sub_eq_add_neg, sheetMetrics, fanW, fanDist, fanPt, e,
      show (i : ℤ) + 1 + (k - 1) + n = i + k + n by ring, f, windowPlace_natCast hi.le]
    have hρ : 0 ≤ 1 - ((i : ℝ) + k + n) / (n ^ 2 * T) :=
      sub_nonneg.2 ((div_le_one (by positivity)).2
        (by exact_mod_cast (by omega : i + k + n ≤ n ^ 2 * T)))
    have hle : θ * ((i : ℝ) / n ^ 2) ≤ ((i : ℝ) + k + n) / (n ^ 2 * T) := by
      rw [show θ * ((i : ℝ) / n ^ 2) = i / (n ^ 2 * T) by rw [hθ]; field_simp]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (abs_clamp_sub_clamp_succ_le (n ^ 2) i) hD0]
  refine (pow_le_pow_left₀ (meanNorm_nonneg _ _) ((meanNorm_le_meanLength _ _).trans h1) 2).trans ?_
  rw [rms_sq hg]
  have h3 := mean_le (hg.mul hg) ((WindowFn.Bounded.const (D ^ 2 * (1 + θ ^ 2))).add
    (bounded_windowPlace.smul (-(2 * θ * D ^ 2)))) fun n b i k => by
      simp only [f, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (show windowPlace n b i k ^ 2 ≤ 1 by
          nlinarith [windowPlace_nonneg n b i k, windowPlace_le_one n b i k])
        (mul_nonneg (sq_nonneg θ) (sq_nonneg D))]
  rw [mean_add (WindowFn.Bounded.const _) (bounded_windowPlace.smul _), mean_const,
    mean_smul bounded_windowPlace, mean_windowPlace] at h3
  linarith

/-- **Claim (iii)** of the proof of Theorem C.1: `N(0, 1)² ≤ θ² Λ₂`. -/
theorem thm_cn_iii (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) :
    meanNorm (fanW d T) (0, 1) ^ 2 ≤ (1 / T : ℝ) ^ 2 * fanΛ₂ d z := by
  have H := fanWs_lip hd (by omega)
  have hLf := fanL_bd hd
  set θ : ℝ := 1 / T
  set L : WindowFn := fun n b i _ => fanL d z n b i
  have h1 : meanLength (fanW d T) (0, 1) ≤ rms (θ • L) := by
    refine rms_mono (H.bounded _ _) (hLf.smul θ) (fun _ _ _ _ => H.nonneg _ _ _ _) ?_
    filter_upwards [eventually_large hT 1] with n hn b i hi k hk
    rcases hn with ⟨e, hn1, hn3, hn2, -⟩
    have hF := fan_at hd e
    have hgj := hF.G_j_le b (clamp (n ^ 2) i) (clamp (n ^ 2 * T) ((i : ℤ) + k + n))
      (clamp (n ^ 2 * T) ((i : ℤ) + (k + 1) + n)) (clamp_le _ _) (clamp_le _ _)
    rw [clamp_window (by positivity) (by exact_mod_cast (by omega : i + k + n ≤ n ^ 2 * T)),
      clamp_window (by positivity) (by exact_mod_cast (by omega : i + (k + 1) + n ≤ n ^ 2 * T))]
      at hgj
    simp only [translateDist, add_zero, sheetMetrics, fanW, fanDist, fanPt, e,
      Pi.smul_apply, smul_eq_mul, L, fanL, fanLen, θ]
    refine hgj.trans_eq ?_
    push_cast
    rw [show (i : ℝ) + k + n - (i + (k + 1 : ℝ) + n) = -1 by ring, abs_neg, abs_one]
  refine (pow_le_pow_left₀ (meanNorm_nonneg _ _)
    ((meanNorm_le_meanLength _ _).trans h1) 2).trans_eq ?_
  rw [rms_sq (hLf.smul θ), fanΛ₂, ← mean_smul (hLf.mul hLf)]
  exact congrArg mean (funext fun _ => funext fun _ => funext fun _ => funext fun _ => by
    simp only [L, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- `n² |L'² - L²| ≤ 2 S D (D + |z m|)`, for `L' = L_{i+S}` and `L = L_i`. -/
theorem thm_cn_iv_bound (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (n : ℕ) (b : Bool)
    (i : ℤ) (S : ℕ) :
    |(n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2)| ≤
      2 * (D + w z m) * (S * D) := by
  have hD0 := (hd n).D_nonneg
  have hLs : |(n : ℝ) ^ 2 * (fanL d z n b (i + S) - fanL d z n b i)| ≤ S * D := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using mul_nonneg (Nat.cast_nonneg S) hD0
    · have e : max n 1 = n := max_eq_left hn
      have hF := fan_at hd e
      set c1 := clamp (n ^ 2) i
      set c2 := clamp (n ^ 2) (i + S)
      have h1 := (hF.γ_le b c1 c2 (clamp_le _ _) (clamp_le _ _)).trans
        (mul_le_mul_of_nonneg_right
          (by simpa [c1, c2, abs_neg, Nat.cast_nonneg] using abs_clamp_sub_le (n ^ 2) i (i + S))
          hD0)
      rw [fanL, fanL, fanLen, fanLen, e, abs_le]
      constructor <;> nlinarith [hF.price.triangle (old z) (γ b c1) (γ b c2),
        hF.price.symm (γ b c2) (γ b c1) ▸ hF.price.triangle (old z) (γ b c2) (γ b c1),
        sq_nonneg (n : ℝ)]
  rw [show (n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2) =
      (fanL d z n b (i + S) + fanL d z n b i) *
        (n ^ 2 * (fanL d z n b (i + S) - fanL d z n b i)) by ring, abs_mul]
  refine mul_le_mul ?_ hLs (abs_nonneg _)
    (by linarith [(hd 0).base z m ▸ (hd 0).price.nonneg (old z) (old m)])
  dsimp only [fanL, fanLen]
  rw [abs_of_nonneg (add_nonneg ((hd n).price.nonneg _ _) ((hd n).price.nonneg _ _))]
  linarith [(hd n).z_γ_le (by simp) b _ (clamp_le (max n 1 ^ 2) (i + S)),
    (hd n).z_γ_le (by simp) b _ (clamp_le (max n 1 ^ 2) i)]

/-- Pointwise square estimate for claim (iv) at points `(i, k)` of the `n`-th window. -/
theorem thm_cn_iv_square (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) (A S : ℕ)
    {n : ℕ}
    (hnn : max n 1 = n ∧ (1 : ℝ) ≤ n ∧ A * S ≤ n ∧ n ^ 2 + 2 * n ≤ n ^ 2 * T ∧
      n ^ 2 + 2 * n ≤ 2 * n ^ 2)
    (b : Bool) {i k : ℕ} (hi : i < n ^ 2) (hk : k < n) :
    (A * S * (1 / T : ℝ)) ^ 2 * (fanL d z n b (i + S) * fanL d z n b (i + S))
      + A * S * (1 / T : ℝ) * ((n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2))
      - 4 * A * (1 / T : ℝ) ^ 2 * S ^ 2 * D * (D + w z m) ≤
      fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) *
        fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) := by
  obtain ⟨e, hn1, hAS, hn2, hn3⟩ := hnn
  have hF := fan_at hd e
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 := hF.D_nonneg
  have hB0 : 0 ≤ w z m := hF.base z m ▸ hF.price.nonneg _ _
  have k1 : (i : ℤ) + k + n ≤ n ^ 2 * T := by exact_mod_cast (by omega : i + k + n ≤ n ^ 2 * T)
  have k3 : ((i : ℤ) + S) + (k - S - (A * S : ℕ)) + n ≤ n ^ 2 * T := by
    linarith [Int.natCast_nonneg (A * S)]
  have g1 := hF.from_z b (i + S) (k - S - (A * S : ℕ)) i k (by omega) k3 (by omega) k1
  have g2 := hF.from_z b i k (i + S) (k - S - (A * S : ℕ)) (by omega) k1 (by omega) k3
  rw [fanDist, hF.price.symm, ← fanDist] at g1
  push_cast at g1 g2
  have hr0 : 0 ≤ 1 - ((i : ℝ) + k + n) / (n ^ 2 * T) :=
    sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast k1))
  have hr1 : 1 - (1 - ((i : ℝ) + k + n) / (n ^ 2 * T)) ≤ 2 * (1 / T) := by
    rw [sub_sub_cancel, div_le_iff₀ (by positivity)]
    exact (by exact_mod_cast (by omega : i + k + n ≤ 2 * n ^ 2) :
      (i : ℝ) + k + n ≤ 2 * n ^ 2).trans_eq (by field_simp)
  have hre : 1 - ((i : ℝ) + S + (k - S - A * S) + n) / (n ^ 2 * T) =
      (1 - ((i : ℝ) + k + n) / (n ^ 2 * T)) + A * S / (n ^ 2 * T) := by ring
  have hmul : (n : ℝ) ^ 2 * (A * S / (n ^ 2 * T)) = A * S * (1 / T) := by field_simp
  rw [hre] at g1 g2
  have hbnd := (abs_le.1 (thm_cn_iv_bound hd n b i S)).2
  simp only [fanWs, fanW, fanL, e] at hbnd ⊢
  refine (le_of_eq (by ring)).trans
    (sq_le_of_abs_le hr0 (by rw [sub_sub_cancel]; positivity) hr1 (a := A * S * (1 / T))
      (by positivity) (by positivity : 0 ≤ 2 * (D + w z m) * (S * D)) hbnd
      (W := fanDist (d n) T n (b, (i, k)) (b, (i + S, k - S - (A * S : ℕ))))
      (hmul ▸ (le_of_eq (by ring)).trans g1)
      (hmul ▸ (le_of_eq (by ring)).trans g2))

/-- **Claim (iv)** of the proof of Theorem C.1:
`N(1, -1 - A)² ≥ A² θ² Λ₂ + A θ Γ - 4 A θ² D (D + |z m|)`. -/
theorem thm_cn_iv (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T) (A : ℕ) :
    (A : ℝ) ^ 2 * ((1 / T : ℝ) ^ 2 * fanΛ₂ d z)
      + A * (1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2)
        - 4 * (1 / T : ℝ) ^ 2 * D * (D + w z m)) ≤
      meanNorm (fanW d T) (1, -1 - (A : ℤ)) ^ 2 := by
  have H := fanWs_lip hd (by omega)
  have hLf := fanL_bd hd
  set θ : ℝ := 1 / T
  set Q := (A : ℝ) ^ 2 * (θ ^ 2 * fanΛ₂ d z)
    + A * (θ * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2)
      - 4 * θ ^ 2 * D * (D + w z m)) with hQdef
  rcases lt_or_ge Q 0 with h | hQ
  · exact h.le.trans (sq_nonneg _)
  have hLsq : WindowFn.Bounded fun n b i _ =>
      (n : ℝ) ^ 2 * (fanL d z n b (i + 1) ^ 2 - fanL d z n b i ^ 2) :=
    ⟨2 * (D + w z m) * ((1 : ℕ) * D), fun n b i _ => by simpa using thm_cn_iv_bound hd n b i 1⟩
  have htele : w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2 ≤
      mean (fun n b i _ => (n : ℝ) ^ 2 * (fanL d z n b (i + 1) ^ 2 - fanL d z n b i ^ 2)) := by
    have h := le_mean_tele (F := fun n b i _ => fanL d z n b i ^ 2) hLsq
      (c := fun _ => 2 * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2))
      tendsto_const_nhds (by
        filter_upwards [eventually_large hT 0] with n hn _ _
        have hF := fan_at hd hn.1
        rw [Fintype.sum_bool, Nat.cast_pow]
        simp only [fanL, fanLen, hn.1, clamp_sq, clamp_zero, hF.z_γ_last, hF.z_γ_zero]
        linarith)
    linarith
  have h1 : √Q ≤ meanNorm (fanW d T) (1, -1 - (A : ℤ)) := by
    refine le_meanNorm _ _ fun S _ => (abs_le_of_sq_le_sq' ?_ (meanLength_nonneg _ _)).2
    rw [mul_pow, Real.sq_sqrt hQ]
    set W := translateDist (fanWs d T) 0 (S • (1, -1 - (A : ℤ)))
    set Ls : WindowFn := fun n b i _ => fanL d z n b (i + S)
    set Z : WindowFn := fun n b i _ => (n : ℝ) ^ 2 * (fanL d z n b (i + S) ^ 2 - fanL d z n b i ^ 2)
    change Q * S ^ 2 ≤ rms W ^ 2
    rw [rms_sq (H.bounded _ _)]
    obtain ⟨hZb, hZm⟩ := mean_steps (F := fun n b i _ => fanL d z n b i ^ 2) hLsq S
    have hsh : Ls.Bounded := hLf.shift S 0
    have h3 : mean ((A * S * θ) ^ 2 • (Ls * Ls) +
          ((A * S * θ) • Z + fun _ _ _ _ => -(4 * A * θ ^ 2 * S ^ 2 * D * (D + w z m)))) ≤
        mean (W * W) := by
      refine mean_mono (((hsh.mul hsh).smul _).add ((hZb.smul _).add (WindowFn.Bounded.const _)))
        ((H.bounded _ _).mul (H.bounded _ _)) ?_
      filter_upwards [eventually_large hT (A * S)] with n hnn b i hi k hk
      have e0 : W n b i k = fanWs d T n b (i, k) (i + S, k - S - (A * S : ℕ)) := by
        simp only [W, translateDist, add_zero, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul]
        refine congrArg (fanWs d T n b (i, k)) (Prod.ext (by ring) ?_)
        push_cast
        ring
      simp only [Ls, Z, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, e0]
      linarith [thm_cn_iv_square hd hT A S hnn b hi hk]
    have h4 : mean (Ls * Ls) = fanΛ₂ d z := mean_shift_left (hLf.mul hLf) S
    rw [mean_add ((hsh.mul hsh).smul _) ((hZb.smul _).add (WindowFn.Bounded.const _)),
      mean_smul (hsh.mul hsh), mean_add (hZb.smul _) (WindowFn.Bounded.const _), mean_smul hZb,
      mean_const, hZm, h4] at h3
    have h5 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg S)) (show 0 ≤ A * S * θ by positivity)
    rw [hQdef]
    exact (by nlinarith : _ ≤ _).trans h3
  exact (Real.sq_sqrt hQ).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)

/-- **The end** of the proof of Theorem C.1. -/
theorem thm_cn_end (hd : ∀ n, IsFan K w x m z D T (max n 1) (d n)) (hT : 2 ≤ T)
    (hxx : w (x true) (x false) = 2 * D) :
    1 / T * (w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2) -
        4 * (1 / T : ℝ) ^ 2 * D * (D + w z m) ≤
      D ^ 2 * (-(1 / T) + (1 / T : ℝ) ^ 2) + (1 / T : ℝ) ^ 2 * fanΛ₂ d z := by
  have par := meanNorm_parallelogram (fanW_price hd) fun n b P g =>
    (hd n).lipschitz (by omega) (by simp) b P g
  set N := meanNorm (fanW d T)
  set θ : ℝ := 1 / T
  set Λ₂ := fanΛ₂ d z
  set Gc := w z m ^ 2 - (w z (x true) ^ 2 + w z (x false) ^ 2) / 2
  have par1 (k : ℤ) :
      N (1, k - 1) ^ 2 + N (1, k + 1) ^ 2 ≤ 2 * N (1, k) ^ 2 + 2 * (θ ^ 2 * Λ₂) := by
    have h := par (1, k) (0, 1)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at h
    linarith [thm_cn_iii hd hT]
  have c2 := le_of_second_diff_le (f := fun j : ℕ => N (1, -1 - (j : ℤ)) ^ 2)
    (φ := N (1, 0) ^ 2) (by simpa using par1 (-1)) (fun j => by
      have h := par1 (-1 - ((j + 1 : ℕ) : ℤ))
      rw [show -1 - ((j + 1 : ℕ) : ℤ) - 1 = -1 - ((j + 2 : ℕ) : ℤ) by omega,
        show -1 - ((j + 1 : ℕ) : ℤ) + 1 = -1 - (j : ℤ) by omega] at h
      exact h)
  simp only [Nat.cast_zero, sub_zero] at c2
  set Δ :=
    θ * Gc - 4 * θ ^ 2 * D * (D + w z m) - (N (1, -1) ^ 2 - N (1, 0) ^ 2 + θ ^ 2 * Λ₂) with hΔ
  have hΔ0 : Δ ≤ 0 := by_contra fun h => by
    obtain ⟨A, hA'⟩ := exists_nat_gt (N (1, -1) ^ 2 / Δ)
    rw [div_lt_iff₀ (not_le.1 h), hΔ] at hA'
    have h1 : (A : ℝ) ^ 2 * (θ ^ 2 * Λ₂) + A * (θ * Gc - 4 * θ ^ 2 * D * (D + w z m)) ≤
        N (1, -1 - (A : ℤ)) ^ 2 := thm_cn_iv hd hT A
    linarith [c2 A]
  linarith [thm_cn_ii hd hT, pow_le_pow_left₀ (hd 0).D_nonneg (thm_cn_i hd hT hxx) 2]

end Claims

public section

/-- **Paper: Theorem C.1.** Let `x, v, m, z` be points of a price `w` with `w(x, m), w(v, m) ≤ D`
and `w(x, v) = 2D`. Then `w(z, m)² ≤ ½ w(z, x)² + ½ w(z, v)² - D²`. -/
theorem isPrice_sq_le_of_mid {Y : Type} {w : Y → Y → ℝ} (hw : IsPrice K w) (x v m z : Y)
    {D : ℝ} (h1 : w x m ≤ D)
    (h2 : w v m ≤ D)
    (h3 : w x v = 2 * D) : w z m ^ 2 ≤ 1 / 2 * w z x ^ 2 + 1 / 2 * w z v ^ 2 - D ^ 2 := by
  have key (T : ℕ) (hT : 2 ≤ T) : w z m ^ 2 - (w z x ^ 2 + w z v ^ 2) / 2 + D ^ 2 ≤
      1 / T * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m)) := by
    have hT0 : 0 < T := by omega
    choose d hd using fun n : ℕ => thm_cn_fan hw (fun b => cond b x v) m z (T := T)
      (by rintro (_ | _) <;> assumption) hT0 (by simp : 0 < max n 1)
    have h4 := thm_cn_end hd hT h3
    simp only [Bool.cond_true, Bool.cond_false] at h4
    exact le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_left (thm_cn_Λ₂_le hd) (sq_nonneg (1 / T : ℝ)),
        show 1 / (T : ℝ) * (1 / T * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m))) =
          (1 / T) ^ 2 * (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m)) by ring])
      (one_div_pos.2 (Nat.cast_pos.2 hT0))
  have hT := tendsto_one_div_atTop_nhds_zero_nat.mul_const
    (D ^ 2 + (D + w z m) ^ 2 + 4 * D * (D + w z m))
  rw [zero_mul] at hT
  linarith [ge_of_tendsto hT ((eventually_ge_atTop 2).mono key)]

end

end Cslib.Circuits.Arithmetic.Separation.Curvature
