/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.NOF.Cube
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty NOF disjointness pattern tensor and cube-norm bound

This module defines the `(r + 1)`-party number-on-forehead (NOF) disjointness pattern-tensor input
space (`NOF.DisjInput`, `NOF.disjExtract`) and proves the cylinder-intersection cube-norm bound
(`NOF.abs_sum_cylinderIntersection_disjPattern_le`) of
[Chattopadhyay and Ada][ChattopadhyayAda2008] and [Lee and Shraibman][LeeShraibman2009]:

1. **Pattern tensor (`NOF.DisjInput`, `NOF.disjExtract`):** Player `0` holds `n` blocks of `m ^ r`
   bits `Fin n → (Fin r → Fin m) → Bool`, and each of the remaining `r` players holds a block
   pointer `Fin n → Fin m`, extracting the `n`-bit string `b ↦ x₀ b (v₁ b, ..., v_r b)`.
2. **Cube-norm & Chernoff bound:** Lifting any degree-`< d` orthogonal dual polynomial `ψ` to
   `Φ x = 2 ^ n * ψ (disjExtract x)` yields cube expectation and `2 ^ (r + 1)`-th power
   cylinder-intersection average at most `(1 / 4) ^ d` whenever
   `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`.

## Main definitions

* `Cslib.Communication.NOF.DisjInput`, `Cslib.Communication.NOF.disjExtract`: the `(r + 1)`-party
  disjointness pattern-tensor input space and projection map.

## Main results

* `Cslib.Communication.NOF.expect_disjExtract`: uniformity of `disjExtract` under the uniform
  distribution on `DisjInput r n m`.
* `Cslib.Communication.NOF.abs_sum_cylinderIntersection_disjPattern_le`: cylinder-intersection
  cube-norm bound on the disjointness pattern tensor [ChattopadhyayAda2008], [LeeShraibman2009].

## References

* [A. Chattopadhyay and A. Ada, *Multiparty Communication Complexity of
  Disjointness*][ChattopadhyayAda2008]
* [T. Lee and A. Shraibman, *Disjointness is Hard in the Multiparty Number-on-the-Forehead
  Model*][LeeShraibman2009]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

/-! ### The `(r + 1)`-party disjointness pattern tensor and cube-norm bound -/

/-- The `(r + 1)`-party disjointness pattern-tensor input family: player `0` holds an array of bits
`Fin n → (Fin r → Fin m) → Bool` (`n` blocks of `m ^ r` bits), and each of the remaining `r`
players holds a block pointer `Fin n → Fin m` [Chattopadhyay and Ada][ChattopadhyayAda2008],
[Lee and Shraibman][LeeShraibman2009]. -/
@[expose]
def DisjInput (r n m : ℕ) : Fin (r + 1) → Type :=
  Fin.cases (Fin n → (Fin r → Fin m) → Bool) (fun _ => Fin n → Fin m)

instance (r n m : ℕ) (i : Fin (r + 1)) : Fintype (DisjInput r n m i) :=
  Fin.cases (motive := fun i => Fintype (DisjInput r n m i))
    (inferInstanceAs (Fintype (Fin n → (Fin r → Fin m) → Bool)))
    (fun _ => inferInstanceAs (Fintype (Fin n → Fin m))) i

/-- Extract the `n`-bit string `b ↦ x₀ b (v₁ b, ..., v_r b)` from a `DisjInput r n m` tuple. -/
@[expose]
def disjExtract {r n m : ℕ} (x : ∀ i, DisjInput r n m i) : Fin n → Bool :=
  fun b => x 0 b (fun p : Fin r => x p.succ b)

/-- Split `∀ i : Fin (r + 1), DisjInput r n m i` into player `0`'s bit array and the `r` pointer
players' arrays. -/
private def disjSplitEquiv (r n m : ℕ) :
    (∀ i, DisjInput r n m i) ≃
      (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m) where
  toFun x := (x 0, fun p => x p.succ)
  invFun p := Fin.cases p.1 (fun j => p.2 j)
  left_inv x := funext fun i => by induction i using Fin.cases <;> rfl
  right_inv p := rfl

/-- Glue an assignment `w` on `Bad` with an assignment `y` outside `Bad`. -/
private def glueBad {n : ℕ} (Bad : Finset (Fin n)) (w : Bad → Bool)
    (y : {b : Fin n // b ∉ Bad} → Bool) : Fin n → Bool :=
  fun b => if hb : b ∈ Bad then w ⟨b, hb⟩ else y ⟨b, hb⟩

/-- Averaging `2 ^ n * ψ (glueBad Bad w y)` over uniform bits `y` outside `Bad`:
1. vanishes identically when `#Bad < d` and `ψ` is orthogonal to degree `< d`, and
2. has absolute value at most `2 ^ #Bad * ∑ z, |ψ z|`. -/
private theorem expect_good_slice_props {n d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (Bad : Finset (Fin n)) (w : Bad → Bool) :
    (#Bad < d → 𝔼 y : {b : Fin n // b ∉ Bad} → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y) = 0) ∧
    |𝔼 y : {b : Fin n // b ∉ Bad} → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y)| ≤
      (2 : ℝ) ^ #Bad * ∑ z, |ψ z| := by
  classical
  constructor
  · intro hlt
    rw [← Finset.mul_expect]
    refine mul_eq_zero_of_right _ ?_
    simp_rw [← sum_fourierCoeff_mul_chi ψ, Finset.expect_sum_comm, ← Finset.mul_expect]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hsub : S ⊆ Bad
    · rw [horth S (lt_of_le_of_lt (card_le_card hsub) hlt), zero_mul]
    · obtain ⟨b, hbS, hbBad⟩ := Finset.not_subset.mp hsub
      refine mul_eq_zero_of_right _ ?_
      rw [← Fintype.expect_expect_update _ ⟨b, hbBad⟩]
      refine Finset.expect_eq_zero fun y _ => ?_
      have hupd (c : Bool) : glueBad Bad w (Function.update y ⟨b, hbBad⟩ c) =
          Function.update (glueBad Bad w y) b c := funext fun a => by
        by_cases hab : a = b <;> by_cases haB : a ∈ Bad <;>
          simp [glueBad, hab, haB, hbBad, Subtype.ext_iff]
      simp only [hupd, chi_update_of_mem hbS, Fintype.expect_bool, Bool.toNat_false,
        Bool.toNat_true]
      ring
  · rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, mul_div_right_comm,
      show (2 : ℝ) ^ n / (Fintype.card ({b : Fin n // b ∉ Bad} → Bool) : ℝ) = (2 : ℝ) ^ #Bad by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
        rw [div_eq_iff (by positivity), ← pow_add,
          Nat.add_sub_cancel' (by simpa [Fintype.card_fin] using card_le_univ Bad)],
      abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    exact (Finset.sum_image (f := fun z => |ψ z|) fun _ _ _ _ h => funext fun ⟨b, hb⟩ => by
      simpa [glueBad, hb] using congrFun h b).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

/-- The set of blocks in which two pointer tuples `a', b'` collide for at least one player. -/
private def badBlocks {r n m : ℕ} (a' b' : Fin r → Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => ∃ p : Fin r, a' p b = b' p b

/-- Inner cube-expectation bound over player `0`'s bit array for fixed pointers `a', b'`. -/
private theorem sq_expect_player0_le {r n m d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (a' b' : Fin r → Fin n → Fin m) :
    let corner (T : Finset (Fin r)) (b : Fin n) : Fin r → Fin m :=
      fun p => if p ∈ T then b' p b else a' p b
    (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
      ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) ^ 2 ≤
      if #(badBlocks a' b') < d then 0 else ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
  classical
  set Bad := badBlocks a' b'
  intro corner
  let g0 (xBad : Bad → (Fin r → Fin m) → Bool) (T : Finset (Fin r))
      (yT : {b : Fin n // b ∉ Bad} → Bool) : ℝ :=
    (2 : ℝ) ^ n * ψ (glueBad Bad (fun b => xBad b (corner T b.val)) yT)
  have hsplit :
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) =
      𝔼 xBad : Bad → (Fin r → Fin m) → Bool, ∏ T : Finset (Fin r), 𝔼 yT, g0 xBad T yT := by
    let eSplit := Equiv.piEquivPiSubtypeProd (· ∈ Bad) (fun _ : Fin n => (Fin r → Fin m) → Bool)
    rw [← Fintype.expect_equiv eSplit.symm _ _ fun _ => rfl, Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun xBad _ => ?_
    let emb : Finset (Fin r) × {b : Fin n // b ∉ Bad} ↪
        {b : Fin n // b ∉ Bad} × (Fin r → Fin m) :=
      ⟨fun p => (p.2, corner p.1 p.2.val), fun ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ h => by
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h
        refine Prod.ext (Finset.ext fun p => ?_) rfl
        have hne : a' p b₁.val ≠ b' p b₁.val := fun heq =>
          b₁.property (mem_filter.mpr ⟨mem_univ _, p, heq⟩)
        have hp := congrFun h2 p
        by_cases h1 : p ∈ T₁ <;> by_cases h2 : p ∈ T₂ <;> simp_all [corner]⟩
    rw [← Fintype.expect_equiv (Equiv.curry _ _ Bool) _ _ fun _ => rfl]
    trans 𝔼 g : {b : Fin n // b ∉ Bad} × (Fin r → Fin m) → Bool,
        ∏ T, g0 xBad T fun b => (g ∘ emb) (T, b)
    · refine Finset.expect_congr rfl fun g _ => Finset.prod_congr rfl fun T _ =>
        congrArg _ (congrArg ψ (funext fun b => ?_))
      by_cases hb : b ∈ Bad <;>
        simp only [eSplit, glueBad, hb, ↓reduceDIte, Equiv.piEquivPiSubtypeProd_symm_apply]
      rfl
    · rw [Fintype.expect_comp_embedding emb (fun y => ∏ T, g0 xBad T fun b => y (T, b)),
        ← Fintype.expect_equiv (Equiv.curry _ _ Bool).symm _ _ fun _ => rfl]
      exact (prod_expect (g0 xBad)).symm
  rw [hsplit]
  split_ifs with hlt
  · rw [Finset.expect_eq_zero fun _ _ =>
      Finset.prod_eq_zero (mem_univ ∅) ((expect_good_slice_props ψ horth Bad _).1 hlt)]
    norm_num
  · refine (Finset.sq_expect_le_expect_sq univ _).trans
      (Finset.expect_le univ_nonempty fun xBad _ => ?_)
    rw [← sq_abs, Finset.abs_prod]
    refine (pow_le_pow_left₀ (by positivity)
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun T _ => by
        simpa only [hl1, mul_one] using (expect_good_slice_props ψ horth Bad _).2) 2).trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      ← pow_mul, pow_succ]
    ring

/-- Split the `(r + 1)`-party cube expectation of `Φ x = 2 ^ n * ψ (disjExtract x)` into the
expectation over pointer pairs `(a', b')` of the squared player-`0` expectation. -/
private theorem cubeExpectation_split_player0 {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
      ∏ S : Finset (Fin (r + 1)), (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a))) =
    𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => x₀ b (fun p => if p ∈ T then b' p b else a' p b))) ^ 2 := by
  classical
  rw [← Fintype.expect_equiv (disjSplitEquiv r n m).symm _ _ fun _ => rfl]
  simp_rw [← Fintype.expect_equiv (disjSplitEquiv r n m).symm _ _ fun _ => rfl,
    Fintype.expect_prod_type]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a' _ => ?_
  simp_rw [Finset.expect_comm (t := (Finset.univ : Finset (Fin r → Fin n → Fin m)))]
  refine Finset.expect_congr rfl fun b' _ => ?_
  rw [sq, Fintype.expect_mul_expect]
  refine Finset.expect_congr rfl fun a₀ _ => Finset.expect_congr rfl fun b₀ _ => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun S : Finset (Fin (r + 1)) => 0 ∈ S),
    mul_comm, Finset.prod_filter_mem_eq_prod_filter_notMem 0]
  congr 1 <;>
  · refine Finset.prod_nbij' (fun S => S.preimage Fin.succ (Fin.succ_injective r).injOn)
      (fun T => T.map ⟨Fin.succ, Fin.succ_injective r⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)
      (fun S hS => Finset.ext fun i => by
        induction i using Fin.cases <;> simp [(mem_filter.mp hS).2])
      (fun T _ => Finset.ext fun p => by simp)
      fun S hS => congrArg _ (congrArg ψ (funext fun b => by
        have h0z f g : (disjSplitEquiv r n m).symm (f, g) 0 = f := rfl
        have h0s f g p : (disjSplitEquiv r n m).symm (f, g) p.succ = g p := rfl
        simp only [disjExtract, Finset.piecewise, (mem_filter.mp hS).2, mem_insert_self,
          ↓reduceIte, h0z, h0s]
        congr 1
        funext p
        by_cases hp : p.succ ∈ S <;> simp [hp, Fin.succ_ne_zero]))

/-- Exponential moment (Chernoff) bound for the number of bad blocks across `n` independent
pointer-pair draws. -/
private theorem chernoff_bad_blocks_le {r n m d : ℕ}
    (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α)
    (hge : (n : ℝ) * r * α ≤ (d : ℝ) * m) :
    (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1) ≤ (3 : ℝ) ^ d := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, Fintype.expect_const]
    exact one_le_pow₀ (by norm_num)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let f (u v : Fin r → Fin m) : ℝ := if ∃ p : Fin r, u p = v p then α else 1
  let e : (Fin r → Fin n → Fin m) × (Fin r → Fin n → Fin m) ≃
      (Fin n → (Fin r → Fin m) × (Fin r → Fin m)) :=
    ((Equiv.piComm _).prodCongr (Equiv.piComm _)).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have hcoord (p : Fin r) :
      (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
        if u p = v p then (1 : ℝ) else 0) = 1 / (m : ℝ) := by
    refine (Finset.expect_congr rfl fun u _ => ?_).trans (Fintype.expect_const _)
    rw [← Fintype.expect_expect_update (fun v => if u p = v p then (1 : ℝ) else 0) p]
    simp
  have hsingle : (𝔼 u, 𝔼 v, f u v) ≤ Real.exp ((d : ℝ) / n) :=
    calc _ ≤ 𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
            (1 + α * ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => by
            have hnn (p : Fin r) : (0 : ℝ) ≤ if u p = v p then 1 else 0 := by split_ifs <;> norm_num
            dsimp only [f]
            split_ifs with h
            · obtain ⟨p₀, hp₀⟩ := h
              have hle : (1 : ℝ) ≤ ∑ p : Fin r, if u p = v p then 1 else 0 := by
                simpa [hp₀] using Finset.single_le_sum (fun p _ => hnn p) (mem_univ p₀)
              nlinarith
            · nlinarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => hnn p]
      _ = 1 + α * ((r : ℝ) * (1 / (m : ℝ))) := by
          simp_rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
            Finset.expect_sum_comm, hcoord, Finset.sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ 1 + (d : ℝ) / n := by
          rw [add_le_add_iff_left, le_div_iff₀ hn_pos,
            show α * ((r : ℝ) * (1 / (m : ℝ))) * n = ((n : ℝ) * r * α) / m by ring,
            div_le_iff₀ hm_pos]
          exact hge
      _ ≤ Real.exp ((d : ℝ) / n) := by linarith [Real.add_one_le_exp ((d : ℝ) / n)]
  calc (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
          ∏ b : Fin n, f (fun p => a' p b) (fun p => b' p b))
      = (𝔼 u, 𝔼 v, f u v) ^ n := by
        rw [← Fintype.expect_prod_type
            (fun ab : (Fin r → Fin n → Fin m) × (Fin r → Fin n → Fin m) =>
              ∏ b, f (fun p => ab.1 p b) (fun p => ab.2 p b)),
          Fintype.expect_equiv e (fun ab => ∏ b, f (fun p => ab.1 p b) (fun p => ab.2 p b))
            (fun q => ∏ b, f (q b).1 (q b).2) fun _ => rfl,
          ← prod_expect
            (fun (_ : Fin n) (uv : (Fin r → Fin m) × (Fin r → Fin m)) => f uv.1 uv.2)]
        simp only [Fintype.expect_prod_type, prod_const, card_univ, Fintype.card_fin]
    _ ≤ (Real.exp ((d : ℝ) / n)) ^ n :=
        pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
          dsimp only [f]
          split_ifs <;> positivity) hsingle n
    _ = (Real.exp 1) ^ d := by
        rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn_pos.ne', ← Real.exp_natCast_mul, mul_one]
    _ ≤ (3 : ℝ) ^ d :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) d

/-- **Chernoff cube-expectation bound for the `(r + 1)`-party disjointness pattern tensor**:
if `ψ` is orthogonal to degree `< d`, `∑ z, |ψ z| = 1`, `1 ≤ m`, and
`n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`, then the `(r + 1)`-party cube expectation of
`Φ x = 2 ^ n * ψ (disjExtract x)` is at most `(1 / 4) ^ d`. -/
private theorem cubeExpectation_disjPattern_le {r n m d : ℕ}
    (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) :
    𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
        ∏ S : Finset (Fin (r + 1)),
          (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a)) ≤
      (1 / 4 : ℝ) ^ d := by
  rw [cubeExpectation_split_player0]
  set α : ℝ := 12 * (2 : ℝ) ^ (2 ^ (r + 1))
  have hα_ge : (1 : ℝ) ≤ α := by linarith [one_le_pow₀ (n := 2 ^ (r + 1)) (one_le_two (α := ℝ))]
  have hgeR : (n : ℝ) * r * α ≤ (d : ℝ) * m := by
    dsimp only [α]
    rw [← mul_assoc]
    exact_mod_cast hm_ge
  calc _ ≤ (12 : ℝ)⁻¹ ^ d * 𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
          ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1 := by
        simp_rw [Finset.mul_expect]
        refine Finset.expect_le_expect fun a' _ => Finset.expect_le_expect fun b' _ => ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        refine (sq_expect_player0_le (d := d) ψ horth hl1 a' b').trans ?_
        split_ifs with hlt
        · positivity
        · rw [mul_pow, ← mul_assoc]
          refine le_mul_of_one_le_left (by positivity) ?_
          rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (not_lt.mp hlt)
    _ ≤ (12 : ℝ)⁻¹ ^ d * (3 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (chernoff_bad_blocks_le hm hα_ge hgeR) (by positivity)
    _ = (1 / 4 : ℝ) ^ d := by
        rw [← mul_pow]
        norm_num

/-- Under the uniform distribution on `DisjInput r n m`, the extracted `n`-bit vector
`disjExtract x` is uniformly distributed on `Fin n → Bool`. -/
theorem expect_disjExtract {r n m : ℕ} (hm : 1 ≤ m) (g : (Fin n → Bool) → ℝ) :
    𝔼 x : ∀ i, DisjInput r n m i, g (disjExtract x) = 𝔼 z : Fin n → Bool, g z := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [← Fintype.expect_equiv (disjSplitEquiv r n m).symm _ _ fun _ => rfl,
    Fintype.expect_prod_type, Finset.expect_comm]
  refine (Finset.expect_congr rfl fun v _ => ?_).trans (Fintype.expect_const _)
  rw [← Fintype.expect_equiv (Equiv.curry (Fin n) (Fin r → Fin m) Bool) _ _ fun _ => rfl]
  exact Fintype.expect_comp_embedding
    ⟨fun b => (b, fun q => v q b), fun _ _ h => (Prod.mk.inj h).1⟩ g

/-- Cylinder-intersection cube-norm bound on the `(r + 1)`-party disjointness pattern tensor:
lifting a degree-`< d` orthogonal dual polynomial `ψ` with `∑ z, |ψ z| = 1` to
`Φ x = 2 ^ n * ψ (disjExtract x)` bounds the `2 ^ (r + 1)`-th power of every cylinder-intersection
average by `(1 / 4) ^ d` whenever `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`. -/
theorem abs_sum_cylinderIntersection_disjPattern_le {r n m d : ℕ}
    (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (φ : ∀ i, View (DisjInput r n m) i → Bool) :
    (|(∑ x with x ∈ cylinderIntersection φ, (2 : ℝ) ^ n * ψ (disjExtract x)) /
      (Fintype.card (∀ i, DisjInput r n m i) : ℝ)|) ^ (2 ^ (r + 1)) ≤ (1 / 4 : ℝ) ^ d := by
  simpa only [Fintype.card_fin] using
    (abs_sum_cylinderIntersection_div_card_pow_le
      (fun x => (2 : ℝ) ^ n * ψ (disjExtract x)) φ).trans
      (cubeExpectation_disjPattern_le hm hm_ge ψ horth hl1)

end Cslib.Communication.NOF
