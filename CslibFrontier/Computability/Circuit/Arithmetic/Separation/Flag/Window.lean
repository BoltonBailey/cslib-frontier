/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flag.Len
public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import CslibFrontier.Foundations.GroupTheory.SLTower.UT
import CslibFrontier.Foundations.GroupTheory.SLTower.Coord
import CslibFrontier.Tactic.FinIndex
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unitriangular group windows and CAT(0) isometric actions

Matrix representations, block decompositions, short word bounds for rank-one elements `1 + u φᵀ`,
and diagonal-block length bounds on the unitriangular group `U n`; finite isometric actions on
complete CAT(0) spaces, fixed-point projections (`Flag.IsoAct.P`), translation actions on finite
`ℓ²` maps (`Flag.transAct`), window restrictions (`Flag.IsoAct.W`), displacements (`Flag.IsoAct.e`),
and the numerical averaging step (`Flag.step_num`).

## Main definitions

* `Flag.mat`, `Flag.mk`, `Flag.win`, `Flag.up`, `Flag.blk`: unitriangular matrices, windows, and
  block decompositions.
* `Flag.Len.S`, `Flag.Len.T`, `Flag.refl`, `Flag.Len.rms`, `Flag.Bd`, `Flag.tr`: root-element sums
  and diagonal-block projections.
* `Flag.IsoAct`, `Flag.IsoAct.len`, `Flag.IsoAct.Fix`, `Flag.IsoAct.P`, `Flag.transIso`,
  `Flag.transAct`: CAT(0) isometric actions and fixed-point projections.
* `Flag.wh`, `Flag.IsoAct.W`, `Flag.IsoAct.e`: window actions and displacements.

## Main results

* `Flag.win_x`, `Flag.up_add`, `Flag.blk_bijective`: window embeddings and block bijection.
* `Flag.exists_col`, `Flag.exists_row`, `Flag.Len.refl_S`, `Flag.Contr.comp`, `Flag.Len.rms_comp`,
  `Flag.S_add_le`: short word bounds and length estimates on `U n`.
* `Flag.IsoAct.P_spec`, `Flag.IsoAct.P_fix`, `Flag.IsoAct.P_comm`, `Flag.transAct_dist`:
  fixed-point projections and translation distances.
* `Flag.win_comm`, `Flag.IsoAct.Fix.sub`, `Flag.IsoAct.e_le`, `Flag.step_num`: window commuting,
  displacement bounds, and the averaging inequality.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.Flag.Uni`, `Nc.Flag.Block`, `Nc.Flag.Words`, `Nc.Flag.Walk`, `Nc.Flag.Act`,
  `Nc.Flag.Main`, `Nc.Flag.Window`, and `Nc.Flag.Avg`
-/

/-! ## Unitriangular matrices and windows -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

/-- The matrix of an element. -/
abbrev mat {h : ℕ} (A : U h) : Matrix (Fin h) (Fin h) F2 := A.val.val

theorem mat_inj {h : ℕ} {A B : U h} (hAB : mat A = mat B) : A = B := Subtype.ext (Subtype.ext hAB)

theorem mat_mul {h : ℕ} (A B : U h) : mat (A * B) = mat A * mat B := rfl

theorem mat_one {h : ℕ} : mat (1 : U h) = 1 := rfl

theorem mat_x {h : ℕ} (j : Fin (h - 1)) : mat (x h j) = 1 + Matrix.single (lo j) (hi j) 1 := rfl

theorem mat_lt {h : ℕ} (A : U h) {i j : Fin h} (hij : j < i) : mat A i j = 0 :=
    (Cslib.SLTower.mem_U.mp A.property i j).1 hij

theorem mat_diag {h : ℕ} (A : U h) (i : Fin h) : mat A i i = 1 :=
  (Cslib.SLTower.mem_U.mp A.property i i).2

/-- An element from its matrix. -/
@[expose] def mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : U h :=
  ⟨⟨M, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [h1]
    · intro i j hij
      exact h0 i j hij⟩, Cslib.SLTower.mem_U.mpr fun i j => ⟨h0 i j, h1 i⟩⟩

theorem mat_mk {h : ℕ} (M : Matrix (Fin h) (Fin h) F2) (h0 : ∀ i j, j < i → M i j = 0)
    (h1 : ∀ i, M i i = 1) : mat (mk M h0 h1) = M := by rfl

/-- Regrouping a product of two sandwiches `P X Wᵀ` and `V Y Q` around the middle factor
`Wᵀ V`. -/
theorem mul_sandwich {k c d e f : ℕ} (P : Matrix (Fin k) (Fin c) F2) (X : Matrix (Fin c) (Fin d) F2)
    (W : Matrix (Fin k) (Fin d) F2) (V : Matrix (Fin k) (Fin e) F2) (Y : Matrix (Fin e) (Fin f) F2)
    (Q : Matrix (Fin f) (Fin k) F2) :
    P * X * Wᵀ * (V * Y * Q) = P * (X * (Wᵀ * V) * Y) * Q := by
  simp only [Matrix.mul_assoc]

private theorem sandwich_zero {k c d e f : ℕ} {P : Matrix (Fin k) (Fin c) F2}
    {X : Matrix (Fin c) (Fin d) F2} {W : Matrix (Fin k) (Fin d) F2}
    {V : Matrix (Fin k) (Fin e) F2} {Y : Matrix (Fin e) (Fin f) F2}
    {Q : Matrix (Fin f) (Fin k) F2} (h : Wᵀ * V = 0) :
    P * X * Wᵀ * (V * Y * Q) = 0 := by
  rw [mul_sandwich, h]
  simp

private theorem sandwich_one {k c d f : ℕ} {P : Matrix (Fin k) (Fin c) F2}
    {X : Matrix (Fin c) (Fin d) F2} {W : Matrix (Fin k) (Fin d) F2}
    {Y : Matrix (Fin d) (Fin f) F2} {Q : Matrix (Fin f) (Fin k) F2} (h : Wᵀ * W = 1) :
    P * X * Wᵀ * (W * Y * Q) = P * (X * Y) * Q := by
  rw [mul_sandwich, h, Matrix.mul_one]

section Win
variable {p n h : ℕ} (hp : p + n ≤ h)

/-- The place of an index of a window. -/
@[expose] def we (i : Fin n) : Fin h := ⟨p + i.val, by omega⟩

theorem we_inj {i j : Fin n} : we hp i = we hp j ↔ i = j := by
  simp only [we, Fin.ext_iff]; omega

theorem we_lt {i j : Fin n} : we hp i < we hp j ↔ i < j := by
  simp only [we, Fin.lt_def]; omega

/-- The window as an embedding. -/
@[expose] def weEmb : Fin n ↪ Fin h := ⟨we hp, fun _ _ e => (we_inj hp).1 e⟩

@[simp] theorem weEmb_apply (a : Fin n) : weEmb hp a = we hp a := rfl

/-- The inclusion matrix of a window. -/
abbrev wi : Matrix (Fin h) (Fin n) F2 := incl (weEmb hp)

theorem wi_t_mul : (wi hp)ᵀ * wi hp = 1 := incl_t_mul _

theorem wi_mul_apply (A : Matrix (Fin n) (Fin n) F2) (i j : Fin h) :
    (wi hp * A * (wi hp)ᵀ) i j =
      ∑ b, ∑ a, if i = we hp a ∧ j = we hp b then A a b else 0 := by
  simp only [Matrix.mul_apply, wi, incl_apply, weEmb_apply, Matrix.transpose_apply,
    sum_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases h1 : i = we hp a <;> by_cases h2 : j = we hp b <;> simp [h1, h2]

theorem wi_mul_we (A : Matrix (Fin n) (Fin n) F2) (a b : Fin n) :
    (wi hp * A * (wi hp)ᵀ) (we hp a) (we hp b) = A a b := by
  simp [wi_mul_apply, we_inj, ite_and]

theorem wi_mul_not (A : Matrix (Fin n) (Fin n) F2) {i : Fin h} (hi : ∀ a, i ≠ we hp a)
    (j : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  simp [wi_mul_apply, hi]

theorem wi_mul_not' (A : Matrix (Fin n) (Fin n) F2) {j : Fin h} (hj : ∀ a, j ≠ we hp a)
    (i : Fin h) : (wi hp * A * (wi hp)ᵀ) i j = 0 := by
  simp [wi_mul_apply, hj]

/-- The matrix of a window element. -/
@[expose] def wm (A : Matrix (Fin n) (Fin n) F2) : Matrix (Fin h) (Fin h) F2 :=
  wi hp * A * (wi hp)ᵀ + (1 - wi hp * (1 : Matrix (Fin n) (Fin n) F2) * (wi hp)ᵀ)

theorem wm_one : wm hp 1 = 1 := by
  simp [wm]

theorem wm_mul (A B : Matrix (Fin n) (Fin n) F2) : wm hp (A * B) = wm hp A * wm hp B := by
  simp only [wm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
    sandwich_one (wi_t_mul hp)]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

/-- The embedding of the unitriangular group of a window. -/
def win : U n →* U h where
  toFun A := mk (wm hp (mat A))
    (by
      intro i j hij
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hij.ne']
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        by_cases h2 : ∃ b, j = we hp b
        · obtain ⟨b, rfl⟩ := h2
          have hba : b < a := (we_lt hp).1 hij
          rw [wi_mul_we, wi_mul_we, mat_lt A hba, Matrix.one_apply_ne hba.ne']
          simp
        · push Not at h2
          rw [wi_mul_not' hp _ h2, wi_mul_not' hp _ h2]
          simp
      · push Not at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
    (by
      intro i
      unfold wm
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
      by_cases h1 : ∃ a, i = we hp a
      · obtain ⟨a, rfl⟩ := h1
        rw [wi_mul_we, wi_mul_we, mat_diag, Matrix.one_apply_eq]
        simp
      · push Not at h1
        rw [wi_mul_not hp _ h1, wi_mul_not hp _ h1]
        simp)
  map_one' := mat_inj (by rw [mat_mk, mat_one, wm_one, mat_one])
  map_mul' A B := mat_inj (by rw [mat_mk, mat_mul, wm_mul]; rfl)

theorem mat_win (A : U n) : mat (win hp A) = wm hp (mat A) := by rfl

/-- The place of a type of a window. -/
@[expose] def wt (j : Fin (n - 1)) : Fin (h - 1) := ⟨p + j.val, by omega⟩

theorem win_x (j : Fin (n - 1)) : win hp (x n j) = x h (wt hp j) := by
  apply mat_inj
  rw [mat_win, mat_x, mat_x, wm, Matrix.mul_add, Matrix.add_mul]
  have : wi hp * Matrix.single (lo j) (hi j) (1 : F2) * (wi hp)ᵀ =
      Matrix.single (lo (wt hp j)) (hi (wt hp j)) (1 : F2) := by
    ext a b
    rw [wi_mul_apply, sum_eq_single (hi j) (fun _ _ hc => by simp [hc.symm]) (by simp),
      sum_eq_single (lo j) (fun _ _ hc => by simp [hc.symm]) (by simp)]
    simp [Matrix.single_apply, show we hp (lo j) = lo (wt hp j) from rfl,
      show we hp (hi j) = hi (wt hp j) from rfl, eq_comm]
  rw [this]
  abel

end Win

section Blocks
variable {a b : ℕ}

theorem hl : 0 + a ≤ a + b := by omega
theorem hr : a + b ≤ a + b := le_rfl

theorem wi_lr : (wi (hl (a := a) (b := b)))ᵀ * wi (hr (a := a) (b := b)) = 0 :=
  incl_t_mul_eq_zero _ _ fun i j => by
    simp only [weEmb_apply, we, ne_eq, Fin.ext_iff]; omega

theorem wi_rl : (wi (hr (a := a) (b := b)))ᵀ * wi (hl (a := a) (b := b)) = 0 := by
  rw [← Matrix.transpose_transpose (wi (hl (a := a) (b := b))), ← Matrix.transpose_mul, wi_lr,
    Matrix.transpose_zero]

theorem wi_add : wi (hl (a := a) (b := b)) * (wi (hl (a := a) (b := b)))ᵀ +
    wi (hr (a := a) (b := b)) * (wi (hr (a := a) (b := b)))ᵀ = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, wi, incl_apply, weEmb_apply,
    Matrix.transpose_apply, Matrix.one_apply, we, Fin.ext_iff]
  by_cases hi : i.val < a
  · rw [sum_eq_single ⟨i.val, hi⟩ (fun k _ hk => by simp [Ne.symm (Fin.val_ne_of_ne hk)]) (by simp),
      sum_eq_zero fun k _ => by simp [show i.val ≠ a + k.val by omega]]
    simp [eq_comm]
  · rw [sum_eq_zero fun k _ => by simp [show i.val ≠ k.val by omega],
      sum_eq_single ⟨i.val - a, by omega⟩ (fun k _ hk => by
        have : i.val ≠ a + k.val := fun h => hk (Fin.ext (by dsimp; omega))
        simp [this]) (by simp)]
    simp [show a + (i.val - a) = i.val by omega, eq_comm]

end Blocks

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Block decomposition of `U (a + b)` -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

variable {a b : ℕ}

/-- The inclusion of the first window. -/
abbrev wl (a b : ℕ) : Matrix (Fin (a + b)) (Fin a) F2 := wi (hl (a := a) (b := b))

/-- The inclusion of the second window. -/
abbrev wr (a b : ℕ) : Matrix (Fin (a + b)) (Fin b) F2 := wi (hr (a := a) (b := b))

/-- The elements `1 + M` with `M` in the upper right block. -/
def up (M : Matrix (Fin a) (Fin b) F2) : U (a + b) :=
  mk (1 + wl a b * M * (wr a b)ᵀ)
    (by
      intro i j hij
      rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne', zero_add, Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      refine sum_eq_zero fun l _ => ?_
      simp only [incl_apply, weEmb_apply, Matrix.transpose_apply]
      by_cases h1 : i = we (hl (a := a) (b := b)) l
      · by_cases h2 : j = we (hr (a := a) (b := b)) k
        · exfalso
          rw [h1, h2] at hij
          simp only [we, Fin.lt_def] at hij
          omega
        · simp [h2]
      · simp [h1])
    (by
      intro i
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
      rw [sum_eq_zero, add_zero]
      intro k _
      rw [Matrix.mul_apply, sum_mul]
      refine sum_eq_zero fun l _ => ?_
      simp only [incl_apply, weEmb_apply, Matrix.transpose_apply]
      by_cases h1 : i = we (hl (a := a) (b := b)) l
      · by_cases h2 : i = we (hr (a := a) (b := b)) k
        · exfalso
          rw [h1] at h2
          simp only [we, Fin.ext_iff] at h2
          omega
        · simp [h2]
      · simp [h1])

theorem mat_up (M : Matrix (Fin a) (Fin b) F2) : mat (up M) = 1 + wl a b * M * (wr a b)ᵀ := by
  rw [up, mat_mk]

theorem up_add (M N : Matrix (Fin a) (Fin b) F2) : up (M + N) = up M * up N := by
  apply mat_inj
  rw [mat_mul, mat_up, mat_up, mat_up]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, sandwich_zero wi_rl]
  abel

theorem wm_l (A : Matrix (Fin a) (Fin a) F2) : wm (hl (a := a) (b := b)) A =
    wl a b * A * (wl a b)ᵀ + wr a b * (wr a b)ᵀ := by
  rw [wm, Matrix.mul_one, ← wi_add (a := a) (b := b)]
  abel

theorem wm_r (A : Matrix (Fin b) (Fin b) F2) : wm (hr (a := a) (b := b)) A =
    wr a b * A * (wr a b)ᵀ + wl a b * (wl a b)ᵀ := by
  rw [wm, Matrix.mul_one, ← wi_add (a := a) (b := b)]
  abel

/-- The element with given blocks. -/
@[expose] def blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)
  | (A, M, C) => win (hr (a := a) (b := b)) C * up M * win (hl (a := a) (b := b)) A

private theorem mat_blk' (t : U a × Matrix (Fin a) (Fin b) F2 × U b) : mat (blk t) =
    wl a b * mat t.1 * (wl a b)ᵀ + wl a b * t.2.1 * (wr a b)ᵀ + wr a b * mat t.2.2 * (wr a b)ᵀ := by
  obtain ⟨A, M, C⟩ := t
  have s1 : wl a b * (wl a b)ᵀ = wl a b * (1 : Matrix (Fin a) (Fin a) F2) * (wl a b)ᵀ := by
    rw [Matrix.mul_one]
  have s2 : wr a b * (wr a b)ᵀ = wr a b * (1 : Matrix (Fin b) (Fin b) F2) * (wr a b)ᵀ := by
    rw [Matrix.mul_one]
  change mat (win (hr (a := a) (b := b)) C * up M * win (hl (a := a) (b := b)) A) = _
  rw [mat_mul, mat_mul, mat_win, mat_win, mat_up, wm_l, wm_r, ← wi_add (a := a) (b := b), s1, s2]
  simp only [Matrix.add_mul, Matrix.mul_add, sandwich_zero (W := wl a b) (V := wr a b) wi_lr,
    sandwich_zero (W := wr a b) (V := wl a b) wi_rl, sandwich_one (W := wl a b) (wi_t_mul _),
    sandwich_one (W := wr a b) (wi_t_mul _), add_zero, zero_add]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

theorem blk_injective : Function.Injective
    (blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)) := by
  intro s t hst
  have h := congrArg mat hst
  have proj (t : U a × Matrix (Fin a) (Fin b) F2 × U b) :
      ((wl a b)ᵀ * mat (blk t) * wl a b = mat t.1) ∧
      ((wl a b)ᵀ * mat (blk t) * wr a b = t.2.1) ∧
      ((wr a b)ᵀ * mat (blk t) * wr a b = mat t.2.2) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mat_blk', Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, wi_t_mul, wi_lr,
        wi_rl, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] <;>
      simp only [← Matrix.mul_assoc, wi_t_mul, wi_lr, wi_rl, Matrix.one_mul, Matrix.zero_mul,
        add_zero, zero_add]
  exact Prod.ext (mat_inj (by rw [← (proj s).1, ← (proj t).1, h]))
    (Prod.ext (by rw [← (proj s).2.1, ← (proj t).2.1, h])
      (mat_inj (by rw [← (proj s).2.2, ← (proj t).2.2, h])))

theorem two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem tri_add (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + a * b + b *
    (b - 1) / 2 := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have h3 := two_mul_tri (a + b)
  rcases a with _ | a <;> rcases b with _ | b <;> simp_all
  have : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  nlinarith

theorem blk_bijective : Function.Bijective
    (blk : U a × Matrix (Fin a) (Fin b) F2 × U b → U (a + b)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨blk_injective, ?_⟩
  have hM : Fintype.card (Matrix (Fin a) (Fin b) F2) = 2 ^ (a * b) := by
    change Fintype.card (Fin a → Fin b → F2) = _
    simp [← pow_mul, mul_comm]
  simp only [Fintype.card_prod, hM, Cslib.SLTower.card_U, tri_add, pow_add]
  ring

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Short words for rank-one elements -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

variable {n : ℕ}

/-- The total length of the generators. -/
@[expose] noncomputable def Len.S (l : Len (U n)) : ℝ := ∑ j : Fin (n - 1), l (x n j)

theorem Len.S_nonneg (l : Len (U n)) : 0 ≤ l.S := sum_nonneg fun _ _ => apply_nonneg l _

theorem Len.x_le_S (l : Len (U n)) (j : Fin (n - 1)) : l (x n j) ≤ l.S :=
  single_le_sum (f := fun j => l (x n j)) (fun _ _ => apply_nonneg l _) (mem_univ j)

theorem x_mul_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (x n j * A) i k = mat A i k + if i = lo j then mat A (hi j) k else 0 := by
  rw [mat_mul, mat_x, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  by_cases h : i = lo j <;> simp [h, Matrix.mul_apply, Matrix.single_apply, eq_comm]

theorem mul_x_apply (j : Fin (n - 1)) (A : U n) (i k : Fin n) :
    mat (A * x n j) i k = mat A i k + if k = hi j then mat A i (lo j) else 0 := by
  rw [mat_mul, mat_x, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  by_cases h : k = hi j <;> simp [h, Matrix.mul_apply, Matrix.single_apply, eq_comm]

/-- The sum of the lengths of the generators of types ≥ p. -/
noncomputable def Len.T (l : Len (U n)) (p : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin (n - 1) => p ≤ j.val), l (x n j)

theorem Len.T_zero (l : Len (U n)) : l.T 0 = l.S := by
  simp [Len.T, Len.S]

theorem Len.T_succ (l : Len (U n)) (j : Fin (n - 1)) : l.T j.val = l.T (j.val + 1) + l (x n j) := by
  have h : univ.filter (fun i : Fin (n - 1) => j.val ≤ i.val) =
      insert j (univ.filter fun i : Fin (n - 1) => j.val + 1 ≤ i.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [Len.T, Len.T, h, sum_insert (by simp), add_comm]

theorem exists_col_aux (l : Len (U n)) (a : Fin n) (k : ℕ) : ∀ p : ℕ, p + k = a.val →
    ∀ u : Fin n → F2, u a = 1 → (∀ i, a < i → u i = 0) → (∀ i : Fin n, i.val < p → u i = 0) →
    ∃ c d : U n, (∀ i j : Fin n, (i.val < p ∨ a ≤ i) → mat c i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i j : Fin n, (i.val < p ∨ a ≤ i) → mat d i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i : Fin n, mat d i a = if p ≤ i.val ∧ i ≤ a then 1 else 0) ∧
      (∀ i, mat (c * d) i a = u i) ∧ l c ≤ l.T p ∧ l d ≤ l.T p := by
  induction k with
  | zero =>
    intro p hp u hua hu1 hu2
    have hT : l 1 ≤ l.T p := (map_one_eq_zero l).trans_le (sum_nonneg fun _ _ => apply_nonneg l _)
    refine ⟨1, 1, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i => ?_, fun i => ?_, hT, hT⟩
    · rw [mat_one, Matrix.one_apply]
      exact if_congr ⟨fun h => ⟨by omega, h.le⟩, fun ⟨h1, h2⟩ => Fin.ext (by omega)⟩ rfl rfl
    · rw [mul_one, mat_one, Matrix.one_apply]
      rcases lt_trichotomy i a with h | rfl | h
      · rw [ite_eq_right h.ne, hu2 i (by omega)]
      · simp [hua]
      · rw [ite_eq_right h.ne', hu1 i h]
  | succ k ih =>
    intro p hp u hua hu1 hu2
    set j : Fin (n - 1) := ⟨p, by have := a.isLt; omega⟩
    have hlo : (lo j).val = p := rfl
    have hhi : (hi j).val = p + 1 := rfl
    have hupd (i : Fin n) (hi : p < i.val) : Function.update u (lo j) 0 i = u i :=
      Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _
    obtain ⟨c, d, hc, hd, hda, hcd, hlc, hld⟩ := ih (p + 1) (by omega)
      (Function.update u (lo j) 0)
      ((hupd a (by omega)).trans hua)
      (fun i hi => (hupd i (by omega)).trans (hu1 i hi))
      (fun i hi => if h : i = lo j then by simp [h] else by
        rw [Function.update_of_ne h]
        exact hu2 i (by have := Fin.val_ne_of_ne h; omega))
    have hT : l.T p = l.T (p + 1) + l (x n j) := l.T_succ j
    have hx0 := apply_nonneg l (x n j)
    have hclo (i : Fin n) : mat c i (lo j) = (1 : Matrix _ _ F2) i (lo j) :=
      if hi : i.val < p + 1 then hc i _ (.inl hi)
      else by
        rw [mat_lt c (Fin.lt_def.2 (by omega)), Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    have hrow (i : Fin n) (hi : i.val < p ∨ a ≤ i) : i ≠ lo j := fun h => by
      rw [h, Fin.le_def, hlo] at hi; omega
    have hd' (i k : Fin n) (hi : i.val < p ∨ a ≤ i) :
        mat (x n j * d) i k = (1 : Matrix _ _ F2) i k := by
      rw [x_mul_apply, ite_eq_right (hrow i hi), add_zero, hd i k (hi.imp_left Nat.lt_succ_of_lt)]
    have hda' (i : Fin n) : mat (x n j * d) i a = if p ≤ i.val ∧ i ≤ a then 1 else 0 := by
      rw [x_mul_apply, hda, hda]
      by_cases h : i = lo j
      · subst h
        simp [Fin.le_def, hlo, hhi, show ¬ p + 1 ≤ p by omega, show p + 1 ≤ a.val by omega,
          show p ≤ a.val by omega]
      · rw [ite_eq_right h, add_zero]
        have := Fin.val_ne_of_ne h
        exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    have hld' : l (x n j * d) ≤ l.T p := by linarith [map_mul_le_add l (x n j) d]
    by_cases hu : u (lo j) = 0
    · refine ⟨c * x n j, x n j * d, fun i k hi => ?_, hd', hda', fun i => ?_, ?_, hld'⟩
      · rw [mul_x_apply, hclo, Matrix.one_apply_ne (hrow i hi), ite_self, add_zero,
          hc i k (hi.imp_left Nat.lt_succ_of_lt)]
      · rw [mul_assoc, ← mul_assoc (x n j), Cslib.SLTower.x_mul_self, one_mul, hcd]
        by_cases h : i = lo j <;> simp [h, hu]
      · linarith [map_mul_le_add l c (x n j)]
    · refine ⟨c, x n j * d, fun i k hi => hc i k (hi.imp_left Nat.lt_succ_of_lt), hd', hda',
        fun i => ?_, by linarith, hld'⟩
      have e : mat (c * (x n j * d)) i a = mat (c * d) i a + mat c i (lo j) * mat d (hi j) a := by
        rw [mat_mul c (x n j * d), mat_mul c d, Matrix.mul_apply, Matrix.mul_apply]
        simp [x_mul_apply, mul_add, sum_add_distrib]
      rw [e, hcd, hclo, hda, ite_eq_left ⟨hhi.ge, Fin.le_def.2 (by omega)⟩, mul_one]
      by_cases h : i = lo j <;> simp [h, (by decide : ∀ b : F2, b ≠ 0 → b = 1) _ hu,
        Matrix.one_apply]

theorem exists_col (l : Len (U n)) (a : Fin n) (u : Fin n → F2) (hua : u a = 1)
    (hu : ∀ i, a < i → u i = 0) :
    ∃ g : U n, (∀ i j : Fin n, a ≤ i → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ i, mat g i a = u i) ∧ l g ≤ 2 * l.S := by
  obtain ⟨c, d, hc, hd, -, hcd, hlc, hld⟩ := exists_col_aux l a a.val 0 (by omega) u hua hu
    (fun _ hi => absurd hi (by omega))
  refine ⟨c * d, fun i j hi => ?_, hcd, ?_⟩
  · rw [mat_mul, Matrix.mul_apply]
    simp only [hc i _ (.inr hi), ← hd i j (.inr hi), ← Matrix.mul_apply, Matrix.one_mul]
  · rw [Len.T_zero] at hlc hld
    linarith [map_mul_le_add l c d]

/-- Reflection in the antidiagonal. -/
def refl (A : U n) : U n :=
  mk (Matrix.of fun i j => mat A (Fin.rev j) (Fin.rev i))
    (fun _ _ hij => mat_lt A (Fin.rev_lt_rev.2 hij)) (fun _ => mat_diag A _)

theorem refl_apply (A : U n) (i j : Fin n) : mat (refl A) i j = mat A (Fin.rev j) (Fin.rev i) :=
    by rfl

theorem refl_mul (A B : U n) : refl (A * B) = refl B * refl A := by
  apply mat_inj
  ext i j
  rw [refl_apply, mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp Fin.revPerm]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem refl_one : refl (1 : U n) = 1 := by
  apply mat_inj
  ext i j
  simp [refl_apply, mat_one, Matrix.one_apply, Fin.rev_inj, eq_comm]

theorem refl_inv (A : U n) : refl A⁻¹ = (refl A)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← refl_mul, mul_inv_cancel, refl_one]

theorem refl_x (j : Fin (n - 1)) : refl (x n j) = x n (Fin.rev j) :=
  mat_inj <| Matrix.ext fun i k => by
    simp only [refl_apply, mat_x, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Fin.rev_inj, eq_comm (a := k), and_comm,
      show (lo j = Fin.rev k ↔ hi (Fin.rev j) = k) by fin_index [lo, hi],
      show (hi j = Fin.rev i ↔ lo (Fin.rev j) = i) by fin_index [lo, hi]]

/-- The reflected length. -/
@[expose] def Len.refl (l : Len (U n)) : Len (U n) where
  toFun A := l (Cslib.Circuits.Arithmetic.Separation.Flag.refl A)
  map_one' := by rw [refl_one, map_one_eq_zero l]
  inv' g := by rw [refl_inv, map_inv_eq_map l]
  mul_le' g h := by
    rw [refl_mul, add_comm]
    exact map_mul_le_add l _ _

theorem Len.refl_S (l : Len (U n)) : l.refl.S = l.S := by
  rw [Len.S, Len.S, ← Equiv.sum_comp Fin.revPerm]
  exact sum_congr rfl fun j _ => by
    change l (Cslib.Circuits.Arithmetic.Separation.Flag.refl _) = _
    simp [refl_x]

theorem exists_row (l : Len (U n)) (b : Fin n) (φ : Fin n → F2) (hb : φ b = 1)
    (hφ : ∀ i, i < b → φ i = 0) :
    ∃ g : U n, (∀ i j : Fin n, j ≤ b → mat g i j = (1 : Matrix _ _ F2) i j) ∧
      (∀ j, mat g b j = φ j) ∧ l g ≤ 2 * l.S := by
  obtain ⟨g, h1, h2, h3⟩ := exists_col l.refl (Fin.rev b) (fun i => φ (Fin.rev i))
    (by simpa using hb) (fun i hi => hφ _ (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hi))
  exact ⟨refl g, fun i j hj => by
      simp [refl_apply, h1 _ _ (Fin.rev_le_rev.2 hj), Matrix.one_apply, Fin.rev_inj, eq_comm],
    fun j => by simp [refl_apply, h2], Len.refl_S l ▸ h3⟩

theorem lead_le (l : Len (U n)) (j : Fin (n - 1)) (u φ : Fin n → F2) (hu1 : u (lo j) = 1)
    (hu : ∀ i, lo j < i → u i = 0) (hφ1 : φ (hi j) = 1) (hφ : ∀ i, i < hi j → φ i = 0)
    (A : U n) (hA : mat A = 1 + Matrix.vecMulVec u φ) : l A ≤ 9 * l.S := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_col l (lo j) u hu1 hu
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_row l (hi j) φ hφ1 hφ
  set Y : U n := k⁻¹ * x n j * k with hY
  have hlt := Cslib.SLTower.lo_lt_hi j
  have hkY : mat k * mat Y = mat k * (1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ) := by
    rw [← mat_mul, show k * Y = x n j * k by rw [hY]; group, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_vecMulVec]
    ext i m
    simp only [x_mul_apply, hk2, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec_single,
      Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
    rw [hk1 i (lo j) hlt.le, Matrix.one_apply]
    split_ifs <;> simp
  have hYm : mat Y = 1 + Matrix.vecMulVec (Pi.single (lo j) 1) φ := by
    have h1 : mat k⁻¹ * mat k = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
    rw [← Matrix.one_mul (mat Y), ← h1, Matrix.mul_assoc, hkY, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  have hAg : A * g = g * Y := by
    apply mat_inj
    rw [mat_mul, mat_mul, hA, hYm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec]
    congr 1
    refine congrArg₂ Matrix.vecMulVec (funext fun i => by simp [Matrix.mulVec_single, hg2])
      (funext fun m => ?_)
    have hterm (c : Fin n) : φ c * mat g c m = if c = m then φ m else 0 := by
      by_cases h : c < hi j
      · split_ifs with hcm
        · simp [← hcm, hφ c h]
        · simp [hφ c h]
      · rw [hg1 c m (hlt.le.trans (not_lt.1 h)), Matrix.one_apply]
        split_ifs <;> simp [*]
    simp [Matrix.vecMul, dotProduct, hterm]
  have hA2 : A = g * Y * g⁻¹ := by rw [← hAg]; group
  linarith [hA2 ▸ l.conj g Y, l.x_le_S j,
    show l Y ≤ 2 * l k + l (x n j) by simpa [hY, map_inv_eq_map] using l.conj k⁻¹ (x n j)]

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Lengths on `U n` and diagonal blocks -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.SLTower (U SL2 lo hi x)

theorem three_le {T : Type*} [Fintype T] (c f g k : T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hg : ∀ t, 0 ≤ g t) (hk : ∀ t, 0 ≤ k t) (h : ∀ t, c t ≤ f t + (g t + k t)) :
    √(∑ t, c t ^ 2) ≤ √(∑ t, f t ^ 2) + (√(∑ t, g t ^ 2) + √(∑ t, k t ^ 2)) := by
  have h1 := sqrt_sum_le univ f (fun t => g t + k t) c hc h
  have h2 := sqrt_sum_le univ g k (fun t => g t + k t)
    (fun t => add_nonneg (hg t) (hk t)) fun t => le_rfl
  linarith

theorem Contr.comp {G H : Type*} [Group G] [Group H] {l : Len H} {m : ℕ} {s : ℝ}
    (h : Contr l m s) (φ : G →* H) : Contr (l.comp φ) m s := by
  intro τ hτ i
  exact h (fun M => φ (τ M)) (fun M N => by rw [hτ, map_mul]) i

/-- The root mean square of a length. -/
noncomputable def Len.rms {G : Type*} [Group G] [Fintype G] (l : Len G) : ℝ :=
  √((∑ g : G, l g ^ 2) / Fintype.card G)

theorem Len.rms_nonneg {G : Type*} [Group G] [Fintype G] (l : Len G) : 0 ≤ l.rms :=
  Real.sqrt_nonneg _

theorem Len.rms_sq {G : Type*} [Group G] [Fintype G] (l : Len G) :
    l.rms ^ 2 = (∑ g : G, l g ^ 2) / Fintype.card G :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- The mean square along a surjective homomorphism. -/
theorem Len.rms_comp {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (l : Len H)
    (φ : G →* H) (hφ : Function.Surjective φ) : Len.rms (l.comp φ) = l.rms := by
  classical
  unfold Len.rms
  congr 1
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have h1 : ∑ h : H, ∑ g : G, l (h * φ g) ^ 2 = Fintype.card G * ∑ h : H, l h ^ 2 := by
    rw [sum_comm, sum_congr rfl fun g _ =>
      Fintype.sum_equiv (Equiv.mulRight (φ g)) (fun x => l (x * φ g) ^ 2) (fun h => l h ^ 2)
        fun _ => rfl]
    simp
  have h2 : ∑ h : H, ∑ g : G, l (h * φ g) ^ 2 = Fintype.card H * ∑ g : G, l (φ g) ^ 2 := by
    simp [show ∀ h : H, ∑ g : G, l (h * φ g) ^ 2 = ∑ g : G, l (φ g) ^ 2 from fun h =>
      let ⟨k, hk⟩ := hφ h
      hk ▸ by simpa [map_mul] using Equiv.sum_comp (Equiv.mulLeft k) fun g => l (φ g) ^ 2]
  change (∑ g : G, l (φ g) ^ 2) * _ = _
  linarith

/-- The bound of Lemma lem:first for one n with the constant κ. -/
@[expose] def Bd (m : ℕ) (s : ℝ) (n : ℕ) (κ : ℝ) : Prop :=
  ∀ l : Len (U n), Contr l m s → l.rms ≤ κ * l.S

theorem bd_one (m : ℕ) (s : ℝ) : Bd m s 1 0 := fun l _ => by
  have h1 (g : U 1) : g = 1 := mat_inj <| Matrix.ext fun i j => by
    rw [Subsingleton.elim i j, mat_diag, mat_one, Matrix.one_apply_eq]
  rw [Len.rms, sum_eq_zero fun g _ => by simp [h1 g, map_one_eq_zero l]]
  simp

theorem S_add_le {a b : ℕ} (l : Len (U (a + b))) :
    Len.S (l.comp (win (hl (a := a) (b := b)))) + Len.S (l.comp (win (hr (a := a) (b := b)))) ≤
      l.S := by
  unfold Len.S
  have hblock {p n} (hp : p + n ≤ a + b) :
      ∑ j, (l.comp (win hp)) (x n j) = ∑ k ∈ univ.image (wt hp), l (x _ k) := by
    rw [sum_image fun _ _ _ _ h => by simpa [wt, Fin.ext_iff] using h]
    exact sum_congr rfl fun _ _ => congrArg l (win_x ..)
  rw [hblock hl, hblock hr, ← sum_union (disjoint_left.2 fun k hk₁ hk₂ => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hk₁
    obtain ⟨j', -, h⟩ := mem_image.1 hk₂
    simp only [wt, Fin.ext_iff] at h
    omega)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => apply_nonneg l _

/-- The upper left block. -/
def tr {n n' : ℕ} (h : n ≤ n') : U n' →* U n where
  toFun A := mk (Matrix.of fun i j => mat A (Fin.castLE h i) (Fin.castLE h j))
    (fun i j hij => mat_lt A (by simpa using hij)) (fun i => mat_diag A _)
  map_one' := by
    apply mat_inj
    ext i j
    change (1 : Matrix _ _ F2) (Fin.castLE h i) (Fin.castLE h j) = (1 : Matrix _ _ F2) i j
    simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' A B := by
    apply mat_inj
    ext i j
    change mat (A * B) (Fin.castLE h i) (Fin.castLE h j) = _
    rw [mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine sum_bij_ne_zero (fun k _ _ => Fin.castLE h k) (fun _ _ _ => mem_univ _)
      (fun k _ _ k' _ _ hk => by simpa [Fin.ext_iff] using hk) ?_ (fun _ _ _ => rfl)
    intro k _ hk
    have hkj : k ≤ Fin.castLE h j := by
      by_contra hlt
      rw [mat_lt B (not_le.1 hlt), mul_zero] at hk
      exact hk rfl
    have hkn : k.val < n := lt_of_le_of_lt (Fin.le_def.1 hkj) j.isLt
    exact ⟨⟨k.val, hkn⟩, mem_univ _, hk, rfl⟩

theorem tr_apply {n n' : ℕ} (h : n ≤ n') (A : U n') (i j : Fin n) :
    mat (tr h A) i j = mat A (Fin.castLE h i) (Fin.castLE h j) := by rfl

theorem tr_surjective {n n' : ℕ} (h : n ≤ n') : Function.Surjective (tr h) := by
  intro A
  have h0 : 0 + n ≤ n' := by omega
  refine ⟨win h0 A, mat_inj <| Matrix.ext fun i j => ?_⟩
  have e (k : Fin n) : Fin.castLE h k = we h0 k := by simp [we, Fin.ext_iff]
  rw [tr_apply, mat_win, e, e, wm, Matrix.add_apply, Matrix.sub_apply, wi_mul_we, wi_mul_we]
  simp [Matrix.one_apply, we_inj]

theorem bd_mono {m : ℕ} {s : ℝ} {n n' : ℕ} (h : n ≤ n') {κ : ℝ} (hκ : 0 ≤ κ) (hB : Bd m s n' κ) :
    Bd m s n κ := by
  intro l hC
  have h1 := hB (l.comp (tr h)) (hC.comp _)
  rw [Len.rms_comp _ _ (tr_surjective h)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hκ)
  have e (j : Fin (n' - 1)) : (l.comp (tr h)) (x n' j) =
      if hj : j.val < n - 1 then l (x n ⟨j.val, hj⟩) else 0 := by
    split_ifs with hj
    · exact congrArg l (mat_inj <| Matrix.ext fun a b => by
        simp [tr_apply, mat_x, Matrix.one_apply, Matrix.single_apply, lo, hi, Fin.ext_iff])
    · rw [show (l.comp (tr h)) (x n' j) = l 1 from congrArg l (mat_inj <| Matrix.ext fun a b => by
          have : ¬(j.val = a.val ∧ j.val + 1 = b.val) := by have := b.isLt; omega
          simp [tr_apply, mat_x, mat_one, Matrix.one_apply, lo, hi, Fin.ext_iff, this]),
        map_one_eq_zero l]
  exact (Finset.sum_of_injOn (Fin.castLE (by omega : n - 1 ≤ n' - 1))
    (Fin.castLE_injective _).injOn (fun _ _ => mem_univ _)
    (fun j _ hj => by rw [e, dite_eq_right fun hlt => hj ⟨⟨j.val, hlt⟩, mem_univ _, rfl⟩])
    (fun j _ => by simp [e, j.isLt])).symm

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Isometric actions and fixed-point projections -/

public section

open Finset

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0

/-- An action of `G` on `Z` by isometries: a homomorphism into the isometries of `Z`. -/
abbrev IsoAct (G Z : Type*) [Group G] [MetricSpace Z] := G →* (Z ≃ᵢ Z)

namespace IsoAct
variable {G H Z : Type*} [Group G] [Group H] [MetricSpace Z] (A : IsoAct G Z)

theorem act_mul (g h : G) (z : Z) : A (g * h) z = A g (A h z) := by
  rw [map_mul, IsometryEquiv.mul_apply]

theorem act_one (z : Z) : A 1 z = z := by
  rw [map_one, IsometryEquiv.coe_one, id]

/-- The displacement `g ↦ dist z (g • z)` of a point, a length function. -/
def len (z : Z) : Len G where
  toFun g := dist z (A g z)
  map_one' := by rw [act_one, dist_self]
  inv' g := by
    rw [← (A g).dist_eq, ← act_mul, mul_inv_cancel, act_one, dist_comm]
  mul_le' g h := by
    rw [act_mul]
    refine (dist_triangle z (A g z) _).trans ?_
    rw [(A g).dist_eq]

theorem len_apply (z : Z) (g : G) : A.len z g = dist z (A g z) := by rfl

/-- Fixed points. -/
@[expose] def Fix (z : Z) : Prop := ∀ g, A g z = z

section proj
variable [CompleteCAT0Space Z] [Fintype G]

theorem exists_proj (z : Z) : ∃ b, IsBarycenter (fun _ : G => (1 : ℝ)) (fun g => A g z) b := by
  have : Nonempty Z := ⟨z⟩
  exact exists_isBarycenter _ (fun _ => zero_le_one) _

/-- The projection to the fixed points: the barycentre of the orbit. -/
noncomputable def P (z : Z) : Z := Classical.choose (A.exists_proj z)

theorem P_spec (z : Z) : IsBarycenter (fun _ : G => (1 : ℝ)) (fun g => A g z) (A.P z) :=
  Classical.choose_spec (A.exists_proj z)

theorem card_pos' : (0 : ℝ) < ∑ _g : G, (1 : ℝ) := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_pos

/-- A surjective isometry `f` that commutes with every group element commutes with the
projection. -/
theorem P_comm (f : Z → Z) (hf : Isometry f) (hs : Function.Surjective f)
    (hc : ∀ g z, f (A g z) = A g (f z)) (z : Z) : f (A.P z) = A.P (f z) :=
  IsBarycenter.unique card_pos' (by simpa only [hc] using (A.P_spec z).map hf hs) (A.P_spec (f z))

theorem P_fix (z : Z) : A.Fix (A.P z) := fun g =>
  ((A.P_spec z).map (A g).isometry (A g).surjective).unique card_pos' <| by
    simpa [Function.comp_def, act_mul] using (A.P_spec z).comp_equiv (Equiv.mulLeft g)

end proj
end IsoAct

/-- The arithmetic at the end of the proof of Lemma lem:angle (a quadrangle with two right angles).
-/
theorem angle_num {r r' α β Q A c : ℝ} (hr : 0 < r) (hr' : 0 < r') (hα : 0 < α) (hβ : 0 < β)
    (hA1 : r ^ 2 + α ^ 2 ≤ A) (hA2 : r' ^ 2 + β ^ 2 ≤ A)
    (hQ : α ^ 2 + β ^ 2 - 2 * c * (α * β) ≤ Q)
    (hbox : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      t * (1 - t) * A + s * (1 - s) * Q ≤ (1 - t) * (1 - s) * r ^ 2 + (1 - t) * s * r' ^ 2 +
        t * (1 - s) * α ^ 2 + t * s * β ^ 2) :
    Q ≤ r ^ 2 + r' ^ 2 + 2 * c * (r * r') := by
  set T := r * α + r' * β with hT
  set S := r * β + r' * α with hS
  set N := r * r' + α * β with hN
  set s := r * α / T with hs
  set t := r * r' / N with ht
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have h1 : s * (1 - s) * Q ≤ (1 - t) ^ 2 * ((1 - s) * r ^ 2 + s * r' ^ 2) +
      t ^ 2 * ((1 - s) * α ^ 2 + s * β ^ 2) := by
    have hb := hbox s t hs0 hs1 ht0 ht1
    linarith [mul_le_mul_of_nonneg_left
      (show (1 - s) * (r ^ 2 + α ^ 2) + s * (r' ^ 2 + β ^ 2) ≤ A by nlinarith)
      (mul_nonneg ht0 (sub_nonneg.2 ht1))]
  have hid : T ^ 2 * N ^ 2 * ((1 - t) ^ 2 * ((1 - s) * r ^ 2 + s * r' ^ 2) +
      t ^ 2 * ((1 - s) * α ^ 2 + s * β ^ 2) - s * (1 - s) * Q) =
      r * r' * α * β * N * (T * S - Q * N) := by
    rw [hs, ht, hT, hS, hN]
    field_simp
    ring
  have h3 : 0 ≤ T * S - Q * N :=
    nonneg_of_mul_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg N), hid])
      (by positivity : 0 < r * r' * α * β * N)
  have h4 : 0 ≤ α * β * (r ^ 2 + r' ^ 2 + 2 * c * (r * r') - Q) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hr'.le) (sub_nonpos.2 hQ),
      show T * S - Q * N = α * β * (r ^ 2 + r' ^ 2 + 2 * c * (r * r') - Q) +
        r * r' * (α ^ 2 + β ^ 2 - 2 * c * (α * β) - Q) by rw [hT, hS, hN]; ring]
  linarith [nonneg_of_mul_nonneg_right h4 (mul_pos hα hβ)]

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Translation action on `ℓ²` maps -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

/-! ### Maps of a group into a complete CAT(0) space -/

section Maps
variable {G : Type} [Group G] [Fintype G] {Y : Type} [MetricSpace Y]

/-- The translation of maps `z ↦ (k ↦ z (g⁻¹ k))`, an isometry of the `ℓ²` product. -/
@[expose] def transIso (G Y : Type) [Group G] [Fintype G] [MetricSpace Y] (g : G) :
    (PiLp 2 fun _ : G => Y) ≃ᵢ (PiLp 2 fun _ : G => Y) where
  toFun z := WithLp.toLp 2 fun k => z (g⁻¹ * k)
  invFun z := WithLp.toLp 2 fun k => z (g * k)
  left_inv z := by ext k; simp
  right_inv z := by ext k; simp
  isometry_toFun := Isometry.of_dist_eq fun z z' => by
    have h1 : dist (WithLp.toLp 2 fun k => z (g⁻¹ * k) : PiLp 2 fun _ : G => Y)
        (WithLp.toLp 2 fun k => z' (g⁻¹ * k)) ^ 2 = dist z z' ^ 2 := by
      rw [dist_sq_eq_sum, dist_sq_eq_sum]
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun k => dist (z k) (z' k) ^ 2)
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1

/-- The action of `G` on maps by translation. -/
@[expose] def transAct (G Y : Type) [Group G] [Fintype G] [MetricSpace Y] :
    IsoAct G (PiLp 2 fun _ : G => Y) where
  toFun := transIso G Y
  map_one' := by ext z k; simp [transIso]
  map_mul' g h := by ext z k; simp [transIso, IsometryEquiv.mul_apply, mul_assoc]

theorem transAct_dist (z : PiLp 2 fun _ : G => Y) (g : G) :
    dist z (transAct G Y g z) ^ 2 = ∑ k, dist (z (g * k)) (z k) ^ 2 := by
  rw [dist_sq_eq_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
  exact sum_congr rfl fun k _ => by simp [transAct, transIso]

end Maps

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Window actions and displacements -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0
open Cslib.SLTower (U SL2 lo hi x)

variable {h : ℕ}

/-- A smaller window. -/
theorem win_win {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ n) (hpp : p + p' + n' ≤ h)
    (A : U n') : win hp (win hp' A) = win hpp A := by
  apply mat_inj
  rw [mat_win, mat_win, mat_win]
  have e : wi hp * wi hp' = wi hpp := by
    ext i j
    simp only [Matrix.mul_apply, wi, incl_apply, weEmb_apply]
    rw [sum_eq_single (we hp' j) (fun _ _ hc => by simp [hc]) (by simp)]
    simp [show we hp (we hp' j) = we hpp j from Fin.ext (by simp only [we]; omega)]
    rfl
  unfold wm
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ← e, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  abel

theorem wi_disj {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ h) (hd : p + n ≤ p') :
    (wi hp)ᵀ * wi hp' = 0 :=
  incl_t_mul_eq_zero _ _ fun i j => by
    simp only [weEmb_apply, we, ne_eq, Fin.ext_iff]
    omega

/-- Disjoint windows commute. -/
theorem win_comm {p n p' n' : ℕ} (hp : p + n ≤ h) (hp' : p' + n' ≤ h) (hd : p + n ≤ p')
    (A : U n) (B : U n') : win hp A * win hp' B = win hp' B * win hp A := by
  apply mat_inj
  rw [mat_mul, mat_mul, mat_win, mat_win]
  have h1 := wi_disj hp hp' hd
  have h2 : (wi hp')ᵀ * wi hp = 0 := by
    rw [← Matrix.transpose_transpose (wi hp), ← Matrix.transpose_mul, h1, Matrix.transpose_zero]
  simp only [wm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
    sandwich_zero h1, sandwich_zero h2]
  simp only [Matrix.mul_one, Matrix.one_mul]
  abel

/-- The homomorphism of a window (trivial if it doesn't fit). -/
@[expose] def wh (h p n : ℕ) : U n →* U h := if hp : p + n ≤ h then win hp else 1

theorem wh_eq {p n : ℕ} (hp : p + n ≤ h) : wh h p n = win hp := dite_eq_left hp

variable {Z : Type*} [MetricSpace Z] (A : IsoAct (U h) Z)

namespace IsoAct

/-- The action of a window. -/
@[expose] def W (p n : ℕ) : IsoAct (U n) Z := A.comp (wh h p n)

/-- The displacement by a generator. -/
@[expose] noncomputable def e (j : ℕ) (z : Z) : ℝ :=
  if hj : j < h - 1 then dist z (A (x h ⟨j, hj⟩) z) else 0

theorem e_nonneg (j : ℕ) (z : Z) : 0 ≤ A.e j z := by
  unfold e
  split_ifs <;> positivity

theorem Fix.sub {p n p' n' : ℕ} {z : Z} (hz : (A.W p n).Fix z) (h1 : p ≤ p')
    (h2 : p' + n' ≤ p + n) (h3 : p + n ≤ h) : (A.W p' n').Fix z := fun g =>
  show A (wh h p' n' g) z = z from
    (show wh h p' n' g = wh h p n (win (p := p' - p) (n := n') (h := n) (by omega) g) by
      rw [wh_eq (by omega), wh_eq h3, win_win h3 (by omega) (by omega)]
      congr! 2
      omega) ▸ hz _

theorem wh_comm {p n p' n' : ℕ} (hd : p + n ≤ p') (hp' : p' + n' ≤ h) (a : U n) (b : U n') :
    wh h p n a * wh h p' n' b = wh h p' n' b * wh h p n a := by
  rw [wh_eq (by omega), wh_eq hp', win_comm _ _ hd]

theorem wh_x {j : ℕ} (hj : j < h - 1) : wh h j 2 (x 2 ⟨0, by omega⟩) = x h ⟨j, hj⟩ := by
  rw [wh_eq (by omega), win_x]
  rfl

theorem e_zero {p n j : ℕ} {z : Z} (hz : (A.W p n).Fix z) (h1 : p ≤ j) (h2 : j + 2 ≤ p + n)
    (h3 : p + n ≤ h) : A.e j z = 0 := by
  have hj : j < h - 1 := by omega
  rw [e, dite_eq_left hj, ← wh_x hj,
    show A (wh h j 2 (x 2 ⟨0, by omega⟩)) z = z from hz.sub A h1 h2 h3 _, dist_self]

theorem e_le {p n j : ℕ} {y : Z} (hy : (A.W p n).Fix y) (h1 : p ≤ j) (h2 : j + 2 ≤ p + n)
    (h3 : p + n ≤ h) (z : Z) : A.e j z ≤ 2 * dist z y := by
  have hj : j < h - 1 := by omega
  have h5 : A (x h ⟨j, hj⟩) y = y := wh_x hj ▸ hy.sub A h1 h2 h3 (x 2 ⟨0, by omega⟩)
  rw [e, dite_eq_left hj]
  linarith [dist_triangle z y (A (x h ⟨j, hj⟩) z),
    (congrArg (dist · (A (x h ⟨j, hj⟩) z)) h5.symm).trans (by rw [(A _).dist_eq, dist_comm])]

end IsoAct

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Numerical averaging step -/

public section

open Finset

namespace Cslib.Circuits.Arithmetic.Separation.Flag

open Cslib.CAT0
open Cslib.SLTower (U SL2 lo hi x)

/-- One step of the averaging. -/
theorem step_num {X Y d L δ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 1 ≤ L) (hδ : 0 < δ)
    (h1 : Y ^ 2 ≤ (1 - δ / L) * X ^ 2) (h2 : L * d ^ 2 ≤ X ^ 2 - Y ^ 2) :
    d ≤ 2 / √δ * (X - Y) := by
  have hL0 : 0 < L := by linarith
  have h3 : δ * X ^ 2 ≤ L * (X ^ 2 - Y ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left h1 hL0.le,
      show L * ((1 - δ / L) * X ^ 2) = L * X ^ 2 - δ * X ^ 2 by field_simp]
  have hYX : Y ≤ X := by nlinarith [sq_nonneg X]
  rcases hX.eq_or_lt with rfl | hX0
  · have : Y = 0 := by linarith
    have : d = 0 := by nlinarith
    simp [this, ‹Y = 0›]
  · have h4 : (L * X ^ 2) * (δ * d ^ 2) ≤ (L * X ^ 2) * (4 * (X - Y) ^ 2) := by
      have := mul_le_mul h3 h2 (by positivity) (by nlinarith)
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show (X + Y) ^ 2 ≤ 4 * X ^ 2 by nlinarith) (sq_nonneg (X - Y))) hL0.le
      linarith [show (L * X ^ 2) * (δ * d ^ 2) = (δ * X ^ 2) * (L * d ^ 2) by ring,
        show (L * (X ^ 2 - Y ^ 2)) * (X ^ 2 - Y ^ 2) = L * ((X + Y) ^ 2 * (X - Y) ^ 2) by ring,
        show L * (4 * X ^ 2 * (X - Y) ^ 2) = (L * X ^ 2) * (4 * (X - Y) ^ 2) by ring]
    have h5 : (√δ * d) ^ 2 ≤ (2 * (X - Y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ.le]
      linarith [le_of_mul_le_mul_left h4 (by positivity : 0 < L * X ^ 2)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hδ)]
    nlinarith [sq_nonneg (√δ * d - 2 * (X - Y))]

end Cslib.Circuits.Arithmetic.Separation.Flag

end
