/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing

/-!
# Gain bounds over a box of parameters, by first-order dominance on cells

A transfer function whose numerator and denominator are polynomials in `s` and in `m` component
values (resistances, capacitances) is certified against a bound `γ |Y (i ω)|² < |X (i ω)|²` for
**every** component vector of a box and every `ω` with `ω² ≥ u₀`, where `X` and `Y` are such
polynomials (for an attenuation relative to DC, `X = N (0, p) D (s, p)` and
`Y = D (0, p) N (s, p)`).
The method is first-order dominance: on a cell of the box, the margin `|X|² - γ |Y|²` at the
cell's anchor corner, plus the first-order terms along each coordinate with the higher-order
remainders charged against it, is certified positive, uniformly in `ω`. The anchor bound proves
positivity on the whole cell directly; no derivative sign is certified, unlike the monotonicity
reduction that #10449 (milestone 3) asks for.

## Representation

A `ParPoly` is a list of terms (`ParTerm`), each a monomial in the parameter variables (a list
of variable indices) and a coefficient list in `s`. Each variable is a box coordinate less a
fixed shift (`BoxVar`, `BoxSpec`); several variables may share a coordinate, so products such
as `N (0, p) D (s, p)` are again `ParPoly`s (`ParPoly.mul`).

## The bound on a cell

On a cell with anchor `a` and widths `w` (`Frame`), the variable values are `a + w τ` with
`0 ≤ τ ≤ 1`. Expanding each monomial (`firstCoefs`, `remCoefs`, `abs_prod_sub_first_le`) gives
`X = X₀ + ∑ τᵢ X₁ᵢ + R` with `|R| ≤ ∑ τᵢ Eᵢ`, `Eᵢ = ∑ₖ ρₖᵢ |cₖ (i ω)|`
(`norm_eval_sub_le`), each higher-order monomial being charged to its first variable. Then
(`dominance`)

  `|X|² - γ |Y|² ≥ |X₀|² - γ |Y₀|² + ∑ τᵢ Cᵢ`,

with `Cᵢ` the dominance coefficient (`domCoeff`): `2 Re (X₁ᵢ conj X₀)` less AM–GM and Cauchy–Schwarz
charges for the remainders. The remainders are bounded through the exact squared moduli
`|cₖ (i ω)|²` with weights (`sq_rem_le`), so every quantity is a polynomial in `u = ω²` with
rational coefficients (`coordPolys`, through `Cslib.LinearAlgebra.sqAbsImag` and
`Cslib.LinearAlgebra.mulConjParts`).

## The checks

On a band piece `[u₁, u₂]` (or `[u₁, ∞)`) each coordinate has a mode (`modes_pos`):
`Chᵢ + εᵢ C₀ ≥ 0` is checked, or `Chᵢ ≤ 0` is checked and `Chᵢ` is charged, or the a-priori bound
`Cᵢ ≥ -Mᵢ` is charged (`PieceCert.modeOk`, `PieceCert.contrib`, selected by `Mode.pick`; a
missing mode entry means the first). The combination is checked positive with the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign` (`pieceOk`,
`RealRoot.posOn`). A
`BoxTree` subdivides the box; every leaf carries pieces covering `[u₀, ∞)` (`cellCheck`,
`boxCheck`).

## Main results

* `Cslib.LinearAlgebra.BoxGain.boxCheck_sound`: an accepted `boxCheck` proves
  `γ |Y (i ω)|² < |X (i ω)|²` for all box coordinates in `[0, 1]` and all `ω² ≥ u₀`.
* `Cslib.LinearAlgebra.BoxGain.pieceOk_sound`: the same on one cell and one piece.
* `Cslib.LinearAlgebra.BoxGain.dominance`, `Cslib.LinearAlgebra.BoxGain.norm_eval_sub_le`: the
  first-order dominance inequality and the expansion bound behind it.

`CslibFrontier.Algorithms.LinearAlgebra.ParamGainCertificate` (`ParamTF.gainLeBox`) certifies a
gain bound for one parameter `κ`, by Bernstein expansion in `κ` over a two-dimensional `κ`/`u` box
(`Cslib.RealRoot.BoxTree`); this module handles `m` parameters, where a tensor Bernstein expansion
would grow exponentially in `m`, by first-order dominance on cells.
-/

public section

open Polynomial Complex Set

namespace Cslib.LinearAlgebra.BoxGain

/-! ### Products of perturbed factors -/

/-- The product of the values `a j` over a list of variables. -/
@[expose] def prodA (a : ℕ → ℚ) (L : List ℕ) : ℚ := (L.map a).prod

/-- For the product `∏ⱼ (a j + d j)` over a list `L`, the coefficient of each first-order term
`d j`: the pairs `(j, ∏_{l ≠ j} a l)`, one for each position of the list. -/
@[expose] def firstCoefs (a : ℕ → ℚ) : List ℕ → List (ℕ × ℚ)
  | [] => []
  | l :: L => (l, prodA a L) :: (firstCoefs a L).map fun x => (x.1, a l * x.2)

/-- The weights of the bound on the higher-order part of `∏ⱼ (a j + d j)` with `|d j| ≤ b j`:
for each position `k` of the list, the pair `(j, ∏_{l before k} a l · (∏_{l after k} (a l + b l) -
∏_{l after k} a l))` with `j` the variable at position `k`. Each higher-order monomial is charged
to the first variable of the list that it contains. -/
@[expose] def remCoefs (a b : ℕ → ℚ) : List ℕ → List (ℕ × ℚ)
  | [] => []
  | l :: L => (l, prodA (fun j => a j + b j) L - prodA a L) ::
      (remCoefs a b L).map fun x => (x.1, a l * x.2)

/-- The weighted sum `∑ f j · c` over pairs `(j, c)`. -/
@[expose] noncomputable def wsum (f : ℕ → ℝ) (l : List (ℕ × ℚ)) : ℝ :=
  (l.map fun x => f x.1 * (x.2 : ℝ)).sum

@[simp] private theorem wsum_nil (f : ℕ → ℝ) : wsum f [] = 0 := rfl

private theorem wsum_cons (f : ℕ → ℝ) (x : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    wsum f (x :: l) = f x.1 * x.2 + wsum f l := by
  simp [wsum]

private theorem wsum_scale (f : ℕ → ℝ) (c : ℚ) (l : List (ℕ × ℚ)) :
    wsum f (l.map fun x => (x.1, c * x.2)) = c * wsum f l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, wsum_cons, ih]
    push_cast
    ring

private theorem cast_prodA (a : ℕ → ℚ) (L : List ℕ) :
    ((prodA a L : ℚ) : ℝ) = (L.map fun j => (a j : ℝ)).prod := by
  simp [prodA, Rat.cast_list_prod, List.map_map, Function.comp_def]

private theorem prodA_mono {a b : ℕ → ℚ} {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hb : ∀ j ∈ L, 0 ≤ b j) :
    prodA a L ≤ prodA (fun j => a j + b j) L :=
  List.prod_map_le_prod_map₀ _ _ ha fun j hj => le_add_of_nonneg_right (hb j hj)

/-- The weights of `remCoefs` are nonnegative for nonnegative anchors and bounds. -/
private theorem remCoefs_nonneg {a b : ℕ → ℚ} {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hb : ∀ j ∈ L, 0 ≤ b j) : ∀ x ∈ remCoefs a b L, 0 ≤ x.2 := by
  induction L with
  | nil => simp [remCoefs]
  | cons l L ih =>
    intro x hx
    simp only [remCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact sub_nonneg.2 (prodA_mono (fun j hj => ha j (by simp [hj]))
        (fun j hj => hb j (by simp [hj])))
    · exact mul_nonneg (ha l (by simp))
        (ih (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj])) y hy)

variable {a w : ℕ → ℚ} {τ : ℕ → ℝ}

/-- The zeroth-order bound: `|∏ (a + w τ) - ∏ a| ≤ ∏ (a + |w|) - ∏ a` for `a ≥ 0`,
`0 ≤ τ ≤ 1`. -/
private theorem abs_prod_sub_le {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hτ : ∀ j ∈ L, 0 ≤ τ j ∧ τ j ≤ 1) :
    |(L.map fun j => (a j : ℝ) + w j * τ j).prod - (L.map fun j => (a j : ℝ)).prod| ≤
      (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - (L.map fun j => (a j : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons]
    set P := (L.map fun j => (a j : ℝ) + w j * τ j).prod
    set Q := (L.map fun j => (a j : ℝ)).prod
    set B := (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod
    have hPQ := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hτ j (by simp [hj]))
    have hQ : 0 ≤ Q := List.prod_nonneg fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact_mod_cast ha j (by simp [hj])
    have hP : |P| ≤ B := by
      have := abs_sub_abs_le_abs_sub P Q
      rw [abs_of_nonneg hQ] at this
      linarith
    have hal : (0 : ℝ) ≤ a l := by exact_mod_cast ha l (by simp)
    obtain ⟨ht0, ht1⟩ := hτ l (by simp)
    have key : ((a l : ℝ) + w l * τ l) * P - a l * Q = a l * (P - Q) + w l * τ l * P := by ring
    rw [key]
    calc |(a l : ℝ) * (P - Q) + w l * τ l * P|
        ≤ |(a l : ℝ) * (P - Q)| + |(w l : ℝ) * τ l * P| := abs_add_le _ _
      _ = a l * |P - Q| + |(w l : ℝ)| * τ l * |P| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hal, abs_of_nonneg ht0]
      _ ≤ a l * (B - Q) + |(w l : ℝ)| * 1 * B := by
          gcongr
      _ = ((a l : ℝ) + |(w l : ℝ)|) * B - a l * Q := by ring

/-- **First-order expansion of a product.** For `a ≥ 0` and `0 ≤ τ ≤ 1`,
`∏ (a + w τ) - ∏ a - ∑ⱼ w j τ j ∏_{l ≠ j} a l` is bounded by `∑ⱼ |w j| τ j ρ j` with the weights
`ρ` of `remCoefs`. -/
theorem abs_prod_sub_first_le {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hτ : ∀ j ∈ L, 0 ≤ τ j ∧ τ j ≤ 1) :
    |(L.map fun j => (a j : ℝ) + w j * τ j).prod - (L.map fun j => (a j : ℝ)).prod -
        wsum (fun j => w j * τ j) (firstCoefs a L)| ≤
      wsum (fun j => |(w j : ℝ)| * τ j) (remCoefs a (fun j => |w j|) L) := by
  induction L with
  | nil => simp [firstCoefs, remCoefs]
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, firstCoefs, remCoefs, wsum_cons, wsum_scale]
    set P := (L.map fun j => (a j : ℝ) + w j * τ j).prod
    set Q := (L.map fun j => (a j : ℝ)).prod
    set S1 := wsum (fun j => w j * τ j) (firstCoefs a L)
    set S2 := wsum (fun j => |(w j : ℝ)| * τ j) (remCoefs a (fun j => |w j|) L)
    have h1 := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hτ j (by simp [hj]))
    have h0 := abs_prod_sub_le (w := w) (τ := τ) (L := L) (fun j hj => ha j (by simp [hj]))
      (fun j hj => hτ j (by simp [hj]))
    have hal : (0 : ℝ) ≤ a l := by exact_mod_cast ha l (by simp)
    obtain ⟨ht0, ht1⟩ := hτ l (by simp)
    have hQ : ((prodA a L : ℚ) : ℝ) = Q := cast_prodA a L
    have hB : ((prodA (fun j => a j + |w j|) L : ℚ) : ℝ) =
        (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod := by
      rw [cast_prodA]; push_cast; rfl
    push_cast
    rw [hQ, hB]
    have key : ((a l : ℝ) + w l * τ l) * P - a l * Q - (w l * τ l * Q + a l * S1) =
        a l * (P - Q - S1) + w l * τ l * (P - Q) := by ring
    rw [key]
    calc |(a l : ℝ) * (P - Q - S1) + w l * τ l * (P - Q)|
        ≤ |(a l : ℝ) * (P - Q - S1)| + |(w l : ℝ) * τ l * (P - Q)| := abs_add_le _ _
      _ = a l * |P - Q - S1| + |(w l : ℝ)| * τ l * |P - Q| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hal, abs_of_nonneg ht0]
      _ ≤ a l * S2 + |(w l : ℝ)| * τ l *
            ((L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - Q) := by
          gcongr
      _ = |(w l : ℝ)| * τ l * ((L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - Q) +
            a l * S2 := by ring


/-! ### Polynomials in `s` with parameter monomials -/

/-- A term of a `ParPoly`: a monomial in the parameter variables times a polynomial in `s`. -/
structure ParTerm where
  /-- The variables of the monomial, as indices (repetitions allowed). -/
  vars : List ℕ
  /-- The coefficient list of the polynomial in `s`, constant coefficient first. -/
  coeffs : List ℚ

/-- A polynomial in `s` whose coefficients are polynomials in parameter variables, as a list of
terms (`ParTerm`). -/
abbrev ParPoly := List ParTerm

/-- The value of a `ParPoly` at the variable values `p` and the complex point `z`. -/
@[expose] noncomputable def ParPoly.eval (P : ParPoly) (p : ℕ → ℝ) (z : ℂ) : ℂ :=
  (P.map fun t => aeval z (ofCoeffList t.coeffs) * (((t.vars.map p).prod : ℝ) : ℂ)).sum

/-- The product of two `ParPoly`s, term by term; the monomials are concatenated (the variables
of a monomial need not be sorted). -/
@[expose] def ParPoly.mul (P Q : ParPoly) : ParPoly :=
  P.flatMap fun t => Q.map fun t' => ⟨t.vars ++ t'.vars, CoeffList.mul t.coeffs t'.coeffs⟩

/-- The value of a product of `ParPoly`s is the product of the values. -/
theorem ParPoly.eval_mul (P Q : ParPoly) (p : ℕ → ℝ) (z : ℂ) :
    (P.mul Q).eval p z = P.eval p z * Q.eval p z := by
  induction P with
  | nil => simp [ParPoly.mul, ParPoly.eval]
  | cons t P ih =>
    simp only [ParPoly.mul, ParPoly.eval, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t' _
    simp only [Function.comp, CoeffList.ofCoeffList_mul, map_mul]
    rw [List.map_append, List.prod_append]
    push_cast
    ring

/-- Anchors `a`, signed widths `w` and coordinates `nu` of the variables on a cell: variable `j`
takes the value `a j + w j τ (nu j)` for the cell coordinates `0 ≤ τ ≤ 1`. -/
structure Frame where
  /-- The anchor of each variable. -/
  a : ℕ → ℚ
  /-- The signed width of each variable. -/
  w : ℕ → ℚ
  /-- The coordinate of each variable. -/
  nu : ℕ → ℕ

/-- The value of each variable at the cell coordinates `τ`. -/
@[expose] noncomputable def Frame.val (F : Frame) (τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  F.a j + F.w j * τ (F.nu j)

/-- The sum of a list of coefficient lists. -/
@[expose] def lsum (l : List (List ℚ)) : List ℚ := l.foldr CoeffList.add []

/-- `lsum` represents the sum of the polynomials. -/
private theorem ofCoeffList_lsum (l : List (List ℚ)) :
    ofCoeffList (lsum l) = (l.map fun c => ofCoeffList c).sum := by
  induction l with
  | nil => simp [lsum]
  | cons c l ih => simp only [lsum, List.foldr_cons] at ih ⊢; simp [CoeffList.ofCoeffList_add, ih]

/-- The first-order coefficient of a monomial `t` in the coordinate `i`. -/
@[expose] def sigma1 (F : Frame) (t : List ℕ) (i : ℕ) : ℚ :=
  (((firstCoefs F.a t).filter fun x => F.nu x.1 == i).map fun x => F.w x.1 * x.2).sum

/-- The weight of a monomial `t` in the remainder bound of the coordinate `i`. -/
@[expose] def rho (F : Frame) (t : List ℕ) (i : ℕ) : ℚ :=
  (((remCoefs F.a (fun j => |F.w j|) t).filter fun x => F.nu x.1 == i).map
    fun x => |F.w x.1| * x.2).sum

/-- The value of a `ParPoly` at the anchor of a cell, as a coefficient list in `s`. -/
@[expose] def taylor0 (F : Frame) (P : ParPoly) : List ℚ :=
  lsum (P.map fun t => CoeffList.smul (prodA F.a t.vars) t.coeffs)

/-- The first-order coefficient of a `ParPoly` in the cell coordinate `i`. -/
@[expose] def taylor1 (F : Frame) (P : ParPoly) (i : ℕ) : List ℚ :=
  lsum (P.map fun t => CoeffList.smul (sigma1 F t.vars i) t.coeffs)

private theorem mem_firstCoefs_fst {a : ℕ → ℚ} {L : List ℕ} {x : ℕ × ℚ} (hx : x ∈ firstCoefs a L) :
    x.1 ∈ L := by
  induction L generalizing x with
  | nil => simp [firstCoefs] at hx
  | cons l L ih =>
    simp only [firstCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih (x := y) hy)

private theorem mem_remCoefs_fst {a b : ℕ → ℚ} {L : List ℕ} {x : ℕ × ℚ} (hx : x ∈ remCoefs a b L) :
    x.1 ∈ L := by
  induction L generalizing x with
  | nil => simp [remCoefs] at hx
  | cons l L ih =>
    simp only [remCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih (x := y) hy)

/-- Regrouping a weighted sum by coordinates. -/
private theorem wsum_regroup (nu : ℕ → ℕ) (m : ℕ) (τ : ℕ → ℝ) (v : ℕ → ℚ) (l : List (ℕ × ℚ))
    (hl : ∀ x ∈ l, nu x.1 < m) :
    wsum (fun j => v j * τ (nu j)) l = ∑ i ∈ Finset.range m,
      τ i * (((l.filter fun x => nu x.1 == i).map fun x => v x.1 * x.2).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [wsum_cons, ih fun y hy => hl y (by simp [hy])]
    have hx := hl x (by simp)
    have : ∀ i ∈ Finset.range m,
        τ i * ((((x :: l).filter fun y => nu y.1 == i).map fun y => v y.1 * y.2).sum : ℚ) =
          (if nu x.1 = i then τ i * ((v x.1 * x.2 : ℚ) : ℝ) else 0) +
            τ i * ((((l.filter fun y => nu y.1 == i).map fun y => v y.1 * y.2).sum : ℚ) : ℝ) := by
      intro i _
      by_cases h : nu x.1 = i
      · simp [h]; ring
      · simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_range, hx, ite_true]
    push_cast
    ring

/-- The value of a weighted sum of the coefficient lists of the terms of a `ParPoly` (the anchor
value `taylor0` and the first-order coefficients `taylor1`), one term at a time. -/
private theorem aeval_lsum_smul_cons (f : ParTerm → ℚ) (t : ParTerm) (P : ParPoly) (z : ℂ) :
    aeval z (ofCoeffList (lsum ((t :: P).map fun t => CoeffList.smul (f t) t.coeffs))) =
      aeval z (ofCoeffList t.coeffs) * (f t : ℂ) +
        aeval z (ofCoeffList (lsum (P.map fun t => CoeffList.smul (f t) t.coeffs))) := by
  simp only [lsum, List.map_cons, List.foldr_cons, CoeffList.ofCoeffList_add,
    CoeffList.ofCoeffList_smul, map_add, map_mul, aeval_C, eq_ratCast]
  ring

/-- **The first-order expansion of a `ParPoly` on a cell.** At cell coordinates `0 ≤ τ ≤ 1`, the
value differs from the anchor value plus the first-order terms by at most
`∑ᵢ τ i ∑ₖ ρ k i ‖cₖ z‖`, where `cₖ` is the coefficient of the `k`-th term. -/
theorem norm_eval_sub_le (F : Frame) (P : ParPoly) (m : ℕ)
    (hnu : ∀ t ∈ P, ∀ j ∈ t.vars, F.nu j < m) (ha : ∀ t ∈ P, ∀ j ∈ t.vars, 0 ≤ F.a j)
    {τ : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (z : ℂ) :
    ‖P.eval (F.val τ) z - aeval z (ofCoeffList (taylor0 F P)) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F P i))‖ ≤
      ∑ i ∈ Finset.range m, τ i *
        (P.map fun t => (rho F t.vars i : ℝ) * ‖aeval z (ofCoeffList t.coeffs)‖).sum := by
  induction P with
  | nil => simp [ParPoly.eval, taylor0, taylor1, lsum]
  | cons t P ih =>
    have ih' := ih (fun t' ht j hj => hnu t' (by simp [ht]) j hj)
      (fun t' ht j hj => ha t' (by simp [ht]) j hj)
    set c := aeval z (ofCoeffList t.coeffs)
    have hfirst := wsum_regroup F.nu m τ F.w (firstCoefs F.a t.vars)
      (fun x hx => hnu t (by simp) x.1 (mem_firstCoefs_fst hx))
    have hrem := wsum_regroup F.nu m τ (fun j => |F.w j|) (remCoefs F.a (fun j => |F.w j|) t.vars)
      (fun x hx => hnu t (by simp) x.1 (mem_remCoefs_fst hx))
    have hb := abs_prod_sub_first_le (a := F.a) (w := F.w) (τ := fun j => τ (F.nu j)) (L := t.vars)
      (fun j hj => ha t (by simp) j hj) (fun j _ => hτ _)
    simp only [Rat.cast_abs] at hrem hb
    rw [hfirst] at hb
    rw [hrem] at hb
    have hv : F.val τ = fun j => (F.a j : ℝ) + F.w j * τ (F.nu j) := rfl
    have hc : ((prodA F.a t.vars : ℚ) : ℂ) = ((((prodA F.a t.vars : ℚ)) : ℝ) : ℂ) :=
      (Complex.ofReal_ratCast _).symm
    have hhead : ‖c * (((t.vars.map (F.val τ)).prod : ℝ) : ℂ) -
        c * ((prodA F.a t.vars : ℚ) : ℂ) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.vars i : ℚ) : ℂ))‖ ≤
        ‖c‖ * ∑ i ∈ Finset.range m, τ i * (rho F t.vars i : ℝ) := by
      have e : c * (((t.vars.map (F.val τ)).prod : ℝ) : ℂ) - c * ((prodA F.a t.vars : ℚ) : ℂ) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.vars i : ℚ) : ℂ)) =
          c * (((((t.vars.map (F.val τ)).prod - (t.vars.map fun j => (F.a j : ℝ)).prod -
            ∑ i ∈ Finset.range m, τ i * (sigma1 F t.vars i : ℝ)) : ℝ)) : ℂ) := by
        rw [hc, cast_prodA]
        push_cast
        sum_ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      rw [hv]
      simpa [sigma1, rho] using hb
    have e0 : ParPoly.eval (t :: P) (F.val τ) z =
        c * (((t.vars.map (F.val τ)).prod : ℝ) : ℂ) + ParPoly.eval P (F.val τ) z := by
      simp [ParPoly.eval, c]
    have e1 : aeval z (ofCoeffList (taylor0 F (t :: P))) =
        c * ((prodA F.a t.vars : ℚ) : ℂ) + aeval z (ofCoeffList (taylor0 F P)) :=
      aeval_lsum_smul_cons (fun t => prodA F.a t.vars) t P z
    have e2 : ∀ i, aeval z (ofCoeffList (taylor1 F (t :: P) i)) =
        c * ((sigma1 F t.vars i : ℚ) : ℂ) + aeval z (ofCoeffList (taylor1 F P i)) :=
      fun i => aeval_lsum_smul_cons (fun t => sigma1 F t.vars i) t P z
    have hsplit : ParPoly.eval (t :: P) (F.val τ) z - aeval z (ofCoeffList (taylor0 F (t :: P))) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F (t :: P) i)) =
        (c * (((t.vars.map (F.val τ)).prod : ℝ) : ℂ) - c * ((prodA F.a t.vars : ℚ) : ℂ) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.vars i : ℚ) : ℂ))) +
        (ParPoly.eval P (F.val τ) z - aeval z (ofCoeffList (taylor0 F P)) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F P i))) := by
      sum_ring [e0, e1, e2]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range m, τ i *
        ((t :: P).map fun t => (rho F t.vars i : ℝ) * ‖aeval z (ofCoeffList t.coeffs)‖).sum =
        ‖c‖ * ∑ i ∈ Finset.range m, τ i * (rho F t.vars i : ℝ) +
        ∑ i ∈ Finset.range m, τ i *
          (P.map fun t => (rho F t.vars i : ℝ) * ‖aeval z (ofCoeffList t.coeffs)‖).sum := by
      sum_ring [List.map_cons, List.sum_cons]
    rw [hsum]
    exact add_le_add hhead ih'


/-! ### Cauchy–Schwarz with weights, and first-order dominance -/

private theorem cs_step {r w c S A B : ℝ} (hr : 0 ≤ r) (hw : 0 < w) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : S ^ 2 ≤ A * B) :
    (r * c + S) ^ 2 ≤ (r * w + A) * (r * c ^ 2 / w + B) := by
  have hq : w * B * (A * c ^ 2 / w) = A * B * c ^ 2 := by field_simp
  have h1 : (2 * S * c) ^ 2 ≤ (w * B + A * c ^ 2 / w) ^ 2 := by
    nlinarith [sq_nonneg (w * B - A * c ^ 2 / w), sq_nonneg c]
  have h2 : 2 * S * c ≤ w * B + A * c ^ 2 / w :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have e : (r * w + A) * (r * c ^ 2 / w + B) =
      r ^ 2 * c ^ 2 + r * (w * B + A * c ^ 2 / w) + A * B := by field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

/-- The first-order dominance coefficient of the coordinate `i`. -/
@[expose] noncomputable def domCoeff (X0 Y0 X1 Y1 : ℂ) (EX EY lam mu Fq : ℝ) (γ : ℝ) : ℝ :=
  2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 - EX ^ 2 / lam -
    γ * (2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu + Fq)

/-- `|A + B|² = |A|² + |B|² + 2 Re (B conj A)`. -/
private theorem normSq_add_conj (A B : ℂ) :
    normSq (A + B) = normSq A + normSq B + 2 * (B * (starRingEnd ℂ) A).re := by
  rw [normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real part of `(∑ τ i V i) conj A` is `∑ τ i Re (V i conj A)`. -/
private theorem re_sum_mul_conj (s : Finset ℕ) (τ : ℕ → ℝ) (V : ℕ → ℂ) (A : ℂ) :
    ((∑ i ∈ s, (τ i : ℂ) * V i) * (starRingEnd ℂ) A).re =
      ∑ i ∈ s, τ i * (V i * (starRingEnd ℂ) A).re := by
  simp only [Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_assoc, Complex.re_ofReal_mul]

/-- `|Re (R conj A)| ≤ |A| b` when `|R| ≤ b`. -/
private theorem abs_re_mul_conj_le {R A : ℂ} {b : ℝ} (h : ‖R‖ ≤ b) :
    |(R * (starRingEnd ℂ) A).re| ≤ ‖A‖ * b := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Weighted AM–GM for a cross term: `|2 Re (B conj A)| ≤ κ |A|² + |B|² / κ`. -/
private theorem abs_two_re_mul_conj_le (A B : ℂ) {k : ℝ} (hk : 0 < k) :
    |2 * (B * (starRingEnd ℂ) A).re| ≤ k * normSq A + 1 / k * normSq B := by
  have h1 := abs_re_mul_conj_le (R := B) (A := A) le_rfl
  have h2 := two_mul_le_add_mul_sq (a := ‖A‖) (b := ‖B‖) hk
  rw [inv_mul_eq_div] at h2
  rw [abs_mul, abs_two, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, one_div_mul_eq_div]
  linarith

/-- Weighted AM–GM, summed: `2 |A| ∑ τ E ≤ ∑ τ (λ |A|² + E² / λ)`. -/
private theorem two_mul_sum_le (s : Finset ℕ) {τ E lam : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hlam : ∀ i ∈ s, 0 < lam i) (A : ℂ) :
    2 * ‖A‖ * ∑ i ∈ s, τ i * E i ≤ ∑ i ∈ s, τ i * (lam i * normSq A + E i ^ 2 / lam i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i hi
  have := two_mul_le_add_mul_sq (a := ‖A‖) (b := E i) (hlam i hi)
  rw [inv_mul_eq_div] at this
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [hτ i]

/-- **First-order dominance.** If `X` is within `∑ τ EX` of its first-order expansion
`X0 + ∑ τ X1` and `Y` within `∑ τ EY` of `Y0 + ∑ τ Y1`, then for `0 ≤ τ ≤ 1`,
`|X|² - γ |Y|²` is at least `|X0|² - γ |Y0|² + ∑ τ i Cᵢ` with the coefficients `domCoeff`, the
square of the first-order part of `Y` being charged through the weights `β`. -/
theorem dominance (m : ℕ) {X X0 Y Y0 : ℂ} {X1 Y1 : ℕ → ℂ} {τ EX EY lam mu beta : ℕ → ℝ}
    {γ : ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hγ : 0 ≤ γ)
    (hX : ‖X - X0 - ∑ i ∈ Finset.range m, (τ i : ℂ) * X1 i‖ ≤
      ∑ i ∈ Finset.range m, τ i * EX i)
    (hY : ‖Y - Y0 - ∑ i ∈ Finset.range m, (τ i : ℂ) * Y1 i‖ ≤
      ∑ i ∈ Finset.range m, τ i * EY i)
    (hlam : ∀ i < m, 0 < lam i) (hmu : ∀ i < m, 0 < mu i) (hbeta : ∀ i < m, 0 < beta i) :
    normSq X0 - γ * normSq Y0 + ∑ i ∈ Finset.range m, τ i * domCoeff X0 Y0 (X1 i) (Y1 i)
      (EX i) (EY i) (lam i) (mu i)
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ Finset.range m, beta j) / beta i) γ ≤
      normSq X - γ * normSq Y := by
  set s := Finset.range m
  set LX := ∑ i ∈ s, (τ i : ℂ) * X1 i
  set LY := ∑ i ∈ s, (τ i : ℂ) * Y1 i
  set RX := X - X0 - LX
  set RY := Y - Y0 - LY
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => (hτ i).1
  have hXexp : normSq X =
      normSq X0 + normSq (LX + RX) + 2 * ((LX + RX) * (starRingEnd ℂ) X0).re := by
    rw [← normSq_add_conj]; congr 1; simp [RX]
  have hYexp : normSq Y =
      normSq Y0 + normSq (LY + RY) + 2 * ((LY + RY) * (starRingEnd ℂ) Y0).re := by
    rw [← normSq_add_conj]; congr 1; simp [RY]
  have hReLX : (LX * (starRingEnd ℂ) X0).re = ∑ i ∈ s, τ i * (X1 i * (starRingEnd ℂ) X0).re :=
    re_sum_mul_conj s τ X1 X0
  have hReLY : (LY * (starRingEnd ℂ) Y0).re = ∑ i ∈ s, τ i * (Y1 i * (starRingEnd ℂ) Y0).re :=
    re_sum_mul_conj s τ Y1 Y0
  have hReRX : |(RX * (starRingEnd ℂ) X0).re| ≤ ‖X0‖ * ∑ i ∈ s, τ i * EX i :=
    abs_re_mul_conj_le hX
  have hReRY : |(RY * (starRingEnd ℂ) Y0).re| ≤ ‖Y0‖ * ∑ i ∈ s, τ i * EY i :=
    abs_re_mul_conj_le hY
  have hamX := two_mul_sum_le s (E := EX) hτ0 (fun i hi => hlam i (Finset.mem_range.1 hi)) X0
  have hamY := two_mul_sum_le s (E := EY) hτ0 (fun i hi => hmu i (Finset.mem_range.1 hi)) Y0
  -- the square of the first-order part of `Y`, by Cauchy–Schwarz with the weights `β`
  have hnLY : ‖LY + RY‖ ≤ ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) := by
    calc ‖LY + RY‖ ≤ ‖LY‖ + ‖RY‖ := norm_add_le _ _
      _ ≤ ∑ i ∈ s, τ i * ‖Y1 i‖ + ∑ i ∈ s, τ i * EY i := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro i _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hτ0 i)]
      _ = _ := by rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have hB0 : 0 ≤ ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := Finset.sum_nonneg fun i hi => by
    have := hτ0 i; have := hbeta i (Finset.mem_range.1 hi); positivity
  have hcs : (∑ i ∈ s, τ i * (‖Y1 i‖ + EY i)) ^ 2 ≤
      (∑ i ∈ s, τ i * beta i) * ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hτ0 i) (hbeta i (Finset.mem_range.1 hi)).le)
      (fun i hi => by have := hτ0 i; have := hbeta i (Finset.mem_range.1 hi); positivity)
      fun i hi => le_of_eq (by have := (hbeta i (Finset.mem_range.1 hi)).ne'; field_simp)
  have hβ : ∑ i ∈ s, τ i * beta i ≤ ∑ j ∈ s, beta j :=
    Finset.sum_le_sum fun i hi => by nlinarith [hτ i, hbeta i (Finset.mem_range.1 hi)]
  have hq : normSq (LY + RY) ≤ ∑ i ∈ s, τ i *
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i) := by
    rw [Complex.normSq_eq_norm_sq]
    calc ‖LY + RY‖ ^ 2 ≤ (∑ i ∈ s, τ i * (‖Y1 i‖ + EY i)) ^ 2 := by gcongr
      _ ≤ (∑ i ∈ s, τ i * beta i) * ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := hcs
      _ ≤ (∑ j ∈ s, beta j) * ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := by gcongr
      _ = _ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
          have := hbeta i (Finset.mem_range.1 hi)
          field_simp
  -- assemble
  have hsumC : ∑ i ∈ s, τ i * domCoeff X0 Y0 (X1 i) (Y1 i) (EX i) (EY i) (lam i) (mu i)
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i) γ =
      2 * ∑ i ∈ s, τ i * (X1 i * (starRingEnd ℂ) X0).re -
        ∑ i ∈ s, τ i * (lam i * normSq X0 + EX i ^ 2 / lam i) -
        γ * (2 * ∑ i ∈ s, τ i * (Y1 i * (starRingEnd ℂ) Y0).re +
          ∑ i ∈ s, τ i * (mu i * normSq Y0 + EY i ^ 2 / mu i) +
          ∑ i ∈ s, τ i * ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i)) := by
    sum_ring [domCoeff]
  rw [hsumC, hXexp, hYexp, add_mul, add_mul, Complex.add_re, Complex.add_re, hReLX, hReLY]
  have hnX : 0 ≤ normSq (LX + RX) := normSq_nonneg _
  nlinarith [(abs_le.1 hReRX).1, (abs_le.1 hReRY).2, hamX, hamY, hq, hγ, norm_nonneg X0,
    norm_nonneg Y0]

/-! ### Modes of the coordinates -/

/-- How a coordinate is handled on a band piece (`modes_pos`). -/
inductive Mode where
  /-- The lower bound `Ch i ≥ -ε i C₀` is checked. -/
  | lowerBound
  /-- `Ch i ≤ 0` is checked, and `Ch i` is charged. -/
  | nonpos
  /-- The a-priori bound `C i ≥ -M i` is charged. -/
  | apriori
  deriving DecidableEq

/-- The alternative of a mode: `lb` for `lowerBound`, `np` for `nonpos` and `ap` for `apriori`.
The checker (`pieceOk`) and `modes_pos` select their per-mode conditions and contributions
through it. -/
@[expose] def Mode.pick {α : Sort*} (md : Mode) (lb np ap : α) : α :=
  match md with
  | .lowerBound => lb
  | .nonpos => np
  | .apriori => ap

/-- **Combining the coordinates.** Each coordinate `i < m` has a mode: `lowerBound` (a lower
bound `Ch i ≥ -ε i C₀` is checked), `nonpos` (`Ch i ≤ 0` is checked) or `apriori` (the a-priori
bound `C i ≥ -M i` is used). If the combination
`T = (1 - ∑ ε) C₀ + ∑_{nonpos} Ch - ∑_{apriori} M` is
positive and `∑ ε < 1`, then `C₀ + ∑ τ i C i > 0` for all `0 ≤ τ ≤ 1`. -/
theorem modes_pos (m : ℕ) {τ C Ch M eps : ℕ → ℝ} {mode : ℕ → Mode} {C0 : ℝ}
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hCh : ∀ i < m, Ch i ≤ C i) (hM : ∀ i < m, -M i ≤ C i)
    (hM0 : ∀ i < m, 0 ≤ M i) (heps : ∀ i < m, 0 ≤ eps i)
    (hmode : ∀ i < m, (mode i).pick (0 ≤ Ch i + eps i * C0) (Ch i ≤ 0) True)
    (hE : ∑ i ∈ Finset.range m, (mode i).pick (eps i) 0 0 < 1)
    (hT : 0 < C0 + ∑ i ∈ Finset.range m, (mode i).pick (-(eps i * C0)) (Ch i) (-M i)) :
    0 < C0 + ∑ i ∈ Finset.range m, τ i * C i := by
  have hC0 : 0 < C0 := by
    have hle : ∑ i ∈ Finset.range m, (mode i).pick (-(eps i * C0)) (Ch i) (-M i) ≤
        -((∑ i ∈ Finset.range m, (mode i).pick (eps i) 0 0) * C0) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_range.1 hi
      have h := hmode i hi'
      cases hmd : mode i <;> simp only [hmd, Mode.pick] at h ⊢
      · rfl
      · simpa using h
      · simpa using hM0 i hi'
    nlinarith
  calc 0 < C0 + ∑ i ∈ Finset.range m, (mode i).pick (-(eps i * C0)) (Ch i) (-M i) := hT
    _ ≤ C0 + ∑ i ∈ Finset.range m, τ i * C i := by
      gcongr with i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨h0τ, h1τ⟩ := hτ i
      have a1 : τ i * Ch i ≤ τ i * C i := mul_le_mul_of_nonneg_left (hCh i hi') h0τ
      have h := hmode i hi'
      cases hmd : mode i <;> simp only [hmd, Mode.pick] at h ⊢
      · have a2 : 0 ≤ τ i * (Ch i + eps i * C0) := mul_nonneg h0τ h
        have a3 : 0 ≤ (1 - τ i) * (eps i * C0) :=
          mul_nonneg (by linarith) (mul_nonneg (heps i hi') hC0.le)
        nlinarith
      · have a2 : 0 ≤ (1 - τ i) * (-Ch i) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have a1 : τ i * (-M i) ≤ τ i * C i := mul_le_mul_of_nonneg_left (hM i hi') h0τ
        have a2 : 0 ≤ (1 - τ i) * M i := mul_nonneg (by linarith) (hM0 i hi')
        nlinarith

/-! ### Values of coefficient lists -/

/-- The real value at `x` of the polynomial with rational coefficient list `l`. -/
@[expose] noncomputable def ev (l : List ℚ) (x : ℝ) : ℝ := aeval x (ofCoeffList l)

/-- `ev` of a sum of coefficient lists. -/
@[simp] private theorem ev_add (p q : List ℚ) (x : ℝ) :
    ev (CoeffList.add p q) x = ev p x + ev q x := by
  simp [ev, CoeffList.ofCoeffList_add]

/-- `ev` of a scaled coefficient list. -/
@[simp] private theorem ev_smul (c : ℚ) (p : List ℚ) (x : ℝ) :
    ev (CoeffList.smul c p) x = c * ev p x := by
  simp [ev, CoeffList.ofCoeffList_smul]

/-- `ev` of the empty list. -/
@[simp] private theorem ev_nil (x : ℝ) : ev [] x = 0 := by simp [ev]

/-- `ev` as the evaluation of the mapped real polynomial. -/
private theorem ev_eq_eval_map (l : List ℚ) (x : ℝ) :
    ev l x = ((ofCoeffList l).map (algebraMap ℚ ℝ)).eval x := by
  rw [ev, eval_map_algebraMap]

/-- `Re (f (i ω) conj (g (i ω)))` is `ev (mulConjParts f g).1 (ω²)`. -/
private theorem re_mul_conj_eq_ev (f g : List ℚ) (ω : ℝ) :
    (aeval ((ω : ℂ) * I) (ofCoeffList f) *
      (starRingEnd ℂ) (aeval ((ω : ℂ) * I) (ofCoeffList g))).re =
      ev (mulConjParts f g).1 (ω ^ 2) := by
  rw [aeval_mul_conj]
  simp [ev]

/-- `ev` of `lsum`. -/
private theorem ev_lsum (l : List (List ℚ)) (x : ℝ) :
    ev (lsum l) x = (l.map fun c => ev c x).sum := by
  simp only [ev, ofCoeffList_lsum, map_list_sum, List.map_map, Function.comp_def]

/-! ### Remainder weights, shared across the coordinates -/

/-- The remainder weights of a monomial for all coordinates `< m`, computing `remCoefs` once. -/
@[expose] def rhoRow (F : Frame) (t : List ℕ) (m : ℕ) : List ℚ :=
  let rc := remCoefs F.a (fun j => |F.w j|) t
  (List.range m).map fun i =>
    ((rc.filter fun x => F.nu x.1 == i).map fun x => |F.w x.1| * x.2).sum

/-- The entries of `rhoRow` are the weights `rho`. -/
private theorem rhoRow_getD (F : Frame) (t : List ℕ) {m i : ℕ} (hi : i < m) :
    (rhoRow F t m).getD i 0 = rho F t i := by
  simp [rhoRow, rho, List.getD_eq_getElem?_getD, hi]

/-- The first-order coefficients of a monomial for all coordinates `< m`. -/
@[expose] def sigRow (F : Frame) (t : List ℕ) (m : ℕ) : List ℚ :=
  let fc := firstCoefs F.a t
  (List.range m).map fun i => ((fc.filter fun x => F.nu x.1 == i).map fun x => F.w x.1 * x.2).sum

/-- The entries of `sigRow` are the coefficients `sigma1`. -/
private theorem sigRow_getD (F : Frame) (t : List ℕ) {m i : ℕ} (hi : i < m) :
    (sigRow F t m).getD i 0 = sigma1 F t i := by
  simp [sigRow, sigma1, List.getD_eq_getElem?_getD, hi]

/-- The row of a term `c` in the per-term table of a cell. -/
structure TermRow where
  /-- The squared modulus `|c (i ω)|²` of the term on the imaginary axis, in `u = ω²`. -/
  normSq : List ℚ
  /-- The remainder weights `ρ` of the term, one per coordinate. -/
  rho : List ℚ

/-- The per-term table of a cell: the squared modulus of each term's coefficient list on the
imaginary axis and its remainder weights. -/
@[expose] def termTable (F : Frame) (P : ParPoly) (m : ℕ) : List TermRow :=
  P.map fun t => ⟨sqAbsImag t.coeffs, rhoRow F t.vars m⟩

/-- The first-order coefficient lists of all coordinates `< m`, sharing `firstCoefs`. -/
@[expose] def taylor1s (F : Frame) (P : ParPoly) (m : ℕ) : List (List ℚ) :=
  let S := P.map fun t => (sigRow F t.vars m, t.coeffs)
  (List.range m).map fun i => lsum (S.map fun x => CoeffList.smul (x.1.getD i 0) x.2)

/-- The entries of `taylor1s` are the first-order coefficients `taylor1`. -/
private theorem taylor1s_getD (F : Frame) (P : ParPoly) {m i : ℕ} (hi : i < m) :
    (taylor1s F P m).getD i [] = taylor1 F P i := by
  simp only [taylor1s, taylor1, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  change CoeffList.smul ((sigRow F t.vars m)[i]?.getD 0) t.coeffs = _
  rw [← List.getD_eq_getElem?_getD, sigRow_getD F t.vars hi]

/-- The Cauchy–Schwarz weight sum `∑ ρ w` of the coordinate `i`, for weights `w`. -/
@[expose] def abA (i : ℕ) : List TermRow → List ℚ → ℚ
  | ⟨_, r⟩ :: l, wk :: ws => r.getD i 0 * wk + abA i l ws
  | _, _ => 0

/-- The Cauchy–Schwarz polynomial `∑ (ρ / w) |c|²` of the coordinate `i`, for weights `w`. -/
@[expose] def abB (i : ℕ) : List TermRow → List ℚ → List ℚ
  | ⟨q, r⟩ :: l, wk :: ws =>
    CoeffList.add (CoeffList.smul (r.getD i 0 / wk) q) (abB i l ws)
  | _, _ => []

/-- The Cauchy–Schwarz pair `(∑ ρ w, ∑ (ρ / w) |c|²)` of the coordinate `i`, for weights `w`. -/
@[expose] def abSum (i : ℕ) (l : List TermRow) (w : List ℚ) : ℚ × List ℚ :=
  (abA i l w, abB i l w)

/-- The remainder weights are nonnegative for nonnegative anchors. -/
private theorem rho_nonneg (F : Frame) {t : List ℕ} (ha : ∀ j ∈ t, 0 ≤ F.a j) (i : ℕ) :
    0 ≤ rho F t i := by
  unfold rho
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hx' := (List.mem_filter.1 hx).1
  exact mul_nonneg (abs_nonneg _)
    (remCoefs_nonneg ha (fun j _ => abs_nonneg _) x hx')

/-- **The Cauchy–Schwarz bound on the remainder.** -/
private theorem sq_rem_le (F : Frame) (P : ParPoly) (m : ℕ) {i : ℕ} (hi : i < m) :
    ∀ (w : List ℚ), w.length = P.length → (∀ x ∈ w, 0 < x) →
      (∀ t ∈ P, ∀ j ∈ t.vars, 0 ≤ F.a j) → ∀ ω : ℝ,
      0 ≤ (P.map fun t => (rho F t.vars i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖).sum ∧
      0 ≤ ((abSum i (termTable F P m) w).1 : ℝ) ∧
      0 ≤ ev (abSum i (termTable F P m) w).2 (ω ^ 2) ∧
      (P.map fun t => (rho F t.vars i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖).sum ^ 2 ≤
        (abSum i (termTable F P m) w).1 * ev (abSum i (termTable F P m) w).2 (ω ^ 2) := by
  induction P with
  | nil => intro w _ _ _ ω; cases w <;> simp [abSum, abA, abB, termTable]
  | cons t P ih =>
    intro w hw hpos ha ω
    cases w with
    | nil => simp at hw
    | cons wk ws =>
      simp only [List.length_cons, add_left_inj] at hw
      obtain ⟨hS, hA, hB, hle⟩ := ih ws hw (fun x hx => hpos x (by simp [hx]))
        (fun t' ht j hj => ha t' (by simp [ht]) j hj) ω
      have hwk : (0 : ℝ) < wk := by exact_mod_cast hpos wk (by simp)
      have hr : (0 : ℝ) ≤ rho F t.vars i := by
        exact_mod_cast rho_nonneg F (fun j hj => ha t (by simp) j hj) i
      have hrow : (rhoRow F t.vars m).getD i 0 = rho F t.vars i := rhoRow_getD F t.vars hi
      have hc : normSq (aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)) =
          ev (sqAbsImag t.coeffs) (ω ^ 2) := normSq_aeval t.coeffs ω
      rw [Complex.normSq_eq_norm_sq] at hc
      have eS : ((t :: P).map fun t => (rho F t.vars i : ℝ) *
          ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖).sum =
          (rho F t.vars i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖ +
          (P.map fun t => (rho F t.vars i : ℝ) *
            ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖).sum := by
        simp
      have eA : ((abSum i (termTable F (t :: P) m) (wk :: ws)).1 : ℝ) =
          (rho F t.vars i : ℝ) * wk + (abSum i (termTable F P m) ws).1 := by
        simp only [termTable, List.map_cons, abSum, abA, hrow]
        push_cast; ring
      have eB : ev (abSum i (termTable F (t :: P) m) (wk :: ws)).2 (ω ^ 2) =
          (rho F t.vars i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖ ^ 2 / wk +
          ev (abSum i (termTable F P m) ws).2 (ω ^ 2) := by
        simp only [termTable, List.map_cons, abSum, abB, hrow, ev_add, ev_smul]
        rw [← hc]
        push_cast; ring
      rw [eS, eA, eB]
      refine ⟨add_nonneg (mul_nonneg hr (norm_nonneg _)) hS, add_nonneg (mul_nonneg hr hwk.le) hA,
        add_nonneg (div_nonneg (mul_nonneg hr (sq_nonneg _)) hwk.le) hB, ?_⟩
      exact cs_step hr hwk (norm_nonneg _) hS hA hB hle

/-! ### The check on a cell and a band piece -/

/-- The certificate of a band piece `[lo, hi]` (or `[lo, ∞)`) of `u = ω²` on a cell: the index
of the Cauchy–Schwarz weights, the parameters `λ`, `μ`, `β`, `κ`, `κ'` of the bounds and the mode
(`Mode`) and slack `ε` of each coordinate. -/
structure PieceCert where
  /-- The lower end of the piece, in `u = ω²`. -/
  lo : ℚ
  /-- The upper end, or `none` for `∞`. -/
  hi : Option ℚ
  /-- The index of the weight lists. -/
  ref : ℕ
  /-- The AM–GM parameters of the remainder of `X`. -/
  lam : List ℚ
  /-- The AM–GM parameters of the remainder of `Y`. -/
  mu : List ℚ
  /-- The Cauchy–Schwarz weights of the square of the first-order part of `Y`. -/
  beta : List ℚ
  /-- The AM–GM parameters of the a-priori bound, for `X`. -/
  kap : List ℚ
  /-- The AM–GM parameters of the a-priori bound, for `Y`. -/
  kapY : List ℚ
  /-- The slack of each coordinate in mode `lowerBound`. -/
  eps : List ℚ
  /-- The mode of each coordinate; a missing entry means `lowerBound`. -/
  mode : List Mode

/-- The mode of the coordinate `i` of a piece. -/
@[expose] def PieceCert.modeAt (pc : PieceCert) (i : ℕ) : Mode := pc.mode.getD i .lowerBound

/-- The data of a cell computed once for all its pieces. -/
structure CellTables where
  /-- The anchor value of `X`. -/
  x0 : List ℚ
  /-- The first-order coefficients of `X`, one per coordinate. -/
  x1 : List (List ℚ)
  /-- The term table of `X`. -/
  tx : List TermRow
  /-- The anchor value of `Y`. -/
  y0 : List ℚ
  /-- The first-order coefficients of `Y`, one per coordinate. -/
  y1 : List (List ℚ)
  /-- The term table of `Y`. -/
  ty : List TermRow

/-- The tables of `X` and `Y` on the cell with frame `F`. -/
@[expose] def cellTables (F : Frame) (X Y : ParPoly) (m : ℕ) : CellTables where
  x0 := taylor0 F X
  x1 := taylor1s F X m
  tx := termTable F X m
  y0 := taylor0 F Y
  y1 := taylor1s F Y m
  ty := termTable F Y m

/-- The polynomial bound `Ch i` (first component) and the a-priori bound `M i` (second component)
of the coordinate `i` on a piece. -/
@[expose] def coordPolys (T : CellTables) (γ : ℚ) (wX wY : List ℚ) (pc : PieceCert) (bs : ℚ)
    (i : ℕ) : List ℚ × List ℚ :=
  let nX := sqAbsImag T.x0
  let nY := sqAbsImag T.y0
  let x1 := T.x1.getD i []
  let y1 := T.y1.getD i []
  let lam := pc.lam.getD i 0
  let mu := pc.mu.getD i 0
  let ax := abSum i T.tx wX
  let ay := abSum i T.ty wY
  let G := CoeffList.add (CoeffList.smul 2 (sqAbsImag y1)) (CoeffList.smul (2 * ay.1) ay.2)
  let ex := CoeffList.smul (ax.1 / lam) ax.2
  let ey := CoeffList.smul (ay.1 / mu) ay.2
  let fq := CoeffList.smul (bs / pc.beta.getD i 0) G
  let yb := lsum [CoeffList.smul 2 (mulConjParts y1 T.y0).1, CoeffList.smul mu nY, ey, fq]
  let ch := lsum [CoeffList.smul 2 (mulConjParts x1 T.x0).1, CoeffList.smul (-lam) nX,
    CoeffList.smul (-1) ex, CoeffList.smul (-γ) yb]
  let kap := pc.kap.getD i 0
  let kapY := pc.kapY.getD i 0
  let M := lsum [CoeffList.smul (kap + lam) nX, CoeffList.smul (1 / kap) (sqAbsImag x1), ex,
    CoeffList.smul γ (lsum [CoeffList.smul (kapY + mu) nY, CoeffList.smul (1 / kapY) (sqAbsImag y1),
      ey, fq])]
  (ch, M)

/-- The Cauchy–Schwarz weights of a certificate: one positive weight per term of `X` and one
per term of `Y`. -/
structure Weights where
  /-- The weights of the terms of `X`. -/
  x : List ℚ
  /-- The weights of the terms of `Y`. -/
  y : List ℚ

/-- The parameters of the coordinate `i` of a piece are admissible: positive AM–GM and
Cauchy–Schwarz parameters and a nonnegative slack. -/
@[expose] def PieceCert.paramsOk (pc : PieceCert) (i : ℕ) : Bool :=
  decide (0 < pc.lam.getD i 0) && decide (0 < pc.mu.getD i 0) && decide (0 < pc.beta.getD i 0) &&
    decide (0 < pc.kap.getD i 0) && decide (0 < pc.kapY.getD i 0) && decide (0 ≤ pc.eps.getD i 0)

/-- The sign check of the coordinate `i` of a piece in its mode, for the anchor margin `c0` and
the bounds `r = (Ch i, M i)` of `coordPolys`: `Ch i + ε i c0 ≥ 0` (`lowerBound`), `Ch i ≤ 0`
(`nonpos`), or nothing (`apriori`). -/
@[expose] def PieceCert.modeOk (pc : PieceCert) (c0 : List ℚ) (r : List ℚ × List ℚ) (i : ℕ) :
    Bool :=
  (pc.modeAt i).pick
    (RealRoot.nonnegOn (CoeffList.add r.1 (CoeffList.smul (pc.eps.getD i 0) c0)) pc.lo pc.hi)
    (RealRoot.nonnegOn (CoeffList.smul (-1) r.1) pc.lo pc.hi) true

/-- The contribution of the coordinate `i` of a piece to the combination of `modes_pos`:
`-ε i c0` (`lowerBound`), `Ch i` (`nonpos`) or `-M i` (`apriori`). -/
@[expose] def PieceCert.contrib (pc : PieceCert) (c0 : List ℚ) (r : List ℚ × List ℚ) (i : ℕ) :
    List ℚ :=
  (pc.modeAt i).pick (CoeffList.smul (-(pc.eps.getD i 0)) c0) r.1 (CoeffList.smul (-1) r.2)

/-- **The check of a band piece on a cell.** -/
@[expose] def pieceOk (m : ℕ) (T : CellTables) (γ : ℚ) (W : List Weights)
    (pc : PieceCert) : Bool :=
  let w := W.getD pc.ref ⟨[], []⟩
  let bs := ((List.range m).map fun i => pc.beta.getD i 0).sum
  let c0 := CoeffList.add (sqAbsImag T.x0) (CoeffList.smul (-γ) (sqAbsImag T.y0))
  let rows := (List.range m).map (coordPolys T γ w.x w.y pc bs)
  (List.range m).all (fun i => pc.paramsOk i && pc.modeOk c0 (rows.getD i ([], [])) i) &&
  decide (((List.range m).map fun i => (pc.modeAt i).pick (pc.eps.getD i 0) 0 0).sum < 1) &&
  RealRoot.posOn (lsum (c0 :: (List.range m).map fun i => pc.contrib c0 (rows.getD i ([], [])) i))
    pc.lo pc.hi

/-- Soundness of `nonnegOn` through `ev`. -/
private theorem ev_nonneg_of_nonnegOn {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : RealRoot.nonnegOn cs a hi = true) {x : ℝ} (hx : x ∈ RealRoot.bandSet a hi) :
    0 ≤ ev cs x := by
  rw [ev_eq_eval_map]; exact RealRoot.eval_nonneg_of_nonnegOn h hx

/-- The anchor value `X0 (i ω)` of a `ParPoly` on a cell. -/
private noncomputable def v0 (F : Frame) (P : ParPoly) (ω : ℝ) : ℂ :=
  aeval ((ω : ℂ) * I) (ofCoeffList (taylor0 F P))

/-- The first-order coefficient `X1ᵢ (i ω)` of a `ParPoly` on a cell. -/
private noncomputable def v1 (F : Frame) (P : ParPoly) (i : ℕ) (ω : ℝ) : ℂ :=
  aeval ((ω : ℂ) * I) (ofCoeffList (taylor1 F P i))

/-- The remainder bound `Eᵢ (ω) = ∑ₖ ρₖᵢ |cₖ (i ω)|` of a `ParPoly` on a cell. -/
private noncomputable def vE (F : Frame) (P : ParPoly) (i : ℕ) (ω : ℝ) : ℝ :=
  (P.map fun t => (rho F t.vars i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.coeffs)‖).sum

/-- The dominance coefficient of the coordinate `i` on a cell and piece. -/
private noncomputable def vC (F : Frame) (X Y : ParPoly) (γ : ℚ) (pc : PieceCert) (bs : ℚ)
    (i : ℕ) (ω : ℝ) : ℝ :=
  domCoeff (v0 F X ω) (v0 F Y ω) (v1 F X i ω) (v1 F Y i ω) (vE F X i ω) (vE F Y i ω)
    (pc.lam.getD i 0) (pc.mu.getD i 0)
    ((‖v1 F Y i ω‖ + vE F Y i ω) ^ 2 * bs / pc.beta.getD i 0) γ

/-- The value of the polynomial bound `Ch i` of `coordPolys`. -/
private theorem ev_coordPolys_fst (T : CellTables) (γ : ℚ) (wX wY : List ℚ) (pc : PieceCert)
    (bs : ℚ) (i : ℕ) (u : ℝ) :
    ev (coordPolys T γ wX wY pc bs i).1 u =
      2 * ev (mulConjParts (T.x1.getD i []) T.x0).1 u -
        (pc.lam.getD i 0 : ℝ) * ev (sqAbsImag T.x0) u -
        ((abSum i T.tx wX).1 / pc.lam.getD i 0 : ℚ) * ev (abSum i T.tx wX).2 u -
        γ * (2 * ev (mulConjParts (T.y1.getD i []) T.y0).1 u +
          (pc.mu.getD i 0 : ℝ) * ev (sqAbsImag T.y0) u +
          ((abSum i T.ty wY).1 / pc.mu.getD i 0 : ℚ) * ev (abSum i T.ty wY).2 u +
          (bs / pc.beta.getD i 0 : ℚ) * (2 * ev (sqAbsImag (T.y1.getD i [])) u +
            2 * (abSum i T.ty wY).1 * ev (abSum i T.ty wY).2 u)) := by
  simp only [coordPolys, lsum, List.foldr_cons, List.foldr_nil, ev_add, ev_smul, ev_nil]
  push_cast
  ring

/-- The value of the a-priori bound `M i` of `coordPolys`. -/
private theorem ev_coordPolys_snd (T : CellTables) (γ : ℚ) (wX wY : List ℚ) (pc : PieceCert)
    (bs : ℚ) (i : ℕ) (u : ℝ) :
    ev (coordPolys T γ wX wY pc bs i).2 u =
      (pc.kap.getD i 0 + pc.lam.getD i 0 : ℚ) * ev (sqAbsImag T.x0) u +
        (1 / pc.kap.getD i 0 : ℚ) * ev (sqAbsImag (T.x1.getD i [])) u +
        ((abSum i T.tx wX).1 / pc.lam.getD i 0 : ℚ) * ev (abSum i T.tx wX).2 u +
        γ * ((pc.kapY.getD i 0 + pc.mu.getD i 0 : ℚ) * ev (sqAbsImag T.y0) u +
          (1 / pc.kapY.getD i 0 : ℚ) * ev (sqAbsImag (T.y1.getD i [])) u +
          ((abSum i T.ty wY).1 / pc.mu.getD i 0 : ℚ) * ev (abSum i T.ty wY).2 u +
          (bs / pc.beta.getD i 0 : ℚ) * (2 * ev (sqAbsImag (T.y1.getD i [])) u +
            2 * (abSum i T.ty wY).1 * ev (abSum i T.ty wY).2 u)) := by
  simp only [coordPolys, lsum, List.foldr_cons, List.foldr_nil, ev_add, ev_smul, ev_nil]
  push_cast
  ring

/-- The real-number core of the bounds of one coordinate. -/
private theorem bounds_core {X0 Y0 X1 Y1 : ℂ} {EX EY Ax Bx Ay By lam mu be ka kaY bs γ : ℝ}
    (hle : EX ^ 2 ≤ Ax * Bx) (hley : EY ^ 2 ≤ Ay * By) (hAx : 0 ≤ Ax) (hBx : 0 ≤ Bx)
    (hAy : 0 ≤ Ay) (hBy : 0 ≤ By) (hl : 0 < lam) (hm : 0 < mu) (hb : 0 < be)
    (hk : 0 < ka) (hkY : 0 < kaY) (hγ : 0 ≤ γ) (hbs : 0 ≤ bs) :
    2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 - Ax / lam * Bx -
        γ * (2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + Ay / mu * By +
          bs / be * (2 * normSq Y1 + 2 * Ay * By)) ≤
      domCoeff X0 Y0 X1 Y1 EX EY lam mu ((‖Y1‖ + EY) ^ 2 * bs / be) γ ∧
    -((ka + lam) * normSq X0 + 1 / ka * normSq X1 + Ax / lam * Bx +
        γ * ((kaY + mu) * normSq Y0 + 1 / kaY * normSq Y1 + Ay / mu * By +
          bs / be * (2 * normSq Y1 + 2 * Ay * By))) ≤
      domCoeff X0 Y0 X1 Y1 EX EY lam mu ((‖Y1‖ + EY) ^ 2 * bs / be) γ ∧
    0 ≤ (ka + lam) * normSq X0 + 1 / ka * normSq X1 + Ax / lam * Bx +
        γ * ((kaY + mu) * normSq Y0 + 1 / kaY * normSq Y1 + Ay / mu * By +
          bs / be * (2 * normSq Y1 + 2 * Ay * By)) := by
  have hEX2 : EX ^ 2 / lam ≤ Ax / lam * Bx := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hle hl.le
  have hEY2 : EY ^ 2 / mu ≤ Ay / mu * By := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hley hm.le
  have hG : (‖Y1‖ + EY) ^ 2 ≤ 2 * normSq Y1 + 2 * Ay * By := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖Y1‖ - EY)]
  have hFq : (‖Y1‖ + EY) ^ 2 * bs / be ≤ bs / be * (2 * normSq Y1 + 2 * Ay * By) := by
    rw [div_mul_eq_mul_div, mul_comm bs _]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hbs) hb.le
  -- the two cross terms, from one AM–GM bound, with the signs selected here
  have hreX := (abs_le.1 (abs_two_re_mul_conj_le X0 X1 hk)).1
  have hreY := (abs_le.1 (abs_two_re_mul_conj_le Y0 Y1 hkY)).2
  have hexq : 0 ≤ Ax / lam * Bx := mul_nonneg (div_nonneg hAx hl.le) hBx
  have heyq : 0 ≤ Ay / mu * By := mul_nonneg (div_nonneg hAy hm.le) hBy
  have hQ : 0 ≤ bs / be * (2 * normSq Y1 + 2 * Ay * By) :=
    mul_nonneg (div_nonneg hbs hb.le) (by
      have := normSq_nonneg Y1; have := mul_nonneg hAy hBy; nlinarith)
  have hX0n := normSq_nonneg X0
  have hY0n := normSq_nonneg Y0
  have hX1n := normSq_nonneg X1
  have hY1n := normSq_nonneg Y1
  have hYM : 0 ≤ (kaY + mu) * normSq Y0 + 1 / kaY * normSq Y1 + Ay / mu * By +
      bs / be * (2 * normSq Y1 + 2 * Ay * By) := by
    have := mul_nonneg (add_pos hkY hm).le hY0n
    have := mul_nonneg (one_div_nonneg.2 hkY.le) hY1n
    linarith
  have hXM : 0 ≤ (ka + lam) * normSq X0 + 1 / ka * normSq X1 + Ax / lam * Bx := by
    have := mul_nonneg (add_pos hk hl).le hX0n
    have := mul_nonneg (one_div_nonneg.2 hk.le) hX1n
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [domCoeff]
    have hYb : 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu +
        (‖Y1‖ + EY) ^ 2 * bs / be ≤ 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 +
          Ay / mu * By + bs / be * (2 * normSq Y1 + 2 * Ay * By) := by linarith
    have := mul_le_mul_of_nonneg_left hYb hγ
    linarith
  · simp only [domCoeff]
    have hYb : 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu +
        (‖Y1‖ + EY) ^ 2 * bs / be ≤ (kaY + mu) * normSq Y0 + 1 / kaY * normSq Y1 +
          Ay / mu * By + bs / be * (2 * normSq Y1 + 2 * Ay * By) := by
      have : (kaY + mu) * normSq Y0 = kaY * normSq Y0 + mu * normSq Y0 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hYb hγ
    have : (ka + lam) * normSq X0 = ka * normSq X0 + lam * normSq X0 := by ring
    linarith
  · have := mul_nonneg hγ hYM
    linarith

/-- The bounds of one coordinate: the polynomial `Ch i` is below the dominance coefficient, which
is above `-M i`, and `M i ≥ 0`. -/
private theorem coordPolys_bounds {F : Frame} {X Y : ParPoly} {m : ℕ} {γ : ℚ} (hγ : 0 ≤ γ)
    {wX wY : List ℚ} {pc : PieceCert} {bs : ℚ} (hbs : 0 ≤ bs) {i : ℕ} (hi : i < m)
    (hXa : ∀ t ∈ X, ∀ j ∈ t.vars, 0 ≤ F.a j) (hYa : ∀ t ∈ Y, ∀ j ∈ t.vars, 0 ≤ F.a j)
    (hwX : wX.length = X.length) (hwX' : ∀ x ∈ wX, 0 < x)
    (hwY : wY.length = Y.length) (hwY' : ∀ x ∈ wY, 0 < x)
    (hlam : 0 < pc.lam.getD i 0) (hmu : 0 < pc.mu.getD i 0) (hbeta : 0 < pc.beta.getD i 0)
    (hkap : 0 < pc.kap.getD i 0) (hkapY : 0 < pc.kapY.getD i 0) (ω : ℝ) :
    ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).1 (ω ^ 2) ≤ vC F X Y γ pc bs i ω ∧
      -ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).2 (ω ^ 2) ≤ vC F X Y γ pc bs i ω ∧
      0 ≤ ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).2 (ω ^ 2) := by
  obtain ⟨-, hA, hB, hle⟩ := sq_rem_le F X m hi wX hwX hwX' hXa ω
  obtain ⟨-, hAy, hBy, hley⟩ := sq_rem_le F Y m hi wY hwY hwY' hYa ω
  have hx1 : (cellTables F X Y m).x1.getD i [] = taylor1 F X i := taylor1s_getD F X hi
  have hy1 : (cellTables F X Y m).y1.getD i [] = taylor1 F Y i := taylor1s_getD F Y hi
  have hn : ∀ f : List ℚ, ev (sqAbsImag f) (ω ^ 2) = normSq (aeval ((ω : ℂ) * I) (ofCoeffList f)) :=
    fun f => (normSq_aeval f ω).symm
  have hr : ∀ f g : List ℚ, ev (mulConjParts f g).1 (ω ^ 2) =
      (aeval ((ω : ℂ) * I) (ofCoeffList f) *
        (starRingEnd ℂ) (aeval ((ω : ℂ) * I) (ofCoeffList g))).re :=
    fun f g => (re_mul_conj_eq_ev f g ω).symm
  have core := bounds_core (X0 := v0 F X ω) (Y0 := v0 F Y ω) (X1 := v1 F X i ω)
    (Y1 := v1 F Y i ω) (EX := vE F X i ω) (EY := vE F Y i ω) (bs := bs)
    (lam := (pc.lam.getD i 0 : ℝ)) (mu := (pc.mu.getD i 0 : ℝ)) (be := (pc.beta.getD i 0 : ℝ))
    (ka := (pc.kap.getD i 0 : ℝ)) (kaY := (pc.kapY.getD i 0 : ℝ)) (γ := (γ : ℝ))
    hle hley hA hB hAy hBy
    (by exact_mod_cast hlam) (by exact_mod_cast hmu) (by exact_mod_cast hbeta)
    (by exact_mod_cast hkap) (by exact_mod_cast hkapY) (by exact_mod_cast hγ)
    (by exact_mod_cast hbs)
  rw [ev_coordPolys_fst, ev_coordPolys_snd, hx1, hy1]
  simp only [hn, hr]
  push_cast
  exact core

/-- **Soundness of the piece check.** On an accepted piece of a cell with frame `F`, for all cell
coordinates `0 ≤ τ ≤ 1` and all `ω` with `ω²` in the piece, `γ |Y (i ω)|² < |X (i ω)|²`. -/
theorem pieceOk_sound {F : Frame} {X Y : ParPoly} {m : ℕ} {γ : ℚ}
    {W : List Weights} {pc : PieceCert} (hγ : 0 ≤ γ)
    (hX : ∀ t ∈ X, ∀ j ∈ t.vars, 0 ≤ F.a j ∧ F.nu j < m)
    (hY : ∀ t ∈ Y, ∀ j ∈ t.vars, 0 ≤ F.a j ∧ F.nu j < m)
    (hwX : (W.getD pc.ref ⟨[], []⟩).x.length = X.length)
    (hwX' : ∀ x ∈ (W.getD pc.ref ⟨[], []⟩).x, 0 < x)
    (hwY : (W.getD pc.ref ⟨[], []⟩).y.length = Y.length)
    (hwY' : ∀ x ∈ (W.getD pc.ref ⟨[], []⟩).y, 0 < x)
    (h : pieceOk m (cellTables F X Y m) γ W pc = true)
    {τ : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) {ω : ℝ}
    (hω : ω ^ 2 ∈ RealRoot.bandSet pc.lo pc.hi) :
    γ * normSq (Y.eval (F.val τ) ((ω : ℂ) * I)) < normSq (X.eval (F.val τ) ((ω : ℂ) * I)) := by
  simp only [pieceOk] at h
  set w := W.getD pc.ref ⟨[], []⟩
  set bs : ℚ := ((List.range m).map fun i => pc.beta.getD i 0).sum
  set T := cellTables F X Y m
  set rows := (List.range m).map (coordPolys T γ w.x w.y pc bs)
  set c0 := CoeffList.add (sqAbsImag T.x0) (CoeffList.smul (-γ) (sqAbsImag T.y0))
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hall, hE⟩, hT⟩ := h
  have hXa : ∀ t ∈ X, ∀ j ∈ t.vars, 0 ≤ F.a j := fun t ht j hj => (hX t ht j hj).1
  have hYa : ∀ t ∈ Y, ∀ j ∈ t.vars, 0 ≤ F.a j := fun t ht j hj => (hY t ht j hj).1
  have hall' : ∀ i < m, pc.paramsOk i = true ∧ pc.modeOk c0 (rows.getD i ([], [])) i = true :=
    fun i hi => by simpa only [Bool.and_eq_true] using hall i (List.mem_range.2 hi)
  have hpar : ∀ i < m, 0 < pc.lam.getD i 0 ∧ 0 < pc.mu.getD i 0 ∧ 0 < pc.beta.getD i 0 ∧
      0 < pc.kap.getD i 0 ∧ 0 < pc.kapY.getD i 0 ∧ 0 ≤ pc.eps.getD i 0 := by
    intro i hi
    have := (hall' i hi).1
    simp only [PieceCert.paramsOk, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨hl, hm⟩, hb⟩, hk⟩, hkY⟩, he⟩ := this
    exact ⟨hl, hm, hb, hk, hkY, he⟩
  have hbs : 0 ≤ bs := List.sum_nonneg fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (hpar i (List.mem_range.1 hi)).2.2.1.le
  have hbsR : (∑ j ∈ Finset.range m, ((pc.beta.getD j 0 : ℚ) : ℝ)) = (bs : ℝ) := by
    simp only [bs]; rw [List.sum_map_range_eq_sum_range]; push_cast; rfl
  have eX := norm_eval_sub_le F X m (fun t ht j hj => (hX t ht j hj).2) hXa hτ ((ω : ℂ) * I)
  have eY := norm_eval_sub_le F Y m (fun t ht j hj => (hY t ht j hj).2) hYa hτ ((ω : ℂ) * I)
  have hdom := dominance m (X0 := v0 F X ω) (Y0 := v0 F Y ω) (X1 := fun i => v1 F X i ω)
    (Y1 := fun i => v1 F Y i ω) (EX := fun i => vE F X i ω) (EY := fun i => vE F Y i ω)
    (lam := fun i => (pc.lam.getD i 0 : ℝ)) (mu := fun i => (pc.mu.getD i 0 : ℝ))
    (beta := fun i => (pc.beta.getD i 0 : ℝ)) (γ := γ) hτ (by exact_mod_cast hγ) eX eY
    (fun i hi => by exact_mod_cast (hpar i hi).1) (fun i hi => by exact_mod_cast (hpar i hi).2.1)
    (fun i hi => by exact_mod_cast (hpar i hi).2.2.1)
  rw [hbsR] at hdom
  have hb := fun i (hi : i < m) => coordPolys_bounds (F := F) (X := X) (Y := Y) hγ hbs hi hXa
    hYa hwX hwX' hwY hwY' (hpar i hi).1 (hpar i hi).2.1 (hpar i hi).2.2.1 (hpar i hi).2.2.2.1
    (hpar i hi).2.2.2.2.1 ω
  have hrow : ∀ i < m, rows.getD i ([], []) = coordPolys T γ w.x w.y pc bs i := fun i hi => by
    simp [rows, List.getD_eq_getElem?_getD, hi]
  have hc0 : ev c0 (ω ^ 2) = normSq (v0 F X ω) - γ * normSq (v0 F Y ω) := by
    simp only [c0, T, cellTables, ev_add, ev_smul, v0, normSq_aeval]
    simp only [ev]; push_cast; ring
  have hEr : ∑ i ∈ Finset.range m, (pc.modeAt i).pick ((pc.eps.getD i 0 : ℚ) : ℝ) 0 0 < 1 := by
    rw [List.sum_map_range_eq_sum_range] at hE
    have h2 : ((∑ i ∈ Finset.range m, (pc.modeAt i).pick (pc.eps.getD i 0) 0 0 : ℚ) : ℝ) < 1 := by
      exact_mod_cast hE
    have e : ∀ i, (((pc.modeAt i).pick (pc.eps.getD i 0) 0 0 : ℚ) : ℝ) =
        (pc.modeAt i).pick ((pc.eps.getD i 0 : ℚ) : ℝ) 0 0 := fun i => by
      cases pc.modeAt i <;> simp [Mode.pick]
    rwa [Rat.cast_sum, Finset.sum_congr rfl fun i _ => e i] at h2
  have hTr : 0 < ev _ (ω ^ 2) := RealRoot.eval_pos_of_posOn hT hω
  rw [ev_lsum, List.map_cons, List.sum_cons, List.map_map,
    List.sum_map_range_eq_sum_range] at hTr
  have hpos := modes_pos m (τ := τ) (C0 := ev c0 (ω ^ 2))
    (C := fun i => vC F X Y γ pc bs i ω)
    (Ch := fun i => ev (rows.getD i ([], [])).1 (ω ^ 2))
    (M := fun i => ev (rows.getD i ([], [])).2 (ω ^ 2))
    (eps := fun i => (pc.eps.getD i 0 : ℝ)) (mode := fun i => pc.modeAt i) hτ
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).1)
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).2.1)
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).2.2)
    (fun i hi => by exact_mod_cast (hpar i hi).2.2.2.2.2)
    (fun i hi => by
      have h := (hall' i hi).2
      simp only [PieceCert.modeOk] at h
      cases hmd : pc.modeAt i <;> simp only [hmd, Mode.pick] at h ⊢
      · have h' := ev_nonneg_of_nonnegOn h hω
        rwa [ev_add, ev_smul] at h'
      · have h' := ev_nonneg_of_nonnegOn h hω
        rw [ev_smul] at h'
        cast_linarith only [h'])
    hEr
    (by
      convert hTr using 2
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp, PieceCert.contrib]
      cases pc.modeAt i <;> simp [Mode.pick, ev_smul])
  rw [hc0] at hpos
  have : normSq (v0 F X ω) - γ * normSq (v0 F Y ω) +
      ∑ i ∈ Finset.range m, τ i * vC F X Y γ pc bs i ω ≤
      normSq (X.eval (F.val τ) ((ω : ℂ) * I)) - γ * normSq (Y.eval (F.val τ) ((ω : ℂ) * I)) :=
    hdom
  linarith

/-! ### Boxes and cells -/

/-- A subdivision of a box of coordinates: a leaf with its data, or a split of the coordinate `i`
at `c`. Unlike `Cslib.RealRoot.BoxTree` (a subdivision of the two-dimensional `κ`/`u` box, without
leaf data), it splits any of `m` coordinates and carries data at its leaves. -/
inductive BoxTree (α : Type) where
  | leaf (d : α)
  | split (i : ℕ) (c : ℚ) (l r : BoxTree α)

/-- Whether every leaf of a tree on the box `[lo, hi]` passes the leaf check. -/
@[expose] def BoxTree.check {α : Type} (cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool) :
    BoxTree α → (ℕ → ℚ) → (ℕ → ℚ) → Bool
  | .leaf d, lo, hi => cell d lo hi
  | .split i c l r, lo, hi =>
    l.check cell lo (fun k => if k = i then c else hi k) &&
      r.check cell (fun k => if k = i then c else lo k) hi

/-- **Every point of the box lies in an accepted leaf.** -/
theorem BoxTree.exists_leaf {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool} (t : BoxTree α)
    {lo hi : ℕ → ℚ} (h : t.check cell lo hi = true) {x : ℕ → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) :
    ∃ d lo' hi', cell d lo' hi' = true ∧ ∀ i, (lo' i : ℝ) ≤ x i ∧ x i ≤ hi' i := by
  induction t generalizing lo hi with
  | leaf d => exact ⟨d, lo, hi, h, hx⟩
  | split i c l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at h
    by_cases hc : x i ≤ c
    · refine ihl h.1 fun k => ⟨(hx k).1, ?_⟩
      by_cases hk : k = i
      · subst hk; simpa using hc
      · simp only [hk, ite_false]; exact (hx k).2
    · refine ihr h.2 fun k => ⟨?_, (hx k).2⟩
      by_cases hk : k = i
      · subst hk; simpa using (not_le.1 hc).le
      · simp only [hk, ite_false]; exact (hx k).1

/-- **Constants for the leaves of an accepted tree give constants for the box**, for a property
`Q M β` of the points of the box that a greater `M` and a lesser `β` preserve. -/
theorem BoxTree.exists_uniform {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool}
    {Q : ℝ → ℝ → (ℕ → ℝ) → Prop}
    (hmono : ∀ {M M' β β' x}, M ≤ M' → β' ≤ β → Q M β x → Q M' β' x)
    (hleaf : ∀ d a b, cell d a b = true → ∃ M β : ℝ, 0 < β ∧
      ∀ x : ℕ → ℝ, (∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ b i) → Q M β x) (t : BoxTree α)
    {lo hi : ℕ → ℚ} (h : t.check cell lo hi = true) : ∃ M β : ℝ, 0 < β ∧
      ∀ x : ℕ → ℝ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) → Q M β x := by
  induction t generalizing lo hi with
  | leaf d => exact hleaf d lo hi h
  | split i c l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at h
    obtain ⟨M₁, β₁, hβ₁, h₁⟩ := ihl h.1
    obtain ⟨M₂, β₂, hβ₂, h₂⟩ := ihr h.2
    refine ⟨max M₁ M₂, min β₁ β₂, lt_min hβ₁ hβ₂, fun x hx => ?_⟩
    by_cases hc : x i ≤ c
    · refine hmono (le_max_left _ _) (min_le_left _ _) (h₁ x fun k => ⟨(hx k).1, ?_⟩)
      by_cases hk : k = i
      · subst hk
        simpa using hc
      · simpa only [hk, ↓reduceIte] using (hx k).2
    · refine hmono (le_max_right _ _) (min_le_right _ _) (h₂ x fun k => ⟨?_, (hx k).2⟩)
      by_cases hk : k = i
      · subst hk
        simpa using (not_le.1 hc).le
      · simpa only [hk, ↓reduceIte] using (hx k).1

/-- **A subdivision into small boxes.** If every sub-box of `[lo, hi]` whose first `m` widths are
less than `δ > 0` has leaf data that pass, then some tree on `[lo, hi]` passes. -/
theorem BoxTree.exists_check {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool} {m : ℕ}
    {lo hi : ℕ → ℚ} {δ : ℚ} (hδ : 0 < δ) (hbox : lo ≤ hi)
    (h : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ i < m, b i - a i < δ) → ∃ d, cell d a b = true) :
    ∃ t : BoxTree α, t.check cell lo hi = true := by
  -- the first `j` coordinates may still be wide
  have key : ∀ j, ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ i < m, j ≤ i → b i - a i < δ) →
      ∃ t : BoxTree α, t.check cell a b = true := by
    intro j
    induction j with
    | zero =>
      intro a b ha hab hb hw
      obtain ⟨d, hd⟩ := h a b ha hab hb fun i hi => hw i hi (Nat.zero_le i)
      exact ⟨.leaf d, hd⟩
    | succ j ih =>
      -- halve the coordinate `j` until it is narrow
      have halve : ∀ p : ℕ, ∀ a b, lo ≤ a → a ≤ b → b ≤ hi →
          (∀ i < m, j + 1 ≤ i → b i - a i < δ) → b j - a j < 2 ^ p * δ →
          ∃ t : BoxTree α, t.check cell a b = true := by
        intro p
        induction p with
        | zero =>
          intro a b ha hab hb hw hj
          refine ih a b ha hab hb fun i hi hji => ?_
          rcases Nat.eq_or_lt_of_le hji with rfl | hlt
          · simpa using hj
          · exact hw i hi hlt
        | succ p ihp =>
          intro a b ha hab hb hw hj
          have habj := hab j
          rw [pow_succ] at hj
          set c := (a j + b j) / 2 with hc
          have hac : a j ≤ c := by linarith
          have hcb : c ≤ b j := by linarith
          have hup : ∀ x : ℕ → ℚ, (fun k => if k = j then c else x k) = Function.update x j c :=
            fun x => by
              ext
              simp [Function.update_apply]
          obtain ⟨t₁, h₁⟩ := ihp a (Function.update b j c) ha
            (le_update_iff.2 ⟨hac, fun k _ => hab k⟩)
            (update_le_iff.2 ⟨hcb.trans (hb j), fun k _ => hb k⟩)
            (fun i hi hji => by
              rw [Function.update_of_ne (by omega)]
              exact hw i hi hji) (by
              rw [Function.update_self]
              linarith)
          obtain ⟨t₂, h₂⟩ := ihp (Function.update a j c) b
            (le_update_iff.2 ⟨(ha j).trans hac, fun k _ => ha k⟩)
            (update_le_iff.2 ⟨hcb, fun k _ => hab k⟩) hb
            (fun i hi hji => by
              rw [Function.update_of_ne (by omega)]
              exact hw i hi hji) (by
              rw [Function.update_self]
              linarith)
          refine ⟨.split j c t₁ t₂, ?_⟩
          rw [BoxTree.check, hup, hup, h₁, h₂]
          rfl
      intro a b ha hab hb hw
      obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt ((b j - a j) / δ) (one_lt_two (α := ℚ))
      exact halve p a b ha hab hb hw ((div_lt_iff₀ hδ).1 hp)
  exact key m lo hi le_rfl hbox le_rfl fun i hi hmi => absurd hi (not_lt.2 hmi)

/-! ### The whole box -/

/-- The value of a `ParPoly` depends only on the values of its variables. -/
theorem ParPoly.eval_congr {P : ParPoly} {p p' : ℕ → ℝ}
    (h : ∀ t ∈ P, ∀ j ∈ t.vars, p j = p' j) (z : ℂ) : P.eval p z = P.eval p' z := by
  unfold ParPoly.eval
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.map_congr_left (h t ht)]

/-- A variable of a `BoxSpec`: a box coordinate less a fixed shift. -/
structure BoxVar where
  /-- The box coordinate of the variable. -/
  coord : ℕ
  /-- The shift subtracted from the coordinate. -/
  shift : ℚ

/-- A box of parameters: `m` coordinates, each between its value `at0` at `t = 0` and its value
`at1` at `t = 1` (in either order), and the variables, each a coordinate minus a shift.

Malformed inputs are read with defaults rather than rejected: a variable index beyond `vars`
is the coordinate `0` with shift `0`, and a coordinate beyond `at0` or `at1` has the endpoint `0`
there. `BoxSpec.val` and `BoxSpec.frame` read them alike, so `boxCheck_sound` covers these
readings as well. -/
structure BoxSpec where
  /-- The number of coordinates. -/
  m : ℕ
  /-- The value of each coordinate at `t = 0`. -/
  at0 : List ℚ
  /-- The value of each coordinate at `t = 1`. -/
  at1 : List ℚ
  /-- The variables. -/
  vars : List BoxVar

/-- The value of the variable `j` at the box coordinates `t`. -/
@[expose] noncomputable def BoxSpec.val (B : BoxSpec) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  let v := B.vars.getD j ⟨0, 0⟩
  B.at0.getD v.coord 0 + (B.at1.getD v.coord 0 - B.at0.getD v.coord 0) * t v.coord - v.shift

/-- The frame of the cell `[lo, hi]` of the box. -/
@[expose] def BoxSpec.frame (B : BoxSpec) (lo hi : ℕ → ℚ) : Frame where
  a j := let v := B.vars.getD j ⟨0, 0⟩
    B.at0.getD v.coord 0 + (B.at1.getD v.coord 0 - B.at0.getD v.coord 0) * lo v.coord - v.shift
  w j := let v := B.vars.getD j ⟨0, 0⟩
    (B.at1.getD v.coord 0 - B.at0.getD v.coord 0) * (hi v.coord - lo v.coord)
  nu j := (B.vars.getD j ⟨0, 0⟩).coord

/-- On a cell `[lo, hi]`, the box point `t` read in the cell's normalized frame coordinates `τ`. -/
theorem BoxSpec.cell_val {B : BoxSpec} {lo hi : ℕ → ℚ} {t : ℕ → ℝ}
    (ht : ∀ i < B.m, (lo i : ℝ) ≤ t i ∧ t i ≤ hi i) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∀ P : ParPoly,
      (∀ s ∈ P, ∀ j ∈ s.vars, (B.frame lo hi).nu j < B.m) → ∀ z : ℂ,
      P.eval ((B.frame lo hi).val τ) z = P.eval (B.val t) z := by
  refine ⟨fun i => if i < B.m then (t i - lo i) / (hi i - lo i) else 0, fun i => ?_, ?_⟩
  · by_cases hi' : i < B.m
    · obtain ⟨h₁, h₂⟩ := ht i hi'
      simp only [hi', ite_true]
      exact ⟨div_nonneg (by linarith) (by linarith),
        div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · simp [hi']
  · intro P hP z
    apply ParPoly.eval_congr
    intro s hs j hj
    have hj' := hP s hs j hj
    simp only [BoxSpec.frame] at hj'
    simp only [Frame.val, BoxSpec.frame, BoxSpec.val, hj', ite_true]
    -- on a coordinate where the cell is one point, `t` is that point
    have key : ((hi (B.vars.getD j ⟨0, 0⟩).coord : ℝ) - lo (B.vars.getD j ⟨0, 0⟩).coord) *
        ((t (B.vars.getD j ⟨0, 0⟩).coord - lo (B.vars.getD j ⟨0, 0⟩).coord) /
          (hi (B.vars.getD j ⟨0, 0⟩).coord - lo (B.vars.getD j ⟨0, 0⟩).coord)) =
        t (B.vars.getD j ⟨0, 0⟩).coord - lo (B.vars.getD j ⟨0, 0⟩).coord :=
      mul_div_cancel_of_imp' fun h => by linarith [ht _ hj']
    push_cast
    rw [mul_assoc, key]
    ring

/-- The variables of a `ParPoly` have nonnegative anchors and coordinates below `m`. -/
@[expose] def varsOk (F : Frame) (m : ℕ) (P : ParPoly) : Bool :=
  P.all fun t => t.vars.all fun j => decide (0 ≤ F.a j) && decide (F.nu j < m)

/-- An accepted `varsOk` check gives nonnegative anchors and in-range coordinates for every
variable of `P`. -/
theorem varsOk_spec {F : Frame} {m : ℕ} {P : ParPoly} (h : varsOk F m P = true) :
    ∀ s ∈ P, ∀ j ∈ s.vars, 0 ≤ F.a j ∧ F.nu j < m := by
  intro s hs j hj
  simp only [varsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h s hs j hj

/-- Whether the pieces cover `[u₀, ∞)` (`u₁ = none`, stopping at the first unbounded piece) or
`[u₀, u₁]` (`u₁ = some hi`, stopping at the first bounded piece reaching `hi` and rejecting
unbounded pieces). Pieces after the stopping piece are not inspected here. -/
@[expose] def coversUntil (u0 : ℚ) (u1 : Option ℚ) : List PieceCert → Bool
  | [] => false
  | p :: ps => decide (p.lo = u0) && match p.hi with
    | none => u1.isNone
    | some b => decide (u0 < b) && (u1.any (fun hi => decide (hi ≤ b)) || coversUntil b u1 ps)

/-- A point of `[u₀, ∞)` (`u₁ = none`) or `[u₀, u₁]` (`u₁ = some hi`) lies in a piece of a covering
list. -/
theorem exists_piece_until {u0 : ℚ} {u1 : Option ℚ} {ps : List PieceCert}
    (h : coversUntil u0 u1 ps = true) {x : ℝ} (hx : x ∈ RealRoot.bandSet u0 u1) :
    ∃ p ∈ ps, x ∈ RealRoot.bandSet p.lo p.hi := by
  induction ps generalizing u0 with
  | nil => simp [coversUntil] at h
  | cons p ps ih =>
    simp only [coversUntil, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases hb : p.hi with
    | none =>
      rw [hb] at h
      exact ⟨p, by simp, hx.1, by simp [hb]⟩
    | some b =>
      rw [hb] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
      by_cases hxb : x ≤ b
      · exact ⟨p, by simp, hx.1, by simp [hb, hxb]⟩
      · rcases h.2 with ⟨hi, hhi, hle⟩ | h2
        · exact absurd ((hx.2 hi hhi).trans (by exact_mod_cast hle)) hxb
        · obtain ⟨q, hq, hqx⟩ := ih h2 ⟨(not_le.1 hxb).le, hx.2⟩
          exact ⟨q, by simp [hq], hqx⟩

/-- Whether the pieces cover `[u₀, ∞)`: the first starts at `u₀`, each next one starts where the
previous one ends, up to an unbounded piece. Pieces after the first unbounded one are not
inspected here (`cellCheck` still checks each of them with `pieceOk`). -/
@[expose] def coversFrom (u0 : ℚ) : List PieceCert → Bool := coversUntil u0 none

/-- A point of `[u₀, ∞)` lies in a piece of a covering list. -/
theorem exists_piece {u0 : ℚ} {ps : List PieceCert} (h : coversFrom u0 ps = true) {x : ℝ}
    (hx : (u0 : ℝ) ≤ x) : ∃ p ∈ ps, x ∈ RealRoot.bandSet p.lo p.hi :=
  exists_piece_until h ⟨hx, by simp⟩

/-- The weights of the reference `r` fit `X` and `Y`: right lengths and positive. -/
@[expose] def weightsOk (W : List Weights) (r : ℕ) (X Y : ParPoly) : Bool :=
  let w := W.getD r ⟨[], []⟩
  decide (w.x.length = X.length) && w.x.all (fun x => decide (0 < x)) &&
    decide (w.y.length = Y.length) && w.y.all (fun x => decide (0 < x))

/-- The check of a cell `[lo, hi]` with its pieces. -/
@[expose] def cellCheck (B : BoxSpec) (X Y : ParPoly) (γ u0 : ℚ) (W : List Weights)
    (pcs : List PieceCert) (lo hi : ℕ → ℚ) : Bool :=
  let F := B.frame lo hi
  (List.range B.m).all (fun i => decide (lo i < hi i)) &&
  varsOk F B.m X &&
  varsOk F B.m Y &&
  coversFrom u0 pcs &&
  let T := cellTables F X Y B.m
  pcs.all fun pc => weightsOk W pc.ref X Y && pieceOk B.m T γ W pc

/-- **The check of a box.** Every leaf cell of the tree is accepted on `[u₀, ∞)` (in `u = ω²`). -/
@[expose] def boxCheck (B : BoxSpec) (X Y : ParPoly) (γ u0 : ℚ) (W : List Weights)
    (tree : BoxTree (List PieceCert)) : Bool :=
  decide (0 ≤ γ) && tree.check (cellCheck B X Y γ u0 W) (fun _ => 0) (fun _ => 1)

/-- **Soundness of the box check.** For all box coordinates `0 ≤ t ≤ 1` and all real `ω` with
`ω² ≥ u₀`, `γ |Y (i ω)|² < |X (i ω)|²`. -/
theorem boxCheck_sound {B : BoxSpec} {X Y : ParPoly} {γ u0 : ℚ} {W : List Weights}
    {tree : BoxTree (List PieceCert)} (h : boxCheck B X Y γ u0 W tree = true) {t : ℕ → ℝ}
    (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (hω : (u0 : ℝ) ≤ ω ^ 2) :
    γ * normSq (Y.eval (B.val t) ((ω : ℂ) * I)) < normSq (X.eval (B.val t) ((ω : ℂ) * I)) := by
  simp only [boxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hγ, h⟩ := h
  obtain ⟨pcs, lo, hi, hc, hx⟩ := tree.exists_leaf h
    (x := fun i => if i < B.m then t i else 0) fun i => by
      by_cases hi : i < B.m
      · simp [hi, ht i hi]
      · simp [hi]
  simp only [cellCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, hXc⟩, hYc⟩, hcov⟩, hpcs⟩ := hc
  obtain ⟨τ, hτ, hval⟩ := B.cell_val (t := t) fun i hi => by simpa [hi] using hx i
  have hXc' := varsOk_spec hXc
  have hYc' := varsOk_spec hYc
  obtain ⟨pc, hpc, hu⟩ := exists_piece hcov hω
  have hp := hpcs pc hpc
  simp only [weightsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨hl1, hp1⟩, hl2⟩, hp2⟩, hok⟩ := hp
  have := pieceOk_sound (F := B.frame lo hi) (X := X) (Y := Y) (m := B.m) (W := W) (pc := pc) hγ
    hXc' hYc' hl1 hp1 hl2 hp2 hok hτ hu
  rwa [hval X (fun s hs j hj => (hXc' s hs j hj).2), hval Y (fun s hs j hj => (hYc' s hs j hj).2)]
    at this

/-- The value at `0` of a coefficient list is its head. -/
theorem aeval_zero_ofCoeffList {A : Type*} [CommRing A] [Algebra ℚ A] (l : List ℚ) :
    aeval (0 : A) (ofCoeffList l) = algebraMap ℚ A (l.headD 0) := by
  rw [aeval_def, eval₂_at_zero, coeff_ofCoeffList, List.headD_eq_getD]

/-- The value of a `ParPoly` at `s = 0`: only the constant coefficients count. -/
theorem ParPoly.eval_zero (P : ParPoly) (p : ℕ → ℝ) :
    P.eval p 0 =
      ((P.map fun t => ((t.coeffs.headD 0 : ℚ) : ℂ) * (((t.vars.map p).prod : ℝ) : ℂ)).sum) := by
  unfold ParPoly.eval
  congr 1
  apply List.map_congr_left
  intro t _
  rw [aeval_zero_ofCoeffList, eq_ratCast]

/-- The terms of a `ParPoly` with a nonzero constant coefficient, with that coefficient. -/
@[expose] def ParPoly.constTerms (P : ParPoly) : List (List ℕ × ℚ) :=
  (P.filter fun t => t.coeffs.headD 0 != 0).map fun t => (t.vars, t.coeffs.headD 0)

/-- The value at `s = 0` through the constant terms. -/
theorem ParPoly.eval_zero' (P : ParPoly) (p : ℕ → ℝ) :
    P.eval p 0 = ((P.constTerms.map fun t => (((t.2 : ℝ) * (t.1.map p).prod : ℝ) : ℂ)).sum) := by
  rw [ParPoly.eval_zero]
  induction P with
  | nil => simp [ParPoly.constTerms]
  | cons t P ih =>
    obtain ⟨vs, cs⟩ := t
    cases cs with
    | nil =>
      simp only [List.map_cons, List.sum_cons, List.headD_nil, Rat.cast_zero, zero_mul, zero_add]
      rw [ih]
      simp [ParPoly.constTerms]
    | cons a cs =>
      simp only [List.map_cons, List.sum_cons, List.headD_cons]
      rw [ih]
      by_cases ha : a = 0
      · simp [ParPoly.constTerms, ha]
      · simp [ParPoly.constTerms, List.filter_cons, ha]

/-- With zero widths, a `ParPoly` is its anchor value `taylor0`. -/
theorem eval_eq_taylor0 (F : Frame) (P : ParPoly) (hw : ∀ j, F.w j = 0) (τ : ℕ → ℝ) (z : ℂ) :
    P.eval (F.val τ) z = aeval z (ofCoeffList (taylor0 F P)) := by
  have hv : F.val τ = fun j => (F.a j : ℝ) := by funext j; simp [Frame.val, hw]
  induction P with
  | nil => simp [ParPoly.eval, taylor0, lsum]
  | cons t P ih =>
    have ih' : ParPoly.eval P (F.val τ) z =
        aeval z (ofCoeffList (lsum (P.map fun t => CoeffList.smul (prodA F.a t.vars) t.coeffs))) :=
      ih
    change _ = aeval z (ofCoeffList
      (lsum ((t :: P).map fun t => CoeffList.smul (prodA F.a t.vars) t.coeffs)))
    rw [aeval_lsum_smul_cons, ← ih']
    simp only [ParPoly.eval, List.map_cons, List.sum_cons]
    rw [hv, ← Complex.ofReal_ratCast, cast_prodA]

end Cslib.LinearAlgebra.BoxGain
