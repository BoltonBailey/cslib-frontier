/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Sign-rank

A real matrix `A` *sign-represents* a Boolean function `f : X → Y → Bool` when each entry of `A` is
nonzero with the sign of the corresponding entry of the sign matrix `signMatrix ℝ f`: negative
where `f` is true and positive where `f` is false (`SignRepresents`). The *sign-rank* of `f` is
the least rank of such a matrix (`signRank`) [Paturi and Simon][PaturiSimon1986]
[Sherstov and Wu, §2.8][SherstovWu2019]. It is invariant under negating `f` (`signRank_not`) and
exchanging the players (`signRank_swap`), does not increase on submatrices
(`signRank_comap_le`), and is at most the rank of the sign matrix (`signRank_le_rank_signMatrix`).
A sign-representation of least rank factors through `signRank f` dimensions
(`exists_mul_signRepresents`), and by scaling and rounding every factorization can be replaced by
an integer one (`exists_int_mul_signRepresents`).

The sign-rank can be much smaller than the rank. The communication matrix of equality on `n`
inputs is the identity, of rank `n`, but its sign-rank is at most three: for an injective
numbering `e` of the inputs, the matrix `(e x - e y) ^ 2 - 1 / 4` sign-represents equality and
has rank at most three (`signRank_equality_le_three`). With three or more inputs it is at least
two (`two_le_signRank_equality`), and for four or more it is at least three
(`three_le_signRank_equality`), hence equal to three (`signRank_equality_eq_three`), the sign-rank
step of Claim 3 in [Alon, Moran and Yehudayoff][AlonMoranYehudayoff2016] (`arXiv:1503.07648v2`,
§1.2 and §3.2.1; the VC-dimension part of Claim 3 is tracked in
[#3262](https://github.com/cslib-community/cslib-frontier/issues/3262)).

The sign-rank characterizes unbounded-error communication; see
`CslibFrontier.Computability.Communication.PaturiSimon`.

## Main definitions

* `Cslib.Communication.SignRepresents`: a real matrix sign-represents a Boolean function.
* `Cslib.Communication.signRank`: the sign-rank of a Boolean function.

## Main results

* `Cslib.Communication.signRank_le_rank`, `Cslib.Communication.signRank_le_iff`: sign-rank in terms
  of sign-representations.
* `Cslib.Communication.signRank_le_rank_signMatrix`,
  `Cslib.Communication.signRank_le_rank_communicationMatrix_add_one`: sign-rank is at most rank.
* `Cslib.Communication.signRank_comap_le`: monotonicity under submatrices.
* `Cslib.Communication.exists_mul_signRepresents`,
  `Cslib.Communication.exists_int_mul_signRepresents`: real and integer factorizations.
* `Cslib.Communication.signRank_equality_le_three`,
  `Cslib.Communication.two_le_signRank_equality`,
  `Cslib.Communication.three_le_signRank_equality`,
  `Cslib.Communication.signRank_equality_eq_three`: bounds and exact value for equality, the
  sign-rank step of Claim 3 in [Alon, Moran and Yehudayoff][AlonMoranYehudayoff2016].
* `Cslib.Communication.signRank_le_of_realThreshold`: rank-sum sign-rank bound for real linear
  thresholds over arbitrary Boolean functions.

## References

* [R. Paturi and J. Simon, *Probabilistic communication complexity*][PaturiSimon1986]
* [A. A. Sherstov and P. Wu, *Near-optimal lower bounds on the threshold degree and sign-rank of
  AC⁰*][SherstovWu2019]
* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
-/

open Finset Matrix Filter Topology

public section

namespace Cslib.Communication

variable {X Y X' Y' : Type*}

/-- A real matrix `A` *sign-represents* a Boolean function `f` when each of its entries has the
sign of the corresponding entry of the sign matrix of `f`: negative where `f` is true and positive
where `f` is false. In particular every entry is nonzero. -/
@[expose] def SignRepresents (A : Matrix X Y ℝ) (f : X → Y → Bool) : Prop :=
  ∀ x y, 0 < signMatrix ℝ f x y * A x y

namespace SignRepresents

variable {A : Matrix X Y ℝ} {f : X → Y → Bool}

/-- Sign-representation entry by entry. -/
theorem iff_lt : SignRepresents A f ↔ ∀ x y, if f x y then A x y < 0 else 0 < A x y := by
  refine forall₂_congr fun x y => ?_
  by_cases h : f x y <;> simp [h]

theorem neg_of_true (hA : SignRepresents A f) {x : X} {y : Y} (h : f x y = true) : A x y < 0 := by
  simpa [h] using iff_lt.mp hA x y

theorem pos_of_false (hA : SignRepresents A f) {x : X} {y : Y} (h : f x y = false) :
    0 < A x y := by
  simpa [h] using iff_lt.mp hA x y

theorem ne_zero (hA : SignRepresents A f) (x : X) (y : Y) : A x y ≠ 0 := by
  cases h : f x y
  · exact (hA.pos_of_false h).ne'
  · exact (hA.neg_of_true h).ne

/-- Scaling by a positive constant preserves sign-representation. -/
theorem smul (hA : SignRepresents A f) {c : ℝ} (hc : 0 < c) : SignRepresents (c • A) f :=
  fun x y => by simpa [mul_left_comm] using mul_pos hc (hA x y)

/-- Negating a matrix sign-represents the negated function. -/
theorem neg (hA : SignRepresents A f) : SignRepresents (-A) fun x y => !f x y := by
  intro x y
  have := hA x y
  cases h : f x y <;> simp_all

/-- Transposing a matrix sign-represents the function with its arguments exchanged. -/
theorem transpose (hA : SignRepresents A f) : SignRepresents Aᵀ fun y x => f x y :=
  fun y x => hA x y

/-- Submatrices sign-represent the restricted function. -/
theorem submatrix (hA : SignRepresents A f) (a : X' → X) (b : Y' → Y) :
    SignRepresents (A.submatrix a b) fun x y => f (a x) (b y) :=
  fun x y => hA (a x) (b y)

end SignRepresents

/-- The sign matrix of `f` sign-represents `f`. -/
theorem signRepresents_signMatrix (f : X → Y → Bool) : SignRepresents (signMatrix ℝ f) f := by
  intro x y
  by_cases h : f x y <;> simp [h]

/-- The *sign-rank* of a Boolean function `f` on a finite column set `Y`: the least rank of a real
matrix that sign-represents `f` [Sherstov and Wu, §2.8][SherstovWu2019]. The sign matrix itself is
such a matrix, so the infimum is attained (`exists_signRepresents_rank_eq`), and `[Finite Y]`
ensures every `Matrix X Y ℝ` has finite rank so `Matrix.rank` (`cRank.toNat`) never collapses
infinite-rank representations to `0`. -/
-- Finiteness restricts the public domain; `Matrix.rank` (`cRank.toNat`) itself does not require it.
@[nolint unusedArguments]
noncomputable def signRank [Finite Y] (f : X → Y → Bool) : ℕ :=
  sInf {r | ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = r}

variable {f : X → Y → Bool}

theorem signRank_le_rank [Finite Y] {A : Matrix X Y ℝ} (hA : SignRepresents A f) :
    signRank f ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Some sign-representation has rank exactly the sign-rank. -/
theorem exists_signRepresents_rank_eq [Finite Y] (f : X → Y → Bool) :
    ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = signRank f :=
  Nat.sInf_mem (s := {r | ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank = r})
    ⟨_, signMatrix ℝ f, signRepresents_signMatrix f, rfl⟩

theorem signRank_le_iff [Finite Y] {r : ℕ} :
    signRank f ≤ r ↔ ∃ A : Matrix X Y ℝ, SignRepresents A f ∧ A.rank ≤ r := by
  refine ⟨fun h => ?_, fun ⟨A, hA, hr⟩ => (signRank_le_rank hA).trans hr⟩
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  exact ⟨A, hA, hr ▸ h⟩

theorem le_signRank_iff [Finite Y] {r : ℕ} :
    r ≤ signRank f ↔ ∀ A : Matrix X Y ℝ, SignRepresents A f → r ≤ A.rank := by
  refine ⟨fun h A hA => h.trans (signRank_le_rank hA), fun h => ?_⟩
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  exact hr ▸ h A hA

/-- A sign-representation by a product through `k` dimensions bounds the sign-rank by `k`. -/
theorem signRank_le_card_of_mul [Finite Y] {ι : Type*} [Fintype ι] {U : Matrix X ι ℝ}
    {V : Matrix ι Y ℝ} (h : SignRepresents (U * V) f) : signRank f ≤ Fintype.card ι :=
  (signRank_le_rank h).trans ((Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U))

/-- **Sign-rank factorization**: `f` is sign-represented by a product through `signRank f`
dimensions. -/
theorem exists_mul_signRepresents [Finite Y] (f : X → Y → Bool) :
    ∃ (U : Matrix X (Fin (signRank f)) ℝ) (V : Matrix (Fin (signRank f)) Y ℝ),
      SignRepresents (U * V) f := by
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank A
  let e : Fin (signRank f) ≃ Fin A.rank := finCongr hr.symm
  refine ⟨C.submatrix id e, D.submatrix e id, ?_⟩
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← hCD]
  exact hA

/-- The sign-rank is at most the rank of the sign matrix. -/
theorem signRank_le_rank_signMatrix [Finite Y] (f : X → Y → Bool) :
    signRank f ≤ (signMatrix ℝ f).rank :=
  signRank_le_rank (signRepresents_signMatrix f)

/-- The sign-rank is at most the rank of the communication matrix plus one. -/
theorem signRank_le_rank_communicationMatrix_add_one [Finite Y] (f : X → Y → Bool) :
    signRank f ≤ (communicationMatrix ℝ f).rank + 1 :=
  (signRank_le_rank_signMatrix f).trans (rank_signMatrix_le f)

/-- The sign-rank is at most the number of columns. -/
theorem signRank_le_card_right [Fintype Y] (f : X → Y → Bool) : signRank f ≤ Fintype.card Y :=
  (signRank_le_rank_signMatrix f).trans (Matrix.rank_le_card_width _)

/-- The sign-rank is at most the number of rows. -/
theorem signRank_le_card_left [Fintype X] [Finite Y] (f : X → Y → Bool) :
    signRank f ≤ Fintype.card X :=
  (signRank_le_rank_signMatrix f).trans (Matrix.rank_le_card_height _)

/-- **Monotonicity under submatrices**: restricting (or repeating) rows and columns does not
increase the sign-rank. -/
theorem signRank_comap_le [Finite Y] [Finite Y'] (f : X → Y → Bool) (a : X' → X) (b : Y' → Y) :
    signRank (fun x y => f (a x) (b y)) ≤ signRank f := by
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  exact (signRank_le_rank (hA.submatrix a b)).trans
    (hr ▸ Matrix.rank_submatrix_le_of_finite_width A a b)

/-- Negating a function does not change its sign-rank. -/
@[simp] theorem signRank_not [Finite Y] (f : X → Y → Bool) :
    signRank (fun x y => !f x y) = signRank f := by
  have key (g : X → Y → Bool) : signRank (fun x y => !g x y) ≤ signRank g := by
    obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq g
    exact (signRank_le_rank hA.neg).trans (by rw [Cslib.ForMathlib.Matrix.rank_neg, hr])
  refine le_antisymm (key f) ?_
  simpa using key fun x y => !f x y

private theorem signRank_swap_le [Finite Y] [Finite X] (f : X → Y → Bool) :
    signRank (fun y x => f x y) ≤ signRank f := by
  obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
  exact (signRank_le_rank hA.transpose).trans (by rw [Matrix.rank_transpose, hr])

/-- Exchanging the arguments does not change the sign-rank. -/
theorem signRank_swap [Finite Y] [Finite X] (f : X → Y → Bool) :
    signRank (fun y x => f x y) = signRank f :=
  le_antisymm (signRank_swap_le f) (signRank_swap_le fun y x => f x y)

/-- When both players have inputs, the sign-rank is positive: the zero matrix sign-represents
nothing. -/
theorem signRank_pos [Finite Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    0 < signRank f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine le_signRank_iff.mpr fun A hA => Nat.pos_of_ne_zero fun h => ?_
  exact hA.ne_zero x y (by rw [Matrix.rank_eq_zero_iff.mp h, Matrix.zero_apply])

/-- If `f` has sign-rank at most one, it is sign-represented by a product `u x * v y`. -/
theorem exists_mul_of_signRank_le_one [Finite Y] [Nonempty X] [Nonempty Y] (h : signRank f ≤ 1) :
    ∃ (u : X → ℝ) (v : Y → ℝ), ∀ x y, 0 < signMatrix ℝ f x y * (u x * v y) := by
  have h1 : signRank f = 1 := le_antisymm h (signRank_pos f)
  obtain ⟨U, V, hUV⟩ := exists_mul_signRepresents f
  have : Unique (Fin (signRank f)) := by rw [h1]; infer_instance
  refine ⟨fun x => U x default, fun y => V default y, fun x y => ?_⟩
  simpa [SignRepresents, Matrix.mul_apply] using hUV x y

/-! ### Integer sign-representations -/

/-- `⌊N z⌋ / N → z` as `N → ∞`. -/
private theorem tendsto_floor_mul_div (z : ℝ) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * z⌋ : ℝ) / N) atTop (𝓝 z) := by
  have h1 : Tendsto (fun N : ℕ => z - 1 / (N : ℝ)) atTop (𝓝 z) := by
    have := (tendsto_const_nhds (x := z) (f := (atTop : Filter ℕ))).sub
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN', sub_mul, one_div, inv_mul_cancel₀ hN'.ne']
    linarith [Int.sub_one_lt_floor ((N : ℝ) * z)]
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN']
    linarith [Int.floor_le ((N : ℝ) * z)]

/-- **Integer sign-representations.** If a product `U * V` of real matrices through `ι`
sign-represents `f` on finite sets of inputs, so does a product of integer matrices through the
same `ι`: for large `N`, the matrices `⌊N U⌋` and `⌊N V⌋` have a product within `o(N ^ 2)` of
`N ^ 2 (U * V)`, whose entries are bounded away from zero. -/
theorem exists_int_mul_signRepresents [Finite X] [Finite Y] {ι : Type*} [Fintype ι]
    {U : Matrix X ι ℝ} {V : Matrix ι Y ℝ} (h : SignRepresents (U * V) f) :
    ∃ (U' : Matrix X ι ℤ) (V' : Matrix ι Y ℤ), SignRepresents ((U' * V').map (↑)) f := by
  have hlim : ∀ x y, Tendsto (fun N : ℕ => signMatrix ℝ f x y *
      ∑ i, (⌊(N : ℝ) * U x i⌋ : ℝ) / N * ((⌊(N : ℝ) * V i y⌋ : ℝ) / N)) atTop
      (𝓝 (signMatrix ℝ f x y * (U * V) x y)) := fun x y =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      (tendsto_floor_mul_div _).mul (tendsto_floor_mul_div _))
  have hev : ∀ᶠ N : ℕ in atTop, ∀ x y, 0 < signMatrix ℝ f x y *
      ∑ i, (⌊(N : ℝ) * U x i⌋ : ℝ) / N * ((⌊(N : ℝ) * V i y⌋ : ℝ) / N) := by
    simp only [eventually_all]
    exact fun x y => (hlim x y).eventually (lt_mem_nhds (h x y))
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨Matrix.of fun x i => ⌊(N : ℝ) * U x i⌋, Matrix.of fun i y => ⌊(N : ℝ) * V i y⌋,
    fun x y => ?_⟩
  have hxy := hN x y
  have heq : ∑ i, (⌊(N : ℝ) * U x i⌋ : ℝ) / N * ((⌊(N : ℝ) * V i y⌋ : ℝ) / N) =
      (∑ i, (⌊(N : ℝ) * U x i⌋ : ℝ) * ⌊(N : ℝ) * V i y⌋) / (N : ℝ) ^ 2 := by
    sum_ring
  rw [heq, mul_div_assoc'] at hxy
  rcases div_pos_iff.mp hxy with ⟨h1, _⟩ | ⟨_, h2⟩
  · simpa [Matrix.mul_apply] using h1
  · exact absurd h2 (not_lt.mpr (sq_nonneg _))

/-! ### Equality -/

/-- **Equality has sign-rank at most three**: for an injective numbering `e` of the inputs, the
matrix `(e x - e y) ^ 2 - 1 / 4` sign-represents equality and has rank at most three. -/
theorem signRank_equality_le_three [Finite Y] [DecidableEq Y] :
    signRank (equality (X := Y)) ≤ 3 := by
  classical
  have := Fintype.ofFinite Y
  let e : Y → ℝ := fun y => (Fintype.equivFin Y y : ℕ)
  have he : ∀ x y, x ≠ y → 1 ≤ (e x - e y) ^ 2 := by
    intro x y hxy
    have hne : (Fintype.equivFin Y x : ℕ) ≠ Fintype.equivFin Y y := fun h =>
      hxy ((Fintype.equivFin Y).injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · dsimp only [e]; cast_nlinarith
    · dsimp only [e]; cast_nlinarith
  let U : Matrix Y (Fin 3) ℝ := Matrix.of fun x i => ![e x ^ 2 - 1 / 4, e x, 1] i
  let V : Matrix (Fin 3) Y ℝ := Matrix.of fun i y => ![1, -2 * e y, e y ^ 2] i
  have hUV : ∀ x y, (U * V) x y = (e x - e y) ^ 2 - 1 / 4 := by
    intro x y
    simp only [Matrix.mul_apply, Fin.sum_univ_three, U, V, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have h : SignRepresents (U * V) equality := by
    refine SignRepresents.iff_lt.mpr fun x y => ?_
    rw [hUV]
    by_cases hxy : x = y
    · subst hxy; simp [equality]
    · have := he x y hxy
      simp only [equality, hxy, decide_false, Bool.false_eq_true, ite_false]
      linarith
  simpa using signRank_le_card_of_mul h

/-- On three or more inputs, equality has sign-rank at least two: a product `u x * v y` takes the
same sign on two rows `x₁ ≠ x₂` with `u x₁`, `u x₂` of the same sign, but equality separates them
in column `x₁`. -/
theorem two_le_signRank_equality [Fintype Y] [DecidableEq Y] (hY : 2 < Fintype.card Y) :
    2 ≤ signRank (equality (X := Y)) := by
  by_contra! hlt
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hY
  have : Nonempty Y := ⟨a⟩
  obtain ⟨u, v, h⟩ := exists_mul_of_signRank_le_one (f := equality (X := Y)) (by omega)
  have hu : ∀ x, u x ≠ 0 := fun x hx => by simpa [hx] using h x x
  -- Two distinct rows `x₁ ≠ x₂` have `u x₁ * u x₂ < 0`: column `x₁` separates them.
  have key : ∀ x₁ x₂, x₁ ≠ x₂ → u x₁ * u x₂ < 0 := by
    intro x₁ x₂ hne
    have h₁ : u x₁ * v x₁ < 0 := by simpa [equality] using h x₁ x₁
    have h₂ : 0 < u x₂ * v x₁ := by simpa [equality, Ne.symm hne] using h x₂ x₁
    refine lt_of_le_of_ne (not_lt.mp fun hpos => ?_) (mul_ne_zero (hu x₁) (hu x₂))
    have e : (u x₁ * v x₁) * (u x₂ * v x₁) = (u x₁ * u x₂) * v x₁ ^ 2 := by ring
    linarith [mul_neg_of_neg_of_pos h₁ h₂, mul_nonneg hpos.le (sq_nonneg (v x₁))]
  have e : (u a * u b) * (u a * u c) * (u b * u c) = (u a * u b * u c) ^ 2 := by ring
  linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (key a b hab) (key a c hac))
    (key b c hbc), sq_nonneg (u a * u b * u c)]

/-- On four or more inputs, equality has sign-rank at least three: in a rank-two factorization
`U * V` on four inputs, the first three rows of `U` satisfy a nontrivial linear relation in `ℝ²`;
testing that relation against the fourth column of `V` rules out coefficients all of one sign, and
testing against the first three columns rules out a single positive or single negative
coefficient. -/
theorem three_le_signRank_equality [Fintype Y] [DecidableEq Y] (hY : 3 < Fintype.card Y) :
    3 ≤ signRank (equality (X := Y)) := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have heq : (fun x y : Fin 4 => equality (e x) (e y)) = equality := by
    ext x y
    simp [equality, e.injective.eq_iff]
  suffices h4 : 3 ≤ signRank (equality (X := Fin 4)) from
    h4.trans (heq ▸ signRank_comap_le equality e e)
  by_contra! hlt
  have hr : signRank (equality (X := Fin 4)) = 2 :=
    le_antisymm (by omega) (two_le_signRank_equality (by decide))
  obtain ⟨U₀, V₀, hUV₀⟩ := exists_mul_signRepresents (equality (X := Fin 4))
  let U := U₀.submatrix id (finCongr hr.symm)
  let V := V₀.submatrix (finCongr hr.symm) id
  have hUV : SignRepresents (U * V) equality := by
    rwa [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  set M := U * V
  have hdiag (x : Fin 4) : M x x < 0 := hUV.neg_of_true (by simp [equality])
  have hoff {x y : Fin 4} (hxy : x ≠ y) : 0 < M x y := hUV.pos_of_false (by simp [equality, hxy])
  obtain ⟨c, hc0, hck⟩ : ∃ c : Fin 3 → ℝ, (c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0) ∧
      ∀ k : Fin 2, c 0 * U 0 k + c 1 * U 1 k + c 2 * U 2 k = 0 := by
    suffices ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) ∧ a * U 0 0 + b * U 1 0 + d * U 2 0 = 0 ∧
        a * U 0 1 + b * U 1 1 + d * U 2 1 = 0 by
      obtain ⟨a, b, d, h0, h1, h2⟩ := this
      exact ⟨![a, b, d], h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩
    by_cases hd : U 0 0 * U 1 1 - U 1 0 * U 0 1 = 0
    · by_cases hu0 : U 0 0 = 0
      · have hu1 : U 0 1 ≠ 0 := fun h => by
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two, hu0, h] using (hdiag 0).ne
        exact ⟨U 1 1, -U 0 1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hu1)), by linarith, by ring⟩
      · exact ⟨U 1 0, -U 0 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hu0)), by ring, by linarith⟩
    · exact ⟨U 1 0 * U 2 1 - U 2 0 * U 1 1, U 2 0 * U 0 1 - U 0 0 * U 2 1,
        U 0 0 * U 1 1 - U 1 0 * U 0 1, Or.inr (Or.inr hd), by ring, by ring⟩
  have hM (y : Fin 4) : c 0 * M 0 y + c 1 * M 1 y + c 2 * M 2 y = 0 := by
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    linarith [mul_eq_zero_of_left (hck 0) (V 0 y), mul_eq_zero_of_left (hck 1) (V 1 y)]
  have no_rel (d₀ d₁ d₂ : ℝ) (hd : ∀ y : Fin 4, d₀ * M 0 y + d₁ * M 1 y + d₂ * M 2 y = 0) :
      ¬(0 < d₀ ∧ d₁ ≤ 0 ∧ d₂ ≤ 0) ∧ ¬(d₀ ≤ 0 ∧ 0 < d₁ ∧ d₂ ≤ 0) ∧
      ¬(d₀ ≤ 0 ∧ d₁ ≤ 0 ∧ 0 < d₂) ∧ ¬(0 ≤ d₀ ∧ 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 < d₀ + d₁ + d₂) :=
    ⟨fun ⟨p₀, p₁, p₂⟩ => by
      nlinarith [hd 0, hdiag 0, hoff (by decide : (1 : Fin 4) ≠ 0),
        hoff (by decide : (2 : Fin 4) ≠ 0)],
     fun ⟨p₀, p₁, p₂⟩ => by
      nlinarith [hd 1, hoff (by decide : (0 : Fin 4) ≠ 1), hdiag 1,
        hoff (by decide : (2 : Fin 4) ≠ 1)],
     fun ⟨p₀, p₁, p₂⟩ => by
      nlinarith [hd 2, hoff (by decide : (0 : Fin 4) ≠ 2),
        hoff (by decide : (1 : Fin 4) ≠ 2), hdiag 2],
     fun ⟨p₀, p₁, p₂, ps⟩ => by
      have hpos : 0 < d₀ ∨ 0 < d₁ ∨ 0 < d₂ := by by_contra!; linarith
      rcases hpos with h | h | h <;>
        nlinarith [hd 3, hoff (by decide : (0 : Fin 4) ≠ 3),
          hoff (by decide : (1 : Fin 4) ≠ 3), hoff (by decide : (2 : Fin 4) ≠ 3)]⟩
  obtain ⟨hp0, hp1, hp2, hps⟩ := no_rel (c 0) (c 1) (c 2) hM
  obtain ⟨hn0, hn1, hn2, hns⟩ := no_rel (-c 0) (-c 1) (-c 2) fun y => by linarith [hM y]
  rcases le_or_gt (c 0) 0 with h0 | h0 <;>
    rcases le_or_gt (c 1) 0 with h1 | h1 <;>
    rcases le_or_gt (c 2) 0 with h2 | h2
  · exact hns ⟨by linarith, by linarith, by linarith, by
      rcases hc0 with h | h | h <;>
        [have := lt_of_le_of_ne h0 h; have := lt_of_le_of_ne h1 h; have := lt_of_le_of_ne h2 h] <;>
        linarith⟩
  · exact hp2 ⟨h0, h1, h2⟩
  · exact hp1 ⟨h0, h1, h2⟩
  · rcases eq_or_lt_of_le h0 with h0' | h0'
    · exact hps ⟨by linarith, h1.le, h2.le, by linarith⟩
    · exact hn0 ⟨by linarith, by linarith, by linarith⟩
  · exact hp0 ⟨h0, h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact hps ⟨h0.le, by linarith, h2.le, by linarith⟩
    · exact hn1 ⟨by linarith, by linarith, by linarith⟩
  · rcases eq_or_lt_of_le h2 with h2' | h2'
    · exact hps ⟨h0.le, h1.le, by linarith, by linarith⟩
    · exact hn2 ⟨by linarith, by linarith, by linarith⟩
  · exact hps ⟨h0.le, h1.le, h2.le, by linarith⟩

/-- The sign-rank step of Claim 3 in [Alon, Moran and Yehudayoff][AlonMoranYehudayoff2016]
(`arXiv:1503.07648v2`, §1.2 and §3.2.1): on four or more inputs, equality has sign-rank three. The
source states Claim 3 for the `N × N` signed identity matrix (`+1` on the diagonal and `-1` off
the diagonal, i.e. `-signMatrix ℝ equality`, which has the same sign-rank by `signRank_not`), and
pairs it with a VC-dimension assertion not formalized here (see
[#3262](https://github.com/cslib-community/cslib-frontier/issues/3262)). -/
theorem signRank_equality_eq_three [Fintype Y] [DecidableEq Y] (hY : 3 < Fintype.card Y) :
    signRank (equality (X := Y)) = 3 :=
  le_antisymm signRank_equality_le_three (three_le_signRank_equality hY)

/-- **Rank-sum sign-rank bound for real linear threshold combinations**: if
`f x y = decide (θ ≤ ∑ j, w j * (g j x y).toNat)` on `X × Y` with `Y` finite for arbitrary real
weights `w : ι → ℝ` and threshold `θ : ℝ`, then shifting `θ` downward by half the smallest positive
deficit over `{0, 1}^ι` gives a real matrix strictly sign-representing `f` of rank at most
`1 + ∑ j, (communicationMatrix ℝ (g j)).rank`. -/
theorem signRank_le_of_realThreshold {ι : Type*} [Finite Y] [Fintype ι]
    (w : ι → ℝ) (θ : ℝ) (g : ι → X → Y → Bool) :
    signRank (fun x y => decide (θ ≤ ∑ j : ι, w j * ((g j x y).toNat : ℝ))) ≤
      1 + ∑ j : ι, (communicationMatrix ℝ (g j)).rank := by
  classical
  have := Fintype.ofFinite Y
  let evalB (b : ι → Bool) : ℝ := ∑ j : ι, w j * ((b j).toNat : ℝ)
  let S (x : X) (y : Y) : ℝ := evalB fun j => g j x y
  let negSet : Finset (ι → Bool) := univ.filter fun b => evalB b < θ
  let δ : ℝ :=
    if hne : negSet.Nonempty then
      (negSet.image fun b => θ - evalB b).min' (hne.image _) / 2
    else 1
  have hδ_pos : 0 < δ := by
    simp only [δ]
    split_ifs with hne
    · obtain ⟨b, hb, hbeq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (negSet.image fun b => θ - evalB b) (hne.image _))
      have hsb : evalB b < θ := (mem_filter.mp hb).2
      linarith
    · norm_num
  have hδ_neg (x : X) (y : Y) (hneg : S x y < θ) : 2 * δ ≤ θ - S x y := by
    let b : ι → Bool := fun j => g j x y
    have hmem : b ∈ negSet := mem_filter.mpr ⟨mem_univ _, hneg⟩
    have hne : negSet.Nonempty := ⟨b, hmem⟩
    simp only [δ, hne, dite_true]
    have hmin := Finset.min'_le (negSet.image fun b => θ - evalB b) (θ - evalB b)
      (Finset.mem_image.mpr ⟨b, hmem, rfl⟩)
    linarith
  let C : Matrix X Y ℝ := Matrix.vecMulVec (fun _ : X => θ - δ) (fun _ : Y => (1 : ℝ))
  let A : Matrix X Y ℝ := C - ∑ j : ι, w j • communicationMatrix ℝ (g j)
  have hA (x : X) (y : Y) : A x y = (θ - δ) - S x y := by
    simp only [A, C, S, evalB, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_one, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, communicationMatrix_apply]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    cases g j x y <;> norm_num
  have hrep : SignRepresents A (fun x y => decide (θ ≤ S x y)) := by
    rw [SignRepresents.iff_lt]
    intro x y
    rw [hA x y]
    by_cases hle : θ ≤ S x y
    · simp only [hle, decide_true, ite_true]; linarith
    · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
      linarith [hδ_neg x y (not_le.mp hle)]
  have hsum : (∑ j : ι, w j • communicationMatrix ℝ (g j)).rank ≤
      ∑ j : ι, (communicationMatrix ℝ (g j)).rank := by
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans
        (Nat.add_le_add (Matrix.rank_smul_le _ _) ih)
  exact (signRank_le_rank hrep).trans
    ((Matrix.rank_sub_le _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) hsum))

end Cslib.Communication

end
