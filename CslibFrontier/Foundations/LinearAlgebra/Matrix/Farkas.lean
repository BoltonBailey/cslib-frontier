/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Farkas.lean`)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Farkas' lemma over linearly ordered fields

A finite system of linear inequalities over a linearly ordered field has no solution exactly when
some nonnegative combination of its rows reads `0 ≤ c` with `c < 0`. The proofs eliminate all
variables by Fourier–Motzkin elimination (`Matrix.FourierMotzkin.exists_projection`), so they hold
over every linearly ordered field, including `ℚ`, and need no topology.

Mathlib proves a topological Farkas lemma for closed convex cones in real locally convex spaces
(`ProperCone.hyperplane_separation`). Its algebraic cone duality `PointedCone.dual` has no Farkas
or Minkowski–Weyl theorem for finitely generated cones. The polyhedral statements below cover
that gap for matrices over an arbitrary linearly ordered field.

See also [DvorakKolmogorov2024], an independent Lean 4 formalization of Farkas-type theorems and
linear-programming duality over linearly ordered fields, with extensions to infinite values.

## Main definitions

* `Cslib.ForMathlib.Matrix.SparseFarkasCertificate`: verified sparse Farkas infeasibility
  certificate (`0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y < 0`, and support cardinality at most `A.rank + 1`),
  together with `Cslib.ForMathlib.Matrix.SparseFarkasCertificate.excludes`.

## Main results

* `Matrix.exists_mulVec_le_iff`: `A *ᵥ x ≤ b` is solvable iff `0 ≤ y ⬝ᵥ b` for every `y ≥ 0`
  with `y ᵥ* A = 0`.
* `Matrix.not_exists_mulVec_le_iff`: the certificate form, `A *ᵥ x ≤ b` is infeasible iff
  there is `y ≥ 0` with `y ᵥ* A = 0` and `y ⬝ᵥ b < 0`.
* `Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff`: the equality form, `A *ᵥ x = b` has a
  solution `x ≥ 0` iff `0 ≤ y ⬝ᵥ b` whenever `0 ≤ y ᵥ* A`.
* `Matrix.not_exists_nonneg_mulVec_eq_iff`: its certificate form.
* `Matrix.exists_prob_mulVec_le_zero_iff`: the simplex form, some probability vector `x` has
  `A *ᵥ x ≤ 0` iff no `y ≥ 0` has `1 ≤ (y ᵥ* A) j` for every column `j`.
* `Cslib.ForMathlib.Matrix.exists_nonneg_ne_zero_mulVec_le_zero_iff`: cone form of Ville's
  alternative, some nonzero `x ≥ 0` has `A *ᵥ x ≤ 0` iff no `y ≥ 0` has `0 < (y ᵥ* A) j` for every
  column `j`.
* `Cslib.ForMathlib.Matrix.exists_le_mulVec_and_dotProduct_le_iff_prob`: moment-constrained
  probability-simplex sandwich Farkas alternative.
* `Cslib.ForMathlib.Matrix.exists_linearIndepOn_nonneg_sum`,
  `Cslib.ForMathlib.Matrix.exists_linearIndepOn_convex_sum_le`: conic and objective-preserving
  Carathéodory support compression over arbitrary linearly ordered fields.
* `Cslib.ForMathlib.Matrix.exists_sparse_farkas_certificate_supported`,
  `Cslib.ForMathlib.Matrix.exists_mulVec_le_or_sparse_farkas`: normalized sparse Farkas certificates
  (`b ⬝ᵥ z = -1`, support size at most `A.rank + 1`).

## References

* [DvorakKolmogorov2024]
* [MatousekGartner2007], Sections 6.4 and 6.7
* [Schrijver1986], Section 7.3, Corollaries 7.1d and 7.1e
* [Ziegler1995], Section 1.4
-/

public section

open Matrix

namespace Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Farkas' lemma** for systems of inequalities: `A *ᵥ x ≤ b` has a solution iff every
nonnegative combination `y` of the rows with `y ᵥ* A = 0` satisfies `0 ≤ y ⬝ᵥ b`
[Schrijver1986, Corollary 7.1e]. -/
theorem exists_mulVec_le_iff (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, A *ᵥ x ≤ b) ↔ ∀ y, 0 ≤ y → y ᵥ* A = 0 → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx⟩ y hy hyA
    have := dotProduct_le_dotProduct_of_nonneg_left hx hy
    rwa [dotProduct_mulVec, hyA, zero_dotProduct] at this
  · intro h
    obtain ⟨ρ, _, T, hT, hTA, hiff⟩ :=
      FourierMotzkin.exists_projection A (0 : Matrix ι PEmpty.{1} K) b
    obtain ⟨x, hx⟩ := (hiff fun j => j.elim).2 fun r => by
      rw [Matrix.mul_zero, zero_mulVec, Pi.zero_apply]
      exact h (T r) (hT r) (congr_fun hTA r)
    exact ⟨x, by rwa [zero_mulVec, add_zero] at hx⟩

/-- **Farkas' lemma**, certificate form: `A *ᵥ x ≤ b` is infeasible iff some `y ≥ 0` has
`y ᵥ* A = 0` and `y ⬝ᵥ b < 0` [Schrijver1986, Corollary 7.1e]. -/
theorem not_exists_mulVec_le_iff (A : Matrix ι κ K) (b : ι → K) :
    (¬∃ x, A *ᵥ x ≤ b) ↔ ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  rw [exists_mulVec_le_iff]
  push Not
  rfl

end Matrix

namespace Cslib.ForMathlib.Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Farkas' lemma**, equality form: `A *ᵥ x = b` has a solution `x ≥ 0` iff `0 ≤ y ⬝ᵥ b` for
every `y` with `0 ≤ y ᵥ* A` [Schrijver1986, Corollary 7.1d]. -/
theorem exists_nonneg_mulVec_eq_iff (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∀ y, 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b := by
  classical
  refine ⟨fun ⟨x, hx, hAx⟩ y hy =>
    hAx ▸ dotProduct_mulVec y A x ▸ dotProduct_nonneg_of_nonneg hy hx, fun h => ?_⟩
  -- `A x = b` and `x ≥ 0` as the system `A x ≤ b`, `-A x ≤ -b`, `-x ≤ 0`
  let M : Matrix (ι ⊕ ι ⊕ κ) κ K := fromRows A (fromRows (-A) (-1))
  let r : ι ⊕ ι ⊕ κ → K := Sum.elim b (Sum.elim (-b) 0)
  obtain ⟨x, hx⟩ := (exists_mulVec_le_iff M r).2 fun w hw hwM => by
    have hwM' : (w ∘ Sum.inl - (w ∘ Sum.inr) ∘ Sum.inl) ᵥ* A = (w ∘ Sum.inr) ∘ Sum.inr := by
      simp only [M, vecMul_fromRows, vecMul_neg, vecMul_one] at hwM
      rw [sub_vecMul]
      linear_combination hwM
    have hw0 : 0 ≤ (w ∘ Sum.inl - (w ∘ Sum.inr) ∘ Sum.inl) ᵥ* A := by
      rw [hwM']
      exact fun k => hw _
    have hy := h _ hw0
    rw [sub_dotProduct] at hy
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr (w ∘ Sum.inr)]
    simp only [r, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_zero, add_zero]
    linarith
  refine ⟨x, fun k => ?_, le_antisymm (fun i => hx (.inl i)) fun i => ?_⟩
  · simpa only [M, r, fromRows_mulVec, neg_mulVec, one_mulVec, Sum.elim_inr, Pi.neg_apply,
      Pi.zero_apply, neg_nonpos] using hx (.inr (.inr k))
  · simpa only [M, r, fromRows_mulVec, neg_mulVec, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply,
      neg_le_neg_iff] using hx (.inr (.inl i))

end Cslib.ForMathlib.Matrix

namespace Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Farkas' lemma**, equality certificate form: `A *ᵥ x = b` has no solution `x ≥ 0` iff some
`y` has `0 ≤ y ᵥ* A` and `y ⬝ᵥ b < 0` [Schrijver1986, Corollary 7.1d]. -/
theorem not_exists_nonneg_mulVec_eq_iff (A : Matrix ι κ K) (b : ι → K) :
    (¬∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∃ y, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0 := by
  rw [Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff]
  push Not
  rfl

/-- **Farkas' lemma** over the standard simplex (Ville's alternative): some probability vector `x`
has `A *ᵥ x ≤ 0` iff no `y ≥ 0` has `1 ≤ (y ᵥ* A) j` for every column `j`. -/
theorem exists_prob_mulVec_le_zero_iff (A : Matrix ι κ K) :
    (∃ x : κ → K, 0 ≤ x ∧ ∑ j, x j = 1 ∧ A *ᵥ x ≤ 0) ↔
      ¬ ∃ y : ι → K, 0 ≤ y ∧ ∀ j, 1 ≤ (y ᵥ* A) j := by
  classical
  refine ⟨fun ⟨x, hx, hx1, hAx⟩ ⟨y, hy, hyA⟩ => ?_, fun h => ?_⟩
  · have h1 := dotProduct_le_dotProduct_of_nonneg_right (u := 1) (fun j => hyA j) hx
    have h2 := dotProduct_le_dotProduct_of_nonneg_left hAx hy
    rw [one_dotProduct, hx1, ← dotProduct_mulVec] at h1
    rw [dotProduct_zero] at h2
    exact absurd (h1.trans h2) (by norm_num)
  -- Otherwise the system `A x ≤ 0`, `-x ≤ 0`, `-∑ x ≤ -1` is infeasible; read `y` off its
  -- Farkas certificate.
  by_contra hno
  let M : Matrix (ι ⊕ κ ⊕ Unit) κ K := fromRows A (fromRows (-1) (-replicateRow Unit 1))
  let b : ι ⊕ κ ⊕ Unit → K := Sum.elim 0 (Sum.elim 0 (-1))
  have hinf : ¬ ∃ x, M *ᵥ x ≤ b := by
    rintro ⟨x, hx⟩
    have hA (i) : (A *ᵥ x) i ≤ 0 := by simpa [M, b] using hx (.inl i)
    have hx0 (j) : 0 ≤ x j := by simpa [M, b, neg_mulVec] using hx (.inr (.inl j))
    have hsum : 1 ≤ ∑ j, x j := by
      simpa [M, b, neg_mulVec, replicateRow_mulVec_eq_const, one_dotProduct] using
        hx (.inr (.inr ()))
    have hpos : 0 < ∑ j, x j := zero_lt_one.trans_le hsum
    refine hno ⟨(∑ j, x j)⁻¹ • x, smul_nonneg (inv_nonneg.2 hpos.le) hx0, ?_, fun i => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
    · simpa [mulVec_smul] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (hA i)
  obtain ⟨y, hy, hyA, hyb⟩ := (not_exists_mulVec_le_iff M b).1 hinf
  set t := y (.inr (.inr ()))
  have ht : 0 < t := by simpa [b, dotProduct, Fintype.sum_sum_type, t] using hyb
  refine h ⟨t⁻¹ • (y ∘ Sum.inl), fun i => mul_nonneg (inv_nonneg.2 ht.le) (hy _), fun j => ?_⟩
  have hj := congrFun hyA j
  have ht' : ((y ∘ Sum.inr) ∘ Sum.inr ᵥ* replicateRow Unit 1) j = t := by
    simp [vecMul, dotProduct, t]
  simp only [M, vecMul_fromRows, vecMul_neg, vecMul_one, Pi.add_apply, Pi.neg_apply,
    Pi.zero_apply, Function.comp_apply, ht'] at hj
  simp only [smul_vecMul, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ ht]
  linarith [show (0 : K) ≤ y (.inr (.inl j)) from hy _]

end Matrix

namespace Cslib.ForMathlib.Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Ville's alternative** (cone form): some nonzero `x ≥ 0` satisfies `A *ᵥ x ≤ 0` iff no
`y ≥ 0` satisfies `0 < (y ᵥ* A) j` for every column `j`. -/
theorem exists_nonneg_ne_zero_mulVec_le_zero_iff (A : Matrix ι κ K) :
    (∃ x : κ → K, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x ≤ 0) ↔
      ¬ ∃ y : ι → K, 0 ≤ y ∧ ∀ j, 0 < (y ᵥ* A) j := by
  refine ⟨fun ⟨x, hx, hx0, hAx⟩ ⟨y, hy, hyA⟩ => ?_, fun h => ?_⟩
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
    have hpos : 0 < (y ᵥ* A) ⬝ᵥ x :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hyA j).le (hx j))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hyA j₀) ((hx j₀).lt_of_ne' hj₀)⟩
    have hle : (y ᵥ* A) ⬝ᵥ x ≤ 0 := by
      rw [← dotProduct_mulVec]
      simpa only [dotProduct_zero] using dotProduct_le_dotProduct_of_nonneg_left hAx hy
    exact hpos.not_ge hle
  · obtain ⟨x, hx, hx1, hAx⟩ := (exists_prob_mulVec_le_zero_iff A).2 fun ⟨y, hy, hyA⟩ =>
      h ⟨y, hy, fun j => zero_lt_one.trans_le (hyA j)⟩
    refine ⟨x, hx, fun h0 => ?_, hAx⟩
    simp [h0] at hx1

/-- **Bounded-objective Farkas lemma**: there exists `c` satisfying `f ≤ M *ᵥ c` and
`d ⬝ᵥ c ≤ δ` iff every `w ≥ 0` and `t ≥ 0` with `w ᵥ* M = t • d` satisfy `w ⬝ᵥ f ≤ t * δ`. -/
private theorem exists_le_mulVec_and_dotProduct_le_iff (M : Matrix ι κ K) (f : ι → K) (d : κ → K)
    (δ : K) :
    (∃ c : κ → K, f ≤ M *ᵥ c ∧ d ⬝ᵥ c ≤ δ) ↔
      ∀ (w : ι → K) (t : K), 0 ≤ w → 0 ≤ t → w ᵥ* M = t • d → w ⬝ᵥ f ≤ t * δ := by
  classical
  refine ⟨fun ⟨c, hfc, hdc⟩ w t hw ht hwt => ?_, fun h => ?_⟩
  · have h1 := dotProduct_le_dotProduct_of_nonneg_left hfc hw
    rw [dotProduct_mulVec, hwt, smul_dotProduct, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdc ht)
  · obtain ⟨c, hc⟩ :=
      (exists_mulVec_le_iff (fromRows (-M) (replicateRow Unit d)) (Sum.elim (-f) fun _ => δ)).2
        fun y hy hyA => by
          rw [vecMul_fromRows, vecMul_neg] at hyA
          have hwt : (y ∘ Sum.inl) ᵥ* M = y (.inr ()) • d := by
            ext j
            have hj := congrFun hyA j
            simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
              vecMul, dotProduct, replicateRow_apply, Fintype.univ_punit, Finset.sum_singleton,
              Function.comp_apply] at hj ⊢
            linarith
          have hle := h (y ∘ Sum.inl) (y (.inr ())) (fun i => hy (.inl i)) (hy (.inr ())) hwt
          conv_rhs => rw [← Sum.elim_comp_inl_inr y]
          rw [sumElim_dotProduct_sumElim, dotProduct_neg]
          simp only [dotProduct, Fintype.univ_punit, Finset.sum_singleton,
            Function.comp_apply] at hle ⊢
          linarith
    rw [fromRows_mulVec, Sum.elim_le_elim_iff, neg_mulVec, neg_le_neg_iff,
      replicateRow_mulVec_eq_const] at hc
    exact ⟨c, hc.1, hc.2 ()⟩

/-- **Moment-constrained sandwich Farkas lemma**: if `M *ᵥ c₀ = 1` and `d ⬝ᵥ c₀ = 1`, then
there exists `c` with `f ≤ M *ᵥ c` and `d ⬝ᵥ c ≤ δ` iff every probability vector `p` matching the
moments `p ᵥ* M = d` satisfies `p ⬝ᵥ f ≤ δ`. -/
theorem exists_le_mulVec_and_dotProduct_le_iff_prob (M : Matrix ι κ K) (f : ι → K)
    (d : κ → K) (δ : K) {c₀ : κ → K} (hM₁ : M *ᵥ c₀ = 1) (hd₁ : d ⬝ᵥ c₀ = 1) :
    (∃ c : κ → K, f ≤ M *ᵥ c ∧ d ⬝ᵥ c ≤ δ) ↔
      ∀ p : ι → K, 0 ≤ p → ∑ i, p i = 1 → p ᵥ* M = d → p ⬝ᵥ f ≤ δ := by
  rw [exists_le_mulVec_and_dotProduct_le_iff]
  refine ⟨fun h p hp _ hpM => by
      simpa only [one_mul] using h p 1 hp zero_le_one (by rwa [one_smul]),
    fun h w t hw ht hwt => ?_⟩
  have hsum : ∑ i, w i = t := by
    have h1 := congrArg (· ⬝ᵥ c₀) hwt
    rw [← dotProduct_mulVec, hM₁, dotProduct_one, smul_dotProduct, hd₁, smul_eq_mul, mul_one] at h1
    exact h1
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hw0 : w = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hsum i (Finset.mem_univ i)
    simp [hw0]
  · have hpM : (t⁻¹ • w) ᵥ* M = d := by
      rw [smul_vecMul, hwt, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hp1 : ∑ i, (t⁻¹ • w) i = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ ht_pos.ne']
    have hle := h (t⁻¹ • w) (smul_nonneg (inv_nonneg.2 ht_pos.le) hw) hp1 hpM
    rw [smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ ht_pos] at hle
    simpa only [mul_comm] using hle

section ConicCaratheodory

omit [Fintype ι] [Fintype κ]

private theorem exists_pos_of_sum_zero_of_ne_zero {s : Finset ι} (u : ι → K)
    (hsum : ∑ i ∈ s, u i = 0) (hne : ∃ j ∈ s, u j ≠ 0) : ∃ k ∈ s, 0 < u k := by
  by_contra! hno
  obtain ⟨j, hjs, hjne⟩ := hne
  exact (Finset.sum_neg' hno ⟨j, hjs, lt_of_le_of_ne (hno j hjs) hjne⟩).ne hsum

/-- Eliminate linear dependences among active generators of a nonnegative sum without increasing a
linear objective `c`. -/
private theorem reduce_nonneg_sum {E : Type*} [AddCommGroup E] [Module K E]
    (v : ι → E) (c : ι → K)
    (hdir : ∀ (s : Finset ι), ¬LinearIndepOn K v (s : Set ι) →
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧ 0 ≤ ∑ i ∈ s, g i * c i ∧
        ∃ k ∈ s, 0 < g k)
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • v i) = ∑ i ∈ s, w i • v i ∧
      ∑ i ∈ t, z i * c i ≤ ∑ i ∈ s, w i * c i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih =>
  by_cases hind : LinearIndepOn K v (s : Set ι)
  · exact ⟨s, w, Finset.Subset.rfl, hind, hw, rfl, le_rfl⟩
  obtain ⟨g, hgz, hgc, k, hks, hk⟩ := hdir s hind
  obtain ⟨p, hp, hpmin⟩ := (s.filter fun i => 0 < g i).exists_min_image (fun i => w i / g i)
    ⟨k, Finset.mem_filter.mpr ⟨hks, hk⟩⟩
  obtain ⟨hps, hpg⟩ := Finset.mem_filter.mp hp
  let a := w p / g p
  let w' := fun i => w i - a * g i
  have ha : 0 ≤ a := div_nonneg (hw p hps) hpg.le
  have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi => sub_nonneg.mpr <| by
    by_cases hgi : 0 < g i
    · exact (le_div_iff₀ hgi).mp (hpmin i (Finset.mem_filter.mpr ⟨hi, hgi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hgi)).trans (hw i hi)
  have hpzero : w' p = 0 := by simp [w', a, hpg.ne']
  have heq : ∑ i ∈ s.erase p, w' i • v i = ∑ i ∈ s, w i • v i := by
    rw [Finset.sum_erase (f := fun i => w' i • v i) s (by simp [hpzero])]
    simp only [w', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hgz,
      smul_zero, sub_zero]
  have hcost : ∑ i ∈ s.erase p, w' i * c i ≤ ∑ i ∈ s, w i * c i := by
    rw [Finset.sum_erase (f := fun i => w' i * c i) s (by simp [hpzero])]
    simp only [w', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    exact sub_le_self _ (mul_nonneg ha hgc)
  obtain ⟨t, z, ht, hi, hz, hrep, hle⟩ := ih (s.erase p) (Finset.erase_ssubset hps) w'
    fun i hi => hw' i (Finset.mem_of_mem_erase hi)
  exact ⟨t, z, ht.trans (Finset.erase_subset p s), hi, hz, hrep.trans heq, hle.trans hcost⟩

/-- **Conic Carathéodory theorem (linear-independence form)**: any finite nonnegative linear
combination over `s : Finset ι` can be rewritten on a linearly independent subset `t ⊆ s` of
nonzero-weight indices. -/
theorem exists_linearIndepOn_nonneg_sum {E : Type*} [AddCommGroup E] [Module K E]
    (v : ι → E) (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∀ i ∈ t, w i ≠ 0) ∧
      (∑ i ∈ t, z i • v i) = ∑ i ∈ s, w i • v i := by
  classical
  have dir (u : Finset ι) (h : ¬LinearIndepOn K v (u : Set ι)) :
      ∃ g : ι → K, (∑ i ∈ u, g i • v i) = 0 ∧
        0 ≤ (∑ i ∈ u, g i * (0 : K)) ∧ ∃ k ∈ u, 0 < g k := by
    obtain ⟨f, hf, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨fun i => -f i, by simp [neg_smul, hf], by simp, j, hj, neg_pos.mpr hneg⟩
    · exact ⟨f, hf, by simp, j, hj, hpos⟩
  obtain ⟨t, z, htS, hind, hz, hrep, _⟩ :=
    reduce_nonneg_sum v (fun _ => 0) dir (s.filter fun i => w i ≠ 0) w fun i hi =>
      hw i (Finset.mem_filter.mp hi).1
  have hfull : (∑ i ∈ s.filter (fun i => w i ≠ 0), w i • v i) = ∑ i ∈ s, w i • v i :=
    Finset.sum_filter_of_ne fun i _ hi hwz => hi (by simp [hwz])
  exact ⟨t, z, htS.trans (Finset.filter_subset _ s), hind, hz,
    fun i hi => (Finset.mem_filter.mp (htS hi)).2, hrep.trans hfull⟩

/-- **Objective-preserving Carathéodory compression**: compress nonnegative weights over
`s : Finset ι` to a subset `t ⊆ s` without increasing a linear objective while preserving the
weighted sum and total weight and keeping augmented generators `(H i, 1)` linearly independent on
`t`. -/
theorem exists_linearIndepOn_convex_sum_le {E : Type*} [AddCommGroup E] [Module K E]
    (H : ι → E) (c : ι → K) (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), t ⊆ s ∧ LinearIndepOn K (fun i => (H i, (1 : K))) (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • H i) = ∑ i ∈ s, w i • H i ∧
      (∑ i ∈ t, z i) = ∑ i ∈ s, w i ∧ (∑ i ∈ t, z i * c i) ≤ ∑ i ∈ s, w i * c i := by
  classical
  let v := fun i => (H i, (1 : K))
  have dir (u : Finset ι) (h : ¬LinearIndepOn K v (u : Set ι)) :
      ∃ g : ι → K, (∑ i ∈ u, g i • v i) = 0 ∧
        0 ≤ (∑ i ∈ u, g i * c i) ∧ ∃ k ∈ u, 0 < g k := by
    obtain ⟨f, hf, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
    have hf0 : ∑ i ∈ u, f i = 0 := by simpa [v, Prod.snd_sum] using congrArg Prod.snd hf
    by_cases hc : 0 ≤ ∑ i ∈ u, f i * c i
    · exact ⟨f, hf, hc, exists_pos_of_sum_zero_of_ne_zero f hf0 ⟨j, hj, hne⟩⟩
    · exact ⟨fun i => -f i, by simp [neg_smul, hf],
        by simpa using neg_nonneg.mpr (le_of_not_ge hc),
        exists_pos_of_sum_zero_of_ne_zero (fun i => -f i) (by simp [hf0])
          ⟨j, hj, neg_ne_zero.mpr hne⟩⟩
  obtain ⟨t, z, hts, hind, hz, hrep, hle⟩ := reduce_nonneg_sum v c dir s w hw
  exact ⟨t, z, hts, hind, hz, by simpa [v, Prod.fst_sum] using congrArg Prod.fst hrep,
    by simpa [v, Prod.snd_sum] using congrArg Prod.snd hrep, hle⟩

end ConicCaratheodory

/-- Verified sparse Farkas infeasibility certificate for `A *ᵥ x ≤ b`: nonnegative multipliers
`y` annihilating all columns of `A`, strictly contradicting `b`, and supported on at most
`A.rank + 1` rows. -/
structure SparseFarkasCertificate {K : Type*} [Field K] [LinearOrder K]
    {ι κ : Type*} [Fintype ι] (A : Matrix ι κ K) (b y : ι → K) : Prop where
  /-- Nonnegativity of the row multipliers. -/
  nonnegative : 0 ≤ y
  /-- Row combination annihilates all columns of `A`. -/
  annihilates : Aᵀ *ᵥ y = 0
  /-- Strict contradiction on the right-hand side. -/
  negative : b ⬝ᵥ y < 0
  /-- Support cardinality is at most `A.rank + 1`. -/
  sparse : (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

/-- A sparse Farkas certificate rules out every primal feasible point. -/
theorem SparseFarkasCertificate.excludes {A : Matrix ι κ K} {b y : ι → K}
    (h : SparseFarkasCertificate A b y) (x : κ → K) : ¬ A *ᵥ x ≤ b := by
  intro hx
  have hbound := dotProduct_le_dotProduct_of_nonneg_left hx h.nonnegative
  rw [dotProduct_mulVec, ← mulVec_transpose, h.annihilates, zero_dotProduct,
    dotProduct_comm] at hbound
  exact (not_le_of_gt h.negative) hbound

omit [Fintype κ] in
/-- **Sparse normalized Farkas certificate** (with support inclusion): any Farkas certificate for
`A *ᵥ x ≤ b` can be compressed and normalized to `b ⬝ᵥ z = -1` on at most `A.rank + 1` rows inside
the original support. -/
theorem exists_sparse_farkas_certificate_supported [Finite κ] (A : Matrix ι κ K) (b y : ι → K)
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) :
    ∃ z : ι → K, 0 ≤ z ∧ Aᵀ *ᵥ z = 0 ∧ b ⬝ᵥ z = -1 ∧
      (Finset.univ.filter fun i => z i ≠ 0).card ≤ A.rank + 1 ∧
      Function.support z ⊆ Function.support y := by
  classical
  let W := Submodule.span K (Set.range A.row)
  let v (i : ι) : W × K := (⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩, b i)
  let scale := (-(b ⬝ᵥ y))⁻¹
  have hscale : 0 ≤ scale := (inv_pos.mpr (neg_pos.mpr hb)).le
  let w : ι → K := scale • y
  have hAw : Aᵀ *ᵥ w = 0 := by simp [w, mulVec_smul, hA]
  have hbw : b ⬝ᵥ w = -1 := by
    rw [show w = scale • y from rfl, dotProduct_smul]
    simp [scale, hb.ne]
  obtain ⟨t, z, _, hind, hz, hwnz, hrep⟩ :=
    exists_linearIndepOn_nonneg_sum v Finset.univ w fun i _ => mul_nonneg hscale (hy i)
  let z' : ι → K := fun i => if i ∈ t then z i else 0
  have hrep' : (∑ i, z' i • v i) = ∑ i, w i • v i := by
    simpa [z', ite_smul] using hrep
  have hsub : Finset.univ.filter (fun i => z' i ≠ 0) ⊆ t := fun i hi => by
    by_contra hnt
    exact (Finset.mem_filter.mp hi).2 (ite_eq_right hnt)
  refine ⟨z', fun i => by dsimp only [z']; split_ifs with hi; exacts [hz i hi, le_rfl], ?_, ?_,
    ?_, fun i hi hzero => hwnz i (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      (by simp [w, hzero])⟩
  · funext j
    have h := congrArg ((LinearMap.proj j).comp (W.subtype.comp (LinearMap.fst K W K))) hrep'
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z' i * A i j) = ∑ i, w i * A i j at h
    simpa [mulVec, dotProduct, mul_comm] using h.trans (by
      simpa [mulVec, dotProduct, mul_comm] using congrFun hAw j)
  · have h := congrArg (LinearMap.snd K W K) hrep'
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z' i * b i) = ∑ i, w i * b i at h
    simpa [dotProduct, mul_comm] using h.trans (by simpa [dotProduct, mul_comm] using hbw)
  · exact (Finset.card_le_card hsub).trans
      (by simpa [Module.finrank_prod, W, finrank_span_range_row] using hind.fintype_card_le_finrank)

/-- **Sparse Farkas alternative**: over any linearly ordered field, either `A *ᵥ x ≤ b` has a
solution or there is a normalized sparse Farkas certificate (`b ⬝ᵥ y = -1`,
`|supp y| ≤ A.rank + 1`). -/
theorem exists_mulVec_le_or_sparse_farkas (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, A *ᵥ x ≤ b) ∨
    (∃ y : ι → K, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
      (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1) := by
  by_cases h : ∃ x, A *ᵥ x ≤ b
  · exact Or.inl h
  · obtain ⟨y, hy, hyA, hyb⟩ := (not_exists_mulVec_le_iff A b).mp h
    rw [← mulVec_transpose] at hyA
    rw [dotProduct_comm] at hyb
    obtain ⟨z, hz, hAz, hbz, hcard, _⟩ :=
      exists_sparse_farkas_certificate_supported A b y hy hyA hyb
    exact Or.inr ⟨z, hz, hAz, hbz, hcard⟩

end Cslib.ForMathlib.Matrix
