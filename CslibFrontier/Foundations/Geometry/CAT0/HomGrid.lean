/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.GramVectors
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Homogeneous flat grids: the cross terms are increments of Euclidean vectors

This proves the kernel representation in [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2].
A *homogeneous grid*
on an alphabet `A` has the same one-coordinate squared lengths `D : A × A → ℝ` and the same cross
kernel `B` on ordered transitions in all coordinates: words `u, w` over any finite linear order of
coordinates are realized in a metric space with squared distance
`∑ᵢ D(uᵢ, wᵢ) + 2 ∑_{i<j} B((uᵢ, wᵢ), (uⱼ, wⱼ))` (`Cslib.CAT0.HomGrid.Realized`, Equation (6.3)),
and reversing a transition changes the sign of `B`. Then
(`Cslib.CAT0.HomGrid.Realized.exists_vectors`) there are vectors `v_a` in a Euclidean space with
`B((a, b), (c, e)) = ⟪v_b - v_a, v_e - v_c⟫` and `‖v_b - v_a‖² ≤ D(a, b)`.

The proof is the paper's. Blocks of `l` equal transitions make squared lengths quadratic in `l`, and
their nonnegativity forces the `l²` coefficients to be nonnegative: for the blocks `u, v, -u, -v`
this gives symmetry of `B`, for blocks with arbitrary multiplicities it gives positive
semidefiniteness, hence Gram vectors (`Cslib.exists_gram_vectors`). The cyclic change of three
blocks is a product of two block transpositions of length `O(√l)`, which forces the cocycle
identity `v_{ab} + v_{bc} + v_{ca} = 0`. Two opposite transitions give `‖v_{ab}‖² ≤ D(a, b)`.

## Main definitions

* `Cslib.CAT0.HomGrid.gramSq`, `Cslib.CAT0.HomGrid.Realized`.

## Main results

* `Cslib.CAT0.HomGrid.Realized.symm`, `Cslib.CAT0.HomGrid.Realized.quadForm_nonneg`.
* `Cslib.CAT0.HomGrid.Realized.exists_vectors`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.CAT0.HomGrid

variable {A : Type*}

variable (D : A × A → ℝ) (B : A × A → A × A → ℝ)

/-- The squared length of a family of transitions indexed by a finite linear order: the
one-coordinate squares plus twice the cross terms of ordered pairs. -/
@[expose] noncomputable def gramSq {ι : Type*} [Fintype ι] [LinearOrder ι] (t : ι → A × A) : ℝ :=
  ∑ i, D (t i) + 2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), B (t i) (t j)

/-- A *realized homogeneous grid*: in every dimension, the words are realized in a metric space
with the squared lengths `gramSq`. -/
@[expose] def Realized : Prop :=
  ∀ s : ℕ, ∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin s → A) → Y),
    ∀ u w : Fin s → A, dist (x u) (x w) ^ 2 = gramSq D B fun i => (u i, w i)

variable {D B}

/-! ### Reindexing -/

private theorem gramSq_comp {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (e : κ ≃o ι) (t : ι → A × A) : gramSq D B (t ∘ e) = gramSq D B t := by
  unfold gramSq
  congr 1
  · exact e.toEquiv.sum_comp (fun i => D (t i))
  · congr 1
    simp only [Function.comp_apply, sum_filter]
    refine Fintype.sum_equiv e.toEquiv _ _ fun i => ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun j => ?_
    simp [e.lt_iff_lt]

/-- **Realization over any finite linear order of coordinates.** -/
private theorem Realized.on (h : Realized D B) (ι : Type*) [Fintype ι] [LinearOrder ι] :
    ∃ (Y : Type) (_ : MetricSpace Y) (x : (ι → A) → Y),
      ∀ u w : ι → A, dist (x u) (x w) ^ 2 = gramSq D B fun i => (u i, w i) := by
  set e := monoEquivOfFin ι (rfl : Fintype.card ι = Fintype.card ι)
  obtain ⟨Y, _, x, hx⟩ := h (Fintype.card ι)
  refine ⟨Y, ‹_›, fun u => x (u ∘ e), fun u w => ?_⟩
  rw [hx]
  exact gramSq_comp e fun i => (u i, w i)

theorem Realized.gramSq_nonneg (h : Realized D B) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (t : ι → A × A) : 0 ≤ gramSq D B t := by
  obtain ⟨Y, _, x, hx⟩ := h.on ι
  have := hx (fun i => (t i).1) (fun i => (t i).2)
  simp only [Prod.mk.eta] at this
  rw [← this]
  positivity

/-- **The squared triangle inequality** `gramSq(u, w) ≤ 2 gramSq(u, v) + 2 gramSq(v, w)`. -/
private theorem Realized.gramSq_le_two_mul_add (h : Realized D B) {ι : Type*} [Fintype ι]
    [LinearOrder ι] (u v w : ι → A) :
    gramSq D B (fun i => (u i, w i)) ≤
      2 * gramSq D B (fun i => (u i, v i)) + 2 * gramSq D B (fun i => (v i, w i)) := by
  obtain ⟨Y, _, x, hx⟩ := h.on ι
  rw [← hx, ← hx, ← hx]
  nlinarith [pow_le_pow_left₀ dist_nonneg (dist_triangle (x u) (x v) (x w)) 2,
    sq_nonneg (dist (x u) (x v) - dist (x v) (x w))]

theorem gramSq_fin_one (t : Fin 1 → A × A) : gramSq D B t = D (t 0) := by
  rw [gramSq]
  simp [sum_filter]

theorem Realized.D_self (h : Realized D B) (a : A) : D (a, a) = 0 := by
  obtain ⟨Y, _, x, hx⟩ := h 1
  simpa [gramSq_fin_one] using (hx (fun _ => a) (fun _ => a)).symm

theorem Realized.D_comm (h : Realized D B) (a b : A) : D (a, b) = D (b, a) := by
  obtain ⟨Y, _, x, hx⟩ := h 1
  have h1 := hx (fun _ => a) (fun _ => b)
  rw [dist_comm, hx] at h1
  simpa [gramSq_fin_one] using h1.symm

/-! ### Blocks -/

/-- Twice the sum over ordered pairs `i < j` of a symmetric kernel equals total minus diagonal. -/
private theorem two_mul_sum_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ι → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), f i j =
      ∑ i, ∑ j, f i j - ∑ i, f i i := by
  have htot (i : ι) : ∑ j, f i j = ∑ j ∈ univ.filter (fun j => i < j), f i j +
      ∑ j ∈ univ.filter (fun j => j < i), f i j + f i i := by
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← add_sum_erase _ _ (mem_univ i), add_comm,
      ← sum_erase_add _ _ (mem_univ i)]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.1 hj).1 with h | h <;> simp [h, not_lt.2 h.le]
  have hswap : ∑ i, ∑ j ∈ univ.filter (fun j => j < i), f i j =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j), f i j := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsymm]
  simp only [htot, sum_add_distrib]
  linarith

/-- The number of ordered pairs `r < r'` in `Fin l`, twice: `l² - l`. -/
private theorem two_mul_card_lt (l : ℕ) :
    2 * ∑ r : Fin l, ∑ r' : Fin l, (if r < r' then (1 : ℝ) else 0) = (l : ℝ) ^ 2 - l := by
  simpa [sum_filter, sq] using two_mul_sum_lt (fun _ _ : Fin l => (1 : ℝ)) fun _ _ => rfl

/-- A sum over blocks of a function of the block. -/
private theorem sum_ofLex {M : Type*} [AddCommMonoid M] [Module ℝ M] {k : ℕ}
    (l : ℕ) (f : Fin k → M) :
    ∑ x : Fin k ×ₗ Fin l, f (ofLex x).1 = (l : ℝ) • ∑ p, f p := by
  refine (Fintype.sum_equiv ofLex _ (fun z : Fin k × Fin l => f z.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  exact sum_congr rfl fun p _ => by
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- The ordered pairs of a lexicographic product of blocks. -/
private theorem sum_lex_lt {k l : ℕ} (g : Fin k → Fin k → ℝ) :
    ∑ x : Fin k ×ₗ Fin l, ∑ y ∈ univ.filter (fun y => x < y), g (ofLex x).1 (ofLex y).1 =
      (l : ℝ) ^ 2 * ∑ p, ∑ q ∈ univ.filter (fun q => p < q), g p q +
        (∑ r : Fin l, ∑ r' : Fin l, if r < r' then (1 : ℝ) else 0) * ∑ p, g p p := by
  simp only [sum_filter]
  rw [Fintype.sum_equiv ofLex _ (fun z : Fin k × Fin l =>
    ∑ w : Fin k × Fin l, if toLex z < toLex w then g z.1 w.1 else 0) fun x =>
      Fintype.sum_equiv ofLex _ _ fun y => by
        simp only [toLex_ofLex]
        exact if_congr Iff.rfl rfl rfl]
  simp only [Fintype.sum_prod_type]
  have hsplit (p q : Fin k) (r r' : Fin l) :
      (if toLex (p, r) < toLex (q, r') then g p q else 0) =
        (if p < q then g p q else 0) +
          (if p = q then g p p else 0) * (if r < r' then (1 : ℝ) else 0) := by
    simp only [Prod.Lex.toLex_lt_toLex]
    rcases lt_trichotomy p q with h | rfl | h
    · simp [h, h.ne]
    · by_cases hr : r < r' <;> simp [hr]
    · simp [h.ne', not_lt.2 h.le]
  simp only [hsplit, sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Squared lengths of block words**: with `l` copies of each transition `τ p` in lexicographic
order, `gramSq = l² (2 ∑_{p<q} B(τp, τq) + ∑_p B(τp, τp)) + l (∑_p D(τp) - ∑_p B(τp, τp))`. -/
private theorem gramSq_blocks {k : ℕ} (l : ℕ) (τ : Fin k → A × A) :
    gramSq D B (fun x : Fin k ×ₗ Fin l => τ (ofLex x).1) =
      (l : ℝ) ^ 2 * (2 * ∑ p, ∑ q ∈ univ.filter (fun q => p < q), B (τ p) (τ q) +
        ∑ p, B (τ p) (τ p)) + l * (∑ p, D (τ p) - ∑ p, B (τ p) (τ p)) := by
  rw [gramSq, sum_ofLex l (fun p => D (τ p)), smul_eq_mul, sum_lex_lt (fun p q => B (τ p) (τ q))]
  linear_combination (∑ p, B (τ p) (τ p)) * two_mul_card_lt l

/-- If `l² Q + l L ≥ 0` for every `l`, then `Q ≥ 0`. -/
private theorem nonneg_of_forall_nat {Q L : ℝ} (h : ∀ l : ℕ, 0 ≤
    (l : ℝ) ^ 2 * Q + l * L) : 0 ≤ Q := by
  by_contra hQ
  push Not at hQ
  obtain ⟨l, hl⟩ := exists_nat_gt (|L| / -Q)
  have hl0 : (0 : ℝ) < l := (div_nonneg (abs_nonneg _) (by linarith)).trans_lt hl
  have h1 : |L| < l * -Q := (div_lt_iff₀ (by linarith)).1 hl
  nlinarith [h l, le_abs_self L]

/-! ### Symmetry -/

variable (hodd : ∀ s s', B (Prod.swap s) s' = -B s s') (hodd' : ∀ s s', B s
    (Prod.swap s') = -B s s')
include hodd hodd'

/-- **The cross kernel is symmetric**, from the blocks `u, v, -u, -v`. -/
theorem Realized.symm (h : Realized D B) (u v : A × A) : B u v = B v u := by
  have hle : ∀ u v : A × A, B v u ≤ B u v := fun u v => by
    have key := fun l : ℕ => h.gramSq_nonneg (fun x : Fin 4 ×ₗ Fin l =>
      (![u, v, Prod.swap u, Prod.swap v] : Fin 4 → A × A) (ofLex x).1)
    simp only [gramSq_blocks] at key
    have hQ := nonneg_of_forall_nat key
    simp only [sum_filter, Fin.sum_univ_four] at hQ
    simp [hodd, hodd'] at hQ
    linarith
  exact le_antisymm (hle v u) (hle u v)

/-- The quadratic form of the cross kernel. -/
@[expose] noncomputable def quadForm [Fintype A] (B : A × A → A × A → ℝ) (x : A × A → ℝ) : ℝ :=
  ∑ s, ∑ s', x s * x s' * B s s'

/-- **The order-free form of the squared length**, once the kernel is symmetric. -/
theorem Realized.gramSq_eq (h : Realized D B) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (t : ι → A × A) :
    gramSq D B t = ∑ i, (D (t i) - B (t i) (t i)) + ∑ i, ∑ j, B (t i) (t j) := by
  rw [gramSq, two_mul_sum_lt (fun i j => B (t i) (t j)) fun _ _ => h.symm hodd hodd' _ _,
    sum_sub_distrib]
  ring

/-! ### Positive semidefiniteness -/

section Fintype

variable [Fintype A]

/-- The bilinear form of the cross kernel. -/
private noncomputable def bil (B : A × A → A × A → ℝ) (x y : A × A → ℝ) : ℝ :=
  ∑ s, ∑ s', x s * y s' * B s s'

omit hodd hodd' in
private theorem bil_add_left (x x' y : A × A → ℝ) : bil B (x + x') y = bil B x y + bil B x' y := by
  simp only [bil, Pi.add_apply, add_mul, sum_add_distrib]

omit hodd hodd' in
private theorem bil_neg_left (x y : A × A → ℝ) : bil B (-x) y = -bil B x y := by
  simp only [bil, Pi.neg_apply, neg_mul, sum_neg_distrib]

omit hodd' in
private theorem bil_rev_left (x y : A × A → ℝ) : bil B (x ∘ Prod.swap) y = -bil B x y := by
  unfold bil
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm A A) _ _ fun s => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s' _ => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, hodd]
  ring

private theorem Realized.bil_comm (h : Realized D B) (x y : A × A → ℝ) : bil B x y = bil B y x := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  rw [h.symm hodd hodd']
  ring

/-- Squared lengths of words with prescribed numbers of each transition, scaled by `l`. -/
private theorem Realized.quadForm_nat (h : Realized D B) (c : A × A → ℕ) :
    0 ≤ quadForm B fun s => (c s : ℝ) := by
  refine nonneg_of_forall_nat (L := ∑ s, (c s : ℝ) * (D s - B s s)) fun l => ?_
  set σ := Σ s : A × A, Fin (l * c s)
  set e := Fintype.equivFin σ
  have hsum (f : A × A → ℝ) : ∑ i, f (e.symm i).1 = ∑ s, (l * c s : ℝ) * f s := by
    rw [Fintype.sum_equiv e.symm (fun i => f (e.symm i).1) (fun σ => f σ.1) fun _ => rfl,
      Fintype.sum_sigma]
    simp
  have key := h.gramSq_nonneg (fun i : Fin (Fintype.card σ) => (e.symm i).1)
  rw [h.gramSq_eq hodd hodd', hsum fun s => D s - B s s] at key
  have h2 : ∑ i, ∑ j, B (e.symm i).1 (e.symm j).1 = (l : ℝ) ^ 2 * quadForm B fun s => c s := by
    simp only [hsum]
    rw [hsum fun s => ∑ s', ((l : ℝ) * c s') * B s s']
    simp only [quadForm, mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  have h3 : ∑ s, ((l : ℝ) * c s) * (D s - B s s) = l * ∑ s, (c s : ℝ) * (D s - B s s) := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  linarith

/-- The quadratic form is nonnegative on nonnegative vectors. -/
private theorem Realized.quadForm_nonneg_of_nonneg (h : Realized D B) {x : A × A → ℝ} (hx : 0 ≤ x) :
    0 ≤ quadForm B x := by
  set y : ℕ → A × A → ℝ := fun l s => (⌊x s * l⌋₊ : ℝ) / l
  have hy (s) : Tendsto (fun l => y l s) atTop (𝓝 (x s)) :=
    (tendsto_nat_floor_mul_div_atTop (hx s)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun l => quadForm B (y l)) atTop (𝓝 (quadForm B x)) :=
    tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun s' _ =>
      ((hy s).mul (hy s')).mul tendsto_const_nhds
  refine ge_of_tendsto hlim (Eventually.of_forall fun l => ?_)
  have h1 := h.quadForm_nat hodd hodd' fun s => ⌊x s * l⌋₊
  have e : quadForm B (y l) = quadForm B (fun s => (⌊x s * l⌋₊ : ℝ)) / (l : ℝ) ^ 2 := by
    simp only [quadForm, y, sum_div]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  rw [e]
  positivity

/-- **The cross kernel is positive semidefinite**: move negative coefficients to the reversed
transitions. -/
theorem Realized.quadForm_nonneg (h : Realized D B) (x : A × A → ℝ) : 0 ≤ quadForm B x := by
  set xp : A × A → ℝ := fun s => max (x s) 0
  set xn : A × A → ℝ := fun s => max (-x s) 0
  have hx : x = xp + -xn := funext fun s => by
    change x s = max (x s) 0 + -max (-x s) 0
    grind
  have h1 := h.quadForm_nonneg_of_nonneg hodd hodd' (x := xp + xn ∘ Prod.swap) fun s => by
    simp only [Pi.add_apply, Function.comp_apply, xp, xn, Pi.zero_apply]
    positivity
  have hc := h.bil_comm hodd hodd'
  have hadd (u v w) : bil B u (v + w) = bil B u v + bil B u w := by rw [hc, bil_add_left, hc, hc w]
  have hneg (u v) : bil B u (-v) = -bil B u v := by rw [hc, bil_neg_left, hc]
  have hrev (u v) : bil B u (v ∘ Prod.swap) = -bil B u v := by rw [hc, bil_rev_left hodd, hc]
  change 0 ≤ bil B _ _ at h1 ⊢
  rw [bil_add_left, hadd, hadd, bil_rev_left hodd, hrev, hrev, bil_rev_left hodd, hc xn xp] at h1
  rw [hx, bil_add_left, hadd, hadd, bil_neg_left, bil_neg_left, hneg, hneg, hc xn xp]
  linarith

/-! ### Gram vectors -/

private theorem Realized.exists_gram (h : Realized D B) :
    ∃ w : A × A → EuclideanSpace ℝ (A × A), ∀ s s', B s s' = inner ℝ (w s) (w s') :=
  exists_gram_vectors B (h.symm hodd hodd') fun x => h.quadForm_nonneg hodd hodd' x

/-- The Gram vector of a reversed transition is the negative. -/
private theorem gram_rev {w : A × A → EuclideanSpace ℝ (A × A)}
    (hw : ∀ s s', B s s' = inner ℝ (w s) (w s')) (s : A × A) : w (Prod.swap s) = -w s := by
  refine eq_neg_of_add_eq_zero_left <| norm_eq_zero.1 <| (pow_eq_zero_iff two_ne_zero).1 ?_
  rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hw, ← hw,
    ← hw, hodd, hodd', neg_neg, hodd s s]
  ring

theorem Realized.gramSq_vec (h : Realized D B) {w : A × A → EuclideanSpace ℝ (A × A)}
    (hw : ∀ s s', B s s' = inner ℝ (w s) (w s')) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (t : ι → A × A) :
    gramSq D B t = ∑ i, (D (t i) - ‖w (t i)‖ ^ 2) + ‖∑ i, w (t i)‖ ^ 2 := by
  rw [h.gramSq_eq hodd hodd']
  congr 1
  · exact sum_congr rfl fun i _ => by rw [hw, real_inner_self_eq_norm_sq]
  · rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun i _ => (sum_congr rfl fun j _ => hw _ _).trans (inner_sum ..).symm

/-- The squared length of block words in terms of the Gram vectors. -/
private theorem Realized.gramSq_blocks_vec (h : Realized D B) {w : A × A → EuclideanSpace ℝ (A × A)}
    (hw : ∀ s s', B s s' = inner ℝ (w s) (w s')) {k : ℕ} (l : ℕ) (τ : Fin k → A × A) :
    gramSq D B (fun x : Fin k ×ₗ Fin l => τ (ofLex x).1) =
      l * ∑ p, (D (τ p) - ‖w (τ p)‖ ^ 2) + (l : ℝ) ^ 2 * ‖∑ p, w (τ p)‖ ^ 2 := by
  rw [h.gramSq_vec hodd hodd' hw, sum_ofLex l (fun p => D (τ p) - ‖w (τ p)‖ ^ 2),
    sum_ofLex l (fun p => w (τ p)), norm_smul, mul_pow, Real.norm_natCast, smul_eq_mul]

/-- **The cocycle identity** `v_{ab} + v_{bc} + v_{ca} = 0`. -/
private theorem Realized.gram_cocycle (h : Realized D B) {w : A × A → EuclideanSpace ℝ (A × A)}
    (hw : ∀ s s', B s s' = inner ℝ (w s) (w s')) (a b c : A) :
    w (a, b) + w (b, c) + w (c, a) = 0 := by
  have hrev := gram_rev hodd hodd' hw
  have hself (x : A) : w (x, x) = 0 := norm_eq_zero.1 <| (pow_eq_zero_iff two_ne_zero).1 <| by
    linarith [real_inner_self_eq_norm_sq (w (x, x)), hw (x, x) (x, x),
      show B (x, x) (x, x) = -B (x, x) (x, x) from hodd (x, x) (x, x)]
  set u1 : Fin 3 → A := ![a, b, c]
  set u2 : Fin 3 → A := ![b, a, c]
  set u3 : Fin 3 → A := ![b, c, a]
  let L (τ : Fin 3 → A × A) : ℝ := ∑ p, (D (τ p) - ‖w (τ p)‖ ^ 2)
  have hK : 0 ≤ -(‖w (a, b) + w (b, c) + w (c, a)‖ ^ 2) := by
    refine nonneg_of_forall_nat (L := 2 * L (fun p => (u1 p, u2 p)) +
      2 * L (fun p => (u2 p, u3 p)) - L (fun p => (u1 p, u3 p))) fun l => ?_
    have hX := h.gramSq_le_two_mul_add (fun x : Fin 3 ×ₗ Fin l => u1 (ofLex x).1)
      (fun x => u2 (ofLex x).1) (fun x => u3 (ofLex x).1)
    have g13 := h.gramSq_blocks_vec hodd hodd' hw l fun p => (u1 p, u3 p)
    have g12 := h.gramSq_blocks_vec hodd hodd' hw l fun p => (u1 p, u2 p)
    have g23 := h.gramSq_blocks_vec hodd hodd' hw l fun p => (u2 p, u3 p)
    rw [show ∑ p, w (u1 p, u2 p) = 0 by
      simp [Fin.sum_univ_three, u1, u2, hself, show w (b, a) = -w (a, b) from hrev (a, b)],
      norm_zero] at g12
    rw [show ∑ p, w (u2 p, u3 p) = 0 by
      simp [Fin.sum_univ_three, u2, u3, hself, show w (c, a) = -w (a, c) from hrev (a, c)],
      norm_zero] at g23
    rw [show ∑ p, w (u1 p, u3 p) = w (a, b) + w (b, c) + w (c, a) by
      simp [Fin.sum_univ_three, u1, u3, add_assoc]] at g13
    dsimp only [L]
    nlinarith
  exact norm_eq_zero.1 <| (pow_eq_zero_iff two_ne_zero).1
    (by linarith [sq_nonneg ‖w (a, b) + w (b, c) + w (c, a)‖])

/-- Two opposite transitions: `‖v_{ab}‖² ≤ D(a, b)`. -/
private theorem Realized.norm_gram_sq_le (h : Realized D B) {w : A × A → EuclideanSpace ℝ (A × A)}
    (hw : ∀ s s', B s s' = inner ℝ (w s) (w s')) (a b : A) : ‖w (a, b)‖ ^ 2 ≤ D (a, b) := by
  have key := h.gramSq_nonneg (![(a, b), (b, a)] : Fin 2 → A × A)
  rw [h.gramSq_vec hodd hodd' hw] at key
  have hr : w (b, a) = -w (a, b) := gram_rev hodd hodd' hw (a, b)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hr, add_neg_cancel,
    norm_zero, norm_neg, h.D_comm b a] at key
  linarith

/-- **The cross kernel is given by increments of Euclidean vectors**
[OpenAI2026HamiltonianPermanent, proof of Lemma 6.2]: for a realized homogeneous grid with an odd
cross kernel, some vectors `v_a` have `B((a, b), (c, e)) = ⟪v_b - v_a, v_e - v_c⟫` and
`‖v_b - v_a‖² ≤ D(a, b)`. -/
theorem Realized.exists_vectors (h : Realized D B) :
    ∃ v : A → EuclideanSpace ℝ (A × A),
      (∀ s s', B s s' = inner ℝ (v s.2 - v s.1) (v s'.2 - v s'.1)) ∧
        ∀ a b, ‖v b - v a‖ ^ 2 ≤ D (a, b) := by
  obtain ⟨w, hw⟩ := h.exists_gram hodd hodd'
  rcases isEmpty_or_nonempty A with hA | ⟨⟨o⟩⟩
  · exact ⟨fun a => isEmptyElim a, fun s => isEmptyElim s.1, fun a => isEmptyElim a⟩
  have hinc (a b : A) : w (a, b) = w (o, b) - w (o, a) := by
    have hc := h.gram_cocycle hodd hodd' hw o a b
    rw [show w (b, o) = -w (o, b) from gram_rev hodd hodd' hw (o, b)] at hc
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hc]
    abel
  exact ⟨fun a => w (o, a), fun s s' => by rw [hw, hinc s.1 s.2, hinc s'.1 s'.2],
    fun a b => hinc a b ▸ h.norm_gram_sq_le hodd hodd' hw a b⟩

end Fintype

end Cslib.CAT0.HomGrid
