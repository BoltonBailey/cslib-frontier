/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct
import CslibFrontier.Tactic.LinarithCast

/-!
# Rational certificates for the zero-penalty laser method

One application of `Cslib.Circuits.Arithmetic.MatrixMultiplication.LaserMethodZeroPenalty` to
a tensor `T` whose labels all lie in `Fin (m + 1)`, with nonzero blocks on the level triples
`(i, j, k)` with `i + j + k = m` selected by a Boolean predicate `inS` (so the labels are tight),
is checked here from rational data (`Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert`):

* the distribution is the product form `P(i, j, k) = f₀(i) f₁(j) f₂(k)` on the selected
  triples, with positive rational factors whose products sum to `1` over these triples, so that
  it has zero penalty (the case `α = β` of the penalty formula in [Singh][Singh2026WRate], §5,
  paragraph "Higher powers"), and the laser method applies through
  `leLogValue_of_productWeights_of_laserMethodZeroPenalty`;
* block values are lower bounds of the form `(a + b log 2 + c log(999/1000)) / log 2`
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue`), with rational `a, b, c`;
* each marginal entropy term `-M log M` is bounded below with `log M ≤ log y + M / y - 1`
  at a grid point `y = 2^{-k} (999/1000)^j`, which is exact in
  the two constants `log 2` and `log (999/1000)`.

The resulting conditions (`Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert.Valid`) are
finitely many rational equalities and inequalities, decided by evaluation, and
`Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_nodeCert_of_laserMethodZeroPenalty`
turns them into a value bound for `T`.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.NodeCert.Valid`.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_nodeCert_of_laserMethodZeroPenalty`:
  a valid certificate gives a value bound, assuming `LaserMethodZeroPenalty K`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue_edgeCoeff_le`: the lower bound for
  `ρ / 3 · log₂ N` at `ρ = 9 / 4`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Theorem 4.1
  and §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], §5
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Finset

/-! ### Logarithm bounds in the constants `log 2` and `log (999/1000)` -/

/-- The constant `log (999 / 1000)`. -/
@[expose] noncomputable def logC : ℝ := Real.log (999 / 1000)

/-- `log (999/1000) < 0`. -/
private theorem logC_neg : logC < 0 := Real.log_neg (by norm_num) (by norm_num)

/-- **A coefficient triple** `(a, b, c)`, standing for the real number
`(a + b log 2 + c log (999/1000)) / log 2`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.coeffValue`). -/
structure LogCoeff where
  /-- The rational part `a`. -/
  rat : ℚ
  /-- The coefficient `b` of `log 2`. -/
  two : ℚ
  /-- The coefficient `c` of `log (999/1000)`. -/
  ratio : ℚ

/-- The real number `(a + b log 2 + c log (999/1000)) / log 2` of a coefficient triple. -/
@[expose] noncomputable def coeffValue (c : LogCoeff) : ℝ :=
  ((c.rat : ℝ) + c.two * Real.log 2 + c.ratio * logC) / Real.log 2

/-- Coefficientwise comparison of coefficient triples, giving `coeffValue x ≤ coeffValue y`. -/
@[expose] def Le3 (x y : LogCoeff) : Prop := x.rat ≤ y.rat ∧ x.two ≤ y.two ∧ y.ratio ≤ x.ratio

/-- `Le3` is decidable. -/
instance (x y : LogCoeff) : Decidable (Le3 x y) := by
  unfold Le3
  infer_instance

/-- Coefficientwise comparison bounds the values, since `log 2 > 0 > log (999/1000)`. -/
theorem coeffValue_le_of_le3 {x y : LogCoeff} (h : Le3 x y) :
    coeffValue x ≤ coeffValue y := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h₁' : (x.rat : ℝ) ≤ y.rat := by exact_mod_cast h₁
  have h₂' : (x.two : ℝ) ≤ y.two := by exact_mod_cast h₂
  have h₃' : (y.ratio : ℝ) ≤ x.ratio := by exact_mod_cast h₃
  rw [coeffValue, coeffValue]
  refine div_le_div_of_nonneg_right ?_ hl2.le
  nlinarith [mul_le_mul_of_nonneg_right h₂' hl2.le, mul_le_mul_of_nonpos_right h₃' logC_neg.le]

/-- The grid point `2^{-k} (999/1000)^j`. -/
@[expose] def gridPt (k j : ℕ) : ℚ := (1 / 2) ^ k * (999 / 1000) ^ j

/-- Grid points are positive. -/
private theorem gridPt_pos (k j : ℕ) : (0 : ℝ) < (gridPt k j : ℝ) := by
  rw [gridPt]
  push_cast
  positivity

/-- `log (2^{-k} (999/1000)^j) = -k log 2 + j log (999/1000)`. -/
private theorem log_gridPt (k j : ℕ) :
    Real.log (gridPt k j : ℝ) = -(k * Real.log 2) + j * logC := by
  rw [gridPt]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
    Real.log_inv, logC]
  ring

/-- **`-M log M` from a grid point**: `log M ≤ log y + M / y - 1` for `y = 2^{-k} (999/1000)^j`
gives `M k log 2 - M j log(999/1000) - M (M / y - 1) ≤ -M log M`. -/
private theorem le_negMulLog_of_gridPt {M : ℝ} (hM : 0 ≤ M) (k j : ℕ) :
    M * k * Real.log 2 - M * j * logC - M * (M / (gridPt k j : ℝ) - 1) ≤ Real.negMulLog M := by
  rcases hM.eq_or_lt with rfl | hM
  · simp
  have hy := gridPt_pos k j
  have h := Real.log_le_sub_one_of_pos (div_pos hM hy)
  rw [Real.log_div hM.ne' hy.ne', log_gridPt] at h
  rw [Real.negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left h hM.le]

/-- The coefficients of the lower bound `ρ / 3 · log₂ N ≥ (3/4) (k log 2 + j log(999/1000) + 1 -
2^k (999/1000)^j / N) / log 2` at `ρ = 9 / 4`. -/
@[expose] def edgeCoeff (N k j : ℕ) : LogCoeff :=
  ⟨3 / 4 * (1 - 2 ^ k * (999 / 1000) ^ j / N), 3 / 4 * k, 3 / 4 * j⟩

/-- **The edge coefficients are lower bounds**: `coeffValue (edgeCoeff N k j) ≤ (9/4)/3 · log₂ N`
for `N ≥ 1`, from `log x ≤ x - 1` at `x = 2^k (999/1000)^j / N`. -/
theorem coeffValue_edgeCoeff_le {N : ℕ} (hN : 0 < N) (k j : ℕ) :
    coeffValue (edgeCoeff N k j) ≤ 9 / 4 / 3 * Real.logb 2 N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy : (0 : ℝ) < 2 ^ k * (999 / 1000) ^ j := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hy hN')
  rw [Real.log_div hy.ne' hN'.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [coeffValue, edgeCoeff, Real.logb, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hl2.le
  push_cast
  rw [logC]
  nlinarith

/-! ### Certificates -/

/-- **A product-form certificate** for one application of the zero-penalty laser method: the
factors `f₀, f₁, f₂` of the distribution, the grid exponents `(k, j)` and the value of every
marginal entry, and the certified coefficient triple of the value. -/
structure NodeCert where
  /-- The factor of the first label. -/
  f₀ : List ℚ
  /-- The factor of the second label. -/
  f₁ : List ℚ
  /-- The factor of the third label. -/
  f₂ : List ℚ
  /-- The grid exponents for the first marginal. -/
  kj₀ : List (ℕ × ℕ)
  /-- The grid exponents for the second marginal. -/
  kj₁ : List (ℕ × ℕ)
  /-- The grid exponents for the third marginal. -/
  kj₂ : List (ℕ × ℕ)
  /-- The first marginal. -/
  mg₀ : List ℚ
  /-- The second marginal. -/
  mg₁ : List ℚ
  /-- The third marginal. -/
  mg₂ : List ℚ
  /-- The certified value coefficients. -/
  val : LogCoeff

/-- The empty certificate. -/
@[expose] def NodeCert.empty : NodeCert := ⟨[], [], [], [], [], [], [], [], [], ⟨0, 0, 0⟩⟩

/-- A sum over the triples `(i, j, m - i - j)` with `i + j ≤ m`. -/
@[expose] def simplexSum (m : ℕ) (g : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if i + j ≤ m then g i j (m - i - j) else 0

namespace NodeCert

variable (c : NodeCert) (m : ℕ) (inS : ℕ → ℕ → ℕ → Bool)

/-- The weight of a selected triple. -/
@[expose] def wt (i j k : ℕ) : ℚ :=
  if inS i j k then c.f₀.getD i 1 * c.f₁.getD j 1 * c.f₂.getD k 1 else 0

/-- The coordinate `ℓ` of a triple. -/
@[expose] def sel (ℓ i j k : ℕ) : ℕ := if ℓ = 0 then i else if ℓ = 1 then j else k

/-- The marginal `P_ℓ(b)`. -/
@[expose] def marg (ℓ b : ℕ) : ℚ :=
  simplexSum m fun i j k => if sel ℓ i j k = b then c.wt inS i j k else 0

/-- The stored marginal entry `P_ℓ(b)`. -/
@[expose] def mg (ℓ b : ℕ) : ℚ :=
  (if ℓ = 0 then c.mg₀ else if ℓ = 1 then c.mg₁ else c.mg₂).getD b 0

/-- The grid exponents of the marginal entry `P_ℓ(b)`. -/
@[expose] def kj (ℓ b : ℕ) : ℕ × ℕ :=
  (if ℓ = 0 then c.kj₀ else if ℓ = 1 then c.kj₁ else c.kj₂).getD b (0, 0)

/-- The coefficients of the lower bound on `-P_ℓ(b) log P_ℓ(b)`. -/
@[expose] def entTerm (ℓ b : ℕ) : LogCoeff :=
  ⟨-(c.mg ℓ b * (c.mg ℓ b / gridPt (c.kj ℓ b).1 (c.kj ℓ b).2 - 1)),
    c.mg ℓ b * (c.kj ℓ b).1, -(c.mg ℓ b * (c.kj ℓ b).2)⟩

/-- The certified lower bound, coefficient by coefficient: entropy terms divided by `3` plus the
weighted block values. -/
@[expose] def lb (cv : ℕ → ℕ → ℕ → LogCoeff) : LogCoeff :=
  ⟨(∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).rat) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).rat),
    (∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).two) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).two),
    (∑ ℓ ∈ range 3, ∑ b ∈ range (m + 1), (c.entTerm ℓ b).ratio) / 3 +
      simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).ratio)⟩

/-- **Validity of a certificate**: positive factors on the selected triples, total weight `1`,
the stored marginals, and the certified value below the lower bound (`Le3`). -/
@[expose] def Valid (cv : ℕ → ℕ → ℕ → LogCoeff) : Prop :=
  (∀ i, i < m + 1 → ∀ j, j < m + 1 → ∀ k, k < m + 1 → i + j + k = m → inS i j k = true →
      0 < c.f₀.getD i 1 ∧ 0 < c.f₁.getD j 1 ∧ 0 < c.f₂.getD k 1) ∧ simplexSum m (c.wt inS) = 1 ∧
    (∀ ℓ, ℓ < 3 → ∀ b, b < m + 1 → c.marg m inS ℓ b = c.mg ℓ b) ∧ Le3 c.val (c.lb m inS cv)

/-- Validity of a certificate is decidable, by evaluation. -/
instance (cv : ℕ → ℕ → ℕ → LogCoeff) : Decidable (c.Valid m inS cv) := by
  unfold Valid
  have : ∀ i j k : ℕ, Decidable (i + j + k = m → inS i j k = true →
      0 < c.f₀.getD i 1 ∧ 0 < c.f₁.getD j 1 ∧ 0 < c.f₂.getD k 1) := fun _ _ _ => inferInstance
  infer_instance

end NodeCert

/-! ### From certificates to value bounds -/

/-- A sum over `Fin (m + 1)³` of a function supported on the triples summing to `m`, as a
`simplexSum`. -/
private theorem sum_fin_eq_simplexSum (m : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    ∑ s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        (if (s.1 : ℕ) + s.2.1 + s.2.2 = m then (g s.1 s.2.1 s.2.2 : ℝ) else 0) =
      (simplexSum m g : ℝ) := by
  rw [simplexSum, Rat.cast_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i : ℕ) + j ≤ m
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨m - i - j, by omega⟩ : Fin (m + 1))]
    · simp only [show (i : ℕ) + j + (m - i - j) = m by omega, ↓reduceIte]
    · intro k _ hk
      split_ifs with h'
      · exact absurd (Fin.ext (show (k : ℕ) = m - i - j by omega)) hk
      · rfl
    · simp
  · simp only [h, ↓reduceIte, Rat.cast_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h'
    · exact absurd h' (by omega)
    · rfl

/-- The real weights of a certificate on `Fin (m + 1)³`: `wt` on the triples summing to `m`, and
`0` elsewhere. -/
private noncomputable def certWeight (c : NodeCert) (m : ℕ) (inS : ℕ → ℕ → ℕ → Bool)
    (s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) : ℝ :=
  if (s.1 : ℕ) + s.2.1 + s.2.2 = m then (c.wt inS s.1 s.2.1 s.2.2 : ℝ) else 0

/-- The certificate weights are nonnegative when the factors are positive on the selected
triples. -/
private theorem certWeight_nonneg {c : NodeCert} {m : ℕ} {inS : ℕ → ℕ → ℕ → Bool}
    (hp : ∀ i, i < m + 1 → ∀ j, j < m + 1 → ∀ k, k < m + 1 → i + j + k = m → inS i j k = true →
      0 < c.f₀.getD i 1 ∧ 0 < c.f₁.getD j 1 ∧ 0 < c.f₂.getD k 1)
    (s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    0 ≤ certWeight c m inS s := by
  obtain ⟨i, j, k⟩ := s
  simp only [certWeight, NodeCert.wt]
  split_ifs with h1 h2
  · obtain ⟨p₀, p₁, p₂⟩ := hp i i.isLt j j.isLt k k.isLt h1 h2
    have := mul_pos (mul_pos p₀ p₁) p₂
    exact_mod_cast this.le
  all_goals simp

/-- The marginal of the certificate weights along the coordinate `g = sel ℓ` is the stored
marginal `mg ℓ`. -/
private theorem sum_ite_certWeight {c : NodeCert} {m ℓ : ℕ} {inS : ℕ → ℕ → ℕ → Bool}
    (hmg : ∀ b, b < m + 1 → c.marg m inS ℓ b = c.mg ℓ b)
    {g : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → Fin (m + 1)}
    (hg : ∀ s, (g s : ℕ) = NodeCert.sel ℓ s.1 s.2.1 s.2.2) (b : Fin (m + 1)) :
    (∑ s, if b = g s then certWeight c m inS s else 0) = (c.mg ℓ b : ℝ) := by
  rw [← hmg b b.isLt, NodeCert.marg, ← sum_fin_eq_simplexSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : b = g a
  · have : NodeCert.sel ℓ a.1 a.2.1 a.2.2 = b := by rw [← hg, hb]
    simp [certWeight, hb, this]
  · have : NodeCert.sel ℓ a.1 a.2.1 a.2.2 ≠ b := fun h => hb (Fin.ext (by rw [hg, h]))
    simp [hb, this]

/-- The certified entropy terms of a marginal are lower bounds on its entropy, in nats:
`∑_b (a_b + b_b log 2 + c_b log (999/1000)) ≤ ∑_b -M_b log M_b` for the stored marginal `M`,
which is nonnegative as a marginal of nonnegative weights. -/
private theorem sum_entTerm_le {c : NodeCert} {m ℓ : ℕ} {inS : ℕ → ℕ → ℕ → Bool}
    (hp : ∀ i, i < m + 1 → ∀ j, j < m + 1 → ∀ k, k < m + 1 → i + j + k = m → inS i j k = true →
      0 < c.f₀.getD i 1 ∧ 0 < c.f₁.getD j 1 ∧ 0 < c.f₂.getD k 1)
    (hmg : ∀ b, b < m + 1 → c.marg m inS ℓ b = c.mg ℓ b)
    {g : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → Fin (m + 1)}
    (hg : ∀ s, (g s : ℕ) = NodeCert.sel ℓ s.1 s.2.1 s.2.2) :
    ∑ b ∈ range (m + 1), (((c.entTerm ℓ b).rat : ℝ) + (c.entTerm ℓ b).two * Real.log 2 +
        (c.entTerm ℓ b).ratio * logC) ≤ ∑ b : Fin (m + 1), Real.negMulLog (c.mg ℓ b) := by
  rw [← Fin.sum_univ_eq_sum_range (fun b => ((c.entTerm ℓ b).rat : ℝ) +
    (c.entTerm ℓ b).two * Real.log 2 + (c.entTerm ℓ b).ratio * logC)]
  refine Finset.sum_le_sum fun b _ => ?_
  have hM : 0 ≤ (c.mg ℓ b : ℝ) := sum_ite_certWeight hmg hg b ▸
    Finset.sum_nonneg fun a _ => ite_nonneg (certWeight_nonneg hp a) le_rfl
  have := le_negMulLog_of_gridPt hM (c.kj ℓ b).1 (c.kj ℓ b).2
  simp only [NodeCert.entTerm]
  cast_linarith

/-- The weighted block values of a certificate, times `log 2`, coefficient by coefficient. -/
private theorem sum_certWeight_mul_coeffValue (c : NodeCert) (m : ℕ) (inS : ℕ → ℕ → ℕ → Bool)
    (cv : ℕ → ℕ → ℕ → LogCoeff) :
    (∑ s, certWeight c m inS s * coeffValue (cv s.1 s.2.1 s.2.2)) * Real.log 2 =
      (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).rat) : ℝ) +
        (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).two) : ℝ) * Real.log 2 +
        (simplexSum m (fun i j k => c.wt inS i j k * (cv i j k).ratio) : ℝ) * logC := by
  rw [← sum_fin_eq_simplexSum, ← sum_fin_eq_simplexSum, ← sum_fin_eq_simplexSum,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [certWeight, coeffValue]
  split_ifs
  · push_cast
    field_simp
  · simp

/-- The certified value is at most the laser bound: from lower bounds `E_ℓ ≤ H_ℓ` on the
marginal entropies (in nats) and the three coefficient inequalities of `NodeCert.Valid`. -/
private theorem coeffValue_val_le {c : NodeCert} {m : ℕ} {inS : ℕ → ℕ → ℕ → Bool}
    {cv : ℕ → ℕ → ℕ → LogCoeff} (hle : Le3 c.val (c.lb m inS cv))
    {H : ℕ → ℝ} (e : ∀ ℓ, ℓ < 3 → ∑ b ∈ range (m + 1), (((c.entTerm ℓ b).rat : ℝ) +
      (c.entTerm ℓ b).two * Real.log 2 + (c.entTerm ℓ b).ratio * logC) ≤ H ℓ) :
    coeffValue c.val ≤
      (H 0 + H 1 + H 2) / Real.log 2 / 3 +
        ∑ s, certWeight c m inS s * coeffValue (cv s.1 s.2.1 s.2.2) := by
  refine (coeffValue_le_of_le3 hle).trans ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : ∀ f : ℕ → ℚ, ∑ ℓ ∈ range 3, f ℓ = f 0 + f 1 + f 2 := fun f => by
    simp [Finset.sum_range_succ]
  rw [coeffValue, div_le_iff₀ hl2, add_mul, sum_certWeight_mul_coeffValue,
    show ∀ x : ℝ, x / Real.log 2 / 3 * Real.log 2 = x / 3 from fun x => by field_simp]
  simp only [NodeCert.lb, h3]
  push_cast
  have e' := add_le_add (add_le_add (e 0 (by norm_num)) (e 1 (by norm_num))) (e 2 (by norm_num))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at e'
  linarith

/-- The coordinate `ℓ` of a label triple: the first, second or (for `ℓ ≥ 2`) third label. -/
private def coord {m : ℕ} (ℓ : ℕ) (s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) :=
  if ℓ = 0 then s.1 else if ℓ = 1 then s.2.1 else s.2.2

/-- The coordinate `ℓ` of a label triple is `NodeCert.sel ℓ` of its entries. -/
private theorem val_coord {m : ℕ} (ℓ : ℕ) (s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    (coord ℓ s : ℕ) = NodeCert.sel ℓ s.1 s.2.1 s.2.2 := by
  simp only [coord, NodeCert.sel]
  split_ifs <;> rfl

/-- **A valid certificate gives a value bound, assuming** the zero-penalty laser method
`LaserMethodZeroPenalty K`, which the library does not prove: for a tensor with labels in
`Fin (m + 1)` whose nonzero blocks are among the selected triples summing to `m`, and lower bounds
`coeffValue (cv s)` on the values of those blocks, a valid certificate gives the lower bound
`coeffValue c.val` on the value of `T`, by the zero-penalty laser method
(`leLogValue_of_productWeights_of_laserMethodZeroPenalty`). The labels are a tight decomposition
of `T`, since every nonzero block lies on a level triple summing to `m`. -/
theorem leLogValue_of_nodeCert_of_laserMethodZeroPenalty {K : Type*} [CommRing K]
    (hlaser : LaserMethodZeroPenalty K)
    {ρ : ℝ} (hρ2 : 2 ≤ ρ) (hρ3 : ρ ≤ 3) {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor K X Y Z) {m : ℕ} (lx : X → Fin (m + 1)) (ly : Y → Fin (m + 1))
    (lz : Z → Fin (m + 1)) (inS : ℕ → ℕ → ℕ → Bool)
    (c : NodeCert) (cv : ℕ → ℕ → ℕ → LogCoeff)
    (hsupp : ∀ i j k : Fin (m + 1), levelBlock lx ly lz (i, j, k) T ≠ 0 →
      ((i : ℕ) + j + k = m ∧ inS i j k = true))
    (hval : ∀ i j k : Fin (m + 1), (i : ℕ) + j + k = m → inS i j k = true →
      LeLogValue ρ (levelBlock lx ly lz (i, j, k) T) (coeffValue (cv i j k)))
    (hc : c.Valid m inS cv) : LeLogValue ρ T (coeffValue c.val) := by
  -- the levels of a nonzero coefficient sum to `m`, so the labels are tight
  have htight : IsTight lx ly lz T := IsTight.of_levels_eq fun _ _ _ hxyz =>
    (hsupp _ _ _ (levelBlock_ne_zero_of_apply_ne_zero hxyz)).1
  rcases subsingleton_or_nontrivial K with _ | _
  · exact LeLogValue.of_subsingleton _ _ _
  -- a selected block has a value bound, so it is nonzero
  replace hsupp : ∀ i j k : Fin (m + 1), levelBlock lx ly lz (i, j, k) T ≠ 0 ↔
      ((i : ℕ) + j + k = m ∧ inS i j k = true) := fun i j k =>
    ⟨hsupp i j k, fun h => (hval i j k h.1 h.2).ne_zero⟩
  obtain ⟨hp, hsum, hmg, hle⟩ := hc
  refine (leLogValue_of_productWeights_of_laserMethodZeroPenalty hlaser htight
    (S := {s | (s.1 : ℕ) + s.2.1 + s.2.2 = m ∧ inS s.1 s.2.1 s.2.2 = true})
    (fun s => (hsupp s.1 s.2.1 s.2.2).symm)
    ⟨certWeight_nonneg hp, (sum_fin_eq_simplexSum m (c.wt inS)).trans (by simp [hsum])⟩
    (fun s hs => by
      simp only [certWeight, NodeCert.wt]
      split_ifs <;> simp_all)
    (f := fun i => (c.f₀.getD i 1 : ℝ)) (g := fun i => (c.f₁.getD i 1 : ℝ))
    (h := fun i => (c.f₂.getD i 1 : ℝ))
    (fun i j k hs => by
      obtain ⟨p₀, p₁, p₂⟩ := hp i i.isLt j j.isLt k k.isLt hs.1 hs.2
      exact ⟨by exact_mod_cast p₀, by exact_mod_cast p₁, by exact_mod_cast p₂⟩)
    (fun i j k hs => by
      simp only [certWeight, hs.1, NodeCert.wt, hs.2, ↓reduceIte]
      push_cast
      ring)
    (sum_ite_certWeight (hmg 0 (by norm_num)) (val_coord 0))
    (sum_ite_certWeight (hmg 1 (by norm_num)) (val_coord 1))
    (sum_ite_certWeight (hmg 2 (by norm_num)) (val_coord 2)) hρ2 hρ3
    (v := fun s => coeffValue (cv s.1 s.2.1 s.2.2))
    (fun s hs => hval _ _ _ hs.1 hs.2)).mono (coeffValue_val_le hle
      (H := fun ℓ => ∑ b : Fin (m + 1), Real.negMulLog (c.mg ℓ b))
      fun ℓ hℓ => sum_entTerm_le hp (hmg ℓ hℓ) (val_coord ℓ))

end Cslib.Circuits.Arithmetic.MatrixMultiplication
