/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Grothendieck-constant bound on quantum advantage in XOR games

This file formalizes Theorem 7 of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004], bounding the entangled advantage
of any XOR game over its trivial random value by Grothendieck's constant times its classical
advantage, together with the converse equivalence and CHSH sharpness lower bound:

1. **Classical `‖·‖_{∞→1}` characterization (`xorWeightMatrix_inftyToOneNorm`):**
   For any finite XOR game `G` with bias matrix `W(x, y) = π(x, y) · xorCoeff(x, y)`,
   `‖W‖_{∞→1} = 2 · (ω_c(G) - τ(G))`.
2. **Grothendieck bound on XOR games (`quantumValue_sub_trivialWinProb_le_of_grothendieck`,
   `quantumValue_sub_trivialWinProb_le_krivineConstant`,
   `xorGame_quantumValue_sub_half_le_krivineConstant`):**
   Combining Tsirelson's unit-vector characterization (`exists_max_unit_vectors_xorGame`) with
   Grothendieck's inequality (`Cslib.ForMathlib.Matrix.grothendieck_inequality`) yields
   `ω*(G) - τ(G) ≤ K_Kriv · (ω_c(G) - τ(G))`, where `K_Kriv = π / (2 · log (1 + √2))` is
   Krivine's constant [Krivine1979].
3. **Converse equivalence (`grothendieck_of_xorGame_bound`):**
   Any constant `K` bounding `ω*(G) - 1/2 ≤ K · (ω_c(G) - 1/2)` across finite XOR games
   `xorGame μ f` is a valid Grothendieck constant for all finite real matrices.
4. **Sharpness (`quantumValue_sub_trivialWinProb_chsh`, `sqrt_two_le_of_xorGame_bound`):**
   CHSH achieves exact ratio `√2`, certifying `√2 ≤ K` for every valid XOR Grothendieck bound.

## Main results

* `Cslib.PCP.TwoProverGame.xorWeightMatrix`: the signed question-weight matrix `W x y` of an
  XOR game.
* `Cslib.PCP.TwoProverGame.xorWeightMatrix_inftyToOneNorm`:
  `inftyToOneNorm W = 2 * (G.value - τ)`.
* `Cslib.PCP.TwoProverGame.quantumValue_sub_trivialWinProb_le_krivineConstant`:
  [Cleve, Høyer, Toner, Watrous, §5.3, Theorem 7][CleveHoyerTonerWatrous2004].
* `Cslib.PCP.TwoProverGame.grothendieck_of_xorGame_bound`: converse recovering Grothendieck's
  inequality from uniform XOR game bounds.
* `Cslib.PCP.TwoProverGame.sqrt_two_le_of_xorGame_bound`: CHSH enforces `√2 ≤ K`.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Quantum Finset Real
open Cslib.ForMathlib.Matrix (abs_sum_sign_le_inftyToOneNorm grothendieck_inequality
  inftyToOneNorm inftyToOneNorm_le_iff inftyToOneNorm_nonneg krivineConstant)
open Cslib.ForMathlib.Real (cos_sq_pi_div_eight)
open Cslib.BitString (signVal)

section WeightMatrix

variable {X Y : Type*}

/-- The bias weight matrix `W(x, y) = π(x, y) · xorCoeff(x, y)` of a binary two-prover game
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
noncomputable def xorWeightMatrix (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] : Matrix X Y ℝ :=
  Matrix.of fun x y => (G.questions (x, y)).toReal * G.xorCoeff x y

@[simp] theorem xorWeightMatrix_apply (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (x : X) (y : Y) :
    G.xorWeightMatrix x y = (G.questions (x, y)).toReal * G.xorCoeff x y := by
  simp only [xorWeightMatrix, Matrix.of_apply]


/-- The `‖·‖_{∞→1}` norm of the bias matrix of an XOR game equals `2 · (ω_c(G) - τ(G))`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem xorWeightMatrix_inftyToOneNorm [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    inftyToOneNorm G.xorWeightMatrix = 2 * (G.value - G.trivialWinProb) := by
  let B (ha : X → Bool) (hb : Y → Bool) : ℝ :=
    ∑ x : X, ∑ y : Y, G.xorWeightMatrix x y * (signVal (ha x) * signVal (hb y))
  have hB_le (ha : X → Bool) (hb : Y → Bool) : B ha hb ≤ 2 * (G.value - G.trivialWinProb) := by
    have hwin := G.winProb_sub_trivialWinProb hG ha hb
    simp only [B, xorWeightMatrix_apply]
    linarith [G.winProb_le_value ha hb]
  have hsign (σ : X → Bool) (τ : Y → Bool) :
      (∑ x : X, ∑ y : Y, G.xorWeightMatrix x y *
        (if σ x then (1 : ℝ) else -1) * (if τ y then (1 : ℝ) else -1)) =
        B (fun x => !σ x) (fun y => !τ y) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      cases hσ : σ x <;> cases hτ : τ y <;> simp [signVal, hσ, hτ]
  apply le_antisymm
  · rw [inftyToOneNorm_le_iff]
    intro σ τ
    have hneg : -B (fun x => !σ x) (fun y => !τ y) = B (fun x => !σ x) τ := by
      sum_ring [B, Cslib.BitString.signVal_not]
    rw [hsign, abs_le]
    exact ⟨by linarith [hB_le (fun x => !σ x) τ], hB_le _ _⟩
  · obtain ⟨ha, hb, hmax⟩ := G.exists_winProb_eq_value
    have hwin := G.winProb_sub_trivialWinProb hG ha hb
    have hle : B ha hb ≤ inftyToOneNorm G.xorWeightMatrix := by
      simpa only [hsign, Bool.not_not] using (le_abs_self _).trans
        (abs_sum_sign_le_inftyToOneNorm G.xorWeightMatrix (fun x => !ha x) (fun y => !hb y))
    simp only [B, xorWeightMatrix_apply, hmax] at hle hwin
    linarith

/-- Every XOR game has classical value at least its trivial random value: `τ(G) ≤ ω_c(G)`. -/
theorem trivialWinProb_le_value [Finite X] [Finite Y] {G : TwoProverGame X Y Bool Bool}
    (hG : G.IsXORGame) : G.trivialWinProb ≤ G.value := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  linarith [G.xorWeightMatrix_inftyToOneNorm hG, inftyToOneNorm_nonneg G.xorWeightMatrix]

end WeightMatrix

section GrothendieckBound

variable {X Y : Type*}

/-- Any Grothendieck constant `K` for the bias matrix of an XOR game `G` bounds the entangled
advantage over `τ(G)` by `K` times the classical advantage. -/
theorem quantumValue_sub_trivialWinProb_le_of_grothendieck
    [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) {K : ℝ}
    (hK : ∀ (u : X → EuclideanSpace ℝ (Fin (min (Fintype.card X) (Fintype.card Y))))
      (v : Y → EuclideanSpace ℝ (Fin (min (Fintype.card X) (Fintype.card Y)))),
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      |∑ x, ∑ y, G.xorWeightMatrix x y * inner ℝ (u x) (v y)| ≤
        K * inftyToOneNorm G.xorWeightMatrix) :
    G.quantumValue - G.trivialWinProb ≤ K * (G.value - G.trivialWinProb) := by
  obtain ⟨u, v, hu, hv, _, hq⟩ := exists_max_unit_vectors_xorGame hG
  have hg := (le_abs_self _).trans (hK u v (fun x => (hu x).le) (fun y => (hv y).le))
  rw [G.xorWeightMatrix_inftyToOneNorm hG] at hg
  simp only [xorWeightMatrix_apply] at hg
  linarith

/-- **CHTW Theorem 7** ([Cleve, Høyer, Toner, Watrous, §5.3, Theorem 7][CleveHoyerTonerWatrous2004];
[Grothendieck1953]; [Krivine1979]): for every finite XOR game `G`,
`ω*(G) - τ(G) ≤ K_Kriv · (ω_c(G) - τ(G))`, where `K_Kriv = π / (2 · log (1 + √2))`. -/
theorem quantumValue_sub_trivialWinProb_le_krivineConstant
    [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    G.quantumValue - G.trivialWinProb ≤
      krivineConstant * (G.value - G.trivialWinProb) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact quantumValue_sub_trivialWinProb_le_of_grothendieck hG fun u v hu hv =>
    grothendieck_inequality G.xorWeightMatrix u v hu hv

/-- Specialization of CHTW Theorem 7 to canonical XOR games `xorGame μ f`:
`ω*(xorGame μ f) - 1/2 ≤ K_Kriv · (ω_c(xorGame μ f) - 1/2)`. -/
theorem xorGame_quantumValue_sub_half_le_krivineConstant
    [Finite X] [Finite Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).quantumValue - 1 / 2 ≤
      krivineConstant * ((xorGame μ f).value - 1 / 2) := by
  simpa only [trivialWinProb_xorGame] using
    quantumValue_sub_trivialWinProb_le_krivineConstant (isXORGame_xorGame μ f)

end GrothendieckBound

section SharpnessAndExamples

/-- The trivial random winning probability of `chsh` is `1 / 2`. -/
@[simp] theorem trivialWinProb_chsh : chsh.trivialWinProb = 1 / 2 := by
  rw [chsh_eq_xorGame, trivialWinProb_xorGame]

/-- For `chsh`, `ω*(chsh) - τ(chsh) = √2 · (ω_c(chsh) - τ(chsh))`
([Cleve, Høyer, Toner, Watrous, §3.1, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem quantumValue_sub_trivialWinProb_chsh :
    chsh.quantumValue - chsh.trivialWinProb = √2 * (chsh.value - chsh.trivialWinProb) := by
  rw [quantumValue_chsh, value_chsh, trivialWinProb_chsh, cos_sq_pi_div_eight]
  ring

/-- Any constant `K` bounding `ω*(G) - τ(G) ≤ K · (ω_c(G) - τ(G))` for binary XOR games
must satisfy `√2 ≤ K`, as witnessed by `chsh`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem sqrt_two_le_of_xorGame_bound {K : ℝ}
    (hK : ∀ (G : TwoProverGame Bool Bool Bool Bool),
      G.IsXORGame → G.quantumValue - G.trivialWinProb ≤ K * (G.value - G.trivialWinProb)) :
    √2 ≤ K := by
  have h := hK chsh (chsh_eq_xorGame ▸ isXORGame_xorGame _ _)
  rw [quantumValue_sub_trivialWinProb_chsh, value_chsh, trivialWinProb_chsh] at h
  linarith

end SharpnessAndExamples

section Converse

/-- Realize the `(inl, inr)` block of any real positive semidefinite matrix `M` with unit diagonal
by unit vectors in `EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))`. -/
theorem exists_fin_unit_vectors_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosSemidef) (hdiag : ∀ p, M p p = 1) :
    ∃ (u' : m → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n))))
      (v' : n → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      ∀ i j, inner ℝ (u' i) (v' j) = M (Sum.inl i) (Sum.inr j) := by
  obtain ⟨vec, hvec_inner⟩ := hM.exists_gram_vectors (Fintype.equivFin (m ⊕ n))
  have hnorm (p : m ⊕ n) : ‖vec p‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      hvec_inner, hdiag p]
  exact ⟨fun i => vec (Sum.inl i), fun j => vec (Sum.inr j),
    fun i => hnorm (Sum.inl i), fun j => hnorm (Sum.inr j),
    fun i j => hvec_inner (Sum.inl i) (Sum.inr j)⟩

/-- Realize the inner-product table `⟪u i, v j⟫` of vectors of norm at most `1` in an arbitrary
real inner product space `H` by unit vectors in `EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))`. -/
theorem exists_fin_unit_vectors_of_norm_le_one {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (u' : m → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n))))
      (v' : n → EuclideanSpace ℝ (Fin (Fintype.card (m ⊕ n)))),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      ∀ i j, inner ℝ (u' i) (v' j) = inner ℝ (u i) (v j) := by
  classical
  let w : m ⊕ n → H := Sum.elim u v
  have hw_le : ∀ p, ‖w p‖ ≤ 1 := Sum.rec hu hv
  have hD_psd : (Matrix.diagonal fun p => 1 - ‖w p‖ ^ 2).PosSemidef :=
    Matrix.PosSemidef.diagonal fun p => sub_nonneg.mpr (by nlinarith [hw_le p, norm_nonneg (w p)])
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_posSemidef
    ((Matrix.posSemidef_gram ℝ w).add hD_psd) fun p => by simp [Matrix.gram_apply]
  refine ⟨u', v', hu', hv', fun i j => ?_⟩
  simpa [Matrix.gram_apply, Matrix.diagonal_apply_ne _ Sum.inl_ne_inr, w] using hinner i j

private theorem abs_sum_inner_le_of_vectors {m n : Type*} [Fintype m] [Fintype n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (u : m → H) (v : n → H) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (M : ℕ) (u' : m → EuclideanSpace ℝ (Fin M)) (v' : n → EuclideanSpace ℝ (Fin M)),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧
      |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| =
        ∑ i, ∑ j, A i j * inner ℝ (u' i) (v' j) := by
  obtain ⟨u', v', hu', hv', huv'⟩ := exists_fin_unit_vectors_of_norm_le_one u v hu hv
  rcases le_or_gt 0 (∑ i, ∑ j, A i j * inner ℝ (u i) (v j)) with h | h
  · exact ⟨_, u', v', hu', hv', by simp only [abs_of_nonneg h, huv']⟩
  · exact ⟨_, fun i => -u' i, v', fun i => by simpa using hu' i, hv', by
      rw [abs_of_neg h]
      sum_ring [huv', inner_neg_left]⟩

private theorem sum_sum_equiv {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (e1 : p ≃ m) (e2 : q ≃ n) (g : m → n → ℝ) :
    (∑ i : p, ∑ j : q, g (e1 i) (e2 j)) = ∑ x : m, ∑ y : n, g x y :=
  Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e2 _ _ fun _ => rfl

private theorem inftyToOneNorm_smul_pos {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (hc : 0 < c) (M : Matrix m n ℝ) :
    inftyToOneNorm (c • M) = c * inftyToOneNorm M := by
  have hterm (σ : m → Bool) (τ : n → Bool) :
      |∑ i : m, ∑ j : n, (c • M) i j * (if σ i then (1 : ℝ) else -1) *
          (if τ j then (1 : ℝ) else -1)| =
        c * |∑ i : m, ∑ j : n, M i j * (if σ i then (1 : ℝ) else -1) *
          (if τ j then (1 : ℝ) else -1)| := by
    rw [show (∑ i : m, ∑ j : n, (c • M) i j * (if σ i then (1 : ℝ) else -1) *
        (if τ j then (1 : ℝ) else -1)) = c * ∑ i : m, ∑ j : n, M i j *
        (if σ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) by
      sum_ring [Matrix.smul_apply, smul_eq_mul], abs_mul, abs_of_pos hc]
  refine le_antisymm ((inftyToOneNorm_le_iff _).mpr fun σ τ => ?_)
    ((le_div_iff₀' hc).mp ((inftyToOneNorm_le_iff _).mpr fun σ τ => ?_))
  · rw [hterm]
    gcongr
    exact abs_sum_sign_le_inftyToOneNorm M σ τ
  · rw [le_div_iff₀' hc, ← hterm]
    exact abs_sum_sign_le_inftyToOneNorm (c • M) σ τ

private theorem inftyToOneNorm_submatrix_le {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (A : Matrix m n ℝ) (e1 : p ≃ m) (e2 : q ≃ n) :
    inftyToOneNorm (A.submatrix e1 e2) ≤ inftyToOneNorm A :=
  (inftyToOneNorm_le_iff _).mpr fun σ τ => by
    rw [show (∑ i : p, ∑ j : q, A.submatrix e1 e2 i j * (if σ i then (1 : ℝ) else -1) *
        (if τ j then (1 : ℝ) else -1)) = ∑ x : m, ∑ y : n, A x y *
        (if σ (e1.symm x) then (1 : ℝ) else -1) * (if τ (e2.symm y) then (1 : ℝ) else -1) by
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
        sum_sum_equiv e1 e2 fun x y =>
          A x y * (if σ (e1.symm x) then (1 : ℝ) else -1) *
            (if τ (e2.symm y) then (1 : ℝ) else -1)]
    exact abs_sum_sign_le_inftyToOneNorm A _ _

private theorem inftyToOneNorm_submatrix {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] (A : Matrix m n ℝ) (e1 : p ≃ m) (e2 : q ≃ n) :
    inftyToOneNorm (A.submatrix e1 e2) = inftyToOneNorm A :=
  le_antisymm (inftyToOneNorm_submatrix_le A e1 e2) <| by
    simpa [Matrix.submatrix_submatrix] using
      inftyToOneNorm_submatrix_le (A.submatrix e1 e2) e1.symm e2.symm

/-- Normalize any nonzero real matrix `B : Matrix (Fin p) (Fin q) ℝ` into an XOR game
`G = xorGame μ f` whose bias matrix is `(∑ i, ∑ j, |B i j|)⁻¹ • B`. -/
private theorem exists_xorGame_of_matrix {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (hZ_pos : 0 < ∑ i : Fin p, ∑ j : Fin q, |B i j|) :
    ∃ (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      let Z := ∑ i : Fin p, ∑ j : Fin q, |B i j|
      (∀ i j, (xorGame μ f).xorWeightMatrix i j = B i j / Z) ∧
      (xorGame μ f).value - 1 / 2 = inftyToOneNorm B / (2 * Z) := by
  let Z : ℝ := ∑ i : Fin p, ∑ j : Fin q, |B i j|
  let μ : PMF (Fin p × Fin q) := PMF.ofFintype (fun r => ENNReal.ofReal (|B r.1 r.2| / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div,
      Fintype.sum_prod_type, div_self hZ_pos.ne', ENNReal.ofReal_one])
  let f : Fin p → Fin q → Bool := fun i j => decide (B i j < 0)
  have hW (i : Fin p) (j : Fin q) : (xorGame μ f).xorWeightMatrix i j = B i j / Z := by
    rw [xorWeightMatrix_apply, xorCoeff_xorGame]
    simp only [xorGame, μ, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ |B i j| / Z), f]
    by_cases hneg : B i j < 0
    · simp only [hneg, decide_true, signVal, ↓reduceIte, abs_of_neg hneg]
      ring
    · simp [hneg, signVal, abs_of_nonneg (not_lt.mp hneg)]
  refine ⟨μ, f, hW, ?_⟩
  have hn1 := (xorGame μ f).xorWeightMatrix_inftyToOneNorm (isXORGame_xorGame μ f)
  rw [trivialWinProb_xorGame, show (xorGame μ f).xorWeightMatrix = Z⁻¹ • B from
    Matrix.ext fun i j => by rw [hW i j, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div],
    inftyToOneNorm_smul_pos _ (by positivity)] at hn1
  field_simp [show Z ≠ 0 from hZ_pos.ne'] at hn1 ⊢
  linarith

private theorem grothendieck_of_xorGame_bound_of_sum_abs_pos {K : ℝ}
    (hK : ∀ (p q : ℕ) [NeZero p] [NeZero q] (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      (xorGame μ f).quantumValue - 1 / 2 ≤ K * ((xorGame μ f).value - 1 / 2))
    {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Matrix m n ℝ) (hZ_pos : 0 < ∑ i, ∑ j, |A i j|) (u : m → H) (v : n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| ≤ K * inftyToOneNorm A := by
  let Z : ℝ := ∑ i, ∑ j, |A i j|
  obtain ⟨M, u', v', hu', hv', hEq⟩ := abs_sum_inner_le_of_vectors A u v hu hv
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let B : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := A.submatrix em en
  have hBsum : (∑ i, ∑ j, |B i j|) = Z := by
    simpa only [B, Matrix.submatrix_apply] using sum_sum_equiv em en fun x y => |A x y|
  obtain ⟨μ, f, hW, hval_G⟩ := exists_xorGame_of_matrix B (hBsum ▸ hZ_pos)
  rw [hBsum] at hW hval_G
  rw [inftyToOneNorm_submatrix] at hval_G
  have hsum_obj : ∑ i : m, ∑ j : n, A i j * inner ℝ (u' i) (v' j) =
      Z * ∑ i, ∑ j, (xorGame μ f).xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) := by
    rw [← sum_sum_equiv em en fun x y => A x y * inner ℝ (u' x) (v' y)]
    simp only [Finset.mul_sum, hW, ← mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (show Z ≠ 0 from hZ_pos.ne'), B, Matrix.submatrix_apply]
  have hq_le : ∑ i, ∑ j,
        (xorGame μ f).xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) ≤
      2 * ((xorGame μ f).quantumValue - 1 / 2) := by
    obtain ⟨_, _, _, _, hmax, hopt⟩ := exists_max_unit_vectors_xorGame (isXORGame_xorGame μ f)
    simp only [xorWeightMatrix_apply, trivialWinProb_xorGame] at hopt ⊢
    linarith [hmax (fun i => u' (em i)) (fun j => v' (en j)) (fun _ => hu' _) (fun _ => hv' _)]
  calc |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)|
      = Z * ∑ i, ∑ j, (xorGame μ f).xorWeightMatrix i j * inner ℝ (u' (em i)) (v' (en j)) :=
          hEq.trans hsum_obj
    _ ≤ Z * (2 * ((xorGame μ f).quantumValue - 1 / 2)) := by gcongr
    _ ≤ Z * (2 * (K * ((xorGame μ f).value - 1 / 2))) := by
          gcongr
          exact hK _ _ μ f
    _ = K * inftyToOneNorm A := by
          rw [hval_G]
          field_simp [show Z ≠ 0 from hZ_pos.ne']

/-- **Converse of CHTW Theorem 7**
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]):
any `K` bounding `ω*(xorGame μ f) - 1/2 ≤ K · (ω_c(xorGame μ f) - 1/2)` across finite XOR games
on `Fin p × Fin q` is a valid Grothendieck constant for all finite real matrices. -/
theorem grothendieck_of_xorGame_bound {K : ℝ}
    (hK : ∀ (p q : ℕ) [NeZero p] [NeZero q] (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      (xorGame μ f).quantumValue - 1 / 2 ≤ K * ((xorGame μ f).value - 1 / 2))
    {m n : Type*} [Fintype m] [Fintype n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Matrix m n ℝ) (u : m → H) (v : n → H)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| ≤ K * inftyToOneNorm A := by
  have hK0 : 0 ≤ K := by
    let G := xorGame (PMF.pure ((0 : Fin 1), (0 : Fin 1))) (fun _ _ => false)
    have hv : 1 ≤ G.value :=
      (by simp [G, xorGame, TwoProverGame.winProb,
          Fintype.sum_subsingleton _ ((0 : Fin 1), (0 : Fin 1))] :
        G.winProb (fun _ => false) (fun _ => false) = 1) ▸ G.winProb_le_value _ _
    nlinarith [hK 1 1 (PMF.pure (0, 0)) (fun _ _ => false), G.value_le_quantumValue]
  have hnn : 0 ≤ K * inftyToOneNorm A := mul_nonneg hK0 (inftyToOneNorm_nonneg A)
  rcases isEmpty_or_nonempty m with _ | _
  · simp [hnn]
  rcases isEmpty_or_nonempty n with _ | _
  · simp [hnn]
  rcases (by positivity : (0 : ℝ) ≤ ∑ i, ∑ j, |A i j|).eq_or_lt with hZ0 | hZ_pos
  · have hA0 (i : m) (j : n) : A i j = 0 := abs_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hZ0.symm i
          (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa only [hA0, zero_mul, Finset.sum_const_zero, abs_zero] using hnn
  · exact grothendieck_of_xorGame_bound_of_sum_abs_pos hK A hZ_pos u v hu hv

end Converse

end Cslib.PCP.TwoProverGame
