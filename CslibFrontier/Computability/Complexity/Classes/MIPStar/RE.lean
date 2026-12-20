/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector
import CslibFrontier.Tactic.PolyTime

/-!
# `MIP* ⊆ RE`

Every problem in `Cslib.Complexity.MIPStar` is recursively enumerable
(`Cslib.Complexity.MIPStar_subset_isRE`): a polynomial-time two-prover one-round game verifier
whose entangled value is `1` on yes-instances and at most `1/2` on no-instances is semidecided by
searching over finite-dimensional quantum strategies with Gaussian-rational entries and testing
whether a sub-normalized Gram-matrix certificate witnesses entangled value strictly above `3/4`
([Ji, Natarajan, Vidick, Wright and Yuen, §1 and §5.3][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)).

A finite-dimensional strategy is witnessed by dimensions `(n, m)`, a positive common denominator
`q`, a nonzero Gaussian-integer state vector `v`, and Gaussian-integer Kraus-like factors `C`, `D`
for each distinct question and answer. The POVM constraint `∑_a (C_a / q)† (C_a / q) ≤ I` is
certified purely by an integer Frobenius-norm slack inequality around `(15 / 16) I`, which
guarantees that the remainder `I - ∑_a (C_a / q)† (C_a / q)` is positive semidefinite and can be
absorbed into a fixed outcome without decreasing any accepting probability. Conversely, any
entangled strategy of value `> 7/8` has square-root effects scaled by `√(15 / 16)` whose
Gaussian-rational approximations satisfy all strict inequalities for sufficiently large `q`, by
continuity.

## Main results

* `Cslib.Complexity.MIPStar_subset_isRE`: `MIP* ⊆ RE` under every encoding.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Turing.MultiTapeTM Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Gaussian integers (`ℤ × ℤ`) and list sums -/

private abbrev GaussInt := ℤ × ℤ

private def gToComplex (z : GaussInt) : ℂ := ⟨z.1, z.2⟩
private def gZero : GaussInt := (0, 0)
private def gMul (z w : GaussInt) : GaussInt := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
private def gConj (z : GaussInt) : GaussInt := (z.1, -z.2)
private def gNormSq (z : GaussInt) : ℤ := z.1 * z.1 + z.2 * z.2
private def gSum (l : List GaussInt) : GaussInt := ((l.map Prod.fst).sum, (l.map Prod.snd).sum)

private lemma gToComplex_mul (z w : GaussInt) :
    gToComplex (gMul z w) = gToComplex z * gToComplex w := by
  apply Complex.ext <;> simp [gToComplex, gMul]

private lemma gToComplex_conj (z : GaussInt) :
    gToComplex (gConj z) = star (gToComplex z) := by
  apply Complex.ext <;> simp [gToComplex, gConj]

private lemma gNormSq_cast (z : GaussInt) : (gNormSq z : ℝ) = ‖gToComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gNormSq]
  simp [gToComplex]

private lemma gToComplex_gSum (l : List GaussInt) :
    gToComplex (gSum l) = (l.map gToComplex).sum := by
  induction l with
  | nil => apply Complex.ext <;> simp [gToComplex, gSum]
  | cons a l ih =>
    apply Complex.ext <;>
      simp [gToComplex, gSum, ← ih]

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc]
    rfl

/-! ### Rounding approximation -/

private noncomputable def roundGauss (q : ℕ) (z : ℂ) : GaussInt :=
  (⌊(q : ℝ) * z.re⌋, ⌊(q : ℝ) * z.im⌋)

private lemma tendsto_roundReal (x : ℝ) :
    Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * (⌊(q : ℝ) * x⌋ : ℝ)) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs,
    show (q : ℝ)⁻¹ * (⌊(q : ℝ) * x⌋ : ℝ) - x = (q : ℝ)⁻¹ * ((⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x) by
      field_simp [hqpos.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hqpos)]
  have habs : |(⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor ((q : ℝ) * x)],
      by linarith [Int.floor_le ((q : ℝ) * x)]⟩
  exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hqpos.le)).trans_eq (mul_one _)

private lemma tendsto_roundGauss (z : ℂ) :
    Tendsto (fun q : ℕ => (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q z))) atTop (nhds z) := by
  have hcomb := ((Complex.continuous_ofReal.tendsto z.re).comp (tendsto_roundReal z.re)).add
    (((Complex.continuous_ofReal.tendsto z.im).comp (tendsto_roundReal z.im)).mul
      (tendsto_const_nhds (x := Complex.I)))
  rw [Complex.re_add_im] at hcomb
  refine hcomb.congr fun q => ?_
  apply Complex.ext <;> simp [gToComplex, roundGauss]

/-! ### Frobenius-norm slack POVM and Kronecker lower bound -/

private lemma posSemidef_smul_one_add_of_frobenius_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∑ i, ∑ j, ‖E i j‖ ^ 2 ≤ c ^ 2) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) + E).PosSemidef := by
  have hHerm : ((c : ℂ) • (1 : Matrix ι ι ℂ) + E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hE.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg hHerm fun u => ?_
  have hnorm : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    simpa [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq] using
      congrArg Complex.re
        (Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 u))
  have hsplit : (star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u)).re =
      c * (∑ i, ‖u i‖ ^ 2) + (star u ⬝ᵥ (E *ᵥ u)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hnorm]
  change 0 ≤ (star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u)).re
  rw [hsplit]
  have hbound : |(star u ⬝ᵥ (E *ᵥ u)).re| ≤ c * ∑ i, ‖u i‖ ^ 2 := by
    have h2 : ‖star u ⬝ᵥ (E *ᵥ u)‖ ≤ ∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      calc ‖∑ i, ∑ j, star (u i) * (E i j * u j)‖
          ≤ ∑ i, ∑ j, ‖star (u i) * (E i j * u j)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              simp only [norm_mul, norm_star]
              ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => ‖E p.1 p.2‖) (fun p => ‖u p.1‖ * ‖u p.2‖)
    have hsumU : (∑ p : ι × ι, (‖u p.1‖ * ‖u p.2‖) ^ 2) = (∑ i, ‖u i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hsq : (∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖)) ^ 2 ≤
        (c * ∑ i, ‖u i‖ ^ 2) ^ 2 := by
      rw [mul_pow]
      rw [hsumU] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (by rwa [Fintype.sum_prod_type]) (sq_nonneg _))
    exact (Complex.abs_re_le_norm _).trans (h2.trans
      (le_of_sq_le_sq hsq (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  linarith [(abs_le.mp hbound).1]

private lemma posSemidef_rem_of_frob_le {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (C : A → Matrix ι ι ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    ((1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a).PosSemidef := by
  have hE : (((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  have hrem : (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a =
      ((1 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  rw [hrem]
  exact posSemidef_smul_one_add_of_frobenius_le hE (by norm_num) hC

private noncomputable def povmOfGramSlack {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (a₀ : A) (C : A → Matrix ι ι ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    POVM A ι where
  effect a := (C a)ᴴ * C a + if a = a₀ then 1 - ∑ a', (C a')ᴴ * C a' else 0
  posSemidef a := (Matrix.posSemidef_conjTranspose_mul_self (C a)).add <| by
    split_ifs
    · exact posSemidef_rem_of_frob_le C hC
    · exact Matrix.PosSemidef.zero
  sum_effect := by simp [Finset.sum_add_distrib]

private lemma gram_kronecker_le_povm_prob {A B ι κ : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a₀ : A) (b₀ : B) (C : A → Matrix ι ι ℂ) (D : B → Matrix κ κ ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (hD : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
      ∑ b, (D b)ᴴ * D b) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (ψ : EuclideanSpace ℂ (ι × κ)) (a : A) (b : B) :
    ∑ k : ι, ∑ l : κ, ‖∑ i : ι, ∑ j : κ, C a k i * D b l j * ψ.ofLp (i, j)‖ ^ 2 ≤
      ((povmOfGramSlack a₀ C hC).kronecker (povmOfGramSlack b₀ D hD)).prob ψ (a, b) := by
  let M := povmOfGramSlack a₀ C hC
  let N := povmOfGramSlack b₀ D hD
  let RA := if a = a₀ then (1 : Matrix ι ι ℂ) - ∑ a', (C a')ᴴ * C a' else 0
  let RB := if b = b₀ then (1 : Matrix κ κ ℂ) - ∑ b', (D b')ᴴ * D b' else 0
  have hRA : RA.PosSemidef := by
    dsimp only [RA]
    split_ifs
    · exact posSemidef_rem_of_frob_le C hC
    · exact Matrix.PosSemidef.zero
  have hRB : RB.PosSemidef := by
    dsimp only [RB]
    split_ifs
    · exact posSemidef_rem_of_frob_le D hD
    · exact Matrix.PosSemidef.zero
  have hdiff : M.effect a ⊗ₖ N.effect b =
      ((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b) + (RA ⊗ₖ N.effect b + ((C a)ᴴ * C a) ⊗ₖ RB) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [M, N, povmOfGramSlack, RA, RB, Matrix.add_apply, kronecker_apply]
    ring
  have hnonneg : 0 ≤ (star ψ.ofLp ⬝ᵥ
      ((RA ⊗ₖ N.effect b + ((C a)ᴴ * C a) ⊗ₖ RB) *ᵥ ψ.ofLp)).re :=
    (Complex.nonneg_iff.mp (((hRA.kronecker (N.posSemidef b)).add
      ((Matrix.posSemidef_conjTranspose_mul_self (C a)).kronecker hRB)).dotProduct_mulVec_nonneg
        ψ.ofLp)).1
  have hgram : (star ψ.ofLp ⬝ᵥ ((((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b)) *ᵥ ψ.ofLp)).re =
      ∑ k : ι, ∑ l : κ, ‖∑ i : ι, ∑ j : κ, C a k i * D b l j * ψ.ofLp (i, j)‖ ^ 2 := by
    rw [show ((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b) = (C a ⊗ₖ D b)ᴴ * (C a ⊗ₖ D b) by
        rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul],
      ← Matrix.norm_toLp_mulVec_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 2
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
  change _ ≤ (star ψ.ofLp ⬝ᵥ ((M.effect a ⊗ₖ N.effect b) *ᵥ ψ.ofLp)).re
  rw [hdiff, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hgram]
  linarith

/-! ### Game winning probability and witness packing -/

private lemma game_quantumWinProb_eq_sum {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m)) :
    (V.game enc a).quantumWinProb S =
      ((2 ^ V.bound enc a : ℕ) : ℝ)⁻¹ *
        ∑ r : Fin (2 ^ V.bound enc a), ∑ u : Fin (2 ^ V.bound enc a),
          ∑ v : Fin (2 ^ V.bound enc a),
            let q := V.sample (a, BitString.lowBits (V.bound enc a) r.val)
            if V.decide (a, q, (BitString.lowBits (V.bound enc a) u.val,
                BitString.lowBits (V.bound enc a) v.val)) = true then
              S.prob q.1 q.2 ((BitString.equivFin (V.bound enc a)).symm u)
                ((BitString.equivFin (V.bound enc a)).symm v)
            else 0 := by
  classical
  let bLen := V.bound enc a
  let f : (Fin bLen → Bool) → List Bool × List Bool := fun r => V.sample (a, List.ofFn r)
  let law : PMF (Fin bLen → Bool) := PMF.uniformOfFintype (Fin bLen → Bool)
  have heq : (V.game enc a).quantumWinProb S =
      ((V.game enc a).toSeeded.pullbackSeed law f).answersWinProb S.answers := by
    rw [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb,
      (V.game enc a).toSeeded.answersWinProb_pullbackSeed law f S.answers]
    rfl
  rw [heq, SeededGame.answersWinProb_eq_sum]
  have hcard : Fintype.card (Fin bLen → Bool) = 2 ^ bLen := by simp
  simp only [SeededGame.pullbackSeed, TwoProverGame.toSeeded, GameVerifier.game, f, law,
    PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, Function.comp_apply, id_eq]
  congr 1
  rw [← (BitString.equivFin bLen).symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← (BitString.equivFin bLen).symm.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (BitString.equivFin bLen).symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [BitString.lowBits_eq_ofFn_equivFin_symm, Prod.mk.eta]
  split_ifs
  · rw [QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq,
      ENNReal.toReal_ofReal (S.prob_nonneg _ _ _ _)]
  · rfl

private lemma exists_quantumStrategy_lt_quantumWinProb {X Y A B : Type} [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) {c : ℝ} (hc : 0 ≤ c) (hlt : c < G.quantumValue) :
    ∃ (n m : ℕ) (S : QuantumStrategy X Y A B (Fin n) (Fin m)), c < G.quantumWinProb S := by
  by_contra hall
  push Not at hall
  have hle : G.quantumValue ≤ c := G.quantumValue_le hc fun {ι κ} _ _ _ _ S => by
    rw [← G.quantumWinProb_reindex S (Fintype.equivFin ι) (Fintype.equivFin κ)]
    exact hall (Fintype.card ι) (Fintype.card κ) _
  linarith

private def firstIdx (f : ℕ → List Bool) (N : ℕ) (target : List Bool) : ℕ :=
  ((List.range N).find? fun r' => decide (f r' = target)).getD N

private lemma firstIdx_lt_and_eq {f : ℕ → List Bool} {N r : ℕ} {target : List Bool}
    (hr : r < N) (heq : f r = target) :
    firstIdx f N target < N ∧ f (firstIdx f N target) = target := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp <|
    (List.find?_isSome (p := fun r' => decide (f r' = target))).mpr
      ⟨r, List.mem_range.mpr hr, decide_eq_true heq⟩
  have htest := List.find?_some hk
  simp only [firstIdx, hk, Option.getD_some]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hk), of_decide_eq_true htest⟩

private def entry4D (l : List GaussInt) (N d r u i j : ℕ) : GaussInt :=
  l.getD (((r * N + u) * d + i) * d + j) gZero

private def gram4D (l : List GaussInt) (N d r i j : ℕ) : GaussInt :=
  gSum ((List.range N).map fun u =>
    gSum ((List.range d).map fun k =>
      gMul (gConj (entry4D l N d r u k i)) (entry4D l N d r u k j)))

private def frob4D (l : List GaussInt) (N d : ℕ) (q : ℤ) (r : ℕ) : ℤ :=
  ((List.range d).map fun i =>
    ((List.range d).map fun j =>
      let g := gram4D l N d r i j
      gNormSq ((if i = j then 15 * q * q else 0) - 16 * g.1, -(16 * g.2))).sum).sum

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private def pack2D (n m : ℕ) (f : Fin n → Fin m → GaussInt) : List GaussInt :=
  List.ofFn fun idx : Fin (n * m) =>
    if h : m = 0 then gZero else
      f ⟨idx.val / m, div_lt_of_lt_mul_right idx.isLt⟩
        ⟨idx.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

private def pack4D (N d : ℕ) (f : Fin N → Fin N → Fin d → Fin d → GaussInt) : List GaussInt :=
  List.ofFn fun idx : Fin (N * N * d * d) =>
    if h : d = 0 ∨ N = 0 then gZero else
      have hd0 : 0 < d := Nat.pos_of_ne_zero (mt Or.inl h)
      have hN0 : 0 < N := Nat.pos_of_ne_zero (mt Or.inr h)
      let t1 := idx.val / d
      let t2 := t1 / d
      have ht1 : t1 < N * N * d := div_lt_of_lt_mul_right idx.isLt
      have ht2 : t2 < N * N := div_lt_of_lt_mul_right ht1
      f ⟨t2 / N, div_lt_of_lt_mul_right ht2⟩ ⟨t2 % N, Nat.mod_lt _ hN0⟩
        ⟨t1 % d, Nat.mod_lt _ hd0⟩ ⟨idx.val % d, Nat.mod_lt _ hd0⟩

private lemma entry4D_pack4D {N d : ℕ} (f : Fin N → Fin N → Fin d → Fin d → GaussInt)
    (r u : Fin N) (i j : Fin d) :
    entry4D (pack4D N d f) N d r.val u.val i.val j.val = f r u i j := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hN0 : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
  have hne : ¬(d = 0 ∨ N = 0) := by tauto
  have ht2_lt : r.val * N + u.val < N * N := by nlinarith [r.isLt, u.isLt]
  have ht1_lt : (r.val * N + u.val) * d + i.val < N * N * d := by nlinarith [i.isLt]
  have hidx : ((r.val * N + u.val) * d + i.val) * d + j.val < N * N * d * d := by
    nlinarith [j.isLt]
  simp only [entry4D, pack4D, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
    Option.getD_some, hne]
  simp only [Nat.mul_add_div_of_lt _ j.isLt, Nat.mul_add_mod_of_lt j.isLt,
    Nat.mul_add_div_of_lt _ i.isLt, Nat.mul_add_mod_of_lt i.isLt,
    Nat.mul_add_div_of_lt _ u.isLt, Nat.mul_add_mod_of_lt u.isLt, Fin.eta]

private lemma getD_pack2D {n m : ℕ} (f : Fin n → Fin m → GaussInt) (i : Fin n) (j : Fin m) :
    (pack2D n m f).getD (i.val * m + j.val) gZero = f i j := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hidx : i.val * m + j.val < n * m := by nlinarith [i.isLt, j.isLt]
  simp only [pack2D, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
    Option.getD_some, hm0]
  simp only [Nat.mul_add_div_of_lt _ j.isLt, Nat.mul_add_mod_of_lt j.isLt, Fin.eta]

private lemma frob4D_eq_complex (l : List GaussInt) (N d q r : ℕ) (hq : 0 < q) :
    (frob4D l N d (q : ℤ) r : ℝ) = (16 * (q : ℝ) ^ 2) ^ 2 *
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ∑ u : Fin N,
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  simp only [frob4D, list_sum_map_range, Int.cast_sum, Finset.mul_sum, gNormSq_cast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hgram : gToComplex (gram4D l N d r i.val j.val) =
      ((q : ℝ) ^ 2 : ℂ) *
        (∑ u : Fin N,
          (Matrix.of fun a b : Fin d =>
              ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
          (Matrix.of fun a b : Fin d =>
              ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j := by
    simp only [gram4D, gToComplex_gSum, List.map_map, Function.comp_def, list_sum_map_range,
      gToComplex_mul, gToComplex_conj, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hq_pos.ne']
  have hcentry : gToComplex
      ((if i.val = j.val then 15 * (q : ℤ) * (q : ℤ) else 0) -
          16 * (gram4D l N d r i.val j.val).1,
        -(16 * (gram4D l N d r i.val j.val).2)) =
      ((16 * (q : ℝ) ^ 2 : ℝ) : ℂ) *
        (((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ∑ u : Fin N,
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j := by
    have hsub : gToComplex
        ((if i.val = j.val then 15 * (q : ℤ) * (q : ℤ) else 0) -
            16 * (gram4D l N d r i.val j.val).1,
          -(16 * (gram4D l N d r i.val j.val).2)) =
        (if i = j then (15 * (q : ℂ) * (q : ℂ)) else 0) -
          16 * gToComplex (gram4D l N d r i.val j.val) := by
      by_cases hij : i = j
      · subst hij
        apply Complex.ext <;> simp [gToComplex]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        apply Complex.ext <;> simp [gToComplex, hij, hne]
    rw [hsub, hgram, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  rw [hcentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]

/-! ### Strategy witness encoding, decoding, and polynomial-time verification -/

private abbrev encGaussInt : GaussInt ↪ List Bool :=
  encProd encIntBin encIntBin

private structure StrategyWitness where
  numSeeds : ℕ
  dimA : ℕ
  dimB : ℕ
  denomPred : ℕ
  state : List GaussInt
  alice : List GaussInt
  bob : List GaussInt

private enc_structure encStrategyWitness : StrategyWitness where
  numSeeds : encUnary,
  dimA : encUnary,
  dimB : encUnary,
  denomPred : encNat,
  state : (encList encGaussInt),
  alice : (encList encGaussInt),
  bob : (encList encGaussInt)

private def StrategyWitness.denom (W : StrategyWitness) : ℕ :=
  W.denomPred + 1

private def vAt (W : StrategyWitness) (i j : ℕ) : GaussInt :=
  W.state.getD (i * W.dimB + j) gZero

private def StrategyWitness.stateNormSq (W : StrategyWitness) : ℤ :=
  ((List.range W.dimA).map fun i =>
    ((List.range W.dimB).map fun j => gNormSq (vAt W i j)).sum).sum

private def rawPairEntry (N : ℕ) (W : StrategyWitness) (ra rb u v k l : ℕ) : ℤ :=
  gNormSq (gSum ((List.range W.dimA).map fun i =>
    gSum ((List.range W.dimB).map fun j =>
      gMul (gMul (entry4D W.alice N W.dimA ra u k i) (entry4D W.bob N W.dimB rb v l j))
        (vAt W i j))))

private def rawPairTerm (N : ℕ) (W : StrategyWitness) (ra rb u v : ℕ) : ℤ :=
  ((List.range W.dimA).map fun k =>
    ((List.range W.dimB).map fun l => rawPairEntry N W ra rb u v k l).sum).sum

private def rawScoreTerm {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) (W : StrategyWitness) (r u v : ℕ) : ℤ :=
  let bLen := V.bound enc a
  let N := W.numSeeds
  let qx (r' : ℕ) := (V.sample (a, BitString.lowBits bLen r')).1
  let qy (r' : ℕ) := (V.sample (a, BitString.lowBits bLen r')).2
  let ra := firstIdx qx N (qx r)
  let rb := firstIdx qy N (qy r)
  if V.decide (a, (qx r, qy r), (BitString.lowBits bLen u, BitString.lowBits bLen v)) then
    rawPairTerm N W ra rb u v
  else 0

private def rawScore {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) (W : StrategyWitness) : ℤ :=
  let N := W.numSeeds
  ((List.range N).map fun r =>
    ((List.range N).map fun u =>
      ((List.range N).map fun v => rawScoreTerm V enc a W r u v).sum).sum).sum

private def validWitnessBool {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) (W : StrategyWitness) : Bool :=
  let N := W.numSeeds
  let q : ℤ := (W.denom : ℕ)
  let q4 : ℤ := q ^ (4 : ℕ)
  decide (N = 2 ^ V.bound enc a) &&
    decide (0 < W.stateNormSq) &&
    (List.range N).all (fun r => decide (frob4D W.alice N W.dimA q r ≤ q4)) &&
    (List.range N).all (fun r => decide (frob4D W.bob N W.dimB q r ≤ q4)) &&
    decide (3 * (N : ℤ) * q4 * W.stateNormSq < 4 * rawScore V enc a W)

private abbrev RawGauss := (Bool × ℕ) × (Bool × ℕ)
private abbrev RawWitness :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × (List RawGauss × (List RawGauss × List RawGauss))

private abbrev encRawGauss : RawGauss ↪ List Bool :=
  encProd (encProd encBool encNat) (encProd encBool encNat)

private abbrev encRawWitness : RawWitness ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) (encProd encUnary encNat))
    (encProd (encList encRawGauss) (encProd (encList encRawGauss) (encList encRawGauss)))

private def rawWitnessDecoder : Decoder encRawWitness :=
  .pair (.pair (.pair .unary .unary) (.pair .unary .nat))
    (.pair (.list (.pair (.pair .bool .nat) (.pair .bool .nat)))
      (.pair (.list (.pair (.pair .bool .nat) (.pair .bool .nat)))
        (.list (.pair (.pair .bool .nat) (.pair .bool .nat)))))

private def rawIntToInt (x : Bool × ℕ) : ℤ := if x.1 then -(x.2 : ℤ) else (x.2 : ℤ)
private def intToRawInt (z : ℤ) : Bool × ℕ := (decide (z < 0), z.natAbs)
private def rawGaussToGauss (g : RawGauss) : GaussInt := (rawIntToInt g.1, rawIntToInt g.2)
private def gaussToRawGauss (g : GaussInt) : RawGauss := (intToRawInt g.1, intToRawInt g.2)

private def decodeWitness (t : ℕ) : StrategyWitness :=
  let rw := rawWitnessDecoder.decode (t.bits.take (t.bits.length - 1))
  ⟨rw.1.1.1, rw.1.1.2, rw.1.2.1, rw.1.2.2,
    rw.2.1.map rawGaussToGauss, rw.2.2.1.map rawGaussToGauss, rw.2.2.2.map rawGaussToGauss⟩

private def encodeWitnessNat (W : StrategyWitness) : ℕ :=
  let rw : RawWitness :=
    (((W.numSeeds, W.dimA), (W.dimB, W.denomPred)),
      (W.state.map gaussToRawGauss, W.alice.map gaussToRawGauss, W.bob.map gaussToRawGauss))
  ofBits (encRawWitness rw ++ [true])

private lemma decodeWitness_encodeWitnessNat (W : StrategyWitness) :
    decodeWitness (encodeWitnessNat W) = W := by
  have hraw (z : ℤ) : rawIntToInt (intToRawInt z) = z := by
    simp only [rawIntToInt, intToRawInt, decide_eq_true_eq]
    split_ifs <;> omega
  have hgauss (g : GaussInt) : rawGaussToGauss (gaussToRawGauss g) = g :=
    Prod.ext (hraw g.1) (hraw g.2)
  have hmap (l : List GaussInt) : (l.map gaussToRawGauss).map rawGaussToGauss = l := by
    simp only [List.map_map, Function.comp_def, hgauss, List.map_id']
  have hbits (w : List Bool) :
      (ofBits (w ++ [true])).bits.take ((ofBits (w ++ [true])).bits.length - 1) = w := by
    simp [bits_ofBits, List.rdropWhile]
  cases W
  simp only [decodeWitness, encodeWitnessNat, hbits, rawWitnessDecoder.decode_enc, hmap]

private lemma decodeWitness_pt :
    ComputableInPolyTime decodeWitness encUnary encStrategyWitness := by
  have _ : ComputableInPolyTime rawIntToInt (encProd encBool encNat) encIntBin :=
    ComputableInPolyTime.intBin_signMagnitude
  have _ : ComputableInPolyTime rawGaussToGauss encRawGauss encGaussInt := by
    polytime [rawGaussToGauss]
  have _ := rawWitnessDecoder.computableInPolyTime
  have _ : ComputableInPolyTime Nat.bits encUnary encBits :=
    ComputableInPolyTime.natBits.comp ComputableInPolyTime.unary_to_binary
  polytime [decodeWitness]

@[local fun_prop]
private lemma gMul_pt {γ : Type} {encIn : γ ↪ List Bool} {z w : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt)
    (hw : ComputableInPolyTime w encIn encGaussInt) :
    ComputableInPolyTime (fun x => gMul (z x) (w x)) encIn encGaussInt := by
  polytime [gMul]

@[local fun_prop]
private lemma gConj_pt {γ : Type} {encIn : γ ↪ List Bool} {z : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt) :
    ComputableInPolyTime (fun x => gConj (z x)) encIn encGaussInt := by
  polytime [gConj]

@[local fun_prop]
private lemma gNormSq_pt {γ : Type} {encIn : γ ↪ List Bool} {z : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt) :
    ComputableInPolyTime (fun x => gNormSq (z x)) encIn encIntBin := by
  polytime [gNormSq]

@[local fun_prop]
private lemma gSum_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List GaussInt}
    (hl : ComputableInPolyTime l encIn (encList encGaussInt)) :
    ComputableInPolyTime (fun x => gSum (l x)) encIn encGaussInt := by
  polytime [gSum]

@[local fun_prop]
private lemma bitsLow_unary {γ : Type} {encIn : γ ↪ List Bool} {w v : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => BitString.lowBits (w x) (v x)) encIn encBits :=
  ComputableInPolyTime.bitsLow hw (ComputableInPolyTime.unary_to_binary.comp hv)

@[local fun_prop]
private lemma denom_pt {γ : Type} {encIn : γ ↪ List Bool} {W : γ → StrategyWitness}
    (hW : ComputableInPolyTime W encIn encStrategyWitness) :
    ComputableInPolyTime (fun x => (W x).denom) encIn encNat := by
  polytime [StrategyWitness.denom]

@[local fun_prop]
private lemma entry4D_pt {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List GaussInt} {N d r u i j : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encGaussInt))
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => entry4D (l x) (N x) (d x) (r x) (u x) (i x) (j x))
      encIn encGaussInt := by
  polytime [entry4D, gZero]

@[local fun_prop]
private lemma frob4D_pt {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List GaussInt} {N d r : γ → ℕ} {q : γ → ℤ}
    (hl : ComputableInPolyTime l encIn (encList encGaussInt))
    (hN : ComputableInPolyTime N encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encIntBin)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => frob4D (l x) (N x) (d x) (q x) (r x)) encIn encIntBin := by
  polytime [frob4D, gram4D]

@[local fun_prop]
private lemma rawPairTerm_pt {γ : Type} {encIn : γ ↪ List Bool}
    {N ra rb u v : γ → ℕ} {W : γ → StrategyWitness}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hW : ComputableInPolyTime W encIn encStrategyWitness)
    (hra : ComputableInPolyTime ra encIn encUnary)
    (hrb : ComputableInPolyTime rb encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => rawPairTerm (N x) (W x) (ra x) (rb x) (u x) (v x))
      encIn encIntBin := by
  polytime [rawPairTerm, rawPairEntry, vAt, gZero]

private lemma validWitnessBool_pt {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (hV : V.IsPolyTime enc) :
    ComputableInPolyTime (fun p : α × StrategyWitness => validWitnessBool V enc p.1 p.2)
      (encProd enc encStrategyWitness) encBool := by
  have _ := hV.sample
  have _ := hV.decide
  let encP := encProd enc encStrategyWitness
  have _ : ComputableInPolyTime (fun p : α × StrategyWitness =>
      decide (p.2.numSeeds = 2 ^ V.bound enc p.1)) encP encBool :=
    ComputableInPolyTime.beq (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)) (by polytime)
  have _ : ComputableInPolyTime (fun p : α × StrategyWitness => p.2.stateNormSq) encP encIntBin :=
    by polytime [StrategyWitness.stateNormSq, vAt, gZero]
  have _ : ComputableInPolyTime (fun q : (((α × StrategyWitness) × ℕ) × ℕ) × ℕ =>
      rawScoreTerm V enc q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encP encUnary) encUnary) encUnary) encIntBin := by
    polytime [rawScoreTerm, firstIdx]
  polytime [validWitnessBool, rawScore]

/-! ### Soundness and completeness of the integer witness -/

private lemma slack_of_frob4D_le {bLen d q : ℕ} (hq : 0 < q) (l : List GaussInt) (r : ℕ)
    (hfrob : frob4D l (2 ^ bLen) d (q : ℤ) r ≤ (q : ℤ) ^ 4) :
    ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin bLen → Bool,
          (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
            gToComplex (entry4D l (2 ^ bLen) d r (BitString.equivFin bLen u).val a.val b.val))ᴴ *
          (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
            gToComplex (entry4D l (2 ^ bLen) d r (BitString.equivFin bLen u).val a.val b.val)))
        i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum_eq : (∑ u : Fin bLen → Bool,
      (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
        gToComplex (entry4D l (2 ^ bLen) d r (BitString.equivFin bLen u).val a.val b.val))ᴴ *
      (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
        gToComplex (entry4D l (2 ^ bLen) d r (BitString.equivFin bLen u).val a.val b.val))) =
      ∑ u : Fin (2 ^ bLen),
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))ᴴ *
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val)) := by
    rw [← (BitString.equivFin bLen).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  rw [hsum_eq]
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      ∑ u : Fin (2 ^ bLen),
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))ᴴ *
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))) i j‖ ^ 2
  have hmul : (16 * (q : ℝ) ^ 2) ^ 2 * S ≤ (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 := by
    rw [← frob4D_eq_complex l (2 ^ bLen) d q r hq]
    have hle : (frob4D l (2 ^ bLen) d (q : ℤ) r : ℝ) ≤ (q : ℝ) ^ 4 := by exact_mod_cast hfrob
    calc (frob4D l (2 ^ bLen) d (q : ℤ) r : ℝ) ≤ (q : ℝ) ^ 4 := hle
      _ = (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma frob4D_le_pow_four_of_slack_le {N d q r : ℕ} (hq : 0 < q) (l : List GaussInt)
    (M : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hmat : ∀ u : Fin N,
      (Matrix.of fun i j : Fin d =>
        ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val i.val j.val)) = M u)
    (hslack : ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin N, (M u)ᴴ * M u) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    frob4D l N d (q : ℤ) r ≤ (q : ℤ) ^ 4 := by
  have hle : (frob4D l N d (q : ℤ) r : ℝ) ≤ (q : ℝ) ^ 4 := by
    rw [frob4D_eq_complex l N d q r hq]
    simp_rw [hmat]
    calc (16 * (q : ℝ) ^ 2) ^ 2 * _ ≤ (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hslack (by positivity)
      _ = (q : ℝ) ^ 4 := by ring
  exact_mod_cast hle

private lemma rawPairTerm_div_le_kronecker_prob {bLen : ℕ} (W : StrategyWitness)
    (ra rb : ℕ) (u v : Fin (2 ^ bLen))
    (CA : (Fin bLen → Bool) → Matrix (Fin W.dimA) (Fin W.dimA) ℂ)
    (DB : (Fin bLen → Bool) → Matrix (Fin W.dimB) (Fin W.dimB) ℂ)
    (hCA_def : ∀ w i j, CA w i j = ((W.denom : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.alice (2 ^ bLen) W.dimA ra
        (BitString.equivFin bLen w).val i.val j.val))
    (hDB_def : ∀ w i j, DB w i j = ((W.denom : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.bob (2 ^ bLen) W.dimB rb
        (BitString.equivFin bLen w).val i.val j.val))
    (hCA_slack : ∑ i : Fin W.dimA, ∑ j : Fin W.dimA,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin W.dimA) (Fin W.dimA) ℂ) -
        ∑ w, (CA w)ᴴ * CA w) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (hDB_slack : ∑ i : Fin W.dimB, ∑ j : Fin W.dimB,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin W.dimB) (Fin W.dimB) ℂ) -
        ∑ w, (DB w)ᴴ * DB w) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (a₀ : Fin bLen → Bool) :
    let vVec : EuclideanSpace ℂ (Fin W.dimA × Fin W.dimB) :=
      WithLp.toLp 2 fun p => gToComplex (vAt W p.1.val p.2.val)
    let ψ : EuclideanSpace ℂ (Fin W.dimA × Fin W.dimB) := (‖vVec‖⁻¹ : ℝ) • vVec
    ((rawPairTerm (2 ^ bLen) W ra rb u.val v.val : ℝ) /
      (((W.denom : ℝ) ^ 4) * (W.stateNormSq : ℝ))) ≤
      ((povmOfGramSlack a₀ CA hCA_slack).kronecker (povmOfGramSlack a₀ DB hDB_slack)).prob ψ
        ((BitString.equivFin bLen).symm u, (BitString.equivFin bLen).symm v) := by
  intro vVec ψ
  have hvNormSq : ‖vVec‖ ^ 2 = (W.stateNormSq : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [StrategyWitness.stateNormSq, list_sum_map_range, Int.cast_sum, gNormSq_cast, vVec]
  refine le_trans (le_of_eq ?_) (gram_kronecker_le_povm_prob a₀ a₀ CA DB hCA_slack hDB_slack ψ
    ((BitString.equivFin bLen).symm u) ((BitString.equivFin bLen).symm v))
  simp only [rawPairTerm, rawPairEntry, list_sum_map_range, Int.cast_sum, Finset.sum_div,
    gNormSq_cast]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hinner : ∑ i : Fin W.dimA, ∑ j : Fin W.dimB,
      CA ((BitString.equivFin bLen).symm u) k i * DB ((BitString.equivFin bLen).symm v) l j *
        ψ.ofLp (i, j) =
      ((((W.denom : ℝ) ^ 2 * ‖vVec‖)⁻¹ : ℝ) : ℂ) *
        gToComplex (gSum ((List.range W.dimA).map fun i =>
          gSum ((List.range W.dimB).map fun j =>
            gMul (gMul (entry4D W.alice (2 ^ bLen) W.dimA ra u.val k.val i)
              (entry4D W.bob (2 ^ bLen) W.dimB rb v.val l.val j))
              (vAt W i j)))) := by
    simp only [hCA_def, hDB_def, Equiv.apply_symm_apply, ψ, vVec, WithLp.ofLp_smul,
      Pi.smul_apply, Complex.real_smul, gToComplex_gSum, List.map_map, Function.comp_def,
      list_sum_map_range, gToComplex_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, mul_inv]
    ring
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, mul_pow, ← pow_mul, hvNormSq, div_eq_inv_mul]

private lemma soundness_of_validWitness {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    {a : α} {W : StrategyWitness}
    (hW : validWitnessBool V enc a W = true) :
    3 / 4 < (V.game enc a).quantumValue := by
  classical
  simp only [validWitnessBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hW
  obtain ⟨⟨⟨⟨hN_eq, hnorm_pos⟩, hfrobA⟩, hfrobB⟩, hscore⟩ := hW
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  have hq_pos : (0 : ℝ) < W.denom := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hstate_pos : (0 : ℝ) < W.stateNormSq := Int.cast_pos.mpr hnorm_pos
  let vVec : EuclideanSpace ℂ (Fin W.dimA × Fin W.dimB) :=
    WithLp.toLp 2 fun p => gToComplex (vAt W p.1.val p.2.val)
  have hvNorm_ne : ‖vVec‖ ≠ 0 := by
    refine sq_pos_iff.mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simpa only [StrategyWitness.stateNormSq, list_sum_map_range, Int.cast_sum, gNormSq_cast, vVec]
      using hstate_pos
  let ψ : EuclideanSpace ℂ (Fin W.dimA × Fin W.dimB) := (‖vVec‖⁻¹ : ℝ) • vVec
  let mkMat {d : ℕ} (l : List GaussInt) (r : Fin N) (u : Fin bLen → Bool) :
      Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => ((W.denom : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D l N d r.val (BitString.equivFin bLen u).val i.val j.val)
  have hCA (r : Fin N) :=
    slack_of_frob4D_le (Nat.succ_pos _) W.alice r.val (hN_eq ▸ hfrobA r.val (hN_eq.symm ▸ r.isLt))
  have hDB (r : Fin N) :=
    slack_of_frob4D_le (Nat.succ_pos _) W.bob r.val (hN_eq ▸ hfrobB r.val (hN_eq.symm ▸ r.isLt))
  let qx : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).2
  let a₀ : Fin bLen → Bool := fun _ => false
  let S : QuantumStrategy (List Bool) (List Bool)
      (Fin bLen → Bool) (Fin bLen → Bool) (Fin W.dimA) (Fin W.dimB) :=
    { state := ψ
      norm_state := by simp [ψ, norm_smul, hvNorm_ne]
      alice := fun x => if h : firstIdx qx N x < N then
        povmOfGramSlack a₀ (mkMat W.alice ⟨_, h⟩) (hCA ⟨_, h⟩) else POVM.const a₀
      bob := fun y => if h : firstIdx qy N y < N then
        povmOfGramSlack a₀ (mkMat W.bob ⟨_, h⟩) (hDB ⟨_, h⟩) else POVM.const a₀ }
  have hwin : (rawScore V enc a W : ℝ) /
      ((N : ℝ) * (W.denom : ℝ) ^ 4 * (W.stateNormSq : ℝ)) ≤ (V.game enc a).quantumWinProb S := by
    rw [game_quantumWinProb_eq_sum V enc a S]
    simp only [rawScore, rawScoreTerm, hN_eq, list_sum_map_range, Int.cast_sum]
    rw [div_eq_inv_mul, mul_assoc (N : ℝ), mul_inv, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
    simp only [Finset.mul_sum, Int.cast_ite, Int.cast_zero]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with hd
    · have hra : firstIdx qx N (qx r.val) < N := (firstIdx_lt_and_eq r.isLt rfl).1
      have hrb : firstIdx qy N (qy r.val) < N := (firstIdx_lt_and_eq r.isLt rfl).1
      simpa only [QuantumStrategy.prob, S, qx, qy, bLen, N, hra, hrb, ↓reduceDIte,
        div_eq_inv_mul] using rawPairTerm_div_le_kronecker_prob W _ _ u v
          (mkMat W.alice ⟨_, hra⟩) (mkMat W.bob ⟨_, hrb⟩)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (hCA ⟨_, hra⟩) (hDB ⟨_, hrb⟩) a₀
    · simp
  have hscore_real : (3 : ℝ) * N * (W.denom : ℝ) ^ 4 * (W.stateNormSq : ℝ) <
      4 * (rawScore V enc a W : ℝ) := by
    rw [hN_eq] at hscore
    exact_mod_cast hscore
  refine lt_of_lt_of_le ?_ (hwin.trans ((V.game enc a).quantumWinProb_le_quantumValue S))
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

private noncomputable def scaledEffect {bLen d : ℕ}
    (M : POVM (Fin bLen → Bool) (Fin d)) (u : Fin (2 ^ bLen)) : Matrix (Fin d) (Fin d) ℂ :=
  ((Real.sqrt (15 / 16) : ℝ) : ℂ) • M.sqrtEffect ((BitString.equivFin bLen).symm u)

private noncomputable def roundedMatrix {d : ℕ} (q : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (M i j))

private noncomputable def roundedWitness {α : Type} (V : GameVerifier α)
    (enc : α ↪ List Bool) (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m))
    (q : ℕ) : StrategyWitness :=
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  { numSeeds := N
    dimA := n
    dimB := m
    denomPred := q - 1
    state := pack2D n m fun i j => roundGauss q (S.state.ofLp (i, j))
    alice := pack4D N n fun r u i j =>
      roundGauss q (scaledEffect (S.alice (V.sample (a, BitString.lowBits bLen r.val)).1) u i j)
    bob := pack4D N m fun r v i j =>
      roundGauss q (scaledEffect (S.bob (V.sample (a, BitString.lowBits bLen r.val)).2) v i j) }

private noncomputable def roundedScore {α : Type} (V : GameVerifier α)
    (enc : α ↪ List Bool) (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m))
    (q : ℕ) : ℝ :=
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  let qx : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).2
  ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
    if V.decide (a, V.sample (a, BitString.lowBits bLen r.val),
        (BitString.lowBits bLen u.val, BitString.lowBits bLen v.val)) = true then
      let ra : Fin N := ⟨firstIdx qx N (qx r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
      let rb : Fin N := ⟨firstIdx qy N (qy r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
      ∑ k : Fin n, ∑ l : Fin m,
        ‖∑ i : Fin n, ∑ j : Fin m,
          roundedMatrix q (scaledEffect (S.alice (qx ra.val)) u) k i *
            roundedMatrix q (scaledEffect (S.bob (qy rb.val)) v) l j *
            (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (S.state.ofLp (i, j))))‖ ^ 2
    else 0

private lemma tendsto_frob_of_povm {bLen d : ℕ} (M : POVM (Fin bLen → Bool) (Fin d)) :
    Tendsto (fun q => ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin (2 ^ bLen),
          (roundedMatrix q (scaledEffect M u))ᴴ *
            roundedMatrix q (scaledEffect M u)) i j‖ ^ 2) atTop (nhds 0) := by
  have hzero : ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin (2 ^ bLen), (scaledEffect M u)ᴴ * scaledEffect M u) i j‖ ^ 2 = 0 := by
    have hsumA : ∑ u : Fin (2 ^ bLen), (scaledEffect M u)ᴴ * scaledEffect M u =
        ((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 (u : Fin (2 ^ bLen)) : (scaledEffect M u)ᴴ * scaledEffect M u =
          ((15 / 16 : ℝ) : ℂ) • M.effect ((BitString.equivFin bLen).symm u) := by
        dsimp only [scaledEffect]
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, POVM.conjTranspose_sqrtEffect,
          POVM.sqrtEffect_mul_self, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]
      simp_rw [h1, ← Finset.smul_sum]
      rw [(BitString.equivFin bLen).symm.sum_comp, M.sum_effect]
    simp [hsumA]
  rw [← hzero]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (Tendsto.norm ?_).pow 2
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    roundedMatrix, Matrix.of_apply]
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun k _ => ?_)
  exact (tendsto_roundGauss (scaledEffect M u k i)).star.mul
    (tendsto_roundGauss (scaledEffect M u k j))

private lemma eventually_frob4D_pack4D_le {bLen d : ℕ}
    (M : Fin (2 ^ bLen) → POVM (Fin bLen → Bool) (Fin d)) :
    ∀ᶠ q : ℕ in atTop, ∀ r < 2 ^ bLen,
      frob4D (pack4D (2 ^ bLen) d fun r u i j => roundGauss q (scaledEffect (M r) u i j))
        (2 ^ bLen) d (q : ℤ) r ≤ (q : ℤ) ^ 4 := by
  have hev := eventually_all.mpr fun r : Fin (2 ^ bLen) =>
    (tendsto_frob_of_povm (M r)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < (1 / 16 : ℝ) ^ 2 by norm_num))
  filter_upwards [eventually_ge_atTop 1, hev] with q hq1 hslack r hr
  exact frob4D_le_pow_four_of_slack_le (by omega) _
    (fun u => roundedMatrix q (scaledEffect (M ⟨r, hr⟩) u))
    (fun u => by
      ext i j
      simp [roundedMatrix, entry4D_pack4D _ ⟨r, hr⟩ u i j])
    (hslack ⟨r, hr⟩).le

private lemma tendsto_rounded_score_of_strategy {α : Type}
    (V : GameVerifier α) (enc : α ↪ List Bool) (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m)) :
    Tendsto (roundedScore V enc a S) atTop
      (nhds ((15 / 16 : ℝ) ^ 2 * ((2 ^ V.bound enc a : ℕ) : ℝ) *
        (V.game enc a).quantumWinProb S)) := by
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  let qx : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).2
  let raIdx (r : Fin N) : Fin N := ⟨firstIdx qx N (qx r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
  let rbIdx (r : Fin N) : Fin N := ⟨firstIdx qy N (qy r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hα : ((Real.sqrt (15 / 16) : ℝ) : ℂ) * ((Real.sqrt (15 / 16) : ℝ) : ℂ) =
      ((15 / 16 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]
  have htarget : ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
      (if V.decide (a, V.sample (a, BitString.lowBits bLen r.val),
          (BitString.lowBits bLen u.val, BitString.lowBits bLen v.val)) = true then
        ∑ k : Fin n, ∑ l : Fin m,
          ‖∑ i : Fin n, ∑ j : Fin m,
            scaledEffect (S.alice (qx (raIdx r).val)) u k i *
              scaledEffect (S.bob (qy (rbIdx r).val)) v l j * S.state.ofLp (i, j)‖ ^ 2
      else 0) = (15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S := by
    rw [game_quantumWinProb_eq_sum V enc a S, mul_assoc ((15 / 16 : ℝ) ^ 2),
      ← mul_assoc (N : ℝ), mul_inv_cancel₀ hN_pos.ne', one_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    dsimp only [bLen]
    split_ifs with hd
    · have hvec (k : Fin n) (l : Fin m) :
          ∑ i : Fin n, ∑ j : Fin m,
            scaledEffect (S.alice (qx (raIdx r).val)) u k i *
              scaledEffect (S.bob (qy (rbIdx r).val)) v l j * S.state.ofLp (i, j) =
          ((15 / 16 : ℝ) : ℂ) *
            (((S.alice (qx r.val)).kronecker (S.bob (qy r.val))).outcomeVector S.state
              ((BitString.equivFin bLen).symm u,
                (BitString.equivFin bLen).symm v)).ofLp (k, l) := by
        simp only [scaledEffect, raIdx, rbIdx, (firstIdx_lt_and_eq (f := qx) r.isLt rfl).2,
          (firstIdx_lt_and_eq (f := qy) r.isLt rfl).2, bLen, POVM.outcomeVector,
          POVM.sqrtEffect_kronecker, WithLp.ofLp_toLp, mulVec, dotProduct, Fintype.sum_prod_type,
          kronecker_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← hα]
        ring
      have hnorm15 : ‖((15 / 16 : ℝ) : ℂ)‖ = (15 / 16 : ℝ) := by norm_num
      simp_rw [hvec, norm_mul, hnorm15, mul_pow, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m =>
        ‖(((S.alice (qx r.val)).kronecker (S.bob (qy r.val))).outcomeVector S.state
          ((BitString.equivFin bLen).symm u, (BitString.equivFin bLen).symm v)).ofLp p‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, POVM.norm_outcomeVector_sq]
      rfl
    · simp
  rw [← htarget]
  refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun u _ =>
    tendsto_finsetSum _ fun v _ => ?_
  split_ifs
  · refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => (Tendsto.norm ?_).pow 2
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((tendsto_roundGauss _).mul (tendsto_roundGauss _)).mul (tendsto_roundGauss _)
  · exact tendsto_const_nhds

private lemma rawScore_eq_pow_six_mul_rounded {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) {n m q : ℕ} (hq : 0 < q)
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m)) :
    (rawScore V enc a (roundedWitness V enc a S q) : ℝ) =
      (q : ℝ) ^ 6 * roundedScore V enc a S q := by
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  let qx : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, BitString.lowBits bLen r)).2
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnorm_q : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by rw [Complex.norm_real, Real.norm_natCast]
  simp only [rawScore, rawScoreTerm, roundedScore, roundedWitness, list_sum_map_range, Int.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  simp only [Int.cast_ite, Int.cast_zero]
  split_ifs
  · let ra : Fin N := ⟨firstIdx qx N (qx r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
    let rb : Fin N := ⟨firstIdx qy N (qy r.val), (firstIdx_lt_and_eq r.isLt rfl).1⟩
    simp only [rawPairTerm, rawPairEntry, vAt, list_sum_map_range, Int.cast_sum, Finset.mul_sum,
      gNormSq_cast]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hterm : gToComplex (gSum ((List.range n).map fun i =>
        gSum ((List.range m).map fun j =>
          gMul (gMul
            (entry4D (pack4D N n fun r u i j =>
              roundGauss q (scaledEffect (S.alice (qx r.val)) u i j))
              N n ra.val u.val k.val i)
            (entry4D (pack4D N m fun r v i j =>
              roundGauss q (scaledEffect (S.bob (qy r.val)) v i j))
              N m rb.val v.val l.val j))
            ((pack2D n m fun i j => roundGauss q (S.state.ofLp (i, j))).getD (i * m + j) gZero)))) =
        ((q : ℝ) ^ 3 : ℂ) * ∑ i : Fin n, ∑ j : Fin m,
          roundedMatrix q (scaledEffect (S.alice (qx ra.val)) u) k i *
            roundedMatrix q (scaledEffect (S.bob (qy rb.val)) v) l j *
            (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (S.state.ofLp (i, j)))) := by
      simp only [gToComplex_gSum, List.map_map, Function.comp_def, list_sum_map_range,
        gToComplex_mul, Finset.mul_sum, roundedMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [entry4D_pack4D, entry4D_pack4D, getD_pack2D]
      field_simp [hq_pos.ne']
    rw [hterm, norm_mul, norm_pow, hnorm_q, mul_pow, ← pow_mul]
  · simp

private lemma completeness_exists_validWitness {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    {a : α} (hval : (V.game enc a).quantumValue = 1) :
    ∃ W : StrategyWitness, validWitnessBool V enc a W = true := by
  obtain ⟨n, m, S, hS⟩ := exists_quantumStrategy_lt_quantumWinProb (V.game enc a) (c := 7 / 8)
    (by norm_num) (by linarith)
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  let stateNormFn (q : ℕ) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin m,
      ‖((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (S.state.ofLp (i, j)))‖ ^ 2
  have hnorm_lim : Tendsto stateNormFn atTop (nhds 1) := by
    have hsum1 : ∑ i : Fin n, ∑ j : Fin m, ‖S.state.ofLp (i, j)‖ ^ 2 = 1 := by
      rw [← sq_eq_one_iff.mpr (Or.inl S.norm_state), EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
    rw [← hsum1]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((tendsto_roundGauss (S.state.ofLp (i, j))).norm).pow 2
  have hev_score : ∀ᶠ q : ℕ in atTop,
      3 * (N : ℝ) * stateNormFn q < 4 * roundedScore V enc a S q := by
    have hdiff := ((tendsto_rounded_score_of_strategy V enc a S).const_mul 4).sub
      (hnorm_lim.const_mul (3 * (N : ℝ)))
    filter_upwards [hdiff.eventually (Ioi_mem_nhds
      (show (0 : ℝ) < 4 * ((15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S) -
        3 * (N : ℝ) * 1 by nlinarith))] with q hq
    linarith
  have hev_A := eventually_frob4D_pack4D_le fun r : Fin N =>
    S.alice (V.sample (a, BitString.lowBits bLen r.val)).1
  have hev_B := eventually_frob4D_pack4D_le fun r : Fin N =>
    S.bob (V.sample (a, BitString.lowBits bLen r.val)).2
  obtain ⟨q, hq1, hq_norm, hq_A, hq_B, hq_score⟩ := ((eventually_ge_atTop 1).and
    ((hnorm_lim.eventually (Ioi_mem_nhds zero_lt_one)).and
      (hev_A.and (hev_B.and hev_score)))).exists
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let W := roundedWitness V enc a S q
  have hnorm_rel : (W.stateNormSq : ℝ) = (q : ℝ) ^ 2 * stateNormFn q := by
    have hnorm_q : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by rw [Complex.norm_real, Real.norm_natCast]
    simp only [StrategyWitness.stateNormSq, vAt, W, roundedWitness, list_sum_map_range,
      Int.cast_sum, Finset.mul_sum, gNormSq_cast, stateNormFn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [getD_pack2D, norm_mul, norm_inv, hnorm_q, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hq_pos.ne'), one_mul]
  have hscore_rel := rawScore_eq_pow_six_mul_rounded V enc a (q := q) (by omega) S
  have hq_eq : W.denom = q := Nat.sub_add_cancel hq1
  refine ⟨W, ?_⟩
  simp only [validWitnessBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, hq_eq]
  refine ⟨⟨⟨⟨rfl, Int.cast_pos.mp (hnorm_rel ▸ mul_pos (pow_pos hq_pos 2) hq_norm)⟩, hq_A⟩, hq_B⟩,
    ?_⟩
  refine (Int.cast_lt (R := ℝ)).mp ?_
  push_cast
  rw [hnorm_rel, hscore_rel]
  calc (3 : ℝ) * N * (q : ℝ) ^ 4 * ((q : ℝ) ^ 2 * stateNormFn q)
      = (q : ℝ) ^ 6 * (3 * N * stateNormFn q) := by ring
    _ < (q : ℝ) ^ 6 * (4 * roundedScore V enc a S q) :=
        mul_lt_mul_of_pos_left hq_score (pow_pos hq_pos 6)
    _ = 4 * ((q : ℝ) ^ 6 * roundedScore V enc a S q) := by ring

/-! ### Main inclusion: `MIP* ⊆ RE` -/

section Main

attribute [local irreducible] validWitnessBool decodeWitness encodeWitnessNat

/-- **`MIP* ⊆ RE`** ([Ji, Natarajan, Vidick, Wright and Yuen, §1 and §5.3][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): every problem in `MIP*` is recursively
enumerable under the same encoding. -/
theorem MIPStar_subset_isRE {α : Type} (enc : α ↪ List Bool) :
    MIPStar enc ⊆ {A | IsRE A enc} := by
  intro A hA
  obtain ⟨V, hV, hgame⟩ := mem_MIPStar.mp hA
  have hpair : ComputableInPolyTime (fun p : α × ℕ => (p.1, decodeWitness p.2))
      (encProd enc encUnary) (encProd enc encStrategyWitness) := by
    have _ := decodeWitness_pt
    polytime
  have hP : ComputableInPolyTime (fun p : α × ℕ => validWitnessBool V enc p.1 (decodeWitness p.2))
      (encProd enc encUnary) encBool :=
    (validWitnessBool_pt V enc hV).comp hpair
  have hEq : A = {a | ∃ t, validWitnessBool V enc a (decodeWitness t) = true} := by
    ext a
    refine ⟨fun ha => ?_, fun ⟨t, ht⟩ => ?_⟩
    · obtain ⟨W, hW⟩ := completeness_exists_validWitness V enc ((hgame a).1 ha)
      exact ⟨encodeWitnessNat W, by rwa [decodeWitness_encodeWitnessNat]⟩
    · by_contra hna
      linarith [soundness_of_validWitness V enc ht, (hgame a).2 hna]
  rw [hEq]
  exact isRE_setOf_exists hP

end Main

end Cslib.Complexity
