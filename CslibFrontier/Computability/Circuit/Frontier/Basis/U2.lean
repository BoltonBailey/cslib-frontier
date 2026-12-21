/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Basis.U2.BranchingProgram
public import CslibFrontier.Computability.Circuit.Frontier.Basis.U2.Compression
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.CostLambda
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric and unconditional `4.6377 n` `U₂` circuit lower bounds

Combines the saturated `U₂` compression (`Basis.U2.Compression`), the `3`-state pair-compressed
branching program (`Basis.U2.BranchingProgram`), the `7/8` cubic matching theorem
(`Layouts.WeightedMatching`), and the unconditional Gaussian two-cap bound
`Gaussian.u2CubicPairBound_gaussian` (`Layouts.Gaussian.CostLambda`) to establish:

1. **Parametric `U₂` frontier reductions** from any `U2CubicPairBound p B_pair` for nondeterministic
   (`∀ k`), worst-case, average-case (`RectangleBias`), and quadratic-form correlation models.
2. **Unconditional `(4.6377 - ε) n` (`46377 / 10000`) `U₂` circuit lower bounds** across
   nondeterministic, worst-case, and average-case circuits over every `U₂` basis
   (`Interpretation.IsU2`), with specializations to `Boolean.DeMorgan` and `Boolean`.

Here `U₂` restricts binary gates to polarized `AND` operations and excludes `XOR` and `XNOR`;
the `Boolean` specialization is the library's `AND`/`OR`/`NOT` basis, with constants.
"Unconditional" refers to the proved numerical layout bound: the worst-case and average-case
reductions still require `DenseRectangleFree` and `RectangleBias` witnesses, respectively.

The `U₂` pair-compressed `4.6377 n` frontier lower bounds and parametric `U2CubicPairBound`
reductions are original to this library.

## Main results

* `Cslib.Circuits.Frontier.eventually_lt_innerSize_u2_nondeterministic`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_u2`,
  `Cslib.Circuits.Frontier.eventually_agreement_le_u2`,
  `Cslib.Circuits.Frontier.eventually_abs_correlation_quadForm_le_u2`: parametric `U₂`
  nondeterministic, worst-case, average-case, and quadratic-form correlation reductions.
* `Cslib.Circuits.Frontier.eventually_46377_div_10000_sub_mul_lt_innerSize_u2_nondeterministic`,
  `Cslib.Circuits.Frontier.eventually_46377_div_10000_sub_mul_lt_innerSize_u2`,
  `Cslib.Circuits.Frontier.eventually_46377_div_10000_sub_mul_lt_innerSize_deMorgan`,
  `Cslib.Circuits.Frontier.eventually_46377_div_10000_sub_mul_lt_innerSize_boolean`: unconditional
  `(4.6377 - ε) n` nondeterministic and worst-case `U₂`, De Morgan, and Boolean lower bounds.
* `Cslib.Circuits.Frontier.eventually_agreement_le_u2_46377`,
  `Cslib.Circuits.Frontier.eventually_agreement_le_deMorgan_46377`,
  `Cslib.Circuits.Frontier.eventually_agreement_le_boolean_46377`: unconditional `(4.6377 - ε) n`
  average-case `U₂`, De Morgan, and Boolean lower bounds.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Asymptotics Cslib.ForMathlib.Asymptotics Matrix Cslib.Circuits.Frontier.Compiler

universe v


private theorem read_hiddenNetwork_zero {σ : Signature} {n m_out : ℕ}
    (c : Circuit σ n m_out) (I : Interpretation σ Bool) (Acc : Fin m_out → Set Bool) :
    (hiddenNetwork (k := 0) c I Acc).read = (network c I Acc).read := by
  ext i
  simp only [hiddenNetwork, Network.read, Network.readIn, Network.hide, Network.reindex,
    mem_ofPred_eq, mem_univ, true_and, Equiv.symm_symm]
  rw [show (@finSumFinEquiv n 0) (.inl i) = i from Fin.ext rfl]

/-- Combine `exists_u2_saturated`, `Multigraph.exists_isMatching_seven_eighths`, and
`U2CubicPairBound p B_pair` to construct `U2PairData` for any `U₂` circuit with uniform constant
`C₀` depending only on `(p, B_pair, ξ)`. -/
private theorem exists_u2PairData_of_u2CubicPairBound {p B_pair : ℝ}
    (hBp_le : B_pair ≤ 2 * p) (hbound : U2CubicPairBound p B_pair)
    (hδA : 2 * p - B_pair ≤ (7 / 8) * B_pair + (1 / 8) * (2 * p)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C₀ : ℝ, ∀ {n k : ℕ} {σ : Signature.{v}} {I : Interpretation σ Bool},
      I.IsU2 → ∀ (Acc : Set Bool) (c : Circuit σ (n + k) 1),
        ∃ D : U2PairData c I, ∀ s_idx : ℕ,
          let P := D.Q.quotient.pairNodeVerts D.M D.M D.score (D.pairLay.initial s_idx)
          ((D.Q.quotient.edgeCut P).ncard : ℝ) -
              (2 - Real.logb 2 3) *
                ((D.Q.quotient.activeCleanPairs D.M D.M D.score P).ncard : ℝ) ≤
            ((7 / 8) * B_pair + (1 / 8) * (2 * p)) * c.innerSize -
              (((7 / 8) * B_pair + (1 / 8) * (2 * p)) - (2 * p - B_pair)) *
                (hiddenNetwork c I fun _ => Acc).read.ncard +
              ξ * Nat.card (Vertex c) + C₀ := by
  classical
  obtain ⟨N₀, hN₀⟩ := hbound ξ hξ
  set δ_dirty := 2 * p - B_pair
  set A := (7 / 8) * B_pair + (1 / 8) * (2 * p)
  have hδ0 : 0 ≤ δ_dirty := sub_nonneg.mpr hBp_le
  have hA_sub : 0 ≤ A - δ_dirty := sub_nonneg.mpr hδA
  let C₀ : ℝ := 3 * (max 1 N₀ : ℝ) + |A| + 1
  refine ⟨C₀, fun {n k σ I} hU2 Acc c => ?_⟩
  obtain ⟨Q, dirty, hsat, -, hgt1⟩ := exists_u2_saturated c hU2 (fun _ => Acc)
  set R := (hiddenNetwork c I fun _ => Acc).read.ncard
  have hR_le : R ≤ c.innerSize + 1 := by
    have h1 : R ≤ (network c I fun _ => Acc).read.ncard :=
      (Network.ncard_read_hide_le _).trans (Network.ncard_read_reindex _ _).le
    have h2 := cycleRank_add_ncard_read_le I (fun _ => Acc) (hU2.fanInAtMost_two c) (connected c)
    omega
  have hblk_le_V : Nat.card Q.blocks ≤ Nat.card (Vertex c) :=
    Nat.card_le_card_of_injective (fun B : Q.blocks => B.val.head (Q.ne_nil B.val B.property))
      fun B₁ B₂ h => Subtype.ext <| Q.eq_of_mem B₁.val B₁.property B₂.val B₂.property _
        (List.head_mem _) ((show B₁.val.head _ = B₂.val.head _ from h).symm ▸ List.head_mem _)
  rcases le_or_gt (Nat.card Q.blocks) (max 1 N₀) with hsmall | hlarge
  · let score : Q.external → ℝ := fun _ => 0
    obtain ⟨pairLay, -⟩ :=
      Layout.exists_threshold (fun _ : Q.quotient.PairNode ∅ ∅ score => (0 : ℝ))
    refine ⟨U2PairData.mk Q hsat ∅ (fun ⟨_, h⟩ => h.elim) (fun _ h => h.elim)
      (fun _ h => h.elim) score pairLay, fun s_idx => ?_⟩
    dsimp only
    set P := Q.quotient.pairNodeVerts ∅ ∅ score (pairLay.initial s_idx)
    have hact0 : Q.quotient.activeCleanPairs ∅ ∅ score P = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h.1
    have hcut_le : (Q.quotient.edgeCut P).ncard ≤ 3 * max 1 N₀ :=
      (ncard_le_ncard (Q.quotient.edgeCut_subset_touching P)).trans <|
        (Q.quotient.ncard_touching_le (fun B => Q.ncard_incidenceSet_quotient B ▸
          Q.ncard_edgeCut_le B.val B.property) P).trans <|
          Nat.mul_le_mul_left 3 ((ncard_le_card P).trans hsmall)
    rw [hact0, ncard_empty, Nat.cast_zero, mul_zero, sub_zero]
    dsimp only [C₀]
    cast_nlinarith [le_abs_self A, show (0 : ℝ) ≤ ξ * Nat.card (Vertex c) by positivity]
  · have htwo : 1 < Nat.card Q.blocks := (le_max_left 1 N₀).trans_lt hlarge
    obtain ⟨hclean3, hread_cnt, hdirty_cnt⟩ := hgt1 htwo
    have h3_all : ∀ B : Q.blocks, (Q.quotient.incidenceSet B).ncard = 3 :=
      hsat.ncard_incidenceSet_quotient (connected c) htwo
    obtain ⟨M_full, hM_full, -, hcov_nat⟩ := Q.quotient.exists_isMatching_seven_eighths
      Q.quotient_loopless hsat.injective_ends_quotient h3_all
    let M_clean : Set Q.external :=
      {e ∈ M_full | (Q.quotient.src e).val ∉ dirty ∧ (Q.quotient.tgt e).val ∉ dirty}
    have hM_clean : Q.quotient.IsMatching M_clean := fun _ h₁ _ h₂ => hM_full h₁.1 h₂.1
    have hdrop_le : M_full.ncard ≤ M_clean.ncard + dirty.card := by
      let D : Set Q.blocks := {v | v.val ∈ dirty}
      have hdrop := (ncard_le_ncard (s := M_full \ M_clean)
        (t := M_full ∩ Q.quotient.touching D) fun _ ⟨he, hn⟩ =>
          ⟨he, by_contra fun h => hn ⟨he, mt Or.inl h, mt Or.inr h⟩⟩).trans <|
        (Q.quotient.ncard_matching_touching_le Q.quotient_loopless hM_full D).trans
          ((min_le_left _ _).trans <|
            (ncard_le_ncard_of_injOn Subtype.val (fun _ hv => hv)
              Subtype.val_injective.injOn).trans_eq
              (ncard_coe_finset _))
      have := ncard_sdiff_add_ncard_of_subset (fun _ he => he.1 : M_clean ⊆ M_full)
      omega
    obtain ⟨score, pairLay, hσ⟩ := hN₀ Q.blocks Q.external Q.quotient Q.quotient_loopless
      hsat.injective_ends_quotient h3_all ((le_max_right 1 N₀).trans_lt hlarge)
      M_clean M_clean hM_clean Subset.rfl
    refine ⟨U2PairData.mk Q hsat M_clean (fun _ => h3_all) hM_clean
        (fun e he => ⟨hclean3 _ (Q.quotient.src e).property he.2.1,
          hclean3 _ (Q.quotient.tgt e).property he.2.2⟩) score pairLay,
      fun s_idx => (hσ s_idx).trans ?_⟩
    set h : ℝ := (Nat.card Q.blocks : ℝ)
    set m : ℝ := (M_clean.ncard : ℝ)
    set d : ℝ := (dirty.card : ℝ)
    have h1 : (Nat.card Q.blocks : ℝ) + 2 * dirty.card ≤ 2 * c.innerSize + 2 := by
      exact_mod_cast hdirty_cnt
    have h2 : h ≤ 2 * c.innerSize - 2 * R := by cast_linarith
    have hm : (7 / 16 : ℝ) * h - d ≤ m := by cast_linarith
    have hid : (h - 2 * m) * p + m * B_pair - (A * c.innerSize - (A - δ_dirty) * R + δ_dirty) =
        -(m - (7 / 16 * h - d)) * δ_dirty - (2 * c.innerSize - 2 * R - h) * ((A - δ_dirty) / 2) -
          (2 * c.innerSize + 2 - (h + 2 * d)) * (δ_dirty / 2) := by
      dsimp only [A, δ_dirty]
      ring
    dsimp only [C₀]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hblk_le_V) hξ.le,
      show (0 : ℝ) ≤ max 1 (N₀ : ℝ) by positivity,
      mul_nonneg (sub_nonneg.mpr hm) hδ0,
      mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ (A - δ_dirty) / 2),
      mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ δ_dirty / 2), le_abs_self A]

private lemma u2_params_pos {p B_pair ε : ℝ} (hBp : 0 < B_pair) (hBp_le : B_pair ≤ 2 * p)
    (hε : 0 < ε) :
    let A := (7 / 8) * B_pair + (1 / 8) * (2 * p)
    let L_u2 := 1 + (1 - (2 * p - B_pair)) / A
    let ε' := min ε (1 / A)
    0 < A ∧ 0 < ε' ∧ 0 ≤ 1 - A * ε' ∧ 0 < A * ε' / (8 * (4 * |L_u2| + 4)) ∧
      ((fun n : ℕ => (7 / Real.log 2) * Real.log (4 * |L_u2| * n + 4)) =o[atTop]
        fun n => (n : ℝ)) := by
  intro A L_u2 ε'
  have hA : 0 < A := by dsimp [A]; linarith
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have h1m : 0 ≤ 1 - A * ε' := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ε (1 / A)) hA.le
    rw [mul_one_div_cancel hA.ne'] at h
    linarith
  exact ⟨hA, hε', h1m, by positivity,
    (isLittleO_log_affine (by positivity) (by norm_num)).const_mul_left _⟩

private lemma u2_vertex_bounds {n m : ℕ} {σ : Signature.{v}} {I : Interpretation σ Bool}
    (hU2 : I.IsU2) (c : Circuit σ m 1) {M μ₀ : ℝ} (hM : 0 ≤ M) (hμ₀ : 0 < μ₀)
    (hs : (c.innerSize : ℝ) ≤ M * n) :
    let ξ := μ₀ / (8 * (4 * M + 4))
    1 ≤ Nat.card (Vertex c) ∧
      ξ * Nat.card (Vertex c) ≤ (μ₀ / 8) * n + 3 * ξ ∧
      Real.logb 2 (Nat.card (Vertex c)) ≤ Real.log (4 * M * n + 4) / Real.log 2 := by
  intro ξ
  have hV_pos : 1 ≤ Nat.card (Vertex c) := by
    have : Nonempty (Vertex c) := ⟨.output 0⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hV_le : (Nat.card (Vertex c) : ℝ) ≤ 4 * M * n + 3 := by
    have := card_vertex_le (hU2.fanInAtMost_two c)
    cast_linarith
  have hxiV : ξ * Nat.card (Vertex c) ≤ (μ₀ / 8) * n + 3 * ξ := by
    have h2 : ξ * (4 * M) ≤ μ₀ / 8 := by
      dsimp only [ξ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hV_le (show 0 ≤ ξ by positivity),
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨hV_pos, hxiV, ?_⟩
  rw [Real.logb]
  have : (0 : ℝ) < Nat.card (Vertex c) := Nat.cast_pos.mpr hV_pos
  gcongr
  linarith

private lemma u2_exp_le {n k : ℕ} {σ : Signature.{v}} {I : Interpretation σ Bool}
    (hU2 : I.IsU2) (c : Circuit σ (n + k) 1) {A δ_dirty ε' C₀ : ℝ}
    (hA : 0 < A) (hδ0 : 0 ≤ δ_dirty) (hA_sub : 0 ≤ A - δ_dirty)
    (hε' : 0 < ε') (h1mAε : 0 ≤ 1 - A * ε')
    {R : Set (Fin n)} {K : ℕ} (hK_pos : 1 ≤ K) (hu : 2 ^ Rᶜ.ncard ≤ K)
    (hs : (c.innerSize : ℝ) ≤ (1 + (1 - δ_dirty) / A - ε') * n) :
    let L_u2 := 1 + (1 - δ_dirty) / A
    let ξ := A * ε' / (8 * (4 * |L_u2| + 4))
    let B_sup := A * c.innerSize - (A - δ_dirty) * R.ncard + ξ * Nat.card (Vertex c) + C₀
    1 ≤ Nat.card (Vertex c) ∧
      max 0 B_sup + 15 + 3 * Real.logb 2 K + 7 * Real.logb 2 (Nat.card (Vertex c)) ≤
        (1 - (7 / 8) * (A * ε')) * n + (3 + A) * Real.logb 2 K +
          (7 / Real.log 2) * Real.log (4 * |L_u2| * n + 4) + (15 + |C₀| + 3 * ξ) := by
  intro L_u2 ξ B_sup
  have hξ : 0 < ξ := by positivity
  obtain ⟨hV_pos, hxiV, hlogV0⟩ := u2_vertex_bounds hU2 c (abs_nonneg L_u2) (mul_pos hA hε')
    (hs.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self L_u2]) (Nat.cast_nonneg n)))
  have hcompl : (R.ncard : ℝ) + Rᶜ.ncard = n := by
    rw [← Nat.cast_add, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hunread_log : (Rᶜ.ncard : ℝ) ≤ Real.logb 2 K := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hK_pos), Real.rpow_natCast]
    exact_mod_cast hu
  have hlogK0 : 0 ≤ Real.logb 2 K := Real.logb_nonneg one_lt_two (by exact_mod_cast hK_pos)
  have hmax_le : max 0 B_sup ≤
      (1 - A * ε') * n + A * Real.logb 2 K + ξ * Nat.card (Vertex c) + |C₀| := by
    refine max_le (by positivity) ?_
    have hmain : A * ((L_u2 - ε') * n) - (A - δ_dirty) * n = (1 - A * ε') * n := by
      dsimp only [L_u2]
      field_simp
      ring
    linarith [mul_le_mul_of_nonneg_left hs hA.le,
      mul_le_mul_of_nonneg_left (show (n : ℝ) - Real.logb 2 K ≤ R.ncard by linarith) hA_sub,
      mul_le_mul_of_nonneg_right (show A - δ_dirty ≤ A by linarith) hlogK0, le_abs_self C₀]
  have hlogV : 7 * Real.logb 2 (Nat.card (Vertex c)) ≤
      (7 / Real.log 2) * Real.log (4 * |L_u2| * n + 4) :=
    (mul_le_mul_of_nonneg_left hlogV0 (by norm_num)).trans_eq (by ring)
  exact ⟨hV_pos, by linarith only [hmax_le, hxiV, hlogV]⟩

/-- **Parametric `U₂` nondeterministic frontier lower bound.** Under `U2CubicPairBound p B_pair`
with `0 < B_pair ≤ 2 p` and `δ_dirty := 2 p - B_pair ≤ A := (7/8) B_pair + (1/8)(2p)`,
every nondeterministic circuit over a `U₂` basis deciding dense `K_n`-rectangle-free sets `S_n`
with any number `k` of witness inputs requires more than `(1 + (1 - δ_dirty) / A - ε) n` inner
gates. -/
theorem eventually_lt_innerSize_u2_nondeterministic {p B_pair : ℝ}
    (hBp : 0 < B_pair) (hBp_le : B_pair ≤ 2 * p) (hbound : U2CubicPairBound p B_pair)
    (hδA : 2 * p - B_pair ≤ (7 / 8) * B_pair + (1 / 8) * (2 * p))
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ (n + k) 1), I.IsU2 → c.NondeterministicDecides I Acc (S n) →
        (1 + (1 - (2 * p - B_pair)) / ((7 / 8) * B_pair + (1 / 8) * (2 * p)) - ε) * n <
          c.innerSize := by
  obtain ⟨hA, hε', h1mAε, hξ, hV_o⟩ := u2_params_pos hBp hBp_le hε
  set δ_dirty := 2 * p - B_pair
  set A := (7 / 8) * B_pair + (1 / 8) * (2 * p)
  set L_u2 := 1 + (1 - δ_dirty) / A
  set ε' := min ε (1 / A)
  set ξ := A * ε' / (8 * (4 * |L_u2| + 4))
  obtain ⟨C₀, hData⟩ := exists_u2PairData_of_u2CubicPairBound.{v} hBp_le hbound hδA hξ
  have hdef_o : (fun n : ℕ => (n : ℝ) - Real.logb 2 (S n).ncard) =o[atTop] fun n => (n : ℝ) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat] using
      isLittleO_sub_logb_ncard hSK.isLittleO_deficit
  have hK_o : (fun n : ℕ => (3 + A) * Real.logb 2 (K n)) =o[atTop] fun n => (n : ℝ) :=
    (IsLittleO.logb hSK.isLittleO_log 2).const_mul_left (3 + A)
  have herr_o := ((hdef_o.add hK_o).add hV_o).add
    (isLittleO_const_id_atTop (15 + |C₀| + 3 * ξ)).natCast_atTop
  filter_upwards [
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul herr_o
      (show 0 < A * ε' / 2 by positivity),
    hSK.eventually_rectangleFree, eventually_card_mul_sq_le_ncard hSK,
    eventually_ge_atTop 1] with n herr hfreen hbign hn1
  intro k σ I Acc c hU2 hdec
  suffices hlt : (L_u2 - ε') * n < c.innerSize from
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) L_u2) (Nat.cast_nonneg n)) hlt
  by_contra! hle
  set N := hiddenNetwork c I fun _ => Acc
  have hacc_N : N.accepted = S n := by
    rw [accepted_hiddenNetwork]
    ext x
    rw [hdec x]
    exact exists_congr fun y => ⟨fun h => h 0, fun h o => Subsingleton.elim o 0 ▸ h⟩
  have hu_lt : Nat.card Bool ^ N.readᶜ.ncard < K n :=
    (hacc_N ▸ hfreen).pow_ncard_compl_lt N.dependsOn_read (hacc_N ▸ hbign)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hu_lt hbign
  have hK_pos : 1 ≤ K n := hfreen.pos
  have hS_pos : (0 : ℝ) < (S n).ncard := by
    exact_mod_cast (by positivity : 0 < 2 * K n ^ 2).trans_le hbign
  obtain ⟨D, hD⟩ := hData hU2 Acc c
  have hclean_N : ∀ v, IsCleanVertex v →
      (∀ x α, N.Constraint v x α ↔ Constraint I (fun _ => univ) v (fun _ => false) α) ∧
        N.readAt v = ∅ :=
    fun v hv => ⟨hidden_constraint_iff_of_isCleanVertex I _ hv,
      readAt_hidden_eq_empty_of_isCleanVertex I _ hv⟩
  obtain ⟨hV_pos, hexp_le⟩ :=
    u2_exp_le (C₀ := C₀) hU2 c hA (sub_nonneg.mpr hBp_le) (by linarith) hε' h1mAε hK_pos hu_lt.le
      hle
  set B_sup := A * c.innerSize - (A - δ_dirty) * N.read.ncard + ξ * Nat.card (Vertex c) + C₀
  have hS_le_rpow : ((S n).ncard : ℝ) ≤ (2 : ℝ) ^
      (max 0 B_sup + 15 + 3 * Real.logb 2 (K n) + 7 * Real.logb 2 (Nat.card (Vertex c))) :=
    (Nat.cast_le.mpr <| by
      simpa only [D.accepted_branchingProgram N rfl hclean_N, hacc_N] using
        (D.branchingProgram N).ncard_accepted_le (D.length_branchingProgram_pos N)
          (by rwa [D.accepted_branchingProgram N rfl hclean_N, hacc_N])).trans <|
      D.mul_size_branchingProgram_le_rpow N hclean_N hV_pos
        (maxDegreeLE le_rfl (hU2.fanInAtMost_two c))
        (fun v => (Network.ncard_readAt_hide_le _ v).trans
          ((Network.ncard_readAt_reindex _ _ v).trans_le (ncard_readAt_le I _ v)))
        hu_lt.le hD
  have hlogS : Real.logb 2 (S n).ncard ≤
      max 0 B_sup + 15 + 3 * Real.logb 2 (K n) + 7 * Real.logb 2 (Nat.card (Vertex c)) := by
    real_log [Real.logb, hS_le_rpow]
  have : 0 < A * ε' * n := mul_pos (mul_pos hA hε') (Nat.cast_pos.mpr hn1)
  linarith only [hlogS, hexp_le, herr, this]

/-- **Parametric `U₂` worst-case frontier lower bound.** Every deterministic circuit over a `U₂`
basis deciding dense `K_n`-rectangle-free sets `S_n` requires more than
`(1 + (1 - δ_dirty) / A - ε) n` inner gates. -/
theorem eventually_lt_innerSize_u2 {p B_pair : ℝ} (hBp : 0 < B_pair)
    (hBp_le : B_pair ≤ 2 * p) (hbound : U2CubicPairBound p B_pair)
    (hδA : 2 * p - B_pair ≤ (7 / 8) * B_pair + (1 / 8) * (2 * p))
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ n 1), I.IsU2 → c.Decides I Acc (S n) →
        (1 + (1 - (2 * p - B_pair)) / ((7 / 8) * B_pair + (1 / 8) * (2 * p)) - ε) * n <
          c.innerSize := by
  filter_upwards [eventually_lt_innerSize_u2_nondeterministic.{v} hBp hBp_le hbound hδA hSK
    hε] with n hn σ I Acc c hU2 hdec
  exact hn 0 σ I Acc c hU2 hdec.nondeterministicDecides

/-- **Parametric `U₂` average-case frontier lower bound.** Below `(1 + (1 - δ_dirty) / A - ε) n`
inner gates, every circuit over a `U₂` basis agrees with a family `S_n` of rectangle bias `b_n`
(`log K_n = o(n)`) on at most `1 / 2 + b_n + exp (-γ n)` of inputs. -/
theorem eventually_agreement_le_u2 {p B_pair : ℝ} (hBp : 0 < B_pair)
    (hBp_le : B_pair ≤ 2 * p) (hbound : U2CubicPairBound p B_pair)
    (hδA : 2 * p - B_pair ≤ (7 / 8) * B_pair + (1 / 8) * (2 * p))
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} {b : ℕ → ℝ}
    (hbias : ∀ᶠ n in atTop, RectangleBias (S n) (K n) (b n))
    (hK : (fun n => Real.log (K n)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ n 1), I.IsU2 →
        (c.innerSize : ℝ) ≤
          (1 + (1 - (2 * p - B_pair)) / ((7 / 8) * B_pair + (1 / 8) * (2 * p)) - ε) * n →
        agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  obtain ⟨hA, hε', h1mAε, hξ, hV_o⟩ := u2_params_pos hBp hBp_le hε
  set δ_dirty := 2 * p - B_pair
  set A := (7 / 8) * B_pair + (1 / 8) * (2 * p)
  set L_u2 := 1 + (1 - δ_dirty) / A
  set ε' := min ε (1 / A)
  set ξ := A * ε' / (8 * (4 * |L_u2| + 4))
  set μ := min (A * ε' / 4) (1 / 4)
  have hμ : 0 < μ := lt_min (by positivity) (by norm_num)
  refine ⟨μ * Real.log 2, by positivity, ?_⟩
  obtain ⟨C₀, hData⟩ := exists_u2PairData_of_u2CubicPairBound.{v} hBp_le hbound hδA hξ
  set K' : ℕ → ℕ := fun n => max (K n) 2
  have hK'_logb : (fun n : ℕ => Real.logb 2 (K' n)) =o[atTop] fun n => (n : ℝ) :=
    isLittleO_logb_max_two hK 2
  have herr_o := ((hK'_logb.const_mul_left (3 + A)).add hV_o).add
    (isLittleO_const_id_atTop (15 + |C₀| + 3 * ξ)).natCast_atTop
  have hsmall_o : (fun n : ℕ => 2 + 2 * Real.logb 2 (K' n)) =o[atTop] fun n => (n : ℝ) :=
    (isLittleO_const_id_atTop _).natCast_atTop.add (hK'_logb.const_mul_left 2)
  filter_upwards [hbias,
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul herr_o
      (show 0 < A * ε' / 2 by positivity),
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul hsmall_o
      (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n hbiasn herr hsmalln hn1
  intro σ I Acc c hU2 hsize
  have hsize' : (c.innerSize : ℝ) ≤ (L_u2 - ε') * n :=
    hsize.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) L_u2)
      (Nat.cast_nonneg n))
  have hK2 : 2 ≤ K' n := le_max_right _ _
  have hS : RectangleBias (S n) (K' n) (b n) := hbiasn.mono (le_max_left _ _)
  have hb : 0 ≤ b n := hS.nonneg (by
    simpa [Nat.card_eq_fintype_card] using
      le_pow_half_of_logb one_lt_two (by omega) (by cast_linarith))
  by_cases hu : K' n ≤ Nat.card Bool ^ (network c I fun _ => Acc).readᶜ.ncard
  · have hunr := agreement_le_of_unread I Acc c hS hb (by omega) hu
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.cast_ofNat] at hunr
    have hlog : Real.logb 2 ((2 * K' n ^ 2 : ℕ) : ℝ) ≤ (1 - μ) * n := by
      push_cast
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Nat.cast_ofNat,
        Real.logb_self_eq_one one_lt_two]
      linarith [mul_le_mul_of_nonneg_right (min_le_right (A * ε' / 4) (1 / 4))
        (Nat.cast_nonneg (α := ℝ) n)]
    linarith [div_pow_le_exp le_rfl (by positivity) hμ.le hlog]
  · push Not at hu
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hu
    obtain ⟨D, hD⟩ := hData (n := n) (k := 0) hU2 Acc c
    rw [read_hiddenNetwork_zero] at hD
    set B_sup := A * c.innerSize - (A - δ_dirty) * (network c I fun _ => Acc).read.ncard +
      ξ * Nat.card (Vertex c) + C₀
    obtain ⟨hV_pos, hexp_bound⟩ := u2_exp_le (k := 0) (C₀ := C₀)
      (R := (network c I fun _ => Acc).read) hU2 c hA (sub_nonneg.mpr hBp_le) (by linarith)
      hε' h1mAε (Nat.one_le_of_lt hK2) hu.le hsize'
    let R_res : ℝ := (2 : ℝ) ^
      (max 0 B_sup + 15 + 3 * Real.logb 2 (K' n) + 7 * Real.logb 2 (Nat.card (Vertex c)))
    have bound_acc (A_set : Set Bool) :
        |signedCount (S n) {x | c.eval I x 0 ∈ A_set}| ≤
          2 * b n * {x | c.eval I x 0 ∈ A_set}.ncard + R_res := by
      set N_A := network c I fun _ => A_set
      have hclean_A : ∀ v, IsCleanVertex v →
          (∀ x α, N_A.Constraint v x α ↔ Constraint I (fun _ => univ) v (fun _ => false) α) ∧
            N_A.readAt v = ∅ :=
        fun v hv =>
          ⟨constraint_iff_of_isCleanVertex I _ hv, readAt_eq_empty_of_isCleanVertex I _ hv⟩
      have hpeel := (D.branchingProgram N_A).abs_signedCount_accepted_le
        (D.unambiguous_branchingProgram N_A rfl hclean_A fun _ _ _ => satisfies_unique)
        (D.length_branchingProgram_pos N_A) hb hS
      rw [D.accepted_branchingProgram N_A rfl hclean_A, accepted_network_eq_eval] at hpeel
      exact hpeel.trans (add_le_add le_rfl (D.mul_size_branchingProgram_le_rpow N_A hclean_A hV_pos
        (maxDegreeLE le_rfl (hU2.fanInAtMost_two c)) (ncard_readAt_le I _) (K := K' n)
        hu.le hD))
    have hagr := agreement_le (bound_acc Acc) (bound_acc Accᶜ)
    rw [show (Nat.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n by simp,
      show (1 + 2 * b n) / 2 = 1 / 2 + b n by ring,
      show (R_res + R_res) / (2 * (2 : ℝ) ^ n) = R_res / (2 : ℝ) ^ n by ring] at hagr
    refine hagr.trans (add_le_add_right (div_pow_le_exp le_rfl (by positivity) hμ.le ?_) _)
    rw [Real.logb_rpow two_pos one_lt_two.ne']
    linarith only [hexp_bound, herr,
      mul_le_mul_of_nonneg_right (min_le_left (A * ε' / 4) (1 / 4)) (Nat.cast_nonneg (α := ℝ) n),
      show (0 : ℝ) ≤ A * ε' * n by positivity]

/-- **Parametric `U₂` quadratic-form correlation bound.** Under `U2CubicPairBound p B_pair` with
`δ_dirty := 2 p - B_pair < 1` and `δ_dirty ≤ A := (7/8) B_pair + (1/8)(2p)`, set
`L_u2 = 1 + (1 - δ_dirty) / A` and `c* = 1 + (1/2 - δ_dirty) / A`. For every `c ≥ 1/2`, every
`γ < (c* - c) / (2 L_u2)`, and every family `Q_n` whose polar matrix has bisection cut rank
`⌊n/2⌋ - o(n)`, every `U₂` circuit with at most `c n` inner gates has correlation at most
`2^{-γ n}` with `BitString.quadForm (Q n)`. -/
theorem eventually_abs_correlation_quadForm_le_u2 {p B_pair c γ : ℝ} (hp : 0 < p)
    (hBp : 0 < B_pair) (hBp_le : B_pair ≤ 2 * p) (hbound : U2CubicPairBound p B_pair)
    (hδA : 2 * p - B_pair ≤ (7 / 8) * B_pair + (1 / 8) * (2 * p))
    (hδ1 : 2 * p - B_pair < 1) (hc : 1 / 2 ≤ c)
    (hγ : γ <
      (1 + (1 / 2 - (2 * p - B_pair)) / ((7 / 8) * B_pair + (1 / 8) * (2 * p)) - c) /
        (2 * (1 + (1 - (2 * p - B_pair)) / ((7 / 8) * B_pair + (1 / 8) * (2 * p)))))
    (Q : ∀ n, Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ → ℝ)
    (he : e =o[atTop] fun n => (n : ℝ))
    (hQ : ∀ᶠ n in atTop, ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q n + (Q n)ᵀ).cutRank U + e n) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (C : Circuit σ n 1), I.IsU2 → (C.innerSize : ℝ) ≤ c * n →
        |correlation {x | BitString.quadForm (Q n) x} {x | C.eval I x 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-γ * n) := by
  set δ_dirty := 2 * p - B_pair
  set A := (7 / 8) * B_pair + (1 / 8) * (2 * p)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA_sub : 0 ≤ A - δ_dirty := sub_nonneg.mpr hδA
  set L_u2 := 1 + (1 - δ_dirty) / A
  set c_star := 1 + (1 / 2 - δ_dirty) / A
  have hL_pos : 0 < L_u2 := add_pos zero_lt_one (div_pos (sub_pos.mpr hδ1) hA)
  set θ := (c_star - c) / L_u2
  have h2γ : 2 * γ < θ := by linarith [div_mul_eq_div_div_swap (c_star - c) 2 L_u2]
  have hdenom_pos : 0 < A + 1 - δ_dirty := by linarith
  have hθ_alt : θ = (A + 1 / 2 - δ_dirty - A * c) / (A + 1 - δ_dirty) := by
    dsimp only [θ, c_star, L_u2]
    field_simp
    ring
  have hθ_bal : A * c - (A - δ_dirty) * (1 - θ) - 1 / 2 = -θ := by
    rw [hθ_alt]
    field_simp
    ring
  have hθ_half : θ ≤ 1 / 2 := by
    rw [hθ_alt, div_le_iff₀ hdenom_pos]
    nlinarith
  set Δ := θ - 2 * γ
  have hΔ : 0 < Δ := sub_pos.mpr h2γ
  set ξ := Δ / (8 * (4 * c + 4))
  obtain ⟨C₀, hData⟩ :=
    exists_u2PairData_of_u2CubicPairBound.{v} hBp_le hbound hδA (ξ := ξ) (by positivity)
  have herr_o := (he.norm_left.add
    ((isLittleO_log_affine (α := 4 * c) (β := 4) (by positivity) (by norm_num)).const_mul_left
      (6 / Real.log 2))).add (isLittleO_const_id_atTop (|C₀| + 3 * ξ + 3 / 2)).natCast_atTop
  filter_upwards [hQ,
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_le_mul herr_o (show 0 < Δ / 2 by positivity),
    eventually_ge_atTop 1] with n hQn herr hn1
  intro σ I Acc C hU2 hsize
  have he_le : e n ≤ ‖e n‖ := Real.le_norm_self (e n)
  have hΔn : 0 ≤ Δ * n := by positivity
  have hΔ_eq : Δ * n = θ * n - 2 * γ * n := by dsimp only [Δ]; ring
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [show ((2 : ℝ) ^ (-γ * n)) ^ 2 = (2 : ℝ) ^ (-(2 * γ) * n) by real_log]
  set N₁ := network C I fun _ => Acc
  have hcompl : (N₁.readᶜ.ncard : ℝ) + N₁.read.ncard = n := by
    rw [← Nat.cast_add, add_comm, ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have hhalf_ge : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    cast_linarith [show n ≤ 2 * (n / 2) + 1 by omega]
  have hθn_half : θ * n ≤ (n : ℝ) / 2 := by
    linarith [mul_le_mul_of_nonneg_right hθ_half (Nat.cast_nonneg (α := ℝ) n)]
  by_cases hd : θ * n ≤ N₁.readᶜ.ncard
  · refine (sq_correlation_quadForm_le_of_unread I Acc C (Q n) hQn
      (k := min N₁.readᶜ.ncard (n / 2)) (min_le_right _ _) (min_le_left _ _)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hk : θ * n - 1 / 2 ≤ ((min N₁.readᶜ.ncard (n / 2) : ℕ) : ℝ) := by
      rcases min_choice N₁.readᶜ.ncard (n / 2) with h | h <;> rw [h] <;> linarith
    linarith only [hk, herr, he_le, hΔn, hΔ_eq,
      show 0 ≤ 3 * ξ + |C₀| by positivity,
      mul_nonneg (show 0 ≤ 6 / Real.log 2 by positivity)
        (Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ 4 * c * n + 4))]
  · push Not at hd
    have hread_lo : (1 - θ) * n < N₁.read.ncard := by linarith
    have hread_half : n / 2 ≤ N₁.read.ncard := by
      exact_mod_cast (by linarith : ((n / 2 : ℕ) : ℝ) ≤ N₁.read.ncard)
    obtain ⟨D, hD⟩ := hData (n := n) (k := 0) hU2 Acc C
    rw [read_hiddenNetwork_zero] at hD
    set B_sup := A * C.innerSize - (A - δ_dirty) * N₁.read.ncard + ξ * Nat.card (Vertex C) + C₀
    refine (D.sq_correlation_quadForm_le Acc (Q n) hQn hread_half hD).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    obtain ⟨hV_pos, hxiV, hlogV0⟩ := u2_vertex_bounds hU2 C (by linarith) hΔ hsize
    have hnatlog : 6 * (Nat.log 2 (Nat.card (Vertex C)) : ℝ) ≤
        (6 / Real.log 2) * Real.log (4 * c * n + 4) := by
      have h1 : (Nat.log 2 (Nat.card (Vertex C)) : ℝ) ≤ Real.logb 2 (Nat.card (Vertex C)) := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact (mul_le_mul_of_nonneg_left (h1.trans hlogV0) (by norm_num)).trans_eq (by ring)
    have hB_le : B_sup - (n : ℝ) / 2 ≤ -θ * n + ξ * Nat.card (Vertex C) + |C₀| := by
      linarith only [mul_le_mul_of_nonneg_left hsize hA.le,
        mul_le_mul_of_nonneg_left hread_lo.le hA_sub,
        show (A * c - (A - δ_dirty) * (1 - θ) - 1 / 2) * n = -θ * n by rw [hθ_bal],
        le_abs_self C₀]
    cast_linarith [hB_le, hxiV, hnatlog, herr, he_le, hΔn, hΔ_eq]


/-! ### Unconditional `4.6377 n` `U₂` circuit lower bounds -/

private theorem u2_dirty_le_A_gaussian :
    2 * Gaussian.gaussianCoefficient - 271031 / 1000000 ≤
      (7 / 8) * (271031 / 1000000) + (1 / 8) * (2 * Gaussian.gaussianCoefficient) := by
  linarith [Gaussian.two_mul_gaussianCoefficient_le]

/-- **Unconditional `(4.6377 - ε) n` `U₂` nondeterministic frontier lower bound.** For every dense
`K_n`-rectangle-free family `S_n ⊆ Bool^n` and every `ε > 0`, eventually every nondeterministic
circuit with any number `k` of witness inputs over any `U₂` basis deciding `S_n` has more than
`(46377 / 10000 - ε) n` inner gates. -/
theorem eventually_46377_div_10000_sub_mul_lt_innerSize_u2_nondeterministic
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ (n + k) 1), I.IsU2 → c.NondeterministicDecides I Acc (S n) →
        (46377 / 10000 - ε) * n < c.innerSize :=
  (eventually_lt_innerSize_u2_nondeterministic.{v} (by norm_num)
    (by linarith [Gaussian.le_two_mul_gaussianCoefficient]) Gaussian.u2CubicPairBound_gaussian
    u2_dirty_le_A_gaussian hSK hε).mono fun n hn k σ I Acc c hU2 hdec =>
      (mul_le_mul_of_nonneg_right (by linarith [Gaussian.u2CircuitCoefficient_ge_46377])
        n.cast_nonneg).trans_lt (hn k σ I Acc c hU2 hdec)

/-- **Unconditional `(4.6377 - ε) n` `U₂` worst-case frontier lower bound.** For every dense
`K_n`-rectangle-free family `S_n ⊆ Bool^n` and every `ε > 0`, eventually every circuit over any `U₂`
basis deciding `S_n` has more than `(46377 / 10000 - ε) n` inner gates. -/
theorem eventually_46377_div_10000_sub_mul_lt_innerSize_u2
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ n 1), I.IsU2 → c.Decides I Acc (S n) →
        (46377 / 10000 - ε) * n < c.innerSize :=
  (eventually_46377_div_10000_sub_mul_lt_innerSize_u2_nondeterministic.{v} hSK hε).mono
    fun _ hn σ I Acc c hU2 hdec => hn 0 σ I Acc c hU2 hdec.nondeterministicDecides

/-- **Unconditional `(4.6377 - ε) n` De Morgan circuit lower bound.** -/
theorem eventually_46377_div_10000_sub_mul_lt_innerSize_deMorgan
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Acc : Set Bool) (c : Circuit Boolean.DeMorgan.signature n 1),
      c.Decides Boolean.DeMorgan.interpretation Acc (S n) →
        (46377 / 10000 - ε) * n < c.innerSize :=
  (eventually_46377_div_10000_sub_mul_lt_innerSize_u2.{0} hSK hε).mono fun _ hn Acc c hdec =>
    hn _ Boolean.DeMorgan.interpretation Acc c Boolean.DeMorgan.isU2 hdec

/-- **Unconditional `(4.6377 - ε) n` Boolean circuit lower bound** (De Morgan with constants). -/
theorem eventually_46377_div_10000_sub_mul_lt_innerSize_boolean
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} (hSK : DenseRectangleFree S K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Acc : Set Bool) (c : Circuit Boolean.signature n 1),
      c.Decides Boolean.interpretation Acc (S n) →
        (46377 / 10000 - ε) * n < c.innerSize :=
  (eventually_46377_div_10000_sub_mul_lt_innerSize_u2.{0} hSK hε).mono fun _ hn Acc c hdec =>
    hn _ Boolean.interpretation Acc c Boolean.isU2 hdec

/-- **Unconditional `(4.6377 - ε) n` `U₂` average-case frontier lower bound.** Below
`(46377 / 10000 - ε) n` inner gates, every circuit over any `U₂` basis agrees with a family `S_n`
of rectangle bias `b_n` (`log K_n = o(n)`) on at most `1 / 2 + b_n + exp (-γ n)` of inputs. -/
theorem eventually_agreement_le_u2_46377
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} {b : ℕ → ℝ}
    (hbias : ∀ᶠ n in atTop, RectangleBias (S n) (K n) (b n))
    (hK : (fun n => Real.log (K n)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
      (c : Circuit σ n 1), I.IsU2 → (c.innerSize : ℝ) ≤ (46377 / 10000 - ε) * n →
        agreement (S n) {x | c.eval I x 0 ∈ Acc} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) :=
  (eventually_agreement_le_u2.{v} (by norm_num)
    (by linarith [Gaussian.le_two_mul_gaussianCoefficient]) Gaussian.u2CubicPairBound_gaussian
    u2_dirty_le_A_gaussian hbias hK hε).imp fun _ ⟨hγ, hev⟩ => ⟨hγ, hev.mono
      fun n hn σ I Acc c hU2 hsize => hn σ I Acc c hU2 (hsize.trans
        (mul_le_mul_of_nonneg_right (by linarith [Gaussian.u2CircuitCoefficient_ge_46377])
          n.cast_nonneg))⟩

/-- **Unconditional `(4.6377 - ε) n` De Morgan average-case lower bound.** -/
theorem eventually_agreement_le_deMorgan_46377
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} {b : ℕ → ℝ}
    (hbias : ∀ᶠ n in atTop, RectangleBias (S n) (K n) (b n))
    (hK : (fun n => Real.log (K n)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ᶠ n in atTop, ∀ (Acc : Set Bool) (c : Circuit Boolean.DeMorgan.signature n 1),
      (c.innerSize : ℝ) ≤ (46377 / 10000 - ε) * n →
        agreement (S n) {x | c.eval Boolean.DeMorgan.interpretation x 0 ∈ Acc} ≤
          1 / 2 + b n + Real.exp (-(γ * n)) :=
  (eventually_agreement_le_u2_46377.{0} hbias hK hε).imp fun _ ⟨hγ, hev⟩ =>
    ⟨hγ, hev.mono fun _ hn Acc c hsize =>
      hn _ Boolean.DeMorgan.interpretation Acc c Boolean.DeMorgan.isU2 hsize⟩

/-- **Unconditional `(4.6377 - ε) n` Boolean average-case lower bound.** -/
theorem eventually_agreement_le_boolean_46377
    {S : ∀ n, Set (Fin n → Bool)} {K : ℕ → ℕ} {b : ℕ → ℝ}
    (hbias : ∀ᶠ n in atTop, RectangleBias (S n) (K n) (b n))
    (hK : (fun n => Real.log (K n)) =o[atTop] fun n => (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ᶠ n in atTop, ∀ (Acc : Set Bool) (c : Circuit Boolean.signature n 1),
      (c.innerSize : ℝ) ≤ (46377 / 10000 - ε) * n →
        agreement (S n) {x | c.eval Boolean.interpretation x 0 ∈ Acc} ≤
          1 / 2 + b n + Real.exp (-(γ * n)) :=
  (eventually_agreement_le_u2_46377.{0} hbias hK hε).imp fun _ ⟨hγ, hev⟩ =>
    ⟨hγ, hev.mono fun _ hn Acc c hsize =>
      hn _ Boolean.interpretation Acc c Boolean.isU2 hsize⟩

end Cslib.Circuits.Frontier
