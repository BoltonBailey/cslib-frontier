/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.Fiber
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel

/-!
# Internal Type-2 (`b = true`) Reduction-Side Bound for Word-Level BBS+ EUF-CMA Security

Proves `Cslib.Crypto.BBSPlusSig.Internal.bbsRed_true_avg_type2_le`: the Type-2 adaptive forgery
probability (`bbsUniformWordGameType` at `isType1 = false`) is bounded by `dyadicSize qMax` times
the `b = true` branch of `bbsQsdhIdealVecBranch`, plus `(qMax² + 3 * qMax) * q⁻¹ + qMax * 2⁻ⁿ`.

## Main results

* `Cslib.Crypto.BBSPlusSig.Internal.bbsRed_true_avg_type2_le`: Type-2 reduction-side probability
  bound against any `qMax`-query-bounded BBS+ word forger.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.Internal

open Cslib.Crypto.BBSPlusSig Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.BBSPlusSig.Internal ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

private theorem uAvg_tsum_le_sum3_add {ι α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : PMF ι) (f : ι → α → ℝ≥0∞) (g : ι → β → γ → δ → ℝ≥0∞) (err : ι → ℝ≥0∞) (B : ℝ≥0∞)
    (hpt : ∀ i, uAvg α (f i) ≤
      uAvg β (fun b => uAvg γ (fun c => uAvg δ (g i b c))) + err i)
    (herr : (∑' i, μ i * err i) ≤ B) :
    uAvg α (fun a => ∑' i, μ i * f i a) ≤
      uAvg β (fun b => uAvg γ (fun c => uAvg δ (fun d => ∑' i, μ i * g i b c d))) + B := by
  rw [← uAvg_tsum_comm μ f]
  refine (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hpt i) zero_le).trans ?_
  simp_rw [mul_add]
  rw [tsum_add, uAvg_tsum_comm μ]
  simp_rw [uAvg_tsum_comm μ]
  exact add_le_add le_rfl herr

private theorem uAvg_tsum_le_sum2_map {α β γ : Type} [Fintype α] [Fintype β]
    (μ : PMF γ) (g : γ → Bool) (c : ℝ≥0∞) (f : α → β → γ → Bool)
    (hpt : ∀ y : γ, μ y * (if g y = true then 1 else 0) ≤
      μ y * (uAvg α (fun a => uAvg β (fun b => if f a b y = true then 1 else 0)) + c)) :
    (μ.map g) true ≤ uAvg α (fun a => uAvg β (fun b => (μ.map (f a b)) true)) + c := by
  rw [Probability.PMF.map_apply_true]
  refine (tsum_le_tsum hpt).trans_eq ?_
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, uAvg_tsum_comm μ]
  simp_rw [uAvg_tsum_comm μ, Probability.PMF.map_apply_true]

private theorem omitTwoIdx_prod_roots {q : ℕ} (x : ZMod q) {jStar j : ℕ} {xs : List ℕ}
    (hjStar : jStar < xs.length) (hj : j < xs.length) (hne : j ≠ jStar) :
    (x + (xs.getD j 0 : ZMod q)) * rootsProd x (omitTwoIdx jStar j xs) =
      rootsProd x (xs.eraseIdx jStar) := by
  have hlen : (xs.eraseIdx jStar).length = xs.length - 1 := List.length_eraseIdx_of_lt hjStar
  have hstep : ∀ k (hk : k < (xs.eraseIdx jStar).length), (xs.eraseIdx jStar)[k] = xs[j] →
      (x + (xs.getD j 0 : ZMod q)) * rootsProd x ((xs.eraseIdx jStar).eraseIdx k) =
        rootsProd x (xs.eraseIdx jStar) := fun k hk hget => by
    rw [show xs.getD j 0 = (xs.eraseIdx jStar).getD k 0 by
      simp [List.getD_eq_getElem?_getD, hk, hj, hget]]
    exact eraseIdx_prod_roots x k (xs.eraseIdx jStar) hk
  dsimp only [omitTwoIdx]
  split_ifs with hlt
  · exact hstep j (by omega) (List.getElem_eraseIdx_of_lt (by omega) hlt)
  · exact hstep (j - 1) (by omega) (by
      rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
      congr 1
      omega)

private theorem list_prod_map_eraseIdx {q : ℕ} (f : ℕ → ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      ((xs.eraseIdx k).map f).prod = ∏ j : Fin xs.length, if j.val = k then 1 else f xs[j.val]
  | _, [], h => by simp at h
  | 0, _ :: xs, _ => by
    have hof : (List.ofFn fun j : Fin xs.length => f xs[j.val]) = xs.map f :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    simp [List.length_cons, Fin.prod_univ_succ, ← List.prod_ofFn, hof]
  | k + 1, _ :: xs, h => by
    rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons,
      list_prod_map_eraseIdx f k xs (by simpa using h)]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, add_left_inj]
    rfl

private theorem list_prod_eraseIdx_ofFn_zmod {q Q : ℕ} [NeZero q] (j₀ : Fin Q) (f : ZMod q → ZMod q)
    (es : Fin Q → ZMod q) :
    (((List.ofFn fun i : Fin Q => (es i).val).eraseIdx j₀.val).map
        fun t : ℕ => f (t : ZMod q)).prod =
      ∏ k : Fin Q, if k = j₀ then 1 else f (es k) := by
  rw [list_prod_map_eraseIdx (fun t : ℕ => f (t : ZMod q)) j₀.val _ (by simp [j₀.isLt])]
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [finCongr_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1
  · rw [List.getElem_ofFn, ZMod.natCast_zmod_val]
    rfl

private theorem prod_ite_one_ne_zero {q Q : ℕ} [Fact q.Prime] (j₀ : Fin Q) (x : ZMod q)
    (es : Fin Q → ZMod q) (hGood : ∀ k : Fin Q, k ≠ j₀ → x + es k ≠ 0) :
    (∏ k : Fin Q, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => by
    split_ifs with h
    · exact one_ne_zero
    · exact hGood k h

private def bbsRedTrue6Equiv (q r : ℕ) :
    (BBSKeyTuple q r × ZMod q × (Fin r → ZMod q) × ZMod q) ≃ BBSMask6 q r where
  toFun := fun ⟨w, b₀, bs, bg⟩ => ⟨bg, w.w₀, b₀, w.w₁, bs, w.wi⟩
  invFun m := (⟨m.gg, m.g₀Exp, m.gs⟩, m.b₀, m.bs, m.bg)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsRedEnv_true_fRoots (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let hf := prod_ite_one_ne_zero j₀ x es hGood
    rootsProd x (bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es).pre.fRoots =
      ∏ k : Fin qMax, if k = j₀ then 1 else x + es k := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro hf
  rw [rootsProd, (bbsRedFiberEnv_fields P r n d x true j₀.val hf bg b₀ bs w es).2.2.2.2.1]
  simpa [j₀.isLt] using list_prod_eraseIdx_ofFn_zmod j₀ (fun z => x + z) es

private noncomputable def bbsType2Sig (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) {r : ℕ}
    (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r)
    (m : Fin r → ZMod (P.G₀.order d)) (e : ZMod (P.G₀.order d)) (sRaw : ℕ) : List Bool :=
  let s : ZMod (P.G₀.order d) := (sRaw : ZMod (P.G₀.order d))
  encSigPayloadWord ⟨P.G₀.encode d (signVal (bbsRedKeyParams P d w) x m e s).A, e.val, s.val⟩

private noncomputable def bbsType2Err (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    ℝ≥0∞ :=
  2 * (P.G₀.order d : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)

private abbrev bbsType2Good {q qMax r : ℕ} (x : ZMod q) (j₀ : Fin qMax) (w : BBSKeyTuple q r)
    (es : Fin qMax → ZMod q) : Prop :=
  w.w₁ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0

private theorem bbsRedEnv_true_roots {q qMax : ℕ} [Fact q.Prime] (x : ZMod q)
    (j₀ : Fin qMax) (es : Fin qMax → ZMod q)
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (j : ℕ) (hlen : j < qMax) (hneJ : j ≠ j₀.val) :
    let roots := omitTwoIdx j₀.val j (List.ofFn fun i : Fin qMax => (es i).val)
    roots.length ≤ qMax ∧
      rootsProd x roots =
        (x + es ⟨j, hlen⟩)⁻¹ * (∏ k : Fin qMax, if k = j₀ then 1 else x + es k) := by
  intro roots
  refine ⟨by
      dsimp only [roots, omitTwoIdx]
      split_ifs <;>
        exact (List.length_eraseIdx_le _ _).trans ((List.length_eraseIdx_le _ _).trans (by simp)),
    ?_⟩
  have hprod := omitTwoIdx_prod_roots x (jStar := j₀.val) (j := j)
    (xs := List.ofFn fun i : Fin qMax => (es i).val) (by simp [j₀.isLt]) (by simp [hlen]) hneJ
  have hget : (List.ofFn fun i : Fin qMax => (es i).val).getD j 0 = (es ⟨j, hlen⟩).val := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have heNZ : x + es ⟨j, hlen⟩ ≠ 0 := hGood ⟨j, hlen⟩ (fun h => hneJ (congrArg Fin.val h))
  rw [hget, ZMod.natCast_zmod_val,
    show rootsProd x ((List.ofFn fun i : Fin qMax => (es i).val).eraseIdx j₀.val) =
      ∏ k : Fin qMax, if k = j₀ then 1 else x + es k from
      list_prod_eraseIdx_ofFn_zmod j₀ (fun z => x + z) es] at hprod
  exact (eq_inv_mul_iff_mul_eq₀ heNZ).mpr hprod

private theorem bbsRed_true_W_zero_le (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {r : ℕ} (w : BBSKeyTuple (P.G₀.order d) r)
    (m : Fin r → ZMod (P.G₀.order d)) (hw₁ : w.w₁ ≠ 0) :
    let q := P.G₀.order d
    ((ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      decide (bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m = 0)) true ≤
      (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let badS : ZMod q := -(w.w₀ + ∑ i : Fin r, m i * w.wi i) * w.w₁⁻¹
  have heq : ∀ s : ZMod q, bbsLinComb w.w₀ w.w₁ w.wi s m = 0 ↔ s = badS := fun s =>
    ⟨fun h => by
        rw [← mul_one s, ← mul_inv_cancel₀ hw₁, ← mul_assoc]
        dsimp only [bbsLinComb] at h
        rw [show s * w.w₁ = -(w.w₀ + ∑ i : Fin r, m i * w.wi i) by linear_combination h],
      fun h => by
        rw [h]
        dsimp only [bbsLinComb, badS]
        rw [mul_assoc, inv_mul_cancel₀ hw₁, mul_one]
        ring⟩
  have hdiff := (((P.G₀.closeTo_uniform_sampleExp n d).symm.map
    (fun s : ZMod (P.G₀.order d) => decide (s = badS))) {true})
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.map_comp, Function.comp_def,
    Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card] at hdiff
  rw [show (fun sRaw : ℕ => decide (bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m = 0)) =
      fun sRaw : ℕ => decide ((sRaw : ZMod q) = badS) from
    funext fun _ => decide_eq_decide.mpr (heq _)]
  simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, q] using hdiff

private theorem bbsRed_true_rem_identity {q r : ℕ} [Fact q.Prime] (fVal : ZMod q)
    (hf : fVal ≠ 0) (x e₀ b₀ s sStar B₀ : ZMod q) (w : BBSKeyTuple q r)
    (m mStar bs : Fin r → ZMod q) (i₀ : Fin r) (v : ZMod q) :
    let bs' := Function.update bs i₀ v
    let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
    let WStar := bbsLinComb w.w₀ w.w₁ w.wi sStar mStar
    let B_rest := B₀ + (sStar - s) * b₀ + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
    fVal * (bbsLinComb bg b₀ bs' sStar mStar * (-e₀) +
        (fVal⁻¹ * WStar - bbsLinComb bg b₀ bs' sStar mStar * x)) =
      WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by
  intro bs' bg WStar B_rest
  have hBsplit : bbsLinComb bg b₀ bs' sStar mStar = B_rest + (mStar i₀ - m i₀) * v := by
    have hsum : ∑ i : Fin r, (mStar i - m i) * bs' i =
        (mStar i₀ - m i₀) * v + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun i => if i = i₀ then 0 else _) (Finset.mem_univ i₀)]
      simp only [bs', Function.update_self, ↓reduceIte, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    have h1 : bbsLinComb bg b₀ bs' sStar mStar =
        B₀ + (sStar - s) * b₀ + ∑ i : Fin r, (mStar i - m i) * bs' i := by
      simp only [bbsLinComb, bg, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h1, hsum]
    dsimp only [B_rest]
    ring
  rw [hBsplit]
  calc fVal * ((B_rest + (mStar i₀ - m i₀) * v) * (-e₀) +
        (fVal⁻¹ * WStar - (B_rest + (mStar i₀ - m i₀) * v) * x))
      = (fVal * fVal⁻¹) * WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by ring
    _ = WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by
        rw [mul_inv_cancel₀ hf, one_mul]

private theorem bbsRed_true_inj_sum_le {q : ℕ} [Fact q.Prime] (fVal W x : ZMod q)
    (hf : fVal ≠ 0) (hW : W ≠ 0) (goodE : Finset (ZMod q)) (shift : ZMod q) (F : ZMod q → ℝ≥0∞) :
    (∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * F (fVal⁻¹ * W * (x + e₀)⁻¹ - shift)) ≤ uAvg (ZMod q) F := by
  let fn : ZMod q → ZMod q := fun e₀ => fVal⁻¹ * W * (x + e₀)⁻¹ - shift
  have hinj : Function.Injective fn := fun e₁ e₂ heq =>
    add_left_cancel (inv_injective
      (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hf) hW) (sub_left_inj.mp heq)))
  dsimp only [uAvg]
  rw [ZMod.card, ← Finset.sum_image (f := fun bg => (q : ℝ≥0∞)⁻¹ * F bg) fun _ _ _ _ h => hinj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem bbsRed_true_w1Zero_prob_eq {q r : ℕ} [Fact q.Prime] :
    uAvg (BBSKeyTuple q r) (fun w => if w.w₁ = 0 then (1 : ℝ≥0∞) else 0) = (q : ℝ≥0∞)⁻¹ := by
  rw [uAvg_equiv (bbsKeyTupleProdEquiv q r).symm, uAvg_prod]
  simp_rw [uAvg_prod, show ∀ (w₀ w₁ : ZMod q) (wi : Fin r → ZMod q),
    ((bbsKeyTupleProdEquiv q r).symm (w₀, w₁, wi)).w₁ = w₁ from fun _ _ _ => rfl, uAvg_const]
  simp [uAvg, ZMod.card]

section Type2Defs

variable (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)

private noncomputable def bbsType2WinE {r qMax : ℕ} (x : ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (j₀ : Fin qMax) (e₀ : ZMod (P.G₀.order d)) :
    (List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool) → Bool
  | ⟨⟨mW, sW⟩, st⟩ =>
    let q := P.G₀.order d
    bbsWinBase P d r (bbsRedKeyPK P d x w) mW sW (st.map Prod.snd) &&
      !(bbsIsType1E q x sW (st.map Prod.fst)) &&
      (sigPayloadDecoder.decode sW).elim false
        (fun ⟨_, eNat, _⟩ => decide ((eNat : ZMod q) = e₀)) &&
      decide (∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)

private noncomputable def bbsRedTrueTermR (r : ℕ) (x : ZMod (P.G₀.order d))
    (env : BBSRedEnv P.toPairingGroupFamily)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) (st : List (ℕ × List ℕ)) : ℝ≥0∞ :=
  ((ProbOracleComp.runWith
    (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) prog st).map
    fun ((mW, sW), _) =>
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true

private noncomputable def bbsType2LHS (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) (st : List (ℕ × List ℕ)) : ℝ≥0∞ :=
  let q := P.G₀.order d
  haveI : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  uAvg (ZMod q) fun e₀ =>
    ((bbsTapeRun P n d x w (Function.update es j₀ e₀) prog (bbsStateProj q st)).map
      (bbsType2WinE P d x w es j₀ e₀)) true

private noncomputable def bbsType2RHS (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) (st : List (ℕ × List ℕ)) : ℝ≥0∞ :=
  let q := P.G₀.order d
  haveI : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  let hf := prod_ite_one_ne_zero j₀ x es hGood
  uAvg (ZMod q) fun b₀ => uAvg (Fin r → ZMod q) fun bs => uAvg (ZMod q) fun bg =>
    bbsRedTrueTermR P d r x (bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es) prog st

private theorem bbsRedTrueTermR_query_inr (r : ℕ) (x : ZMod (P.G₀.order d))
    (env : BBSRedEnv P.toPairingGroupFamily) (extQ : Unit × List Bool)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) :
    bbsRedTrueTermR P d r x env (OracleComp.query (Sum.inr extQ) >>= cont) st =
      ((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s') =>
        (ProbOracleComp.runWith (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
          (cont a) s').map fun ((mW, sW), _) =>
            bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true := by
  dsimp only [bbsRedTrueTermR]
  simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
  rfl

end Type2Defs

private theorem bbsTapeRun_query_some (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) {extQ : Unit × List Bool}
    {m : Fin r → ZMod (P.G₀.order d)} (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ZMod (P.G₀.order d) × List Bool)) (hlen : st.length < qMax)
    (p : (List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool) → Bool) :
    ((bbsTapeRun P n d x w es (OracleComp.query (Sum.inr extQ) >>= cont) st).map p) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        let e := es ⟨st.length, hlen⟩
        ((bbsTapeRun P n d x w es (cont (bbsSignResp P d (bbsRedKeyParams P d w) x m e sRaw))
          ((e, encodeMsgVector m) :: st)).map p) true := by
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  dsimp only [bbsTapeRun]
  simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
  dsimp only [StateT.run]
  simp only [bbsTapeFunctionOracle_some P n d r (bbsRedKeyParams P d w) x es hm,
    hlen, ↓reduceDIte, PMF.bind_map, Function.comp_def, PMF.bind_apply, hw]

private theorem bbsTapeRun_query_none (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r)
    {es : Fin qMax → ZMod (P.G₀.order d)} {extQ : Unit × List Bool}
    (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = none)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    bbsTapeRun P n d x w es (OracleComp.query (Sum.inr extQ) >>= cont) st =
      bbsTapeRun P n d x w es (cont []) st := by
  dsimp only [bbsTapeRun]
  simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
  dsimp only [StateT.run]
  simp only [bbsTapeFunctionOracle_none P n d r (bbsRedKeyParams P d w) x es hm, PMF.pure_bind]

section Type2Step

variable (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r n qMax : ℕ)
  (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) (w : BBSKeyTuple (P.G₀.order d) r)
  (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)

private theorem bbsRedEnv_true_step_eq (b₀ : ZMod (P.G₀.order d))
    (bs : Fin r → ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hW : bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod (P.G₀.order d)) m ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let bg := fVal⁻¹ * bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m * (x + e₀)⁻¹ -
      ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
    ∀ (st : List (ℕ × List ℕ)), st.length = j₀.val →
      let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
      res.1 = bbsType2Sig P d x w m e₀ sRaw ∧
        bbsStateProj q res.2 = (e₀, encodeMsgVector m) :: bbsStateProj q st ∧
        res.2.length = st.length + 1 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf bg env st hlen res
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  let W := bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m
  have hfRoots := bbsRedEnv_true_fRoots P r n d x j₀ bg b₀ bs w es hGood
  obtain ⟨hfld, hesL, hjStar, hb, hfRootsEq, hfCoeffs⟩ :=
    bbsRedFiberEnv_fields P r n d x true j₀.val hf bg b₀ bs w es
  have hlenF : env.pre.fRoots.length ≤ qMax := by
    rw [show env.pre.fRoots = _ from hfRootsEq]
    simp only [Bool.true_and, j₀.isLt, decide_true, ↓reduceIte]
    exact (List.length_eraseIdx_le _ _).trans (by simp)
  have hcond : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = true := by
    simp [show env.pre.b = true from hb, show env.vecs.jStar = j₀.val from hjStar, hlen,
      show env.vecs.es.length = qMax by rw [show env.vecs.es = _ from hesL, List.length_ofFn],
      j₀.isLt]
  have hB : bbsLinComb bg b₀ bs (sRaw : ZMod q) m = fVal⁻¹ * W * (x + e₀)⁻¹ := by
    dsimp only [bbsLinComb, bg, W]
    ring
  have hC : bbsLinComb (φ bg w.w₀) (φ b₀ w.w₁) (fun i => φ (bs i) (w.wi i)) (sRaw : ZMod q) m =
      fVal⁻¹ * W - (fVal⁻¹ * W * (x + e₀)⁻¹) * x := by
    rw [bbsRed_mask_lin fVal x hf bg b₀ bs w (sRaw : ZMod q) m, hB]
  have hmsg : msgCommit (bbsRedKeyParams P d w) (sRaw : ZMod q) m = W • P.G₀.generator d := by
    dsimp only [bbsRedKeyParams, msgCommit, toBBSParams, W, bbsLinComb]
    simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
  dsimp only [res]
  rw [bbsRedHandlerPost_special_encode P d (qMax := qMax) x env fVal bg (φ bg w.w₀)
    b₀ (φ b₀ w.w₁) bs (fun i => φ (bs i) (w.wi i)) hfld hfCoeffs hlenF hfRoots hf st.length m
    sRaw st e₀ W hxe₀ hW hcond hB hC (bbsRedKeyParams P d w) hmsg]
  refine ⟨rfl, ?_, rfl⟩
  simp only [bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]
  rfl

private theorem bbsRed_true_post_bad_rem_pt (b₀ : ZMod (P.G₀.order d))
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m mStar : Fin r → ZMod (P.G₀.order d)) (aStar : P.G₀.Carrier d) (s sStar : ZMod (P.G₀.order d))
    (B₀ : ZMod (P.G₀.order d)) (i₀ : Fin r) (hi₀ : mStar i₀ ≠ m i₀)
    (bs : Fin r → ZMod (P.G₀.order d)) (hx : x ≠ 0) :
    let q := P.G₀.order d
    let hf : (∏ k : Fin qMax, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
      prod_ite_one_ne_zero j₀ x es hGood
    Verify (bbsRedKeyParams P d w) (x • P.G₁.generator d) mStar ⟨aStar, e₀, sStar⟩ →
    ∃ vBad : ZMod q, ∀ v : ZMod q, v ≠ vBad →
      let bs' := Function.update bs i₀ v
      let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
        (bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs' w es)
        (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, e₀.val, sStar.val⟩)) =
        true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q hf hver
  let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
  let WStar := bbsLinComb w.w₀ w.w₁ w.wi sStar mStar
  let dm : ZMod q := mStar i₀ - m i₀
  have hdm : dm ≠ 0 := sub_ne_zero.mpr hi₀
  let B_rest : ZMod q := B₀ + (sStar - s) * b₀ +
    ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
  refine ⟨dm⁻¹ * ((fVal * (x + e₀))⁻¹ * WStar - B_rest), fun v hv => ?_⟩
  intro bs' bg
  refine bbsRedFiberEnv_post_win P r n d x true j₀.val hf bg b₀ bs' w es hx
    (bbsRedEnv_true_fRoots P r n d x j₀ bg b₀ bs' w es hGood) hver
    (Or.inr (mul_ne_zero ?_ ?_))
  · intro hlin
    have hz : fVal * (bbsLinComb bg b₀ bs' sStar mStar * (-e₀) +
        (fVal⁻¹ * WStar - bbsLinComb bg b₀ bs' sStar mStar * x)) = 0 := by
      dsimp only [fVal, WStar]
      rw [hlin, mul_zero]
    rw [bbsRed_true_rem_identity fVal hf x e₀ b₀ s sStar B₀ w m mStar bs i₀ v] at hz
    have h1 : B_rest + dm * v = (fVal * (x + e₀))⁻¹ * WStar := by
      rw [← show fVal * (x + e₀) * (B_rest + dm * v) = WStar from (sub_eq_zero.mp hz).symm,
        ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hf hxe₀), one_mul]
    exact hv (by rw [← eq_sub_of_add_eq' h1, ← mul_assoc, inv_mul_cancel₀ hdm, one_mul])
  · rw [rootsProd, (bbsRedFiberEnv_fields P r n d x true j₀.val hf bg b₀ bs' w es).2.2.2.2.1]
    simp only [Bool.true_and, j₀.isLt, decide_true, ↓reduceIte,
      list_prod_eraseIdx_ofFn_zmod j₀ (fun z => -e₀ + z) es]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · rw [neg_add_eq_sub]
        exact sub_ne_zero.mpr (hesNe k h)

private theorem bbsRed_true_post_bad_rem_le (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m : Fin r → ZMod (P.G₀.order d)) (s B₀ : ZMod (P.G₀.order d))
    (mW sW : List Bool) (st' : List (ZMod (P.G₀.order d) × List Bool))
    (hnmem : !((st'.map Prod.snd).contains mW) = true)
    (hmemM : encodeMsgVector m ∈ st'.map Prod.snd)
    (hverW : bbsVectorVerify P d r (bbsRedKeyPK P d x w) mW sW = true)
    (heS : (sigPayloadDecoder.decode sW).elim false
      (fun ⟨_, eNat, _⟩ => decide ((eNat : ZMod (P.G₀.order d)) = e₀)) = true) :
    let q := P.G₀.order d
    let hf : (∏ k : Fin qMax, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
      prod_ite_one_ne_zero j₀ x es hGood
    (1 : ℝ≥0∞) ≤
      uAvg (ZMod q) (fun b₀ => uAvg (Fin r → ZMod q) fun bs =>
        if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedFiberEnv P r n d x true j₀.val hf
              (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) b₀ bs w es)
            (mW, sW)) = true then 1 else 0) + (q : ℝ≥0∞)⁻¹ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q hf
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hpkNe, hver⟩ :=
    bbsVectorVerify_unpack P d r (w.w₀ • P.G₀.generator d) (w.w₁ • P.G₀.generator d)
      (fun i => w.wi i • P.G₀.generator d) (x • P.G₁.generator d) mW sW hverW
  have heEq : eStar = e₀ := by
    rw [sigPayloadDecoder.decode_enc] at heS
    simpa [ZMod.natCast_zmod_val] using heS
  subst heEq
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, mStar i₀ ≠ m i₀ := by
    by_contra h
    exact absurd hmemM (by simpa [funext (not_exists_not.mp h)] using hnmem)
  let g (b₀ : ZMod q) (bs : Fin r → ZMod q) : Bool :=
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedFiberEnv P r n d x true j₀.val hf
        (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) b₀ bs w es)
      (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩))
  refine ((uAvg_const (α := ZMod q) 1).symm.trans_le (uAvg_mono
    (g := fun b₀ => uAvg (Fin r → ZMod q) (fun bs => if g b₀ bs = true then 1 else 0) +
      (q : ℝ≥0∞)⁻¹) fun b₀ => ?_)).trans_eq (by simp [g])
  rw [uAvg_pi_update i₀]
  refine ((uAvg_const (α := Fin r → ZMod q) 1).symm.trans_le
    (uAvg_mono (g := fun bs => (uAvg (ZMod q) fun v =>
      if g b₀ (Function.update bs i₀ v) = true then 1 else 0) + (q : ℝ≥0∞)⁻¹)
    fun bs => ?_)).trans_eq (by simp)
  obtain ⟨vBad, hvBad⟩ := bbsRed_true_post_bad_rem_pt P d r n qMax x j₀ w es hGood b₀
    eStar hxe₀ hesNe m mStar aStar s sStar B₀ i₀ hi₀ bs
    (fun h => hpkNe (by simp only [h, zero_smul])) hver
  simpa only [mul_one] using uAvg_zmod_le_of_one_bad 1
    (fun v => g b₀ (Function.update bs i₀ v)) vBad hvBad

private theorem bbsRed_true_type2_at_j_pt (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (hW : bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod (P.G₀.order d)) m ≠ 0)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let B₀ := fVal⁻¹ * bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m * (x + e₀)⁻¹
    ((bbsTapeRun P n d x w (Function.update es j₀ e₀) (cont (bbsType2Sig P d x w m e₀ sRaw))
      ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map (bbsType2WinE P d x w es j₀ e₀)) true ≤
      uAvg (ZMod q) (fun b₀ => uAvg (Fin r → ZMod q) fun bs =>
        let env := bbsRedFiberEnv P r n d x true j₀.val hf
          (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) b₀ bs w es
        let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
          sRaw st
        bbsRedTrueTermR P d r x env (cont res.1) res.2) + (q : ℝ≥0∞)⁻¹ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf B₀
  let sig := bbsType2Sig P d x w m e₀ sRaw
  let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
  dsimp only [bbsTapeRun]
  rw [bbsTapeWord_runWith_gt_update P n d r (bbsRedKeyParams P d w) x es j₀ e₀ (cont sig) stNext
    (by simp [stNext, bbsStateProj, hlen])]
  let μ := bbsTapeRun P n d x w es (cont sig) stNext
  have hsum : (μ.map (bbsType2WinE P d x w es j₀ e₀)) true ≤
      uAvg (ZMod q) (fun b₀ => uAvg (Fin r → ZMod q) fun bs =>
        (μ.map fun ((mW, sW), _) => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
          (bbsRedFiberEnv P r n d x true j₀.val hf
            (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) b₀ bs w es)
          (mW, sW))) true) + (q : ℝ≥0∞)⁻¹ := by
    refine uAvg_tsum_le_sum2_map μ (bbsType2WinE P d x w es j₀ e₀) (q : ℝ≥0∞)⁻¹ _ fun
        ((mW, sW), st') => ?_
    by_cases h0 : μ ((mW, sW), st') = 0
    · simp [h0]
    · by_cases hw : bbsType2WinE P d x w es j₀ e₀ ((mW, sW), st') = true
      · have hmemM : encodeMsgVector m ∈ st'.map Prod.snd :=
          ((runWith_bbsTapeWord_suffix P n d r _ x es (cont sig) stNext
            ((PMF.mem_support_iff μ _).mpr h0)).map Prod.snd).subset (by simp [stNext])
        have hw0 := hw
        dsimp only [bbsType2WinE, bbsWinBase] at hw
        simp only [Bool.and_eq_true] at hw
        have hbad := bbsRed_true_post_bad_rem_le P d r n qMax x j₀ w es hGood e₀ hxe₀ hesNe
          m (sRaw : ZMod q) B₀ mW sW st' hw.1.1.1.1.2 hmemM hw.1.1.1.2 hw.1.2
        simp only [hw0, ↓reduceIte, mul_one]
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hbad zero_le)
      · simp [hw]
  refine hsum.trans_eq (congrArg (· + (q : ℝ≥0∞)⁻¹) (uAvg_congr fun b₀ => uAvg_congr fun bs => ?_))
  let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
  let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
  let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
  obtain ⟨hsig, hst, hlen2⟩ := bbsRedEnv_true_step_eq P d r n qMax x j₀ w es hGood b₀ bs m sRaw
    e₀ hxe₀ hW st hlen
  have hrw := bbsRedEnv_runWith_of_step P r n d x env (bbsRedKeyParams P d w) es (j₀.val + 1)
    (fun req s hlo hlt =>
      have hne : s.length ≠ j₀.val := by omega
      bbsRedEnv_step_nonSpecial P r n d x true j₀.val hf bg b₀ bs w es req s hlt
        (hGood ⟨s.length, hlt⟩ (fun h => hne (congrArg Fin.val h))) (by simp [hne])
        (by simpa [j₀.isLt] using bbsRedEnv_true_roots x j₀ es hGood s.length hlt hne))
    (hcont res.1) res.2 (hlen2 ▸ by omega) (hlen2 ▸ hk)
  dsimp only at hsig hst hrw
  have hrw2 : (ProbOracleComp.runWith
      (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont res.1) res.2).map
      (fun x => (x.1, bbsStateProj q x.2)) = μ := by
    rw [hsig, hst] at hrw
    rwa [hsig]
  rw [← hrw2, PMF.map_comp]
  rfl

private theorem bbsRed_true_type2_at_j_sRaw_le (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    let q := P.G₀.order d
    let hf : (∏ k : Fin qMax, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
      prod_ite_one_ne_zero j₀ x es hGood
    uAvg (ZMod q) (fun e₀ =>
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        ((bbsTapeRun P n d x w (Function.update es j₀ e₀) (cont (bbsType2Sig P d x w m e₀ sRaw))
          ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map (bbsType2WinE P d x w es j₀ e₀)) true
      else 0) ≤
      uAvg (ZMod q) (fun b₀ => uAvg (Fin r → ZMod q) fun bs => uAvg (ZMod q) fun bg =>
        let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
        let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
          sRaw st
        bbsRedTrueTermR P d r x env (cont res.1) res.2) +
        ((q : ℝ≥0∞)⁻¹ +
          if bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m = 0 then (1 : ℝ≥0∞) else 0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q hf
  by_cases hW : bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m = 0
  · rw [ite_eq_left hW]
    refine (uAvg_le_const (c := 1) fun e₀ => ?_).trans (le_add_self.trans le_add_self)
    split_ifs
    · exact PMF.coe_le_one _ true
    · exact zero_le
  · rw [ite_eq_right hW, add_zero]
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let W := bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m
    let goodE : Finset (ZMod q) :=
      Finset.univ.filter fun e₀ : ZMod q => x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
    let fE (e₀ : ZMod q) : ℝ≥0∞ :=
      ((bbsTapeRun P n d x w (Function.update es j₀ e₀) (cont (bbsType2Sig P d x w m e₀ sRaw))
        ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map (bbsType2WinE P d x w es j₀ e₀)) true
    let termR (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
      let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
      let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
      bbsRedTrueTermR P d r x env (cont res.1) res.2
    rw [show uAvg (ZMod q) (fun e₀ => if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
          fE e₀ else 0) = ∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * fE e₀ by
      simp only [uAvg, goodE, ZMod.card, Finset.sum_filter, mul_ite, mul_zero]]
    refine (Finset.sum_le_sum (g := fun e₀ =>
        uAvg (ZMod q) (fun b₀ => uAvg (Fin r → ZMod q) fun bs =>
          (q : ℝ≥0∞)⁻¹ * termR b₀ bs (fVal⁻¹ * W * (x + e₀)⁻¹ -
            ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i))) +
        (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) fun e₀ he => ?_).trans ?_
    · have hmem := (Finset.mem_filter.mp he).2
      have hmul := mul_le_mul_of_nonneg_left
        (bbsRed_true_type2_at_j_pt P d r n qMax x j₀ w es hGood m sRaw hW cont hcont st hlen hk
          e₀ hmem.1 hmem.2) (zero_le : (0 : ℝ≥0∞) ≤ (q : ℝ≥0∞)⁻¹)
      simpa only [mul_add, ← uAvg_const_mul] using hmul
    · rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
        (by simpa [uAvg, ZMod.card] using uAvg_const (α := ZMod q) (q : ℝ≥0∞)⁻¹))
      have hpull : ∀ (β : Type) [Fintype β] (F : ZMod q → β → ℝ≥0∞),
          (∑ e₀ ∈ goodE, uAvg β (F e₀)) = uAvg β (fun b => ∑ e₀ ∈ goodE, F e₀ b) := fun β _ F => by
        dsimp only [uAvg]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hpull]
      refine uAvg_mono fun b₀ => ?_
      rw [hpull]
      exact uAvg_mono fun bs => bbsRed_true_inj_sum_le fVal W x hf hW goodE _ (termR b₀ bs)

private theorem bbsRed_true_type2_step_at_j (hw₁ : w.w₁ ≠ 0) (extQ : Unit × List Bool)
    (m : Fin r → ZMod (P.G₀.order d)) (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    bbsType2LHS P d r n qMax x j₀ w es (OracleComp.query (Sum.inr extQ) >>= cont) st ≤
      bbsType2RHS P d r n qMax x j₀ w es hGood (OracleComp.query (Sum.inr extQ) >>= cont) st +
        bbsType2Err P d n := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let hf := prod_ite_one_ne_zero j₀ x es hGood
  let gTape (sRaw : ℕ) (e₀ : ZMod q) : ℝ≥0∞ :=
    if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
      ((bbsTapeRun P n d x w (Function.update es j₀ e₀) (cont (bbsType2Sig P d x w m e₀ sRaw))
        ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map (bbsType2WinE P d x w es j₀ e₀)) true
    else 0
  let termR (sRaw : ℕ) (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
    let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
    bbsRedTrueTermR P d r x env (cont res.1) res.2
  have hstepL : bbsType2LHS P d r n qMax x j₀ w es (OracleComp.query (Sum.inr extQ) >>= cont) st ≤
      uAvg (ZMod q) fun e₀ => ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        gTape sRaw e₀ := by
    refine uAvg_mono fun e₀ => ?_
    have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen, j₀.isLt]
    have hidx : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = j₀ :=
      Fin.ext (by simp [bbsStateProj, hlen])
    rw [bbsTapeRun_query_some P n d x w (Function.update es j₀ e₀) hm cont _ hstlen,
      hidx, Function.update_self]
    refine tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hgood : x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
    · dsimp only [gTape]
      rw [ite_eq_left hgood, bbsSignResp_of_ne P d (bbsRedKeyParams P d w) x m hgood.1]
      exact le_rfl
    · simp only [gTape, hgood, ↓reduceIte, nonpos_iff_eq_zero, Probability.PMF.map_apply_true,
        tsum_eq_zero_iff]
      intro ⟨⟨mW, sW⟩, st'⟩
      have hfalse : bbsType2WinE P d x w es j₀ e₀ ((mW, sW), st') = false := by
        dsimp only [bbsType2WinE, bbsIsType1E]
        by_cases h0 : x + e₀ = 0
        · cases sigPayloadDecoder.decode sW with
          | none => simp
          | some p => by_cases he : (p.eNat : ZMod q) = e₀ <;> simp [he, h0]
        · simp [show ¬∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ from fun h => hgood ⟨h0, h⟩]
      simp [hfalse]
  have herr : (∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
      ((q : ℝ≥0∞)⁻¹ + if bbsLinComb w.w₀ w.w₁ w.wi (sRaw : ZMod q) m = 0 then 1 else 0)) ≤
      bbsType2Err P d n := by
    have hW := bbsRed_true_W_zero_le P n d w m hw₁
    dsimp only at hW
    rw [Probability.PMF.map_apply_true] at hW
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact (add_le_add le_rfl (by simpa only [decide_eq_true_eq] using hW)).trans_eq
      (by rw [bbsType2Err, ← add_assoc, ← two_mul])
  refine (hstepL.trans (uAvg_tsum_le_sum3_add (ProbComp.eval (P.G₀.sampleExp n d)) gTape termR _ _
    (fun sRaw => bbsRed_true_type2_at_j_sRaw_le P d r n qMax x j₀ w es hGood m sRaw cont hcont st
      hlen hk) herr)).trans_eq (congrArg (· + _) (uAvg_congr fun b₀ => uAvg_congr fun bs =>
        uAvg_congr fun bg => ?_))
  have hfld := (bbsRedFiberEnv_fields P r n d x true j₀.val hf bg b₀ bs w es).1
  rw [bbsRedTrueTermR_query_inr, eval_bbsRedHandler_some P r _ extQ st hfld.hn hfld.hd m hm,
    PMF.bind_map, PMF.bind_apply]
  rfl

private theorem bbsRed_true_type2_step_lt (extQ : Unit × List Bool)
    (m : Fin r → ZMod (P.G₀.order d)) (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) (hlt : st.length < j₀.val)
    (ih : ∀ sRaw : ℕ,
      let e := es ⟨st.length, hlt.trans j₀.isLt⟩
      let st1 := (e.val, List.ofFn fun i : Fin r => (m i).val) :: st
      bbsType2LHS P d r n qMax x j₀ w es (cont (bbsType2Sig P d x w m e sRaw)) st1 ≤
        bbsType2RHS P d r n qMax x j₀ w es hGood (cont (bbsType2Sig P d x w m e sRaw)) st1 +
          bbsType2Err P d n) :
    bbsType2LHS P d r n qMax x j₀ w es (OracleComp.query (Sum.inr extQ) >>= cont) st ≤
      bbsType2RHS P d r n qMax x j₀ w es hGood (OracleComp.query (Sum.inr extQ) >>= cont) st +
        bbsType2Err P d n := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hlen : st.length < qMax := hlt.trans j₀.isLt
  have hneJ : st.length ≠ j₀.val := Nat.ne_of_lt hlt
  let e := es ⟨st.length, hlen⟩
  let st1 := (e.val, List.ofFn fun i : Fin r => (m i).val) :: st
  have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen]
  have hneIdx : (⟨st.length, hlen⟩ : Fin qMax) ≠ j₀ := fun h => hneJ (congrArg Fin.val h)
  have hL : ∀ e₀, ((bbsTapeRun P n d x w (Function.update es j₀ e₀)
      (OracleComp.query (Sum.inr extQ) >>= cont) (bbsStateProj q st)).map
      (bbsType2WinE P d x w es j₀ e₀)) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        ((bbsTapeRun P n d x w (Function.update es j₀ e₀) (cont (bbsType2Sig P d x w m e sRaw))
          (bbsStateProj q st1)).map (bbsType2WinE P d x w es j₀ e₀)) true := fun e₀ => by
    rw [bbsTapeRun_query_some P n d x w (Function.update es j₀ e₀) hm cont _ hstlen,
      show (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = ⟨st.length, hlen⟩ from
        Fin.ext (by simp [bbsStateProj]),
      Function.update_of_ne hneIdx]
    simp only [bbsSignResp_of_ne P d _ x m (hGood _ hneIdx), st1, bbsStateProj, List.map_cons,
      ZMod.natCast_zmod_val]
    rfl
  have hR : ∀ b₀ bs bg, bbsRedTrueTermR P d r x
      (bbsRedFiberEnv P r n d x true j₀.val (prod_ite_one_ne_zero j₀ x es hGood) bg b₀ bs w es)
      (OracleComp.query (Sum.inr extQ) >>= cont) st =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        bbsRedTrueTermR P d r x
          (bbsRedFiberEnv P r n d x true j₀.val (prod_ite_one_ne_zero j₀ x es hGood) bg b₀ bs w es)
          (cont (bbsType2Sig P d x w m e sRaw)) st1 := fun b₀ bs bg => by
    rw [bbsRedTrueTermR_query_inr,
      bbsRedEnv_step_nonSpecial_eval P r n d x true j₀.val _ bg b₀ bs w es extQ m hm st hlen
        (by simp [hneJ])
        (by simpa [j₀.isLt] using bbsRedEnv_true_roots x j₀ es hGood st.length hlen hneJ),
      PMF.bind_map, PMF.bind_apply]
    rfl
  dsimp only [bbsType2LHS, bbsType2RHS]
  rw [uAvg_congr hL, uAvg_congr fun b₀ => uAvg_congr fun bs => uAvg_congr (hR b₀ bs)]
  exact uAvg_tsum_le_sum3_add (ProbComp.eval (P.G₀.sampleExp n d)) _ _ _ _ ih
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

private theorem bbsRed_true_type2_j_le (hw₁ : w.w₁ ≠ 0) :
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit (List Bool × List Bool)}, prog.IsQueryBounded k →
      ∀ (st : List (ℕ × List ℕ)), st.length ≤ j₀.val → st.length + k ≤ qMax →
        ((bbsStateProj (P.G₀.order d) st).map Prod.fst).reverse =
          (List.ofFn fun i : Fin qMax => es i).take st.length →
        bbsType2LHS P d r n qMax x j₀ w es prog st ≤
          bbsType2RHS P d r n qMax x j₀ w es hGood prog st + bbsType2Err P d n
  | _, _, hQ, st, hle, hk, hinv => by
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    induction hQ generalizing st with
    | pure a k =>
      have hf (e₀ : ZMod (P.G₀.order d)) :
          bbsType2WinE P d x w es j₀ e₀ (a, bbsStateProj (P.G₀.order d) st) = false := by
        dsimp only [bbsType2WinE, bbsIsType1E]
        cases sigPayloadDecoder.decode a.2 with
        | none => simp
        | some p =>
          by_cases h2 : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
          · have hnmem : e₀ ∉ (bbsStateProj (P.G₀.order d) st).map Prod.fst := fun hm => by
              rcases (bbsTapeWord_queriedEs_iff es (bbsStateProj (P.G₀.order d) st)
                (by simpa [bbsStateProj] using hinv) e₀).mp hm with ⟨k₀, hk₀, hke⟩
              exact h2 k₀ (fun h => by
                simp only [h, bbsStateProj, List.length_map] at hk₀
                omega) hke
            by_cases h1 : (p.eNat : ZMod (P.G₀.order d)) = e₀ <;> simp [h1, hnmem]
          · simp [h2]
      simp [bbsType2LHS, bbsTapeRun, ProbOracleComp.runWith_pure, hf]
    | liftBind q cont k hq ih =>
      rcases q with u | extQ
      · simp only [Sum.elim_inl, add_zero] at hk
        dsimp only [bbsType2LHS, bbsType2RHS]
        simp only [bbsTapeRun, bbsRedTrueTermR, ProbOracleComp.runWith_eq_run_interpret,
          interp_norm, pmf_norm, PMF.map_bind, PMF.bind_apply]
        exact uAvg_tsum_le_sum3_add (ProbComp.unifOracle u) _ _ _ _
          (fun v => by
            simpa only [bbsType2LHS, bbsType2RHS, bbsTapeRun, bbsRedTrueTermR,
              ProbOracleComp.runWith_eq_run_interpret] using ih v st hle hk hinv)
          (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
      · simp only [Sum.elim_inr] at hk
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          dsimp only [bbsType2LHS, bbsType2RHS]
          simp only [bbsTapeRun_query_none P n d x w hm]
          have hR : ∀ b₀ bs bg,
              bbsRedTrueTermR P d r x
                (bbsRedFiberEnv P r n d x true j₀.val (prod_ite_one_ne_zero j₀ x es hGood)
                  bg b₀ bs w es) (OracleComp.query (Sum.inr extQ) >>= cont) st =
              bbsRedTrueTermR P d r x
                (bbsRedFiberEnv P r n d x true j₀.val (prod_ite_one_ne_zero j₀ x es hGood)
                  bg b₀ bs w es) (cont []) st := fun b₀ bs bg => by
            rw [bbsRedTrueTermR_query_inr, eval_bbsRedHandler_none P r _ extQ st
              (bbsRedFiberEnv_fields P r n d x true j₀.val _ bg b₀ bs w es).1.hd hm, PMF.pure_bind]
            rfl
          simp_rw [hR]
          exact ih [] st hle (by omega) hinv
        | some msg =>
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact bbsRed_true_type2_step_lt P d r n qMax x j₀ w es hGood extQ msg hm cont st hlt
              fun sRaw => ih _ _ hlt (by
                simp only [List.length_cons]
                omega) (by
                dsimp only [bbsStateProj] at hinv ⊢
                rw [List.map_cons, List.map_cons, List.reverse_cons, ZMod.natCast_zmod_val, hinv,
                  List.length_cons,
                  List.take_succ_eq_append_getElem (by simpa using hlt.trans j₀.isLt)]
                simp)
          · exact bbsRed_true_type2_step_at_j P d r n qMax x j₀ w es hGood hw₁ extQ msg hm cont
              hq st heq (by omega)

end Type2Step

section Type2Avg

variable (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)

private noncomputable def bbsType2Branch (x : ZMod (P.G₀.order d))
    (jStar : Fin (dyadicSize qMax)) (es : Fin qMax → ZMod (P.G₀.order d)) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype (BBSMask6 (P.G₀.order d) r)).bind fun m =>
    bbsRedRunGame P d r adversary x (bbsRedEnvOfVecs P r n d qMax x true jStar.val m es)) true

private theorem bbsRed_true_branch_fiber_eq (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    bbsType2Branch P d r n qMax adversary x (Fin.castLE (lt_dyadicSize qMax).le j₀) es =
      uAvg (BBSKeyTuple (P.G₀.order d) r) fun w =>
        bbsType2RHS P d r n qMax x j₀ w es hGood (bbsAdvAt P d n adversary x w) [] := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let hf := prod_ite_one_ne_zero j₀ x es hGood
  let eAll := (bbsRedTrue6Equiv q r).trans (bbsRedFalseFiberEquiv q r _ x hf)
  dsimp only [bbsType2Branch]
  rw [show (Fin.castLE (lt_dyadicSize qMax).le j₀).val = j₀.val from rfl,
    show ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun m =>
        bbsRedRunGame P d r adversary x (bbsRedEnvOfVecs P r n d qMax x true j₀.val m es)) =
      (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin r → ZMod q)).bind fun bs =>
            (PMF.uniformOfFintype (ZMod q)).bind fun bg =>
              let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ bs w es
              (ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (bbsAdvAt P d n adversary x w) []).map fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW)) by
    relabel_uniform ← eAll with p
    rcases p with ⟨w, b₀, bs, bg⟩
    dsimp only [eAll, Equiv.trans_apply, bbsRedTrue6Equiv, bbsRedFalseFiberEquiv, Equiv.coe_fn_mk]
    exact bbsRedRunGame_fiberEnv_eq P r n d x adversary true j₀.val hf bg b₀ bs w es
      (bbsRedEnv_true_fRoots P r n d x j₀ bg b₀ bs w es hGood)]
  simp_rw [uAvg_bind_apply]
  rfl

variable (hQ : BBSKeyQB P d r n qMax adversary)
include hQ

private theorem bbsRed_true_avg_type2_j_le (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) :
    let q := P.G₀.order d
    uAvg (Fin qMax → ZMod q) (fun es => uAvg (BBSKeyTuple q r) fun w =>
      if bbsType2Good x j₀ w es then
        ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
          (bbsType2WinE P d x w es j₀ (es j₀))) true
      else 0) ≤
      uAvg (Fin qMax → ZMod q)
        (bbsType2Branch P d r n qMax adversary x (Fin.castLE (lt_dyadicSize qMax).le j₀)) +
      bbsType2Err P d n := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  rw [show uAvg (Fin qMax → ZMod q) (fun es => uAvg (BBSKeyTuple q r) fun w =>
        if bbsType2Good x j₀ w es then
          ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
            (bbsType2WinE P d x w es j₀ (es j₀))) true else 0) =
      uAvg (Fin qMax → ZMod q) fun es => uAvg (BBSKeyTuple q r) fun w =>
        if bbsType2Good x j₀ w es then
          bbsType2LHS P d r n qMax x j₀ w es (bbsAdvAt P d n adversary x w) [] else 0 by
    rw [uAvg_comm]
    refine (uAvg_congr fun w => ?_).trans (uAvg_comm _)
    rw [uAvg_pi_update j₀]
    refine uAvg_congr fun es => ?_
    have hwinEq : ∀ e₀, bbsType2WinE P d x w (Function.update es j₀ e₀) j₀ e₀ =
        bbsType2WinE P d x w es j₀ e₀ := fun e₀ => by
      ext ⟨⟨mW, sW⟩, st⟩
      simp only [bbsType2WinE]
      congr 1
      exact decide_eq_decide.mpr (forall₂_congr fun k hk => by simp [Function.update_of_ne hk])
    have hge : ∀ e₀, bbsType2Good x j₀ w (Function.update es j₀ e₀) ↔ bbsType2Good x j₀ w es :=
      fun e₀ => and_congr_right fun _ =>
        forall₂_congr fun k hk => by simp [Function.update_of_ne hk]
    by_cases hc : bbsType2Good x j₀ w es
    · rw [ite_eq_left hc]
      refine uAvg_congr fun e₀ => ?_
      rw [ite_eq_left ((hge e₀).mpr hc)]
      simp only [Function.update_self, hwinEq, bbsStateProj, List.map_nil]
    · simp only [hc, hge, ↓reduceIte, uAvg_zero]]
  refine (uAvg_mono (g := fun es =>
      bbsType2Branch P d r n qMax adversary x (Fin.castLE (lt_dyadicSize qMax).le j₀) es +
        bbsType2Err P d n) fun es => ?_).trans_eq (by simp [q])
  by_cases hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0
  · rw [bbsRed_true_branch_fiber_eq P d r n qMax adversary x j₀ es hGood,
      ← uAvg_const (α := BBSKeyTuple q r) (bbsType2Err P d n), ← uAvg_add]
    refine uAvg_mono fun w => ?_
    by_cases hw₁ : w.w₁ ≠ 0
    · rw [ite_eq_left ⟨hw₁, hGood⟩]
      exact bbsRed_true_type2_j_le P d r n qMax x j₀ w es hGood hw₁
        (hQ x w) [] (by simp) (by simp) (by simp [bbsStateProj])
    · simp [bbsType2Good, hw₁]
  · simp [bbsType2Good, hGood]

private theorem bbsRed_true_avg_type2_inner_le (x : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    uAvg (Fin qMax → ZMod q) (fun es => uAvg (BBSKeyTuple q r) fun w =>
      ∑ j₀ : Fin qMax, if bbsType2Good x j₀ w es then
        ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
          (bbsType2WinE P d x w es j₀ (es j₀))) true else 0) ≤
      (dyadicSize qMax : ℝ≥0∞) *
        uAvg (Fin (dyadicSize qMax)) (fun jStar =>
          uAvg (Fin qMax → ZMod q) (bbsType2Branch P d r n qMax adversary x jStar)) +
      (qMax : ℝ≥0∞) * bbsType2Err P d n := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  simp_rw [uAvg_sum_comm]
  refine (Finset.sum_le_sum fun j₀ _ =>
    bbsRed_true_avg_type2_j_le P d r n qMax adversary hQ x j₀).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  let fB (jStar : Fin (dyadicSize qMax)) : ℝ≥0∞ :=
    uAvg (Fin qMax → ZMod q) (bbsType2Branch P d r n qMax adversary x jStar)
  refine ((Finset.sum_image (f := fB) (g := Fin.castLE (lt_dyadicSize qMax).le)
      fun _ _ _ _ h => Fin.castLE_injective _ h).symm.trans_le
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans_eq ?_
  dsimp only [fB, uAvg]
  rw [Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (lt_dyadicSize qMax).ne_bot)
      (ENNReal.natCast_ne_top _), one_mul]

private theorem bbsRed_true_pt_win_le (x : ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (w : BBSKeyTuple (P.G₀.order d) r) :
    ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
      (bbsWinType P d r (bbsRedKeyPK P d x w) x false)) true ≤
      (∑ j₀ : Fin qMax, if bbsType2Good x j₀ w es then
        ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
          (bbsType2WinE P d x w es j₀ (es j₀))) true else 0) +
      ((if 0 < qMax then 1 else 0 : ℕ) : ℝ≥0∞) * (if w.w₁ = 0 then (1 : ℝ≥0∞) else 0) +
      (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) +
      (if Function.Injective es then 0 else (1 : ℝ≥0∞)) := by
  by_cases hw1 : 0 < qMax ∧ w.w₁ = 0
  · simp only [hw1.1, hw1.2, ↓reduceIte, Nat.cast_one, mul_one]
    exact (PMF.coe_le_one _ true).trans (le_add_self.trans (le_self_add.trans le_self_add))
  · by_cases hbg : ∀ j : Fin qMax, x + es j ≠ 0
    · by_cases hinj : Function.Injective es
      · have hw0 : ((if 0 < qMax then 1 else 0 : ℕ) : ℝ≥0∞) *
            (if w.w₁ = 0 then (1 : ℝ≥0∞) else 0) = 0 := by
          by_cases hq : 0 < qMax <;> simp_all
        rw [hw0, ite_eq_left hbg, ite_eq_left hinj, add_zero, add_zero, add_zero]
        refine (Probability.PMF.map_true_le_sum _ Finset.univ fun ⟨⟨mW, sW⟩, st⟩ hmem hwin =>
          ?_).trans_eq (Finset.sum_congr rfl fun j₀ _ =>
            (ite_eq_left ⟨fun h0 => hw1 ⟨j₀.pos, h0⟩, fun k _ => hbg k⟩).symm)
        have hinv := runWith_bbsTapeWord_tapeInv P n d r _ x es (hQ x w) [] (by simp) rfl hmem
        simp only [bbsWinType, Bool.and_eq_true, beq_false] at hwin
        rcases hwin with ⟨hwb, hnot1⟩
        cases hdec : sigPayloadDecoder.decode sW with
        | none =>
          simp only [bbsWinBase, Bool.and_eq_true] at hwb
          obtain ⟨_, _, _, _, _, rfl, _, _⟩ :=
            bbsVectorVerify_unpack P d r (w.w₀ • P.G₀.generator d) (w.w₁ • P.G₀.generator d)
              (fun i => w.wi i • P.G₀.generator d) (x • P.G₁.generator d) mW sW hwb.2
          rw [sigPayloadDecoder.decode_enc] at hdec
          exact nomatch hdec
        | some p =>
          have hmemE : (p.eNat : ZMod (P.G₀.order d)) ∈ st.map Prod.fst :=
            ((not_or.mp (by simpa [bbsIsType1E, hdec] using hnot1)).2 |> not_not.mp)
          rcases (bbsTapeWord_queriedEs_iff es st hinv.2 _).mp hmemE with ⟨j₀, _, hjEq⟩
          refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
          simp only [bbsType2WinE, hwb, hnot1, hdec, Option.elim_some, hjEq, Bool.true_and,
            decide_true, decide_eq_true_eq]
          exact fun k hk => hjEq ▸ hinj.ne hk
      · rw [ite_eq_right hinj]
        exact (PMF.coe_le_one _ true).trans le_add_self
    · rw [ite_eq_right hbg]
      exact (PMF.coe_le_one _ true).trans (le_add_self.trans le_self_add)

/-- Type-2 (`b = true`) reduction-side bound: the Type-2 forgery mass is bounded by
`dyadicSize qMax` times the `true` branch of `bbsQsdhIdealVecBranch` plus the explicit
collision, zero-key, and `2⁻ⁿ` error terms. -/
theorem bbsRed_true_avg_type2_le :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n false) true ≤
      (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true +
        (((qMax * qMax + 3 * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
          (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  rw [bbsRed_evalType_pmf_eq P d r n qMax adversary hQ false]
  simp_rw [uAvg_bind_apply]
  refine (uAvg_mono fun x =>
    (uAvg_mono fun es => uAvg_mono fun w =>
      bbsRed_true_pt_win_le P d r n qMax adversary hQ x es w).trans (by
      simp only [uAvg_add, uAvg_const, uAvg_const_mul, bbsRed_true_w1Zero_prob_eq]
      exact add_le_add (add_le_add (add_le_add
        (bbsRed_true_avg_type2_inner_le P d r n qMax adversary hQ x) le_rfl) le_rfl)
        le_rfl)).trans ?_
  simp only [uAvg_add, uAvg_const, uAvg_const_mul]
  have hbr : uAvg (ZMod q) (fun x => uAvg (Fin (dyadicSize qMax)) fun jStar =>
        uAvg (Fin qMax → ZMod q) (bbsType2Branch P d r n qMax adversary x jStar)) =
      (bbsQsdhIdealVecBranch P r n d qMax adversary true) true := by
    unfold bbsType2Branch
    simp_rw [bbsQsdhIdealVecBranch_eq_es_bind, uAvg_bind_apply]
    rfl
  have hinjInner : uAvg (Fin qMax → ZMod q) (fun es => if Function.Injective es then 0 else 1) ≤
      ((qMax.choose 2 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    have hmeas := (uAvg_bind_apply (α := Fin qMax → ZMod q)
      (fun es => PMF.pure (decide (¬ Function.Injective es))) true).symm.trans
      (Probability.PMF.bind_pure_decide_apply_true _ (fun es => ¬ Function.Injective es))
    simpa only [PMF.pure_apply, @eq_comm Bool true, decide_eq_true_eq, ite_not, Fintype.card_fin,
      ZMod.card, div_eq_mul_inv, ← hmeas] using
      Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin qMax) (ZMod q)
  have hchoose : qMax.choose 2 + (if 0 < qMax then 1 else 0) ≤ qMax * qMax := by
    cases qMax with
    | zero => simp
    | succ k =>
      have := Nat.div_le_self ((k + 1) * k) 2
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.choose_two_right, Nat.add_sub_cancel]
      nlinarith
  rw [hbr]
  refine (add_le_add (add_le_add le_rfl (uAvg_le_const fun x => uAvg_badGood_es_le qMax x))
    hinjInner).trans (le_trans (le_of_eq (by
      simp only [bbsType2Err, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring)) (add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hchoose _)) zero_le)
        le_rfl)))

end Type2Avg

end Cslib.Crypto.BBSPlusSig.Internal
