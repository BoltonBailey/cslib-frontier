/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.Parameters
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.LeftoverHash
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Goldreich–Levin hybrid reduction and PPT inverter for `CondEPPRG`

Internal scaffolding for `CslibFrontier.Crypto.Computational.OneWay.CondEPPRG`:
bundles the saved-coin distinguisher and Goldreich–Levin parameters (`InvCfg`), constructs the
uniform strict PPT inverter (`InvCfg.condInverter`, `InvCfg.isPPT_condInverter`), and proves the
finite-length conditional PRG distinguishing bound (`InvCfg.dist_condSeedSet_uniform_le`) via the
fiber Goldreich–Levin hybrid reduction
([Liu and Pass, Appendix A, pp. 22–23 of arXiv:2009.11514v1][LiuPass2020]).
-/

public section

namespace Cslib.Crypto.CondEPPRGInternal

open Probability Probability.PMF BitString Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Crypto.CondEPPRGInternal.GenCfg

/-! ### Inverter configuration and PPT word reduction -/

/-- Generator configuration extended with a seeded distinguisher evaluator, coin budget parameters
`(cEval, dEval)`, and Goldreich–Levin list-decoding degree `deg`. -/
structure InvCfg extends GenCfg where
  /-- Total seeded deterministic evaluator realizing the PRG distinguisher. -/
  evaluate : (ℕ × List Bool) → List Bool → Bool
  /-- Constant factor in the distinguisher coin budget. -/
  cEval : ℕ
  /-- Polynomial degree in the distinguisher coin budget. -/
  dEval : ℕ
  /-- Goldreich–Levin precision degree. -/
  deg : ℕ

private def spliceMatrixWord (k idx : ℕ) (h2 query : List Bool) : List Bool :=
  h2.take (idx * k) ++ query ++ h2.drop ((idx + 1) * k)

private def wordChallenge (k m1 idx : ℕ)
    (pad h1 image h2 digest rWord zTail query : List Bool) : List Bool :=
  pad ++ h1 ++ LinearHash.wordHash m1 h1 image ++
    spliceMatrixWord k idx h2 query ++ digest ++ rWord ++ zTail

private def wordStepPredictor (evaluate : (ℕ × List Bool) → List Bool → Bool) (n k m1 idx : ℕ)
    (pad h1 image h2 digest rWord polWord zTail coins query : List Bool) : Bool :=
  let rBit := rWord.headD false
  (if evaluate (n, wordChallenge k m1 idx pad h1 image h2 digest rWord zTail query) coins then
    rBit else !rBit) ^^ polWord.headD false

namespace InvCfg

variable (ic : InvCfg)

private def coinBudget (n : ℕ) : ℕ :=
  ic.cEval * (3 * n + ic.γ * Nat.log 2 n + 2) ^ ic.dEval

private def hitsFiber {k : ℕ} (x₀ : BitString k) (w : List Bool) : Bool :=
  decide (ic.g w = List.ofFn (ic.fn k x₀))

private noncomputable def hitProb {k : ℕ} (x₀ : BitString k) (p : ProbComp (List Bool)) : ℝ :=
  (((ProbComp.eval p).map (ic.hitsFiber x₀)) true).toReal

private noncomputable def evalWith (n : ℕ) (P : PMF (List Bool)) : PMF Bool :=
  P.bind fun y => (BitString.uniformList (ic.coinBudget n)).map (ic.evaluate (n, y))

private noncomputable def stepAuxInverter (k rVal nOffset j : ℕ) (image : List Bool) :
    ProbComp (List Bool) := do
  let n := ic.coreSeedLen k + nOffset
  let pad ← BitString.sampleList nOffset
  let h1 ← BitString.sampleList (k * ic.imgLen k)
  let polWord ← BitString.sampleList 1
  let rWord ← BitString.sampleList 1
  let zTail ← BitString.sampleList (ic.mActual k n - (j + 1))
  let coins ← BitString.sampleList (ic.coinBudget n)
  let h2 ← BitString.sampleList (ic.h2Rows k * k)
  let digest ← BitString.sampleList (ic.l2Val k rVal + j)
  let masks ← BitString.sampleList
    (GoldreichLevin.maskCount k (GoldreichLevin.precision ic.deg k) * k)
  return GoldreichLevin.wordDecode ic.g
    (wordStepPredictor ic.evaluate n k (ic.l1Val k rVal) (ic.l2Val k rVal + j)
      pad h1 image h2 digest rWord polWord zTail coins)
    ic.deg k image masks

/-- Uniform PPT inverter reducing conditional PRG distinguishing to inverting `ic.g`. -/
noncomputable def condInverter : Inverter := fun k image => do
  let rVal ← ProbComp.sampleDyadicIndex (k + 1)
  let nOffset ← ProbComp.sampleDyadicIndex (ic.coreSeedLen (k + 1))
  let j ← ProbComp.sampleDyadicIndex (ic.mActual k (ic.coreSeedLen k + nOffset))
  ic.stepAuxInverter k rVal nOffset j image

/-- `ic.condInverter` is uniformly strict PPT whenever `ic.g`, `ic.imgLen`, and `ic.evaluate`
are computable in polynomial time. -/
theorem isPPT_condInverter
    (hg : ComputableInPolyTime ic.g encBits encBits)
    (himgLen : ComputableInPolyTime ic.imgLen encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => ic.evaluate p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool) :
    IsPPT encBits ic.condInverter := by
  realize_ppt [condInverter, stepAuxInverter, wordStepPredictor, wordChallenge,
    spliceMatrixWord, coinBudget, GenCfg.coreSeedLen, GenCfg.h2Rows, GenCfg.mMax, regWidth,
    GenCfg.mActual, GenCfg.l1Val, GenCfg.l2Val]

/-! ### Typed predictor, matrix splicing, and single-step fiber inequality -/

private def stepPredictor (n k rVal j : ℕ) (pad h1 rWord polWord zTail coins : List Bool)
    (image : BitString (ic.imgLen k)) (rows : Fin (ic.h2Rows k) → BitString k)
    (digest : BitString (ic.l2Val k rVal + j)) (query : BitString k) : Bool :=
  wordStepPredictor ic.evaluate n k (ic.l1Val k rVal) (ic.l2Val k rVal + j)
    pad h1 (List.ofFn image) (List.ofFn ((blocksEquiv (m := ic.h2Rows k) (k := k)).symm rows))
    (List.ofFn digest) rWord polWord zTail coins (List.ofFn query)

private theorem spliceMatrixWord_eq_ofFn_update {m k : ℕ} (rows : Fin m → BitString k)
    (idx : Fin m) (query : BitString k) :
    spliceMatrixWord k idx.val (List.ofFn ((blocksEquiv (m := m) (k := k)).symm rows))
        (List.ofFn query) =
      List.ofFn ((blocksEquiv (m := m) (k := k)).symm (Function.update rows idx query)) := by
  have hbound : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
  have hstep : (idx.val + 1) * k = idx.val * k + k := Nat.succ_mul _ _
  have hlen : (spliceMatrixWord k idx.val (List.ofFn ((blocksEquiv (m := m) (k := k)).symm rows))
      (List.ofFn query)).length = m * k := by
    simp only [spliceMatrixWord, List.length_append, List.length_take, List.length_drop,
      List.length_ofFn]
    omega
  refine List.ext_getElem (hlen.trans List.length_ofFn.symm) fun i h1 h2 => ?_
  have hi : i < m * k := by simpa only [List.length_ofFn] using h2
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hi
  unfold spliceMatrixWord at h1 ⊢
  simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    List.length_append, List.length_take, List.length_ofFn, blocksEquiv_symm_apply,
    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
    Nat.min_eq_left (by omega : idx.val * k ≤ m * k)]
  split_ifs with hlt1 hlt2
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.div_lt_of_lt_mul (by rwa [mul_comm])).ne)]
  · have hdiv : i / k = idx.val := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : i - idx.val * k = i % k := by
      have := Nat.div_add_mod i k
      rw [hdiv, mul_comm] at this
      omega
    rw [show (⟨i / k, _⟩ : Fin m) = idx from Fin.ext hdiv, Function.update_self]
    exact congrArg query (Fin.ext hmod)
  · have hsum : (idx.val + 1) * k + (i - (idx.val * k + k)) = i := by omega
    rw [Function.update_of_ne (Fin.ne_of_val_ne
      (Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hk).mpr (by
        rw [Nat.succ_eq_add_one]
        omega))).ne')]
    congr 1 <;> exact Fin.ext (by simp [hsum])

private theorem sum_bool_agreement_eq {k : ℕ} (evalBit : BitString k → Bool → Bool)
    (x : BitString k) :
    (∑ rBit : Bool, (PMF.uniformOfFintype Bool rBit).toReal *
      (2 * GoldreichLevin.agreement (fun q => if evalBit q rBit then rBit else !rBit) x - 1)) =
    2 * ((((PMF.uniformOfFintype (BitString k)).map (fun q => evalBit q (x ⬝ᵥ q))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun q =>
          (PMF.uniformOfFintype Bool).map (evalBit q)) true).toReal) := by
  have hsum :
      ∑ rBit : Bool, (PMF.uniformOfFintype Bool rBit).toReal *
        GoldreichLevin.agreement (fun q => if evalBit q rBit then rBit else !rBit) x =
      1 / 2 + (((PMF.uniformOfFintype (BitString k)).map
          (fun q => evalBit q (x ⬝ᵥ q))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun q =>
          (PMF.uniformOfFintype Bool).map (evalBit q)) true).toReal := by
    refine Eq.symm <| (PRG.toReal_bind_guessOfDistinguisher (PMF.uniformOfFintype (BitString k))
      (fun q => x ⬝ᵥ q) (fun q b => PMF.pure (evalBit q b))).symm.trans ?_
    simp only [pmf_norm, GoldreichLevin.agreement_eq_probability, PRG.guessOfDistinguisher,
      PMF.map, beq_eq_decide]
    rw [PMF.bind_comm, PMF.bind_apply_toReal]
  simp_rw [mul_sub, mul_one, mul_left_comm _ (2 : ℝ)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal, hsum]
  ring

private theorem sum_mul_sum_mul_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (f : α → β → γ → ℝ) :
    (∑ a, wa a * ∑ b, wb b * ∑ c, wc c * f a b c) =
    ∑ c, wc c * ∑ a, wa a * ∑ b, wb b * f a b c := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def fiberErr (deg k m2 fibCard : ℕ) : ℝ :=
  1 / (GoldreichLevin.precision deg k : ℝ) +
    if m2 = 0 then 0 else 2 * Real.sqrt ((2 : ℝ) ^ m2 / fibCard)

private def hybridWord {k : ℕ} (rVal j : ℕ) (hlen : ic.l2Val k rVal + j ≤ ic.h2Rows k)
    (pad h1 : List Bool) (y : BitString (ic.imgLen k))
    (rows : Fin (ic.h2Rows k) → BitString k) (x : BitString k) (tail : List Bool) : List Bool :=
  pad ++ h1 ++ LinearHash.wordHash (ic.l1Val k rVal) h1 (List.ofFn y) ++
    List.ofFn ((blocksEquiv (m := ic.h2Rows k) (k := k)).symm rows) ++
    List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x) ++ tail

private theorem hybridWord_succ {k : ℕ} (rVal j : ℕ)
    (hidx_lt : ic.l2Val k rVal + j < ic.h2Rows k) (pad h1 : List Bool)
    (y : BitString (ic.imgLen k)) (rows : Fin (ic.h2Rows k) → BitString k)
    (x : BitString k) (tail : List Bool) :
    ic.hybridWord rVal (j + 1) (Nat.succ_le_of_lt hidx_lt) pad h1 y rows x tail =
      ic.hybridWord rVal j hidx_lt.le pad h1 y rows x
        ((x ⬝ᵥ rows ⟨ic.l2Val k rVal + j, hidx_lt⟩) :: tail) := by
  have hhash : List.ofFn (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt hidx_lt)) x) =
      List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hidx_lt.le) x) ++
        [x ⬝ᵥ rows ⟨ic.l2Val k rVal + j, hidx_lt⟩] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    simp only [LinearHash.hash, Function.comp_apply, dotProduct_comm]
    rfl
  simp only [hybridWord, hhash, List.append_assoc, List.singleton_append]

private noncomputable def stepGuessHit {k : ℕ} (x₀ : BitString k)
    (n rVal j : ℕ) (pad h1 zTail coins : List Bool) (rBit pol : Bool) : PMF Bool :=
  (Pseudoentropy.guessInverter (ic.fn k)
    (ic.stepPredictor n k rVal j pad h1 [rBit] [pol] zTail coins (ic.fn k x₀))
    (PMF.uniformOfFintype (Fin (ic.h2Rows k) → BitString k))
    (GoldreichLevin.precision ic.deg k) (ic.fn k x₀)).map (fun z => ic.fn k z == ic.fn k x₀)

private noncomputable def fiberStepDist {k : ℕ} (x₀ : BitString k) (pol : Bool)
    (n rVal j : ℕ) (pad h1 zTail coins : List Bool)
    (hidx_lt : ic.l2Val k rVal + j < ic.h2Rows k) (real : Bool) : PMF Bool :=
  haveI : Nonempty {x : BitString k // ic.fn k x = ic.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  (PMF.uniformOfFintype (Fin (ic.h2Rows k) → BitString k)).bind fun rows =>
    (PMF.uniformOfFintype {x : BitString k // ic.fn k x = ic.fn k x₀}).bind fun x =>
      let body b :=
        (ic.evaluate (n, ic.hybridWord rVal j hidx_lt.le pad h1 (ic.fn k x₀) rows x.val
          (b :: zTail)) coins) ^^ pol
      if real then PMF.pure (body (x.val ⬝ᵥ rows ⟨ic.l2Val k rVal + j, hidx_lt⟩))
      else (PMF.uniformOfFintype Bool).map body

private theorem fiber_step_diff_le {k : ℕ} (x₀ : BitString k) (pol : Bool)
    (n rVal j : ℕ) (pad h1 zTail coins : List Bool)
    (hidx_lt : ic.l2Val k rVal + j < ic.h2Rows k) :
    2 * ((ic.fiberStepDist x₀ pol n rVal j pad h1 zTail coins hidx_lt true true).toReal -
          (ic.fiberStepDist x₀ pol n rVal j pad h1 zTail coins hidx_lt false true).toReal) ≤
      fiberErr ic.deg k (ic.l2Val k rVal) (Nat.card {x : BitString k // ic.fn k x = ic.fn k x₀}) +
      2 ^ (j + 1) *
        ∑ rBit : Bool, (PMF.uniformOfFintype Bool rBit).toReal *
          (ic.stepGuessHit x₀ n rVal j pad h1 zTail coins rBit pol true).toReal := by
  have : Nonempty {x : BitString k // ic.fn k x = ic.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  let hlen : ic.l2Val k rVal + j ≤ ic.h2Rows k := hidx_lt.le
  let idx : Fin (ic.h2Rows k) := ⟨ic.l2Val k rVal + j, hidx_lt⟩
  let evalBit (rows : Fin (ic.h2Rows k) → BitString k) (x query : BitString k) (b : Bool) : Bool :=
    (ic.evaluate (n, wordChallenge k (ic.l1Val k rVal) (ic.l2Val k rVal + j) pad h1
      (List.ofFn (ic.fn k x₀)) (List.ofFn ((blocksEquiv (m := ic.h2Rows k) (k := k)).symm rows))
      (List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x)) [b] zTail
      (List.ofFn query)) coins) ^^ pol
  have hdist (real : Bool) : ic.fiberStepDist x₀ pol n rVal j pad h1 zTail coins hidx_lt real =
      (PMF.uniformOfFintype (Fin (ic.h2Rows k) → BitString k)).bind fun rows =>
        (PMF.uniformOfFintype {x : BitString k // ic.fn k x = ic.fn k x₀}).bind fun x =>
          (PMF.uniformOfFintype (BitString k)).bind fun query =>
            if real then PMF.pure (evalBit rows x.val query (x.val ⬝ᵥ query))
            else (PMF.uniformOfFintype Bool).map (evalBit rows x.val query) := by
    dsimp only [fiberStepDist]
    rw [PMF.bind_uniformOfFintype_update idx]
    pmf_swap with rows x query
    simp only [hybridWord, wordChallenge, ← spliceMatrixWord_eq_ofFn_update rows idx query,
      show Function.update rows idx query ∘ Fin.castLE hlen = rows ∘ Fin.castLE hlen from
        funext fun i => Function.update_of_ne (Fin.ne_of_val_ne i.isLt.ne) _ _,
      show Function.update rows idx query ⟨ic.l2Val k rVal + j, hidx_lt⟩ = query from
        Function.update_self idx query rows,
      List.append_assoc, List.singleton_append, evalBit]
    rfl
  have hpred_eq (rBit : Bool) (rows : Fin (ic.h2Rows k) → BitString k) (x : BitString k) :
      (fun query => if evalBit rows x query rBit then rBit else !rBit) =
      ic.stepPredictor n k rVal j pad h1 [rBit] [pol] zTail coins (ic.fn k x₀)
        rows (LinearHash.hash (rows ∘ Fin.castLE hlen) x) :=
    funext fun query => by
      simp only [stepPredictor, wordStepPredictor, evalBit, List.headD_cons]
      exact (show ∀ ev, (if (ev ^^ pol) then rBit else !rBit) =
        ((if ev then rBit else !rBit) ^^ pol) from
        fun ev => by cases ev <;> cases rBit <;> cases pol <;> rfl) _
  rw [hdist true, hdist false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (PMF.sum_le_affine (PMF.uniformOfFintype Bool) fun rBit =>
    Pseudoentropy.matrix_fiber_correlation_le (ic.fn k) (ic.fn k x₀) hlen
      (ic.stepPredictor n k rVal j pad h1 [rBit] [pol] zTail coins (ic.fn k x₀))
      (GoldreichLevin.precision ic.deg k) (GoldreichLevin.precision_pos ic.deg k))
  refine (Finset.sum_congr rfl fun rows _ => ?_).trans (sum_mul_sum_mul_sum_comm _ _ _ _)
  rw [PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← mul_sub, ← Finset.sum_sub_distrib,
    mul_left_comm, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_sub, mul_left_comm,
    show ((PMF.uniformOfFintype (BitString k)).bind fun q =>
      PMF.pure (evalBit rows x.val q (x.val ⬝ᵥ q))) =
      (PMF.uniformOfFintype (BitString k)).map (fun q => evalBit rows x.val q (x.val ⬝ᵥ q))
      from rfl,
    ← sum_bool_agreement_eq (evalBit rows x.val) x.val]
  simp_rw [hpred_eq _ rows x.val]

/-! ### Multi-step hybrid telescope and bucket averaging -/

private abbrev HybridAux (k n j : ℕ) :=
  BitString (n - ic.coreSeedLen k) × BitString (k * ic.imgLen k) ×
    BitString (ic.mActual k n - (j + 1)) × BitString (ic.coinBudget n)

private noncomputable def fiberHybridAcceptDist {k : ℕ} (x₀ : BitString k) (pol : Bool)
    (n rVal j : ℕ) (hlen : ic.l2Val k rVal + j ≤ ic.h2Rows k) : PMF Bool :=
  haveI : Nonempty {x : BitString k // ic.fn k x = ic.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  do
    let pad ← BitString.uniformList (n - ic.coreSeedLen k)
    let h1 ← BitString.uniformList (k * ic.imgLen k)
    let zTail ← BitString.uniformList (ic.mActual k n - j)
    let coins ← BitString.uniformList (ic.coinBudget n)
    let rows ← PMF.uniformOfFintype (Fin (ic.h2Rows k) → BitString k)
    (PMF.uniformOfFintype {x : BitString k // ic.fn k x = ic.fn k x₀}).map fun x =>
      (ic.evaluate (n, ic.hybridWord rVal j hlen pad h1 (ic.fn k x₀) rows x.val zTail) coins) ^^ pol

private theorem eval_stepAuxInverter_map_eq {k n : ℕ}
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (x₀ : BitString k) (rVal j : ℕ) (hfits : ic.coreSeedLen k ≤ n) :
    (ProbComp.eval (ic.stepAuxInverter k rVal (n - ic.coreSeedLen k) j
        (List.ofFn (ic.fn k x₀)))).map (ic.hitsFiber x₀) =
      (PMF.uniformOfFintype (ic.HybridAux k n j)).bind fun (pad, h1, zTail, coins) =>
        (PMF.uniformOfFintype Bool).bind fun p =>
          (PMF.uniformOfFintype Bool).bind fun rBit =>
            ic.stepGuessHit x₀ n rVal j
              (List.ofFn pad) (List.ofFn h1) (List.ofFn zTail) (List.ofFn coins) rBit p := by
  have h1 : BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
    simp only [pmf_norm]
    rfl
  have hmatrix : uniformList (ic.h2Rows k * k) =
      (PMF.uniformOfFintype (Fin (ic.h2Rows k) → BitString k)).map
        fun rows => List.ofFn ((blocksEquiv (m := ic.h2Rows k) (k := k)).symm rows) := by
    rw [uniformList]
    relabel_uniform (blocksEquiv (m := ic.h2Rows k) (k := k)).symm
  have hdecode (pred : List Bool → Bool) :
      ((uniformList (GoldreichLevin.maskCount k (GoldreichLevin.precision ic.deg k) * k)).bind
        fun masks => PMF.pure (GoldreichLevin.wordDecode ic.g pred ic.deg k
          (List.ofFn (ic.fn k x₀)) masks)) =
      (GoldreichLevin.invertFixed (ic.fn k) (fun query => pred (List.ofFn query))
        (GoldreichLevin.maskCount k (GoldreichLevin.precision ic.deg k)) (ic.fn k x₀)).map
          List.ofFn := by
    change (uniformList _).map _ = _
    rw [GoldreichLevin.uniform_wordDecode,
      show (fun b => ic.g (List.ofFn b)) = List.ofFn ∘ ic.fn k from
        funext fun b => (ic.fn_ofFn himgLen b).symm,
      GoldreichLevin.invertFixed_comp_injective _ List.ofFn fun _ _ h => List.ofFn_inj.mp h]
  simp only [stepAuxInverter, Nat.add_sub_of_le hfits, HybridAux, ← PMF.uniformOfFintype_prod,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, h1]
  simp_rw [hdecode, hmatrix]
  simp only [BitString.uniformList, pmf_norm, stepGuessHit, Pseudoentropy.guessInverter]
  pmf_swap with pad h1 zTail coins p rBit rows digest
  refine congrArg (fun q => PMF.map q _) (funext fun z => ?_)
  simp only [hitsFiber, ← ic.fn_ofFn himgLen z, List.ofFn_inj, beq_eq_decide]

private theorem two_mul_bind_sub_toReal_le {α : Type*} [Fintype α]
    (μ : PMF α) (p₁ p₂ : α → PMF Bool) (C W : ℝ) (G : α → ℝ)
    (hpoint : ∀ a, μ a ≠ 0 → 2 * ((p₁ a true).toReal - (p₂ a true).toReal) ≤ C + W * G a) :
    2 * (((μ.bind p₁) true).toReal - ((μ.bind p₂) true).toReal) ≤
      C + W * ∑ a : α, (μ a).toReal * G a := by
  simp only [PMF.bind_apply_toReal, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub,
    mul_left_comm (2 : ℝ)]
  rw [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (PMF.sum_affine μ C W G)
  by_cases ha : μ a = 0
  · simp only [ha, ENNReal.toReal_zero, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hpoint a ha) ENNReal.toReal_nonneg

private theorem fiberHybrid_step_le {k n : ℕ}
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (x₀ : BitString k) (pol : Bool) (rVal j : ℕ) (hfits : ic.coreSeedLen k ≤ n)
    (hj : j < ic.mActual k n) (hidx_lt : ic.l2Val k rVal + j < ic.h2Rows k) :
    2 * ((ic.fiberHybridAcceptDist x₀ pol n rVal (j + 1) (Nat.succ_le_of_lt hidx_lt) true).toReal -
        (ic.fiberHybridAcceptDist x₀ pol n rVal j hidx_lt.le true).toReal) ≤
      fiberErr ic.deg k (ic.l2Val k rVal) (Nat.card {x : BitString k // ic.fn k x = ic.fn k x₀}) +
      2 ^ (j + 2) * ic.hitProb x₀
        (ic.stepAuxInverter k rVal (n - ic.coreSeedLen k) j (List.ofFn (ic.fn k x₀))) := by
  let stepD (real : Bool) : ic.HybridAux k n j → PMF Bool
    | (pad, h1, zTail, coins) => ic.fiberStepDist x₀ pol n rVal j
        (List.ofFn pad) (List.ofFn h1) (List.ofFn zTail) (List.ofFn coins) hidx_lt real
  let invHit : ic.HybridAux k n j → Bool → ℝ
    | (pad, h1, zTail, coins), p =>
      ∑ rBit : Bool, (PMF.uniformOfFintype Bool rBit).toReal *
        (ic.stepGuessHit x₀ n rVal j
          (List.ofFn pad) (List.ofFn h1) (List.ofFn zTail) (List.ofFn coins) rBit p true).toReal
  have hsucc_eq : ic.fiberHybridAcceptDist x₀ pol n rVal (j + 1) (Nat.succ_le_of_lt hidx_lt) =
      (PMF.uniformOfFintype (ic.HybridAux k n j)).bind (stepD true) := by
    simp only [HybridAux, ← PMF.uniformOfFintype_prod, pmf_norm, fiberHybridAcceptDist, stepD,
      fiberStepDist, ↓reduceIte, BitString.uniformList]
    pmf_swap with pad h1 zTail coins rows x
    rw [ic.hybridWord_succ]
  have hcurr_eq : ic.fiberHybridAcceptDist x₀ pol n rVal j hidx_lt.le =
      (PMF.uniformOfFintype (ic.HybridAux k n j)).bind (stepD false) := by
    unfold fiberHybridAcceptDist
    rw [show ic.mActual k n - j = (ic.mActual k n - (j + 1)) + 1 by omega,
      BitString.uniformList_succ]
    simp only [HybridAux, ← PMF.uniformOfFintype_prod, pmf_norm, stepD, fiberStepDist,
      Bool.false_eq_true, ↓reduceIte, BitString.uniformList]
    pmf_swap with pad h1 zTail coins rows x b
    rfl
  rw [hsucc_eq, hcurr_eq]
  refine (two_mul_bind_sub_toReal_le (PMF.uniformOfFintype (ic.HybridAux k n j))
    (stepD true) (stepD false)
    (fiberErr ic.deg k (ic.l2Val k rVal) (Nat.card {x : BitString k // ic.fn k x = ic.fn k x₀}))
    ((2 : ℝ) ^ (j + 2))
    (fun a => ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * invHit a p)
    fun ⟨pad, h1, zTail, coins⟩ _ => ?_).trans_eq ?_
  · refine (ic.fiber_step_diff_le x₀ pol n rVal j
      (List.ofFn pad) (List.ofFn h1) (List.ofFn zTail) (List.ofFn coins) hidx_lt).trans
      (add_le_add le_rfl ?_)
    have hnn (p : Bool) : 0 ≤ invHit (pad, h1, zTail, coins) p :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [show (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change invHit (pad, h1, zTail, coins) pol ≤ _
    simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    cases pol <;> linarith [hnn true, hnn false]
  · rw [hitProb, ic.eval_stepAuxInverter_map_eq himgLen x₀ rVal j hfits]
    simp only [invHit, PMF.bind_apply_toReal]

private theorem sum_hitProb_le_dyadic {k : ℕ} (x₀ : BitString k) (bound : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (dyadicSize bound)) (P : ℕ → ProbComp (List Bool)) :
    ∑ j ∈ s, ic.hitProb x₀ (P j) ≤
      (dyadicSize bound : ℝ) * ic.hitProb x₀ (ProbComp.sampleDyadicIndex bound >>= P) := by
  have hpos : (0 : ℝ) < dyadicSize bound := Nat.cast_pos.mpr (dyadicSize_pos bound)
  simp only [hitProb, pmf_norm, ProbComp.eval_sampleDyadicIndex, PMF.bind_apply_toReal,
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [Fin.sum_univ_eq_sum_range fun j =>
    (((ProbComp.eval (P j)).map (ic.hitsFiber x₀)) true).toReal]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ENNReal.toReal_nonneg

private theorem hitProb_le_dyadic {k : ℕ} (x₀ : BitString k) (bound i : ℕ) (hi : i ≤ bound)
    (P : ℕ → ProbComp (List Bool)) :
    ic.hitProb x₀ (P i) ≤
      (dyadicSize bound : ℝ) * ic.hitProb x₀ (ProbComp.sampleDyadicIndex bound >>= P) := by
  simpa only [Finset.sum_singleton] using ic.sum_hitProb_le_dyadic x₀ bound {i}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (lt_of_le_of_lt hi (lt_dyadicSize _)))) P

private theorem fiberHybrid_total_le {k n : ℕ}
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (x₀ : BitString k) (pol : Bool) (rVal : ℕ)
    (hr_le : rVal ≤ k + 1) (hfits : ic.coreSeedLen k ≤ n) (hlt_next : n < ic.coreSeedLen (k + 1))
    (hm_le : ic.l2Val k rVal + ic.mActual k n ≤ ic.h2Rows k) :
    let m := ic.mActual k n
    2 * ((ic.fiberHybridAcceptDist x₀ pol n rVal m hm_le true).toReal -
        (ic.fiberHybridAcceptDist x₀ pol n rVal 0 (by omega) true).toReal) ≤
      (m : ℝ) * fiberErr ic.deg k (ic.l2Val k rVal)
        (Nat.card {x : BitString k // ic.fn k x = ic.fn k x₀}) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ic.coreSeedLen (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) *
        ic.hitProb x₀ (ic.condInverter k (List.ofFn (ic.fn k x₀))) := by
  intro m
  let F (j : ℕ) : ℝ := if hj : ic.l2Val k rVal + j ≤ ic.h2Rows k then
    (ic.fiberHybridAcceptDist x₀ pol n rVal j hj true).toReal else 0
  let C : ℝ := fiberErr ic.deg k (ic.l2Val k rVal)
    (Nat.card {x : BitString k // ic.fn k x = ic.fn k x₀})
  have hsum_step : 2 * (F m - F 0) ≤ (m : ℝ) * C + (2 : ℝ) ^ (m + 1) *
      ∑ j ∈ Finset.range m, ic.hitProb x₀
        (ic.stepAuxInverter k rVal (n - ic.coreSeedLen k) j (List.ofFn (ic.fn k x₀))) := by
    rw [← Finset.sum_range_sub, Finset.mul_sum, Finset.mul_sum,
      show (m : ℝ) * C = ∑ _j ∈ Finset.range m, C by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hidx_lt : ic.l2Val k rVal + j < ic.h2Rows k := by omega
    rw [show F (j + 1) = _ from dite_eq_left (Nat.succ_le_of_lt hidx_lt),
      show F j = _ from dite_eq_left hidx_lt.le]
    refine (ic.fiberHybrid_step_le himgLen x₀ pol rVal j hfits hj_lt hidx_lt).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) ENNReal.toReal_nonneg))
  let runOff rV nOff := ProbComp.sampleDyadicIndex (ic.mActual k (ic.coreSeedLen k + nOff)) >>=
    fun j => ic.stepAuxInverter k rV nOff j (List.ofFn (ic.fn k x₀))
  let runR rV := ProbComp.sampleDyadicIndex (ic.coreSeedLen (k + 1)) >>= runOff rV
  have h1a : ∑ j ∈ Finset.range m, ic.hitProb x₀
      (ic.stepAuxInverter k rVal (n - ic.coreSeedLen k) j (List.ofFn (ic.fn k x₀))) ≤
      (dyadicSize m : ℝ) * ic.hitProb x₀ (runOff rVal (n - ic.coreSeedLen k)) := by
    simpa only [runOff, m, Nat.add_sub_of_le hfits] using
      ic.sum_hitProb_le_dyadic x₀ m (Finset.range m) (Finset.range_mono (lt_dyadicSize m).le) _
  have h1 := h1a.trans <| mul_le_mul_of_nonneg_left
    ((ic.hitProb_le_dyadic x₀ (ic.coreSeedLen (k + 1)) (n - ic.coreSeedLen k) (by omega)
        (runOff rVal)).trans
      (mul_le_mul_of_nonneg_left
        (ic.hitProb_le_dyadic x₀ (k + 1) rVal hr_le runR) (by positivity)))
    (by positivity)
  rw [show F m = _ from dite_eq_left hm_le, show F 0 = _ from dite_eq_left (by omega)] at hsum_step
  refine hsum_step.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
    change _ = _ * ic.hitProb x₀ (ProbComp.sampleDyadicIndex (k + 1) >>= runR)
    ring)

private theorem bucketHybrid_total_le {k n : ℕ}
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (r : Fin (k + 1)) (hS : (ic.bucket r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (ic.bucket r).card)
    (pol : Bool) (hfits : ic.coreSeedLen k ≤ n)
    (hgap : r.val + ic.d * Nat.log 2 k ≤ k) (hlt_next : n < ic.coreSeedLen (k + 1))
    (hm_le : ic.l2Val k r.val + ic.mActual k n ≤ ic.h2Rows k) :
    let m := ic.mActual k n
    let side := PMF.uniformOfFinset (ic.bucket r) hS
    2 * (((side.bind fun x₀ => ic.fiberHybridAcceptDist x₀ pol n r.val m hm_le) true).toReal -
        ((side.bind fun x₀ => ic.fiberHybridAcceptDist x₀ pol n r.val 0 (by omega)) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision ic.deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ic.coreSeedLen (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval (inversionGame ic.g ic.condInverter k)) : ℝ) := by
  intro m side
  let invX (x₀ : BitString k) : ℝ := ic.hitProb x₀ (ic.condInverter k (List.ofFn (ic.fn k x₀)))
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize (ic.coreSeedLen (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ)
  refine (two_mul_bind_sub_toReal_le side
    (fun x₀ => ic.fiberHybridAcceptDist x₀ pol n r.val m hm_le)
    (fun x₀ => ic.fiberHybridAcceptDist x₀ pol n r.val 0 (by omega))
    ((m : ℝ) * (1 / (GoldreichLevin.precision ic.deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k)))) W invX fun x₀ ha => ?_).trans ?_
  · have hx₀ := (PMF.mem_support_uniformOfFinset_iff hS x₀).mp ha
    refine (ic.fiberHybrid_total_le himgLen x₀ pol r.val r.isLt.le hfits hlt_next hm_le).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (ic.sqrt_l2Val_fiber_le (by norm_num) hgap
          (by exact_mod_cast (card_fiber_of_mem_regularityBucket (ic.fn k) r hx₀).1)))
        (Nat.cast_nonneg _)) le_rfl)
  · refine add_le_add le_rfl ?_
    have hsucc : (Game.succProbability (ProbComp.eval (inversionGame ic.g ic.condInverter k)) : ℝ) =
        ∑ x₀ : BitString k, (PMF.uniformOfFintype (BitString k) x₀).toReal * invX x₀ := by
      rw [Game.coe_succProbability]
      simp only [pmf_norm, inversionGame, inversionExperiment, BitString.eval_sampleList,
        BitString.uniformList, PMF.bind_apply_toReal, beq_eq_decide, invX, hitProb]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      simp only [PMF.map, Function.comp_def, hitsFiber, ic.fn_ofFn himgLen x₀]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    simpa only [W, mul_assoc, hsucc] using mul_le_mul_of_nonneg_left
      (sum_uniformOfFinset_le_mul_uniformOfFintype hS
        (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hdense) invX
        fun _ => ENNReal.toReal_nonneg) (by positivity : 0 ≤ W)

/-! ### Hybrid endpoint identifications and combined distinguishing bound -/

private theorem bind_fiberHybridAcceptDist_eq {k : ℕ}
    (r : Fin (k + 1)) (hS : (ic.bucket r).Nonempty) (pol : Bool)
    (n j : ℕ) (hlen : ic.l2Val k r.val + j ≤ ic.h2Rows k) :
    ((PMF.uniformOfFinset (ic.bucket r) hS).bind fun x₀ =>
      ic.fiberHybridAcceptDist x₀ pol n r.val j hlen) = (do
      let x ← PMF.uniformOfFinset (ic.bucket r) hS
      let pad ← BitString.uniformList (n - ic.coreSeedLen k)
      let h1 ← BitString.uniformList (k * ic.imgLen k)
      let zTail ← BitString.uniformList (ic.mActual k n - j)
      let coins ← BitString.uniformList (ic.coinBudget n)
      (PMF.uniformOfFintype (BitString (ic.h2Rows k * k))).map fun h2 =>
        (ic.evaluate (n, pad ++ h1 ++
          LinearHash.wordHash (ic.l1Val k r.val) h1 (List.ofFn (ic.fn k x)) ++ List.ofFn h2 ++
          List.ofFn (LinearHash.hash (block h2 ∘ Fin.castLE hlen) x) ++ zTail) coins) ^^ pol) := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // ic.fn k x = ic.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  conv_rhs => rw [← bind_regularityBucket_fiber_eq (ic.fn k) r hS]
  simp only [fiberHybridAcceptDist, hybridWord, pmf_norm]
  congr 1
  funext x₀
  pmf_swap with x pad h1 zTail coins
  relabel_uniform ← (blocksEquiv (m := ic.h2Rows k) (k := k)) with h2
  rw [x.property, Equiv.symm_apply_apply]
  rfl

private noncomputable def evalCore (pol : Bool) {k : ℕ} (n rVal : ℕ)
    (c : ic.CoreTuple k rVal) : PMF Bool := do
  let pad ← PMF.uniformOfFintype (BitString (n - ic.coreSeedLen k))
  let zTail ← BitString.uniformList (ic.mActual k n)
  (BitString.uniformList (ic.coinBudget n)).map fun coins =>
    (ic.evaluate (n, ic.packCoreWord pad c ++ zTail) coins) ^^ pol

private theorem bind_fiberHybridAcceptDist_zero_eq {k : ℕ}
    (r : Fin (k + 1)) (hS : (ic.bucket r).Nonempty) (pol : Bool) (n : ℕ) :
    ((PMF.uniformOfFinset (ic.bucket r) hS).bind fun x₀ =>
      ic.fiberHybridAcceptDist x₀ pol n r.val 0 (ic.l2Val_le_h2Rows k r.val)) =
    (ic.coreLHLDist r hS).bind (ic.evalCore pol n r.val) := by
  rw [ic.bind_fiberHybridAcceptDist_eq]
  unfold GenCfg.coreLHLDist evalCore GenCfg.packCoreWord
  simp only [pmf_norm, Nat.sub_zero, BitString.uniformList]
  pmf_swap with x h1 h2 pad zTail coins
  simp only [wordHash_ofFn_prefix (ic.l1Val_le k r.val) h1 (ic.fn k x)]
  rfl

private theorem bind_fiberHybridAcceptDist_top_eq
    (r : ∀ k, Fin (k + 1)) (hS : ∀ k, (ic.bucket (r k)).Nonempty) (pol : Bool) {n : ℕ}
    (hfits : ic.coreSeedLen (ic.param n) ≤ n)
    (hk_2d : 2 * (ic.d * Nat.log 2 (ic.param n)) ≤ ic.param n)
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (hm_le : ic.l2Val (ic.param n) (r (ic.param n)).val + ic.mActual (ic.param n) n ≤
      ic.h2Rows (ic.param n)) :
    let k := ic.param n
    ((PMF.uniformOfFinset (ic.bucket (r k)) (hS k)).bind fun x₀ =>
      ic.fiberHybridAcceptDist x₀ pol n (r k).val (ic.mActual k n) hm_le) =
    (ic.evalWith n (ic.condOut r hS n)).map (· ^^ pol) := by
  intro k
  rw [ic.bind_fiberHybridAcceptDist_eq, ic.condOut_eq r hS hfits hk_2d himgLen,
    Nat.sub_self, BitString.uniformList_zero]
  simp only [evalWith, pmf_norm, BitString.uniformList]
  congr 1
  funext x
  pmf_swap with h1 h2 pad coins
  rw [List.append_nil, wordHash_ofFn_prefix hm_le h2 x]
  rfl

private theorem dist_bool_le_of_xor_sub_le (P₁ P₂ : PMF Bool) (B : ℝ)
    (h : ∀ pol : Bool,
      ((P₁.map (· ^^ pol)) true).toReal - ((P₂.map (· ^^ pol)) true).toReal ≤ B) :
    dist P₁ P₂ ≤ B := by
  rw [dist_bool, abs_sub_le_iff]
  refine ⟨by
    simpa only [Bool.xor_false, show (· : Bool → Bool) = id from rfl, PMF.map_id] using h false, ?_⟩
  have htrue : (1 - (P₁ true).toReal) - (1 - (P₂ true).toReal) ≤ B := by
    simpa only [Bool.xor_true, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Bool.not_true,
      Bool.not_false, Bool.true_eq_false, reduceIte, add_zero, zero_add,
      PMF.toReal_false_eq_one_sub] using h true
  linarith

private theorem eval_bind_of_seeded (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      ic.cEval * ((encProd encUnary encBits a).length + 1) ^ ic.dEval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (ic.evaluate a))
    {α : Type} (μ : PMF α) (n : ℕ) (hmap : α → List Bool)
    (hlen : ∀ a, (hmap a).length = n + ic.γ * Nat.log 2 n) :
    ((μ.map hmap).bind fun y => ProbComp.eval (adversary n y)) = ic.evalWith n (μ.map hmap) := by
  simp only [evalWith, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun a => hlaw (n, hmap a) (ic.coinBudget n)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
  have hw := hlen a
  enc_len [hw]

/-- Combined conditional PRG distinguishing bound at seed length `n`: bounds the advantage of
`adversary n` between `ic.condOut r hS n` and `BitString.uniformList`. -/
theorem dist_condSeedSet_uniform_le
    (r : ∀ k, Fin (k + 1)) (hS : ∀ k, (ic.bucket (r k)).Nonempty)
    (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      ic.cEval * ((encProd encUnary encBits a).length + 1) ^ ic.dEval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (ic.evaluate a))
    {n : ℕ} (hfits : ic.coreSeedLen (ic.param n) ≤ n)
    (hk_2d : 2 * (ic.d * Nat.log 2 (ic.param n)) ≤ ic.param n)
    (hgap : (r (ic.param n)).val + ic.d * Nat.log 2 (ic.param n) ≤ ic.param n)
    (hm_le : ic.l2Val (ic.param n) (r (ic.param n)).val + ic.mActual (ic.param n) n ≤
      ic.h2Rows (ic.param n))
    (himgLen : ∀ x, (ic.g x).length = ic.imgLen x.length)
    (hdense : 2 ^ ic.param n ≤ (ic.param n + 1) * (ic.bucket (r (ic.param n))).card) :
    let k := ic.param n
    let m := ic.mActual k n
    (Game.advantage
      ((ic.condOut r hS n).bind fun y => ProbComp.eval (adversary n y))
      ((BitString.uniformList (n + ic.γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary n y)) : ℝ) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) +
      (m : ℝ) / (2 * (GoldreichLevin.precision ic.deg k : ℝ)) +
      (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ic.coreSeedLen (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval (inversionGame ic.g ic.condInverter k)) : ℝ) := by
  intro k m
  have hreal : ((ic.condOut r hS n).bind fun y => ProbComp.eval (adversary n y)) =
      ic.evalWith n (ic.condOut r hS n) := by
    simpa only [GenCfg.condOut, PMF.map_comp] using ic.eval_bind_of_seeded adversary hlaw
      (PMF.uniformOfFinset (ic.condSeedSet r n) (ic.condSeedSet_nonempty r hS n)) n
      (ic.fullGen ∘ List.ofFn) fun _ => by grind
  have hideal : ((BitString.uniformList (n + ic.γ * Nat.log 2 n)).bind
      fun y => ProbComp.eval (adversary n y)) =
      ic.evalWith n (BitString.uniformList (n + ic.γ * Nat.log 2 n)) :=
    ic.eval_bind_of_seeded adversary hlaw _ n List.ofFn fun _ => List.length_ofFn
  rw [hreal, hideal, Game.advantage_eq_nnDist, coe_nnDist]
  refine dist_bool_le_of_xor_sub_le _ _ _ fun pol => ?_
  have hP₂ : (ic.evalWith n (BitString.uniformList (n + ic.γ * Nat.log 2 n))).map (· ^^ pol) =
      (ic.unifCoreDist k (r k).val).bind (ic.evalCore pol n (r k).val) := by
    have hL : (n - ic.coreSeedLen k) + k * ic.imgLen k + ic.l1Val k (r k).val +
        ic.h2Rows k * k + ic.l2Val k (r k).val + m = n + ic.γ * Nat.log 2 n := by grind
    rw [← hL, BitString.uniformList_add, ← ic.unifCoreDist_bind_pad_append]
    simp only [evalWith, pmf_norm, m]
    rfl
  let P₀ : PMF Bool :=
    (PMF.uniformOfFinset (ic.bucket (r k)) (hS k)).bind fun x₀ =>
      ic.fiberHybridAcceptDist x₀ pol n (r k).val 0 (ic.l2Val_le_h2Rows k (r k).val)
  have hdist_core : (P₀ true).toReal -
      (((ic.evalWith n (BitString.uniformList (n + ic.γ * Nat.log 2 n))).map (· ^^ pol))
        true).toReal ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (ic.d * Nat.log 2 k)) := by
    refine ((le_abs_self _).trans_eq (dist_bool P₀ _).symm).trans ?_
    rw [show P₀ = (ic.coreLHLDist (r k) (hS k)).bind (ic.evalCore pol n (r k).val) from
        ic.bind_fiberHybridAcceptDist_zero_eq .., hP₂]
    exact (PMF.dist_bind_le _ _ _).trans
      (ic.dist_coreLHLDist_unifCoreDist_le_of_gap (r k) (hS k) hdense hgap)
  have hbucket := ic.bucketHybrid_total_le himgLen (r k) (hS k) hdense pol hfits hgap
    (ic.lt_coreSeedLen_param_succ n) hm_le
  rw [← ic.bind_fiberHybridAcceptDist_top_eq r hS pol hfits hk_2d himgLen hm_le]
  linarith [show (m : ℝ) * (1 / (GoldreichLevin.precision ic.deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k))) =
      2 * ((m : ℝ) / (2 * (GoldreichLevin.precision ic.deg k : ℝ)) +
        (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (ic.d * Nat.log 2 k))) by ring]

end InvCfg

end Cslib.Crypto.CondEPPRGInternal
