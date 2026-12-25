/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.NCCollapse
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.AmplifiedMACircuit
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Williams Exact-SAT and IKW Subexponential-CAPP Lower-Bound Bridges for `P/poly` and `NCᵏ`

This module formalizes two PCP-free algorithm-to-lower-bound bridges on canonical
`Turing.MultiTapeTM` (`ComputableInOWithOutput`) and non-uniform De Morgan circuit (`PPoly`, `NC k`)
models:

1. **Exact-`CircuitSAT` regime (`2 ^ n / n ^ ω(1)`)** ([Williams2010], Theorem 1.1 & Theorem 3.2;
   [Williams2014], Theorem 3.2 & Section 5; [Zak1983]):
   - Combining Žák's fine exponential hierarchy (`fineExpLazyDiagonal`), Williams's Fact 3.1
     quasilinear succinct 3-CNF decoder (`CookLevin.Quasilinear.exists_circuitSuccinctReduction`),
     and the IKW Easy-Witness Lemma (`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) shows that
     `2 ^ n / n ^ ω(1)` deterministic `MultiTapeTM` `CircuitSAT` on polynomial-size De Morgan
     circuits implies **`E^NP ⊄ P/poly`**, **`NEXP ⊄ P/poly`**, and
     **`NTIME(2^{n^{1/t}}) ⊄ P/poly`** (`t ≥ 1`).
   - For any `k : ℕ`, combining `verifyAndOutputCertBM` (`DeMorganVerify.lean`) with universal
     wire-evaluator simulation (`exists_wireEvaluatorBM_of_evalCircuits`) for `k ≥ 1` (and
     `P ⊄ AC⁰` at `k = 0`) proves that fast `NCᵏ`-`CircuitSAT` implies superpolynomial
     witness-circuit hardness under `circuitEvalLanguage ∈ NC k` ([Williams2010], Theorem 3.2;
     [Williams2014], Theorem 3.2), **`E^NP ⊄ NC k`**, **`NEXP ⊄ NC k`**,
     **`NTIME(2^{n^{1/t}}) ⊄ NC k`**, and **`NEXP ⊄ ⋃ k, NC k`** across all `k ≥ 1`.
   - Companion (`exists_poly_NC_witness_of_NEXP_subset_NC`): `NEXP ⊆ NC k` yields polynomial-size,
     depth-`O((log n)^k)` witness circuits for any polynomial-time De Morgan succinct 3-CNF decoder.
2. **IKW subexponential white-box `CAPP` regime (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r m)`)**
   ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1 & Theorem 5.2):
   - Without PCPs, deterministic `MultiTapeTM` `±(1/6)`-error white-box `CAPP` in time
     `O(2 ^ Nat.nthRoot r m)` for all `r ≥ 1` on polynomial-size De Morgan (resp. `NC k`)
     circuits implies **`NEXP ⊄ P/poly`** (resp. **`NEXP ⊄ NC k`**, and **`NEXP ⊄ ⋃ k, NC k`**).
   - Under `NEXP ⊆ P/poly` (resp. `NC k`), `NEXP_eq_MA_of_NEXP_subset_PPoly`
     ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2) places
     `expLazyDiagonal 1 ∈ NTIME(2^{24 n}) \ NTIME(2^n)` in `MA`, amplified to error `≤ 1/8` and
     compiled via `CircuitValue.exists_uniformCircuitFamily` to `C_{x,y}`; estimating `C_{x,y}` (or
     `verifyCircuitBM` and `outputCircuitBM` via `satCount_outputCircuitBM_le_add_verifyCircuitBM`)
     contradicts `expLazyDiagonal 1 ∉ NTIME(2^n)`.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.HasSuperpolySavingsDeMorganSAT`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.HasSuperpolySavingsNCSAT`:
  `2 ^ n / n ^ ω(1)` deterministic `MultiTapeTM` `CircuitSAT` predicates for `P/poly` and `NC k`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.HasForallSubexpDeMorganCAPP`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.HasForallSubexpNCCAPP`:
  `∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)` deterministic `MultiTapeTM` `±(1/6)`-error white-box `CAPP`
  predicates for `P/poly` and `NC k`.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_poly_NC_witness_of_NEXP_subset_NC`:
  IKW easy-witness lemma with `NC k` witness circuits.
* `exists_mem_ENP_notMem_PPoly_of_fast_CircuitSAT`,
  `exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT`,
  `exists_mem_NTIME_two_pow_nthRoot_notMem_PPoly_of_fast_CircuitSAT`:
  Williams (2010) Theorem 1.1 & Lemma 3.2 lower bounds against `P/poly`.
* `exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT`,
  `exists_mem_ENP_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NEXP_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NTIME_two_pow_nthRoot_notMem_NC_of_fast_NC_SAT`,
  `exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT`:
  Williams exact-SAT lower bounds against `NC k` and `⋃ k, NC k`.
* `exists_mem_NEXP_notMem_PPoly_of_forall_subexp_CAPP`,
  `exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP`,
  `exists_mem_NEXP_notMem_iUnion_NC_of_forall_subexp_NC_CAPP`:
  PCP-free IKW-regime subexponential white-box `CAPP` lower bounds against `P/poly`, `NC k`, and
  `⋃ k, NC k`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [S. Žák, *A Turing Machine Time Hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Logic.PL Filter

attribute [local irreducible] ComputableInOWithOutput

/-! ### 1. Faithful algorithmic predicates and asymptotic helpers -/

/-- Superpolynomial-savings (`2 ^ n / n ^ ω(1)`) deterministic `MultiTapeTM` `CircuitSAT` for
polynomial-size De Morgan circuits ([Williams2010], Theorem 1.1). -/
@[expose] def HasSuperpolySavingsDeMorganSAT : Prop :=
  ∀ d_s : ℕ, ∃ (sat : (Σ n, Circuit Boolean.signature n 1) → Bool)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ),
    ComputableInOWithOutput sat (Boolean.encCircuit 1) encBool T S ∧
    (∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → (sat c = true ↔ c ∈ CircuitSAT)) ∧
    ∀ a : ℕ, ∃ M : ℕ, ∀ c, M ≤ c.1 → c.2.size ≤ (c.1 + 1) ^ d_s →
      T c ≤ 2 ^ c.1 / (c.1 + 1) ^ a

/-- Superpolynomial-savings (`2 ^ n / n ^ ω(1)`) deterministic `MultiTapeTM` `CircuitSAT` for
polynomial-size, depth-`O((log n) ^ k)` (`NCᵏ`) De Morgan circuits. -/
@[expose] def HasSuperpolySavingsNCSAT (k : ℕ) : Prop :=
  ∀ d_s c_d : ℕ, ∃ (sat : (Σ n, Circuit Boolean.signature n 1) → Bool)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ),
    ComputableInOWithOutput sat (Boolean.encCircuit 1) encBool T S ∧
    (∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k →
      (sat c = true ↔ c ∈ CircuitSAT)) ∧
    ∀ a : ℕ, ∃ M : ℕ, ∀ c, M ≤ c.1 → c.2.size ≤ (c.1 + 1) ^ d_s →
      c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k → T c ≤ 2 ^ c.1 / (c.1 + 1) ^ a

/-- Subexponential (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)`) deterministic `MultiTapeTM` white-box
`±(1 / 6)`-error `CAPP` for polynomial-size De Morgan circuits (IKW regime). -/
@[expose] def HasForallSubexpDeMorganCAPP : Prop :=
  ∀ d_s r_exp : ℕ, 1 ≤ r_exp → ∃ (est : (Σ n, Circuit Boolean.signature n 1) → ℚ)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ) (C : ℕ),
    ComputableInOWithOutput est (Boolean.encCircuit 1) encRat T S ∧
    ∀ c, c.2.size ≤ (c.1 + 1) ^ d_s →
      |est c - (c.2.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ c.1| ≤ 1 / 6 ∧
      T c ≤ C * 2 ^ Nat.nthRoot r_exp c.1 + C

/-- Subexponential (`∀ r ≥ 1`, `O(2 ^ Nat.nthRoot r n)`) deterministic `MultiTapeTM` white-box
`±(1 / 6)`-error `CAPP` for polynomial-size, depth-`O((log n) ^ k)` (`NCᵏ`) De Morgan circuits
(IKW regime). -/
@[expose] def HasForallSubexpNCCAPP (k : ℕ) : Prop :=
  ∀ d_s c_d r_exp : ℕ, 1 ≤ r_exp → ∃ (est : (Σ n, Circuit Boolean.signature n 1) → ℚ)
      (T S : (Σ n, Circuit Boolean.signature n 1) → ℕ) (C : ℕ),
    ComputableInOWithOutput est (Boolean.encCircuit 1) encRat T S ∧
    ∀ c, c.2.size ≤ (c.1 + 1) ^ d_s → c.2.depth ≤ c_d * (Nat.log 2 c.1 + 1) ^ k →
      |est c - (c.2.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ c.1| ≤ 1 / 6 ∧
      T c ≤ C * 2 ^ Nat.nthRoot r_exp c.1 + C

private theorem log_poly_le_mul_log {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ e : ℕ, ∀ n, Nat.log 2 (s n) + 1 ≤ e * (Nat.log 2 n + 1) := by
  obtain ⟨e, he⟩ :=
    PolynomiallyBounded.exists_clog_le_mul_log (hs.add (PolynomiallyBounded.const 1))
  exact ⟨e + 1, fun n => by
    have := (Nat.log_mono_right (Nat.le_add_right (s n) 1)).trans (Nat.log_le_clog 2 _)
    nlinarith [he n]⟩

private theorem exists_pow_of_poly_at_ge_one {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ d : ℕ, ∀ n m : ℕ, n + 1 ≤ m → f n ≤ (m + 1) ^ d := by
  obtain ⟨C, e, hC⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨C.size + e, fun n m hnm => (hC n).trans <| ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.lt_size_self C).le.trans (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

private theorem eval_prefixCircuit_slice {L : Language Bool} {m : ℕ} (pref : List Bool)
    {C : Circuit Boolean.signature (pref.length + m) 1}
    (hC : C.Computes Boolean.interpretation (single (L.slice (pref.length + m))))
    (y : BitString m) :
    (Boolean.prefixCircuit pref C).eval Boolean.interpretation y 0 = true ↔
      pref ++ List.ofFn y ∈ L := by
  rw [Boolean.eval_prefixCircuit, Circuit.computes_single_iff.mp hC,
    Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem]

private theorem exists_monotone_eval_NC {k : ℕ} (hEval_NC : circuitEvalLanguage ∈ NC k) :
    ∃ (cE CE dE_exp : ℕ),
      let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
      let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
      Monotone sE_fn ∧ Monotone dE_fn ∧
      ∀ N : ℕ, ∃ U : Circuit Boolean.signature N 1,
        U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
        U.size ≤ sE_fn N ∧ U.depth ≤ dE_fn N := by
  obtain ⟨cE, sE_raw, hsE_poly, hU_raw⟩ := PolylogDepth.mem_iff.1 hEval_NC
  obtain ⟨CE, dE_exp, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  exact ⟨cE, CE, dE_exp, fun _ _ h => by dsimp only; gcongr,
    fun _ _ h => Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) k),
    fun N => let ⟨U, hUc, hUd, hUs⟩ := hU_raw N; ⟨U, hUc, hUs.trans (hsE_le N), hUd⟩⟩

private theorem polylog_mul_add_one_le {k cE eN n N : ℕ}
    (hlog : Nat.log 2 N + 1 ≤ eN * (Nat.log 2 n + 1)) :
    cE * (Nat.log 2 N + 1) ^ k + 1 ≤ (cE * eN ^ k + 1) * (Nat.log 2 n + 1) ^ k := by
  have hpow : (Nat.log 2 N + 1) ^ k ≤ eN ^ k * (Nat.log 2 n + 1) ^ k :=
    (Nat.pow_le_pow_left hlog k).trans_eq (Nat.mul_pow _ _ _)
  nlinarith [Nat.one_le_pow k (Nat.log 2 n + 1) (Nat.succ_pos _)]

private theorem polylog_depth_combine {k cE_tot eB n m : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m) :
    cE_tot * (Nat.log 2 n + 1) ^ k + eB * (Nat.log 2 n + 1) + 5 ≤
      (cE_tot + eB + 5) * (Nat.log 2 m + 1) ^ k := by
  have hlog : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 := by gcongr
  nlinarith [hlog.trans (Nat.le_self_pow (by omega : k ≠ 0) _),
    Nat.pow_le_pow_left hlog k, Nat.one_le_pow k (Nat.log 2 m + 1) (Nat.succ_pos _)]

private theorem quasilinear_le_linear {c : ℕ} {u : List Bool → ℕ}
    (hu : ∀ x, u x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) (x : List Bool) :
    u x ≤ (c + 1) * x.length + (3 * c + 1) := by
  nlinarith [hu x, Nat.log_le_self 2 (x.length + 2)]

/-! ### 2. `NCᵏ` Easy-Witness Lemma -/

/-- **IKW Easy-Witness Lemma with `NCᵏ` witness circuits**
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 5.1): under `NEXP ⊆ NC k`, every
polynomial-time uniform De Morgan succinct 3-CNF decoder `(q, r, D)` admits polynomial-size,
depth-`O((log |x| + 1) ^ k)` witness circuits on every satisfiable instance. -/
theorem exists_poly_NC_witness_of_NEXP_subset_NC {k : ℕ}
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k)
    {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ∃ (c : ℕ) (s : Polynomial ℕ), ∀ x, (SuccinctVerifier.toCNF (D x)).Satisfiable →
      ∃ W : Circuit Boolean.signature (r x) 1,
        (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true ∧
        W.size ≤ s.eval x.length ∧
        W.depth ≤ c * (Nat.log 2 x.length + 1) ^ k := by
  obtain ⟨cW, hcW⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun L hL => NC_subset_PPoly k (h L hL)) D hq_pt hr_pt hD_pt
  obtain ⟨cE, CE, dE, hsE_mono, -, hU⟩ := exists_monotone_eval_NC
    (h circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))))
  obtain ⟨Cr, dr, hCr⟩ := hr_pt.polyBounded.exists_le
  let N_bd (n : ℕ) : ℕ :=
    Cr * (n + 1) ^ dr +
      124 * (cW * (n + 1) ^ cW + 1) * (Cr * (n + 1) ^ dr + cW * (n + 1) ^ cW + 2)
  have hN_pb : PolynomiallyBounded N_bd := by dsimp only [N_bd]; fun_prop
  obtain ⟨CN, dN, hCN⟩ := polynomiallyBounded_iff_le.mp hN_pb
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hN_pb
  let s_out : Polynomial ℕ :=
    Polynomial.C CE * (Polynomial.C CN * (Polynomial.X + 1) ^ dN + 1) ^ dE + Polynomial.C 2
  refine ⟨cE * eN ^ k + 1, s_out, fun x hsat => ?_⟩
  obtain ⟨f, hf_sat, hf_comp⟩ := hcW x hsat
  obtain ⟨W₀, hW₀_comp, hW₀_sz⟩ := complexity_le_iff.mp hf_comp
  let pref := evalPrefix W₀
  have hrx : r x ≤ Cr * (x.length + 1) ^ dr := by simpa only [encBits_apply] using hCr x
  have hpref : pref.length + r x ≤ N_bd x.length := by
    have h2 := length_evalPrefix_le_of_le hrx W₀ hW₀_sz
    dsimp only [pref, N_bd]; omega
  obtain ⟨U, hUc, hUs, hUd⟩ := hU (pref.length + r x)
  let W := Boolean.prefixCircuit pref U
  have hW_eval (y : BitString (r x)) : W.eval Boolean.interpretation y 0 = f y := by
    rw [Bool.eq_iff_iff, eval_prefixCircuit_slice pref hUc y, mem_circuitEvalLanguage_evalPrefix,
      Circuit.computes_single_iff.mp hW₀_comp]
  refine ⟨W, (congrArg (SuccinctVerifier.toCNF (D x)).eval (funext hW_eval)).trans hf_sat, ?_, ?_⟩
  · rw [Boolean.size_prefixCircuit]
    have : U.size ≤ CE * (CN * (x.length + 1) ^ dN + 1) ^ dE :=
      hUs.trans (hsE_mono (hpref.trans (hCN x.length)))
    simp only [s_out, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; omega
  · have hd1 := (depth_prefixCircuit_le pref U).trans (Nat.add_le_add_right hUd 1)
    have hlog1 : Nat.log 2 (pref.length + r x) + 1 ≤ eN * (Nat.log 2 x.length + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right hpref) 1).trans (heN x.length)
    exact hd1.trans (polylog_mul_add_one_le (k := k) (cE := cE) hlog1)

/-! ### 3. Williams (2010) Exact-`CircuitSAT` Lower Bounds for `P/poly` and `NCᵏ` -/

section ExactSATBridges

private def padInputsBM {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    Circuit Boolean.signature (max q n) 1 :=
  C.comp (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left q n)))

private theorem size_padInputsBM {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    (padInputsBM C n).size = C.size := by
  simp only [padInputsBM, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem depth_padInputsBM_le {q : ℕ} (C : Circuit Boolean.signature q 1) (n : ℕ) :
    (padInputsBM C n).depth ≤ C.depth := by
  unfold padInputsBM
  circuit_bound

private theorem computableInPolyTime_padInputsBM {α : Type} {enc : α ↪ List Bool}
    {q nPad : α → ℕ} {C : ∀ a, Circuit Boolean.signature (q a) 1}
    (hq : ComputableInPolyTime q enc encUnary)
    (hnPad : ComputableInPolyTime nPad enc encUnary)
    (hC : ComputableInPolyTime (fun a => (⟨q a, C a⟩ : Σ n, Circuit Boolean.signature n 1))
      enc (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1)) :
    ComputableInPolyTime
      (fun a => (⟨max (q a) (nPad a), padInputsBM (C a) (nPad a)⟩ :
        Σ n, Circuit Boolean.signature n 1))
      enc (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1) := by
  have hCode : ComputableInPolyTime (fun a => (C a).code) enc (Circuit.encCode Boolean.encOp) :=
    (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp hC
  have hmax : ComputableInPolyTime (fun a => max (q a) (nPad a)) enc encUnary := by polytime
  have hrange : ComputableInPolyTime (fun a => List.range (q a)) enc (encList encNat) :=
    (ComputableInPolyTime.unary_to_binary.map.comp (ComputableInPolyTime.range.comp hq)).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  have hcomp := Circuit.computableInPolyTime_compCode
    (ComputableInPolyTime.unary_to_binary.comp hmax) hCode
    (show ComputableInPolyTime (fun a => (([] : List (Boolean.Op × List ℕ)), List.range (q a)))
      enc Boolean.encCode by polytime)
  refine (hmax.prod hcomp).of_enc_eq fun a => ?_
  rw [Boolean.encCircuit_apply]
  congr 1
  refine Prod.ext rfl ?_
  have hw : (Circuit.wiring Boolean.signature (Fin.castLE (le_max_left (q a) (nPad a)))).code =
      ([], List.range (q a)) :=
    (Circuit.code_wiring_eq_map (σ := Boolean.signature)
      (f := Fin.castLE (le_max_left (q a) (nPad a))) (g := id) fun _ => rfl).trans
      (congrArg (Prod.mk []) (List.map_id _))
  simp only [padInputsBM, Circuit.code_comp, hw]; rfl

private theorem padInputsBM_notMem_CircuitSAT_iff {q n : ℕ} (C : Circuit Boolean.signature q 1) :
    (⟨max q n, padInputsBM C n⟩ ∉ CircuitSAT) ↔ (⟨q, C⟩ ∉ CircuitSAT) := by
  simp only [mem_CircuitSAT, not_exists, padInputsBM, Circuit.eval_comp, Circuit.eval_wiring]
  refine ⟨fun h x => ?_, fun h x => h (x ∘ Fin.castLE (le_max_left q n))⟩
  have hx := h (fun i => if hi : i.val < q then x ⟨i.val, hi⟩ else false)
  have hcomp :
      ((fun i : Fin (max q n) => if hi : i.val < q then x ⟨i.val, hi⟩ else false) ∘
        Fin.castLE (le_max_left q n)) = x := by
    funext i; simp [Fin.eta]
  rwa [hcomp] at hx

private theorem exists_quasilinear_div_pow_bound (c e : ℕ) {p_pre : ℕ → ℕ}
    (hp : PolynomiallyBounded p_pre) :
    ∃ M₀ C₀ : ℕ, ∀ n m T_val : ℕ, M₀ ≤ n → n ≤ m →
      m ≤ n + c * Nat.log 2 (n + 2) + c →
      T_val ≤ 2 ^ m / (m + 1) ^ (c + e + 3) →
      p_pre n + T_val ≤ C₀ * (2 ^ n / (n + 1) ^ (e + 1)) + C₀ := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
    PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => (p_pre n + 1) * (n + 1) ^ (e + 1)) (by fun_prop)
  refine ⟨max M₁ (2 ^ (c + 2)), 2 ^ (2 * c + 1) + 2, fun n m T_val hMn hnm hm_le hT => ?_⟩
  have hpos_n : 0 < n + 1 := by omega
  have hpre_div : p_pre n ≤ 2 ^ n / (n + 1) ^ (e + 1) := by
    have hlt := hM₁ n ((le_max_left _ _).trans hMn)
    have := Nat.mul_le_mul_right ((n + 1) ^ (e + 1)) (by omega : p_pre n ≤ p_pre n + 1)
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos hpos_n)).mpr (by omega)
  have h2m_le : 2 ^ m ≤ 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
    have hpow_log : 2 ^ Nat.log 2 (n + 2) ≤ 2 * (n + 1) :=
      (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + c) := Nat.pow_le_pow_right two_pos hm_le
      _ = 2 ^ c * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by
          rw [pow_add, pow_add, mul_comm c (Nat.log 2 (n + 2)), pow_mul]; ring
      _ ≤ 2 ^ c * (2 * (n + 1)) ^ c * 2 ^ n := by gcongr
      _ = 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n := by
          rw [mul_pow, show 2 ^ c * (2 ^ c * (n + 1) ^ c) = (2 ^ c * 2 ^ c) * (n + 1) ^ c by ring,
            ← pow_add, two_mul]
  have hT_div : T_val ≤ 2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) := by
    have hstep1 : T_val ≤ (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) :=
      (hT.trans (Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_pos hpos_n))).trans (Nat.div_le_div_right h2m_le)
    have hstep2 : (2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n) / (n + 1) ^ (c + e + 3) ≤
        (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) := by
      rw [show (n + 1) ^ (c + e + 3) = (n + 1) ^ c * ((n + 1) ^ (e + 1) * (n + 1) ^ 2) by ring,
        show 2 ^ (2 * c) * (n + 1) ^ c * 2 ^ n = (n + 1) ^ c * (2 ^ (2 * c) * 2 ^ n) by ring,
        Nat.mul_div_mul_left _ _ (Nat.pow_pos hpos_n)]
      exact Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos_n))
        (Nat.pow_pos hpos_n)
    have hstep3 : (2 ^ (2 * c) * 2 ^ n) / (n + 1) ^ (e + 1) ≤
        2 ^ (2 * c) * (2 ^ n / (n + 1) ^ (e + 1)) + 2 ^ (2 * c) :=
      Nat.div_le_of_le_mul <| by
        have hdm := Nat.div_add_mod (2 ^ n) ((n + 1) ^ (e + 1))
        have hmod := Nat.mod_lt (2 ^ n) (Nat.pow_pos hpos_n (n := e + 1))
        nlinarith [congrArg (2 ^ (2 * c) * ·) hdm, Nat.mul_le_mul_left (2 ^ (2 * c)) hmod.le]
    exact hstep1.trans (hstep2.trans hstep3)
  nlinarith [pow_succ 2 (2 * c)]

/-- Fine-diagonal language `H ∈ NTIME(2 ^ n) \ NTIME(2 ^ n / (n+1)^(e+1))` with a quasilinear
succinct 3-CNF decoder whose `decoderWitnessLanguage` lies in `E^NP`. -/
private theorem exists_hard_NTIME_quasilinear :
    ∃ (e : ℕ) (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (decoderWitnessLanguage D : Set (List Bool)) ∈ ENP encBits := by
  obtain ⟨e, he⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c_h, hc_h⟩ := he e le_rfl
  let H := fineExpLazyDiagonal e c_h
  have hH_mem : H ∈ NTIME encBits (fun n => 2 ^ n) := hc_h c_h le_rfl
  obtain ⟨c, -, hfact⟩ := CookLevin.Quasilinear.exists_circuitSuccinctReduction
  obtain ⟨q, r, D, hq, hr, hD, hq_le0, hr_le0, hD_sz, hred⟩ := hfact hH_mem
  have hq_le (x : List Bool) : q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hq_le0 x).trans (Nat.le_add_right _ c)
  have hr_le (x : List Bool) : r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c :=
    (hr_le0 x).trans (Nat.le_add_right _ c)
  exact ⟨e, H, q, r, D, c, hH_mem, fineExpLazyDiagonal_notMem_NTIME e c_h, hq, hr, hD,
    hq_le, hr_le, hD_sz, hred,
    decoderWitnessLanguage_mem_ENP D hq hr hD (quasilinear_le_linear hq_le)⟩

private theorem exists_poly_witness_of_witnessLanguage_mem_PPoly
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    (hWL_PPoly : decoderWitnessLanguage D ∈ PPoly) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
        (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) =
          true := by
  obtain ⟨CW, dW, hCW⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp hWL_PPoly)
  let N_in (n : ℕ) : ℕ := 2 * n + 1 + ((c + 1) * n + (3 * c + 1))
  refine ⟨fun n => CW * (N_in n + 1) ^ dW + 2, by dsimp only [N_in]; fun_prop, fun x hxH => ?_⟩
  have hN_le : (delimit x).length + r x ≤ N_in x.length := by
    have := quasilinear_le_linear hr_le x
    enc_len [N_in]
  obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.mp (hCW ((delimit x).length + r x))
  refine ⟨Boolean.prefixCircuit (delimit x) C, ?_,
    eval_toCNF_prefixCircuit_decoderWitnessLanguage D ((hred x).mp hxH) C hC_comp⟩
  rw [Boolean.size_prefixCircuit, Nat.add_comm]
  exact Nat.add_le_add_right
    (hC_sz.trans (Nat.mul_le_mul_left CW (Nat.pow_le_pow_left (Nat.add_le_add_right hN_le 1) dW))) 2

private theorem mem_NTIME_div_pow_of_sat_query {H : Set (List Bool)} {q : List Bool → ℕ}
    {ℓ_of : ℕ → ℕ} {query : List Bool × List Bool → Σ n, Circuit Boolean.signature n 1}
    {sat : (Σ n, Circuit Boolean.signature n 1) → Bool}
    {Tℓ Sℓ : List Bool → ℕ} {Tq Sq : List Bool × List Bool → ℕ}
    {T_sat S_sat : (Σ n, Circuit Boolean.signature n 1) → ℕ} {c e M_sat : ℕ}
    (hℓ_pb : PolynomiallyBounded ℓ_of) (hTℓ : PolyBounded (fun a => (encBits a).length) Tℓ)
    (hTq : PolyBounded (fun a => (encProd encBits encBits a).length) Tq)
    (hLO : ComputableInOWithOutput (fun x : List Bool => ℓ_of x.length) encBits encUnary Tℓ Sℓ)
    (hqO : ComputableInOWithOutput query (encProd encBits encBits) (Boolean.encCircuit 1) Tq Sq)
    (hsatO : ComputableInOWithOutput sat (Boolean.encCircuit 1) encBool T_sat S_sat)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hquery_fst : ∀ x w, (query (x, w)).1 = max (q x) (x.length + 1))
    (hM_sat : ∀ x w, M_sat ≤ (query (x, w)).1 →
      T_sat (query (x, w)) ≤ 2 ^ (query (x, w)).1 / ((query (x, w)).1 + 1) ^ ((c + 1) + e + 3))
    (hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cq, dq, hCq⟩ := hTq.exists_le
  let p_pre (n : ℕ) : ℕ :=
    n + Cℓ * (n + 1) ^ dℓ + Cq * (2 * n + 1 + ℓ_of n + 1) ^ dq + 4
  obtain ⟨M₀, C₀, hM₀⟩ :=
    exists_quasilinear_div_pow_bound (c + 1) e (p_pre := p_pre) (by dsimp only [p_pre]; fun_prop)
  rw [← hlang]
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := max M₀ M_sat) (C₀ := C₀)
    hLO ((hsatO.comp hqO).not') fun x w hbig hw => ?_
  rw [encBits_apply] at hbig ⊢
  have hfst := hquery_fst x w
  have hnm : x.length ≤ (query (x, w)).1 := hfst ▸ (Nat.le_succ _).trans (le_max_right _ _)
  have hm_le : (query (x, w)).1 ≤ x.length + (c + 1) * Nat.log 2 (x.length + 2) + (c + 1) := by
    rw [hfst]
    exact max_le (by nlinarith [hq_le x]) (by omega)
  have hpre_x : x.length + Tℓ x + (Tq (x, w) + 1) ≤ p_pre x.length := by
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have h2 : Tq (x, w) ≤ Cq * (2 * x.length + 1 + ℓ_of x.length + 1) ^ dq := by
      have : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + ℓ_of x.length := by
        enc_len [hw]
      simpa only [this] using hCq (x, w)
    dsimp only [p_pre]
    omega
  have := hM₀ x.length (query (x, w)).1 (T_sat (query (x, w))) ((le_max_left _ _).trans hbig) hnm
    hm_le (hM_sat x w (((le_max_right _ _).trans hbig).trans hnm))
  omega

private theorem witness_cert_length_le {c Cs ds : ℕ} {r : List Bool → ℕ}
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (x : List Bool) {W : Circuit Boolean.signature (r x) 1}
    (hW : W.size ≤ Cs * (x.length + 1) ^ ds) :
    (Boolean.certificate (r x) (Cs * (x.length + 1) ^ ds) W.code.1 (W.outputs 0).toNat).length ≤
      3 * (((c + 1) * x.length + (3 * c + 1)) + Cs * (x.length + 1) ^ ds + 1) ^ 2 := by
  have h1 := Boolean.length_certificate_code W hW
  have h2 := Boolean.certLength_le_three_mul_sq (r x) (Cs * (x.length + 1) ^ ds)
  have h3 := quasilinear_le_linear hr_le x
  refine (h1.trans_le h2).trans ?_
  gcongr

/-- Core `P/poly` simulation: under `HasSuperpolySavingsDeMorganSAT`, any quasilinear succinct
3-CNF family with polynomial-size De Morgan witnesses lies in `NTIME(2 ^ n / (n + 1) ^ (e + 1))`. -/
private theorem mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) (e : ℕ)
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let ℓ_of (n : ℕ) : ℕ := 3 * (((c + 1) * n + (3 * c + 1)) + Cs * (n + 1) ^ ds + 1) ^ 2
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) p.2
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (B_fn p) (p.1.length + 1)⟩
  have hL_pt : ComputableInPolyTime (fun x : List Bool => ℓ_of x.length) encBits encUnary := by
    polytime [ℓ_of]
  have hq_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    have hB_circ : ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨q p.1, B_fn p⟩ : Σ n, Circuit Boolean.signature n 1))
        (encProd encBits encBits) (Boolean.encCircuit 1) :=
      SuccinctVerifier.computableInPolyTime_certificateCircuit
        (by polytime) (by polytime) (by polytime [s_cap]) (by polytime) (by polytime)
    exact computableInPolyTime_padInputsBM (by polytime) (by polytime) hB_circ
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one
    (f := fun n => c * (n + 1) ^ c + c + 3 * (Cs * (n + 1) ^ ds) + 17) (by fun_prop)
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s := by
    have hsz := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) w
    have hpad : (query (x, w)).2.size = (B_fn (x, w)).size := size_padInputsBM _ _
    have := hD_sz x
    dsimp only [B_fn, s_cap] at hpad hsz
    exact (by omega : (query (x, w)).2.size ≤
      c * (x.length + 1) ^ c + c + 3 * (Cs * (x.length + 1) ^ ds) + 17).trans
      (hd_s x.length _ (le_max_right (q x) (x.length + 1)))
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hL_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hq_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H := by
    ext x
    change (∃ w : List Bool, w.length = ℓ_of x.length ∧ (!sat (query (x, w))) = true) ↔ x ∈ H
    have hsat_iff (w : List Bool) : ((!sat (query (x, w))) = true) ↔
        ∃ W : Circuit Boolean.signature (r x) 1,
          SuccinctVerifier.decodeCertificate (r x) (s_cap x) w = some W ∧
          (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) =
            true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hsat_spec (query (x, w)) (hq_size x w)]
      change (⟨max (q x) (x.length + 1), padInputsBM (B_fn (x, w)) (x.length + 1)⟩ ∉
        CircuitSAT) ↔ _
      rw [padInputsBM_notMem_CircuitSAT_iff]
      exact SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) w
    simp only [hsat_iff]
    refine ⟨fun ⟨_, _, W, _, hW⟩ => (hred x).mpr ⟨_, hW⟩, fun hxH => ?_⟩
    obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
    have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
    let cert := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
    have hcert_len : cert.length ≤ ℓ_of x.length := witness_cert_length_le hr_le x hW_cap
    let pad := List.replicate (ℓ_of x.length - cert.length) false
    exact ⟨cert ++ pad, by simp [pad]; omega,
      W, SuccinctVerifier.decodeCertificate_certificate_append W hW_cap pad, hWsat⟩
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of) (by dsimp only [ℓ_of]; fun_prop)
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl) (fun x w hMs => hM_sat _ hMs (hq_size x w)) hlang

/-- **Williams (2010), Lemma 3.2 / Theorem 1.1 (`E^NP` form)**: `HasSuperpolySavingsDeMorganSAT`
implies **`E^NP ⊄ P/poly`**. -/
theorem exists_mem_ENP_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ PPoly := by
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear
  refine ⟨decoderWitnessLanguage D, hWL_ENP, fun hWL_PPoly => hH_not ?_⟩
  obtain ⟨s_wit, hs_pb, hs_wit⟩ :=
    exists_poly_witness_of_witnessLanguage_mem_PPoly D c hr_le hred hWL_PPoly
  exact mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT hSAT e D c hq hr hD hq_le hr_le
    hD_sz hred hs_pb hs_wit

/-- **Williams (2010), Theorem 1.1**: `HasSuperpolySavingsDeMorganSAT` implies
**`NEXP ⊄ P/poly`**. -/
theorem exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra hAll; push Not at hAll
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear
  obtain ⟨cW, hcW⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly hAll D hq hr hD
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_CircuitSAT hSAT e D c hq hr hD hq_le
    hr_le hD_sz hred (s := fun n => cW * (n + 1) ^ cW) (by fun_prop) fun x hxH => ?_)
  obtain ⟨f, hf_sat, hf_comp⟩ := hcW x ((hred x).mp hxH)
  obtain ⟨W, hW_comp, hW_sz⟩ := complexity_le_iff.mp hf_comp
  exact ⟨W, hW_sz, (congrArg (SuccinctVerifier.toCNF (D x)).eval
    (funext (Circuit.computes_single_iff.mp hW_comp))).trans hf_sat⟩

/-- Subexponential strengthening of Williams (2010), Theorem 1.1: for `t ≥ 1`,
`HasSuperpolySavingsDeMorganSAT` implies **`NTIME(2 ^ Nat.nthRoot t n) ⊄ P/poly`**. -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) {t : ℕ} (ht : 1 ≤ t) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ PPoly := by
  by_contra hAll; push Not at hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT hSAT
  exact hnot (NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly ht hAll L hL)

private theorem exists_ncWireEvalEnv {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (Q_bd S_B : ℕ → ℕ)
    (hQ_pt : ComputableInPolyTime (fun x : List Bool => Q_bd x.length) encBits encUnary)
    (hS_pt : ComputableInPolyTime (fun x : List Bool => S_B x.length) encBits encUnary) :
    ∃ (sE_bd dE_bd L_E : ℕ → ℕ) (d_s c_d : ℕ),
      PolynomiallyBounded L_E ∧
      ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary ∧
      ComputableInPolyTime (fun x : List Bool => dE_bd x.length) encBits encUnary ∧
      ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary ∧
      (∀ n m : ℕ, n + 1 ≤ m → 2 * sE_bd n + 8 * S_B n + 2 ≤ (m + 1) ^ d_s) ∧
      (∀ n m s : ℕ, n ≤ m → s ≤ S_B n →
        dE_bd n + Nat.clog 2 s + 5 ≤ c_d * (Nat.log 2 m + 1) ^ k) ∧
      ∀ (n q : ℕ) (B : Circuit Boolean.signature q 1), q ≤ Q_bd n → B.size ≤ S_B n →
        ∃ E : Circuit Boolean.signature q B.size,
          E.eval Boolean.interpretation = B.program.eval Boolean.interpretation ∧
          E.size ≤ sE_bd n ∧ E.depth ≤ dE_bd n ∧
          (delimit (Boolean.encCode E.code)).length ≤ L_E n := by
  have pb_of_pt {f : ℕ → ℕ}
      (hf : ComputableInPolyTime (fun x : List Bool => f x.length) encBits encUnary) :
      PolynomiallyBounded f := by
    obtain ⟨C, d, h⟩ := hf.polyBounded.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨C, d, fun n => by
      simpa only [List.length_replicate, encBits_apply] using h (List.replicate n false)⟩
  have hQ_pb : PolynomiallyBounded Q_bd := pb_of_pt hQ_pt
  have hS_pb : PolynomiallyBounded S_B := pb_of_pt hS_pt
  obtain ⟨cE, CE, dE_exp, hsE_mono, hdE_mono, hEval⟩ := exists_monotone_eval_NC hEval_NC
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE_exp
  let N_max (n : ℕ) : ℕ := Q_bd n + 124 * (S_B n + 1) * (Q_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  have hNmax_pb : PolynomiallyBounded N_max := by dsimp only [N_max]; fun_prop
  have hsEbd_pb : PolynomiallyBounded sE_bd := by dsimp only [sE_bd, sE_fn]; fun_prop
  obtain ⟨eN, heN⟩ := log_poly_le_mul_log hNmax_pb
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log hS_pb
  let cE_tot : ℕ := cE * eN ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  let L_E (n : ℕ) : ℕ :=
    2 * (2 * sE_bd n * (23 + 8 * (Q_bd n + sE_bd n)) + 1 +
      S_B n * (2 * (Q_bd n + sE_bd n) + 1)) + 1
  have hLE_pb : PolynomiallyBounded L_E := by dsimp only [L_E]; fun_prop
  obtain ⟨d_s, hd_s⟩ :=
    exists_pow_of_poly_at_ge_one (f := fun n => 2 * sE_bd n + 8 * S_B n + 2) (by fun_prop)
  have hNmax_pt : ComputableInPolyTime (fun x : List Bool => N_max x.length) encBits encUnary :=
    (show ComputableInPolyTime (fun t : ℕ × ℕ => t.1 + 124 * (t.2 + 1) * (t.1 + t.2 + 2))
      (encProd encUnary encUnary) encUnary by polytime).comp (hQ_pt.prod hS_pt)
  have hsE_pt : ComputableInPolyTime (fun x : List Bool => sE_bd x.length) encBits encUnary :=
    (show ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * (CE * t.2 + 2))
      (encProd encUnary encUnary) encUnary by polytime).comp
      (hS_pt.prod ((ComputableInPolyTime.unary_pow dE_exp).comp (by polytime)))
  have hdE_pt : ComputableInPolyTime (fun x : List Bool => dE_bd x.length) encBits encUnary := by
    have _ : ComputableInPolyTime (fun x : List Bool => Nat.log 2 x.length) encBits encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    polytime [dE_bd]
  have hLE_pt : ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary :=
    (show ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ =>
        2 * (2 * t.2 * (23 + 8 * (t.1.1 + t.2)) + 1 + t.1.2 * (2 * (t.1.1 + t.2) + 1)) + 1)
      (encProd (encProd encUnary encUnary) encUnary) encUnary by polytime).comp
      ((hQ_pt.prod hS_pt).prod hsE_pt)
  refine ⟨sE_bd, dE_bd, L_E, d_s, cE_tot + eB + 5, hLE_pb, hsE_pt, hdE_pt, hLE_pt,
    hd_s, fun n m s hnm hs => ?_, fun n q B hq hB => ?_⟩
  · have hclog := (Nat.clog_mono_right 2 hs).trans (heB n)
    have hcomb := polylog_depth_combine (cE_tot := cE_tot) (eB := eB) hk hnm
    dsimp only [dE_bd]
    omega
  · obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
    have hN_le : q + 124 * (B.size + 1) * (q + B.size + 2) ≤ N_max n := by
      dsimp only [N_max]
      gcongr
    have hSE : B.size * (sE_fn (q + 124 * (B.size + 1) * (q + B.size + 2)) + 2) ≤ sE_bd n := by
      have := hsE_mono hN_le
      dsimp only [sE_bd]
      gcongr
    have hdel : (delimit (Boolean.encCode E.code)).length =
        2 * (Boolean.encCode E.code).length + 1 := by enc_len
    refine ⟨E, hE_eval, hE_sz.trans hSE,
      (hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)).trans
        (polylog_mul_add_one_le (k := k) (cE := cE) (heN n)),
      hdel.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hE_len.trans (by gcongr))) 1)⟩

/-- Core `NCᵏ` (`k ≥ 1`) simulation: given `circuitEvalLanguage ∈ NC k` and
`HasSuperpolySavingsNCSAT k`, any quasilinear succinct 3-CNF family with polynomial-size De Morgan
witnesses lies in `NTIME(2 ^ n / (n + 1) ^ (e + 1))` via `verifyAndOutputCertBM`. -/
private theorem mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT
    {k : ℕ} (hk : 1 ≤ k) (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) (e : ℕ)
    {H : Set (List Bool)} {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    (hq_le : ∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hr_le : ∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c)
    (hD_sz : ∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c)
    (hred : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable)
    {s : ℕ → ℕ} (hs_pb : PolynomiallyBounded s)
    (hs_wit : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (r x) 1, W.size ≤ s x.length ∧
      (SuccinctVerifier.toCNF (D x)).eval (fun y => W.eval Boolean.interpretation y 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ (e + 1)) := by
  classical
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp hs_pb
  let s_cap (x : List Bool) : ℕ := Cs * (x.length + 1) ^ ds
  let qr_bd (n : ℕ) : ℕ := (c + 1) * n + (3 * c + 1)
  let S_B (n : ℕ) : ℕ := c * (n + 1) ^ c + c + 3 * (Cs * (n + 1) ^ ds) + 17
  let L_W (n : ℕ) : ℕ := 3 * (qr_bd n + Cs * (n + 1) ^ ds + 1) ^ 2
  obtain ⟨sE_bd, dE_bd, L_E, d_s, c_d, hLE_pb, hsE_x_pt, hdE_x_pt, hLE_pt, hd_s, hdep_comb,
      hEnv_eval⟩ :=
    exists_ncWireEvalEnv hk hEval_NC qr_bd S_B (by polytime [qr_bd]) (by polytime [S_B])
  let ℓ_of (n : ℕ) : ℕ := 2 * L_W n + 1 + L_E n
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    SuccinctVerifier.certificateCircuit (D p.1) (s_cap p.1) (undelimit p.2)
  let Q_unpad (p : List Bool × List Bool) : Circuit Boolean.signature (q p.1) 1 :=
    verifyAndOutputCertBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length) (dropDelimited p.2)
  let query (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨max (q p.1) (p.1.length + 1), padInputsBM (Q_unpad p) (p.1.length + 1)⟩
  have hℓ_pt : ComputableInPolyTime (fun x : List Bool => ℓ_of x.length) encBits encUnary :=
    ComputableInPolyTime.unary_add' (by polytime [L_W, qr_bd]) hLE_pt
  have hquery_pt : ComputableInPolyTime query (encProd encBits encBits) (Boolean.encCircuit 1) := by
    let encP := encProd encBits encBits
    have hB_code :=
      (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp
        (SuccinctVerifier.computableInPolyTime_certificateCircuit (enc := encP)
          (q := fun p : List Bool × List Bool => q p.1) (r := fun p => r p.1) (D := fun p => D p.1)
          (s := fun p => s_cap p.1) (w := fun p => undelimit p.2)
          (by polytime) (by polytime) (by polytime [s_cap]) (by polytime) (by polytime))
    exact computableInPolyTime_padInputsBM (by polytime) (by polytime)
      ((computableInPolyTime_verifyAndOutputCertBM B_fn
        (sE := fun p : List Bool × List Bool => sE_bd p.1.length)
        (dE := fun p : List Bool × List Bool => dE_bd p.1.length)
        (by polytime) hB_code (by polytime) (by polytime)).comp
        (by polytime : ComputableInPolyTime
          (fun p : List Bool × List Bool => (p, dropDelimited p.2)) encP (encProd encP encBits)))
  have hB_sz (x w : List Bool) : (B_fn (x, w)).size ≤ S_B x.length :=
    (SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) (undelimit w)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (hD_sz x) _) 17)
  have hq_size (x w : List Bool) : (query (x, w)).2.size ≤ ((query (x, w)).1 + 1) ^ d_s :=
    ((size_padInputsBM _ _).trans_le ((size_verifyAndOutputCertBM_le _ _ _ _).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (hB_sz x w)) _) 2))).trans
      (hd_s x.length _ (le_max_right _ _))
  have hq_depth (x w : List Bool) :
      (query (x, w)).2.depth ≤ c_d * (Nat.log 2 (query (x, w)).1 + 1) ^ k :=
    ((depth_padInputsBM_le _ _).trans (depth_verifyAndOutputCertBM_le _ _ _ _)).trans
      (hdep_comb x.length _ _ ((Nat.le_succ _).trans (le_max_right _ _)) (hB_sz x w))
  obtain ⟨sat, T_sat, S_sat, hsatO, hsat_spec, hsat_time⟩ := hSAT d_s c_d
  obtain ⟨M_sat, hM_sat⟩ := hsat_time ((c + 1) + e + 3)
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tq, Sq, hTq, _, hqO⟩ := hquery_pt.exists_computableInO
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_of x.length ∧
      (!sat (query (x, w))) = true} = H := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hsat_iff (w : List Bool) : ((!sat (query (x, w))) = true) ↔
        ∃ E, decodeWireEvalBM (q x) (B_fn (x, w)).size (sE_bd x.length) (dE_bd x.length)
            (dropDelimited w) = some E ∧
          E.eval Boolean.interpretation = (B_fn (x, w)).program.eval Boolean.interpretation ∧
          (⟨q x, B_fn (x, w)⟩ ∉ CircuitSAT) := by
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hsat_spec _ (hq_size x w) (hq_depth x w)]
      exact (padInputsBM_notMem_CircuitSAT_iff _).trans
        (not_mem_CircuitSAT_verifyAndOutputCertBM_iff _ _ _ _)
    refine ⟨fun ⟨w, _, hacc⟩ => ?_, fun hxH => ?_⟩
    · obtain ⟨_, -, -, hB_unsat⟩ := (hsat_iff w).mp hacc
      obtain ⟨_, -, hWsat⟩ :=
        (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff _ _ _).mp hB_unsat
      exact (hred x).mpr ⟨_, hWsat⟩
    · obtain ⟨W, hWsz, hWsat⟩ := hs_wit x hxH
      have hW_cap : W.size ≤ s_cap x := hWsz.trans (hCs x.length)
      let uW := Boolean.certificate (r x) (s_cap x) W.code.1 (W.outputs 0).toNat
      have hlenW : uW.length ≤ L_W x.length := witness_cert_length_le hr_le x hW_cap
      let B := SuccinctVerifier.certificateCircuit (D x) (s_cap x) uW
      obtain ⟨E, hE_eval, hE_sz', hE_dep', hE_len'⟩ :=
        hEnv_eval x.length (q x) B (quasilinear_le_linear hq_le x)
          (by simpa only [B, B_fn, undelimit_delimit] using hB_sz x (delimit uW))
      let uE := delimit (Boolean.encCode E.code)
      have hlenP : (delimit uW ++ uE).length = 2 * uW.length + 1 + uE.length := by enc_len
      let pad := List.replicate (ℓ_of x.length - (delimit uW ++ uE).length) false
      let w := delimit uW ++ (uE ++ pad)
      refine ⟨w, ?_, (hsat_iff w).mpr ?_⟩
      · simp only [w, pad, uE, ℓ_of, List.length_append, List.length_replicate] at hlenP ⊢
        omega
      · rw [show B_fn (x, w) = B from congrArg (SuccinctVerifier.certificateCircuit (D x) (s_cap x))
            (by simp only [w, undelimit_delimit_append]),
          show dropDelimited w = uE ++ pad by simp only [w, dropDelimited_delimit_append]]
        exact ⟨E, decodeWireEvalBM_frame_append E hE_sz' hE_dep' _, hE_eval,
          (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) uW).mpr
            ⟨W, by simpa only [List.append_nil] using
              SuccinctVerifier.decodeCertificate_certificate_append W hW_cap [], hWsat⟩⟩
  exact mem_NTIME_div_pow_of_sat_query (ℓ_of := ℓ_of)
    (by fun_prop : PolynomiallyBounded (fun n =>
      2 * (3 * ((c + 1) * n + (3 * c + 1) + Cs * (n + 1) ^ ds + 1) ^ 2) + 1 + L_E n))
    hTℓ hTq hLO hqO hsatO hq_le (fun _ _ => rfl)
    (fun x w hMs => hM_sat _ hMs (hq_size x w) (hq_depth x w)) hlang

private theorem exists_mem_P_notMem_NC_zero :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 0 :=
  let ⟨L, hLP, hLnot⟩ := exists_mem_P_notMem_AC0
  ⟨L, hLP, fun h => hLnot (AC_zero ▸ NC_subset_AC 0 h)⟩

/-- **Williams's Theorem 3.2 witness-circuit hardness for `NCᵏ`** ([Williams2010],
Theorem 3.2; [Williams2014], Theorem 3.2): if `circuitEvalLanguage ∈ NC k` and
`HasSuperpolySavingsNCSAT k`, some `H ∈ NTIME(2 ^ n)` has a quasilinear succinct 3-CNF decoder
(`2 ^ |x| * poly(|x|)` clauses and variables, i.e., `q x, r x ≤ |x| + c * log₂(|x| + 2) + c`, with
decoder circuit size `(D x).size ≤ c * (|x| + 1) ^ c + c`) whose witnesses require superpolynomial
De Morgan circuits. -/
theorem exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT
    {k : ℕ} (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ (H : Set (List Bool)) (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))) (c : ℕ),
      H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, r x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
      (∀ x, (D x).size ≤ c * (x.length + 1) ^ c + c) ∧
      (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      ∀ s : Polynomial ℕ, ∃ x ∈ H,
        ∀ f : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨L, hLP, hLnot⟩ := exists_mem_P_notMem_NC_zero
    exact False.elim (hLnot ((PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hEval_NC).1 ▸
      mem_PPolyOn_encBits_iff.mp (P_subset_PPolyOn hLP)))
  obtain ⟨e, H, q, r, D, c, hH_mem, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, -⟩ :=
    exists_hard_NTIME_quasilinear
  refine ⟨H, q, r, D, c, hH_mem, hq, hr, hD, hq_le, hr_le, hD_sz, hred, fun s => ?_⟩
  by_contra! hsmall
  refine hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT hk hEval_NC hSAT e D c hq hr hD
    hq_le hr_le hD_sz hred (s := fun n => s.eval n) (PolynomiallyBounded.polynomial_eval s)
    fun x hxH => ?_)
  obtain ⟨f, hf_sat, hf_comp⟩ := hsmall x hxH
  obtain ⟨W, hW_comp, hW_sz⟩ := complexity_le_iff.mp hf_comp
  exact ⟨W, hW_sz, (congrArg (SuccinctVerifier.toCNF (D x)).eval
    (funext (Circuit.computes_single_iff.mp hW_comp))).trans hf_sat⟩

private example {k : ℕ} (hEval_NC : circuitEvalLanguage ∈ NC k)
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ (q r : List Bool → ℕ)
      (D : ∀ x : List Bool, Circuit Boolean.signature (q x) (3 * (r x + 1))),
      (decoderWitnessLanguage D : Set (List Bool)) ∈ ENP encBits := by
  obtain ⟨_, q, r, D, _, _, hq, hr, hD, hq_le, -, -, -, -⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT hEval_NC hSAT
  exact ⟨q, r, D, decoderWitnessLanguage_mem_ENP D hq hr hD (quasilinear_le_linear hq_le)⟩

/-- **Williams's `E^NP ⊄ NCᵏ` from fast `NCᵏ`-`CircuitSAT`**. -/
theorem exists_mem_ENP_notMem_NC_of_fast_NC_SAT {k : ℕ}
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ NC k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨L, hLP, hLnot⟩ := exists_mem_P_notMem_NC_zero
    exact ⟨L, E_subset_ENP encBits (P_subset_E hLP), hLnot⟩
  by_contra hAll; push Not at hAll
  have hEval_NC : circuitEvalLanguage ∈ NC k :=
    hAll circuitEvalLanguage (E_subset_ENP encBits (P_subset_E circuitEvalLanguage_mem_P))
  obtain ⟨e, H, q, r, D, c, _, hH_not, hq, hr, hD, hq_le, hr_le, hD_sz, hred, hWL_ENP⟩ :=
    exists_hard_NTIME_quasilinear
  obtain ⟨s_wit, hs_pb, hs_wit⟩ :=
    exists_poly_witness_of_witnessLanguage_mem_PPoly D c hr_le hred
      (NC_subset_PPoly k (hAll _ hWL_ENP))
  exact hH_not (mem_NTIME_div_pow_of_poly_witness_of_fast_NC_SAT hk hEval_NC hSAT e D c hq hr hD
    hq_le hr_le hD_sz hred hs_pb hs_wit)

/-- **Williams's `NEXP ⊄ NCᵏ` from fast `NCᵏ`-`CircuitSAT`** (covers `NC¹` at `k = 1`). -/
theorem exists_mem_NEXP_notMem_NC_of_fast_NC_SAT {k : ℕ}
    (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  by_contra hAll; push Not at hAll
  have hEval_NC := hAll _ (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨H, q, r, D, _, _, hq, hr, hD, _, _, _, hred, hhard⟩ :=
    exists_hard_deMorgan_witness_of_circuitEval_mem_NC_of_fast_NC_SAT hEval_NC hSAT
  obtain ⟨cW, hcW⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun L hL => NC_subset_PPoly k (hAll L hL)) D hq hr hD
  obtain ⟨x, hxH, hgt⟩ := hhard (Polynomial.C cW * (Polynomial.X + 1) ^ cW)
  obtain ⟨f, hf_sat, hf_le⟩ := hcW x ((hred x).mp hxH)
  exact (not_lt_of_ge (by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using hf_le)) (hgt f hf_sat)

/-- Subexponential strengthening: for `t ≥ 1`, `HasSuperpolySavingsNCSAT k` implies
**`NTIME(2 ^ Nat.nthRoot t n) ⊄ NC k`**. -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_NC_of_fast_NC_SAT {k t : ℕ}
    (ht : 1 ≤ t) (hSAT : HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_fast_NC_SAT hSAT
  exact hnot (NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC ht hAll L hL)

private theorem exists_NEXP_subset_NC_of_NEXP_subset_iUnion_NC
    (hAll : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ⋃ k, NC k) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k := by
  have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hEval_u
  have hEval_NC : circuitEvalLanguage ∈ NC (max k₀ 1) := NC_mono (le_max_left k₀ 1) hk₀
  have hEq : NCPoly = NC (max k₀ 1) := (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hEval_NC).2
  exact ⟨max k₀ 1, le_max_right k₀ 1, fun L hL =>
    hEq ▸ mem_NCPoly_iff.mpr (Set.mem_iUnion.mp (hAll L hL))⟩

/-- **Williams's `NEXP ⊄ ⋃ k, NC k` (`NC/poly`) from fast `NCᵏ`-`CircuitSAT` for all `k ≥ 1`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT
    (hSAT : ∀ k : ℕ, 1 ≤ k → HasSuperpolySavingsNCSAT k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨k₁, hk₁, hNC⟩ := exists_NEXP_subset_NC_of_NEXP_subset_iUnion_NC hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_fast_NC_SAT (hSAT k₁ hk₁)
  exact hnot (hNC L hL)

end ExactSATBridges

/-! ### 4. PCP-free IKW-Regime Subexponential White-Box `CAPP` Lower Bounds -/

section SubexpCAPPBridges

/-- Amplified `(7 / 8, 1 / 8)` uniform De Morgan `MA` circuit environment for `expLazyDiagonal 1`
under `NEXP ⊆ P/poly` ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2). -/
private theorem exists_amplified_MA_env (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) :
    ∃ (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
      (C_v C_p d_p C_q d_q : ℕ),
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ n, p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p) ∧
      (∀ n, q_ma.eval n ≤ C_q * (n + 1) ^ d_q) ∧
      (∀ x y : List Bool, y.length ≤ q_ma.eval x.length →
        (C_ma (delimit x ++ y)).size ≤
          C_v * (2 * x.length + 1 + C_q * (x.length + 1) ^ d_q + 1) ^ C_v + C_v) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (x ∈ expLazyDiagonal 1 → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤ ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ P) ∧
        (x ∉ expLazyDiagonal 1 → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
            (2 : ℚ) ^ P ≤ (1 : ℚ) / 8) := by
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_of_mem_NEXP hNEXP_PPoly
      (NE_subset_NEXP (mem_NE_iff.mpr ⟨24, expLazyDiagonal_mem_NTIME 1⟩))
  obtain ⟨C_p, d_p, hCp⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded (fun n => p_ma.eval n + n + 1) by fun_prop)
  obtain ⟨C_q, d_q, hCq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q_ma)
  refine ⟨q_ma, p_ma, C_ma, C_v, C_p, d_p, C_q, d_q, hC_code, hCp, hCq, fun x y hy => ?_, hC_gap⟩
  have hulen : (delimit x ++ y).length ≤ 2 * x.length + 1 + C_q * (x.length + 1) ^ d_q := by
    have hlen : (delimit x ++ y).length = 2 * x.length + 1 + y.length := by enc_len
    have := hCq x.length
    omega
  exact (hC_sz (delimit x ++ y)).trans (by gcongr)

/-- Contradicts `expLazyDiagonal 1 ∉ NTIME(2 ^ n)` given a nondeterministic verifier
`chk ∘ est ∘ mk` whose witness length, circuit builder `mk`, and checker `chk` are polynomial-time
and whose estimator `est` runs in time `O(2 ^ Nat.nthRoot (d_p + 1) (C_p * (n + 1) ^ d_p))` plus
linear overhead in the encoded query length. -/
private theorem false_of_expLazyDiagonal_subexp_verifier
    {mid res : Type} {encMid : mid ↪ List Bool} {encRes : res ↪ List Bool}
    {ℓ_len : ℕ → ℕ} {mk : List Bool × List Bool → mid} {est : mid → res} {chk : res → Bool}
    {T_est S_est : mid → ℕ} {C_p d_p K_t K_m : ℕ}
    (hℓ_pb : PolynomiallyBounded ℓ_len)
    (hℓ_pt : ComputableInPolyTime (fun x : List Bool => ℓ_len x.length) encBits encUnary)
    (hmk_pt : ComputableInPolyTime mk (encProd encBits encBits) encMid)
    (hestO : ComputableInOWithOutput est encMid encRes T_est S_est)
    (hchk_pt : ComputableInPolyTime chk encRes encBool)
    (hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_len x.length ∧
      chk (est (mk (x, w))) = true} = expLazyDiagonal 1)
    (hT_est : ∀ x w : List Bool, w.length = ℓ_len x.length →
      T_est (mk (x, w)) ≤
        K_t * (2 ^ Nat.nthRoot (d_p + 1) (C_p * (x.length + 1) ^ d_p) + 1) +
          K_m * ((encMid (mk (x, w))).length + 1)) :
    False := by
  obtain ⟨Tℓ, Sℓ, hTℓ, _, hLO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨Tm, Sm, hTm, _, hmkO⟩ := hmk_pt.exists_computableInO
  obtain ⟨Tc, Sc, hTc, _, hchkO⟩ := hchk_pt.exists_computableInO
  obtain ⟨Cℓ, dℓ, hCℓ⟩ := hTℓ.exists_le
  obtain ⟨Cm, dm, hCm⟩ := hTm.exists_le
  obtain ⟨Cc, dc, hCc⟩ := hTc.exists_le
  obtain ⟨C_ml, hC_ml⟩ := hmkO.length_le_time
  obtain ⟨C_el, hC_el⟩ := hestO.length_le_time
  obtain ⟨C_len, d_len, hC_len⟩ := polynomiallyBounded_iff_le.mp hℓ_pb
  let p_tm (n : ℕ) : ℕ := Cm * (2 * n + 1 + C_len * (n + 1) ^ d_len + 1) ^ dm
  let p_mid (n : ℕ) : ℕ := K_m * (C_ml * (p_tm n + 1) + 1)
  let p_out (n : ℕ) : ℕ := C_el * (p_mid n + 1) + 1
  let p_pre (n : ℕ) : ℕ := n + Cℓ * (n + 1) ^ dℓ + p_tm n + p_mid n + Cc * 2 ^ dc * p_out n ^ dc
  let K_sub : ℕ := K_t + Cc * 2 ^ dc * (C_el * K_t) ^ dc
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * p_pre n < 2 ^ n :=
    PolynomiallyBounded.eventually_lt_two_pow (by dsimp only [p_pre, p_out, p_mid, p_tm]; fun_prop)
  have hev2 :=
    Nat.eventually_poly_two_pow_nthRoot_le_two_pow (Nat.lt_succ_self d_p) C_p K_sub (max dc 1)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and hev2)
  have hH_in : expLazyDiagonal 1 ∈ NTIME encBits (fun n => 2 ^ n) := by
    rw [← hlang]
    refine setOf_exists_mem_NTIME_of_eventually (M₀ := M₀) (C₀ := 2) hLO
      (hchkO.comp (hestO.comp hmkO)) fun x w hbig hw => ?_
    rw [encBits_apply] at hbig ⊢
    obtain ⟨hpre_lt, hsub_le⟩ := hM₀ x.length hbig
    set A := 2 ^ Nat.nthRoot (d_p + 1) (C_p * (x.length + 1) ^ d_p)
    have h1 : Tℓ x ≤ Cℓ * (x.length + 1) ^ dℓ := by simpa only [encBits_apply] using hCℓ x
    have h2 : Tm (x, w) ≤ p_tm x.length :=
      (hCm (x, w)).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left (by
        have : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + w.length := by enc_len
        have := hC_len x.length
        omega) dm))
    have hmid : (encMid (mk (x, w))).length ≤ C_ml * (p_tm x.length + 1) :=
      (hC_ml (x, w)).trans (Nat.mul_le_mul_left C_ml (Nat.add_le_add_right h2 1))
    have hT : T_est (mk (x, w)) ≤ K_t * (A + 1) + p_mid x.length :=
      (hT_est x w hw).trans (Nat.add_le_add_left (Nat.mul_le_mul_left K_m (by omega)) _)
    have hL : (encRes (est (mk (x, w)))).length + 1 ≤ p_out x.length + C_el * K_t * (A + 1) := by
      have := hC_el (mk (x, w))
      dsimp only [p_out]
      nlinarith
    have hpow_add (a b : ℕ) : (a + b) ^ dc ≤ 2 ^ dc * (a ^ dc + b ^ dc) := by
      have hle : a + b ≤ 2 * max a b := by omega
      have hmax : (max a b) ^ dc ≤ a ^ dc + b ^ dc := by
        rcases le_total a b with h | h <;> simp [h]
      exact ((Nat.pow_le_pow_left hle dc).trans_eq (mul_pow 2 _ dc)).trans (by gcongr)
    have hTc_le : Tc (est (mk (x, w))) ≤ Cc * 2 ^ dc * p_out x.length ^ dc +
        Cc * 2 ^ dc * (C_el * K_t) ^ dc * (A + 1) ^ max dc 1 := by
      have hsub_pow : (C_el * K_t * (A + 1)) ^ dc ≤ (C_el * K_t) ^ dc * (A + 1) ^ max dc 1 :=
        (mul_pow _ _ _).le.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos A) (le_max_left dc 1)))
      have h1 := (hCc _).trans
        (Nat.mul_le_mul_left Cc ((Nat.pow_le_pow_left hL dc).trans (hpow_add _ _)))
      nlinarith [Nat.mul_le_mul_left (Cc * 2 ^ dc) hsub_pow]
    have hT_pow := Nat.mul_le_mul_left K_t (Nat.le_self_pow (by omega : max dc 1 ≠ 0) (A + 1))
    have hsub_tot : K_t * (A + 1) + Cc * 2 ^ dc * (C_el * K_t) ^ dc * (A + 1) ^ max dc 1 ≤
        2 ^ x.length := by
      dsimp only [K_sub] at hsub_le
      nlinarith
    dsimp only [Function.comp_apply, p_pre] at hpre_lt ⊢
    omega
  exact expLazyDiagonal_notMem_NTIME 1 (by simpa only [one_mul] using hH_in)

/-- **PCP-free IKW-regime subexponential white-box `CAPP` implies `NEXP ⊄ P/poly`**
([ImpagliazzoKabanetsWigderson2002]): `±(1 / 6)`-error white-box `CAPP` in time
`O(2 ^ Nat.nthRoot r_exp n)` for all `d_s` and `r_exp ≥ 1` implies `NEXP ⊄ P/poly`. -/
theorem exists_mem_NEXP_notMem_PPoly_of_forall_subexp_CAPP
    (hCAPP : HasForallSubexpDeMorganCAPP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll; push Not at hAll
  obtain ⟨q_ma, p_ma, C_ma, C_v, C_p, d_p, C_q, d_q, hC_code, hCp, _, hC_sz_d, hC_gap⟩ :=
    exists_amplified_MA_env (fun L hL => mem_PPolyOn_encBits_iff.mpr (hAll L hL))
  obtain ⟨d_s, hd_s⟩ := exists_pow_of_poly_at_ge_one
    (f := fun n => C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v) (by fun_prop)
  obtain ⟨est, T_est, _, C_est, hestO, hest_spec⟩ := hCAPP d_s (d_p + 1) (Nat.succ_pos d_p)
  let mkCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    let u := delimit p.1 ++ p.2
    ⟨p_ma.eval (undelimit u).length + (undelimit u).length + 1, C_ma u⟩
  have hmk_pt : ComputableInPolyTime mkCirc (encProd encBits encBits) (Boolean.encCircuit 1) := by
    have hu : ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.of_eq fun _ => rfl
    exact ((show ComputableInPolyTime (fun p : List Bool × List Bool =>
        p_ma.eval (undelimit (delimit p.1 ++ p.2)).length +
          (undelimit (delimit p.1 ++ p.2)).length + 1) (encProd encBits encBits) encUnary by
        polytime).prod (hC_code.comp hu)).of_enc_eq fun p => by rw [Boolean.encCircuit_apply]; rfl
  have hsz_ok (x y : List Bool) (hy : y.length = q_ma.eval x.length) :
      (mkCirc (x, y)).2.size ≤ ((mkCirc (x, y)).1 + 1) ^ d_s :=
    (hC_sz_d x y hy.le).trans
      (hd_s x.length _ (by simp only [mkCirc, undelimit_delimit_append]; omega))
  have hlang : {x : List Bool | ∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true} = expLazyDiagonal 1 := by
    ext x
    change (∃ y : List Bool, y.length = q_ma.eval x.length ∧
      decide ((1 : ℚ) / 2 ≤ est (mkCirc (x, y))) = true) ↔ x ∈ expLazyDiagonal 1
    simp only [decide_eq_true_eq]
    have herr_at (y : List Bool) (hy : y.length = q_ma.eval x.length) :
        |est (mkCirc (x, y)) - ((mkCirc (x, y)).2.satCount Boolean.interpretation : ℚ) /
          (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6 := by
      have h := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).1
      rwa [congrArg ((2 : ℚ) ^ ·) (show (mkCirc (x, y)).1 = p_ma.eval x.length + x.length + 1 by
        simp only [mkCirc, undelimit_delimit_append])] at h
    refine ⟨fun ⟨y, hy, hge⟩ => ?_, fun hxH => ?_⟩
    · by_contra hxnot
      have := (hC_gap x).2 hxnot y hy; have := (abs_le.mp (herr_at y hy)).2; linarith
    · obtain ⟨y, hy, hgap⟩ := (hC_gap x).1 hxH
      have := (abs_le.mp (herr_at y hy)).1; exact ⟨y, hy, by linarith⟩
  exact false_of_expLazyDiagonal_subexp_verifier (ℓ_len := fun n => q_ma.eval n)
    (chk := fun r : ℚ => decide ((1 : ℚ) / 2 ≤ r))
    (PolynomiallyBounded.polynomial_eval q_ma) (by polytime) hmk_pt hestO (by polytime) hlang
    (C_p := C_p) (d_p := d_p) (K_t := C_est) (K_m := 0) fun x y hy => by
    have hT := (hest_spec (mkCirc (x, y)) (hsz_ok x y hy)).2
    have hq_le : (mkCirc (x, y)).1 ≤ C_p * (x.length + 1) ^ d_p := by
      simpa only [mkCirc, undelimit_delimit_append] using hCp x.length
    have hnr : 2 ^ Nat.nthRoot (d_p + 1) (mkCirc (x, y)).1 ≤
        2 ^ Nat.nthRoot (d_p + 1) (C_p * (x.length + 1) ^ d_p) :=
      Nat.pow_le_pow_right two_pos (Nat.nthRoot_mono (Nat.succ_ne_zero d_p) hq_le)
    nlinarith only [hT, hnr]

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` implies `NEXP ⊄ NCᵏ`**
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Lemma 3.1): `±(1 / 6)`-error white-box
`NCᵏ`-`CAPP` in time `O(2 ^ Nat.nthRoot r_exp n)` for all `d_s`, `c_d`, and `r_exp ≥ 1`
implies `NEXP ⊄ NC k`. -/
theorem exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP {k : ℕ}
    (hCAPP : HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨L, hLP, hLnot⟩ := exists_mem_P_notMem_NC_zero
    exact ⟨L, EXP_subset_NEXP (E_subset_EXP (P_subset_E hLP)), hLnot⟩
  classical
  by_contra! hAll
  obtain ⟨q_ma, p_ma, C_ma, C_v, C_p, d_p, C_q, d_q, hC_code, hCp, _, hC_sz_d, hC_gap⟩ :=
    exists_amplified_MA_env fun L hL => mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  obtain ⟨sE_bd, dE_bd, L_E, d_s, c_d, hLE_pb, hsE_x_pt, hdE_x_pt, hLE_x_pt, hd_s, hdep_comb,
      hEnv_eval⟩ := exists_ncWireEvalEnv hk
    (hAll _ (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))))
    (fun n => C_p * (n + 1) ^ d_p) S_B (by polytime) (by polytime [S_B])
  obtain ⟨est, T_est, _, C_est, hestO, hest_spec⟩ := hCAPP d_s c_d (d_p + 1) (Nat.succ_pos d_p)
  let pairU (p : List Bool × List Bool) := delimit p.1 ++ p.2.take (q_ma.eval p.1.length)
  let q_u (p : List Bool × List Bool) :=
    p_ma.eval (undelimit (pairU p)).length + (undelimit (pairU p)).length + 1
  let B_fn (p : List Bool × List Bool) : Circuit Boolean.signature (q_u p) 1 := C_ma (pairU p)
  let tailW (p : List Bool × List Bool) := p.2.drop (q_ma.eval p.1.length)
  let badCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, verifyCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length) (tailW p)⟩
  let outCirc (p : List Bool × List Bool) : Σ n, Circuit Boolean.signature n 1 :=
    ⟨q_u p, outputCircuitBM (B_fn p) (sE_bd p.1.length) (dE_bd p.1.length) (tailW p)⟩
  let pairCheck (r : ℚ × ℚ) : Bool := decide (r.1 ≤ (1 : ℚ) / 6) && decide ((2 : ℚ) / 3 ≤ r.2)
  have hbad_out_pt : ComputableInPolyTime (fun p : List Bool × List Bool => (badCirc p, outCirc p))
      (encProd encBits encBits) (encProd (Boolean.encCircuit 1) (Boolean.encCircuit 1)) := by
    let encP := encProd encBits encBits
    have hB_code := hC_code.comp ((by polytime : ComputableInPolyTime
      (fun p => (p.1, p.2.take (q_ma.eval p.1.length))) encP encP).of_enc_eq fun _ => rfl)
    have harg : ComputableInPolyTime (fun p => (p, tailW p)) encP (encProd encP encBits) := by
      polytime [tailW]
    exact ((computableInPolyTime_verifyCircuitBM B_fn (sE := fun p => sE_bd p.1.length)
      (dE := fun p => dE_bd p.1.length) (by polytime [q_u]) hB_code (by polytime)
      (by polytime)).comp harg).prod ((computableInPolyTime_outputCircuitBM B_fn
        (sE := fun p => sE_bd p.1.length) (dE := fun p => dE_bd p.1.length) (by polytime [q_u])
        hB_code (by polytime) (by polytime)).comp harg)
  have hB_sz (x w : List Bool) := hC_sz_d x (w.take (q_ma.eval x.length)) (List.length_take_le _ _)
  have hEst (x w : List Bool) (C : Circuit Boolean.signature (q_u (x, w)) 1)
      (hsz : C.size ≤ sE_bd x.length + 8 * S_B x.length + 2)
      (hdep : C.depth ≤ dE_bd x.length + Nat.clog 2 (B_fn (x, w)).size + 5) :
      |est ⟨_, C⟩ - (C.satCount Boolean.interpretation : ℚ) /
        (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1)| ≤ 1 / 6 ∧
      T_est ⟨_, C⟩ ≤ C_est * 2 ^ Nat.nthRoot (d_p + 1) (C_p * (x.length + 1) ^ d_p) + C_est := by
    have hq : q_u (x, w) = p_ma.eval x.length + x.length + 1 := by
      simp only [q_u, pairU, undelimit_delimit_append]
    have hspec := hest_spec ⟨_, C⟩
      ((by omega : C.size ≤ 2 * sE_bd x.length + 8 * S_B x.length + 2).trans
        (hd_s x.length (q_u (x, w)) (by omega)))
      (hdep.trans (hdep_comb x.length (q_u (x, w)) _ (by omega) (hB_sz x w)))
    refine ⟨congrArg ((2 : ℚ) ^ ·) hq ▸ hspec.1, hspec.2.trans ?_⟩
    gcongr
    exact Nat.nthRoot_mono (Nat.succ_ne_zero d_p) (hq.le.trans (hCp x.length))
  have hbad_ok (x w : List Bool) := hEst x w (badCirc (x, w)).2
    ((size_verifyCircuitBM_le _ _ _ _).trans
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (hB_sz x w)) _) (by decide)))
    ((depth_verifyCircuitBM_le _ _ _ _).trans (Nat.add_le_add_left (by decide) _))
  have hout_ok (x w : List Bool) := hEst x w (outCirc (x, w)).2
    ((size_outputCircuitBM_le _ _ _ _).trans (Nat.add_le_add (Nat.le_add_right _ _) (by decide)))
    ((depth_outputCircuitBM_le _ _ _ _).trans (Nat.add_le_add (Nat.le_add_right _ _) (by decide)))
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = q_ma.eval x.length + L_E x.length ∧
      pairCheck (est (badCirc (x, w)), est (outCirc (x, w))) = true} = expLazyDiagonal 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, pairCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨w, hw, hbad_le, hout_ge⟩ => ?_, fun hxH => ?_⟩
    · by_contra hxnot
      have hgap := (hC_gap x).2 hxnot (w.take (q_ma.eval x.length)) (by simp [hw])
      have hunion := (div_le_div_of_nonneg_right
          (show ((outCirc (x, w)).2.satCount Boolean.interpretation : ℚ) ≤
              ((B_fn (x, w)).satCount Boolean.interpretation : ℚ) +
              ((badCirc (x, w)).2.satCount Boolean.interpretation : ℚ) by
            exact_mod_cast satCount_outputCircuitBM_le_add_verifyCircuitBM (B_fn (x, w))
              (sE_bd x.length) (dE_bd x.length) (tailW (x, w)))
          (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (p_ma.eval x.length + x.length + 1))).trans_eq
        (add_div _ _ _)
      linarith [(abs_le.mp (hbad_ok x w).1).1, (abs_le.mp (hout_ok x w).1).2]
    · obtain ⟨y, hy_len, hgap⟩ := (hC_gap x).1 hxH
      obtain ⟨E, hE_eval, hE_sz', hE_dep', hE_len'⟩ :=
        hEnv_eval x.length _ (C_ma (delimit x ++ y))
          (by simpa only [undelimit_delimit_append] using hCp x.length) (hC_sz_d x y hy_len.le)
      let uE := delimit (Boolean.encCode E.code)
      let pad := List.replicate (L_E x.length - uE.length) false
      set w := y ++ (uE ++ pad)
      have hBO : (badCirc (x, w)).2.satCount Boolean.interpretation = 0 ∧
          (outCirc (x, w)).2.satCount Boolean.interpretation =
            (C_ma (delimit x ++ y)).satCount Boolean.interpretation := by
        have hdec := decodeWireEvalBM_frame_append E hE_sz' hE_dep' pad
        dsimp only [badCirc, outCirc, B_fn, q_u, tailW]
        have hu : pairU (x, w) = delimit x ++ y := by simp only [pairU, w, ← hy_len, List.take_left]
        rw [show w.drop (q_ma.eval x.length) = uE ++ pad by simp only [w, ← hy_len, List.drop_left]]
        generalize pairU (x, w) = u at hu ⊢
        subst hu
        exact ⟨satCount_verifyCircuitBM_eq_zero_of_decode _ hdec hE_eval,
          satCount_outputCircuitBM_eq_of_decode _ hdec hE_eval⟩
      exact ⟨w, by simp only [w, pad, uE, List.length_append, hy_len, List.length_replicate,
          Nat.add_sub_of_le hE_len'],
        by simpa [hBO.1] using (abs_le.mp (hbad_ok x w).1).2,
        by linarith [(abs_le.mp (hBO.2 ▸ (hout_ok x w).1)).1]⟩
  exact false_of_expLazyDiagonal_subexp_verifier (ℓ_len := fun n => q_ma.eval n + L_E n)
    (chk := pairCheck) (by fun_prop) (ComputableInPolyTime.unary_add' (by polytime) hLE_x_pt)
    hbad_out_pt
      ((hestO.comp (ComputableInOWithOutput.fst _ _)).prod
      (hestO.comp (ComputableInOWithOutput.snd _ _)))
    (by polytime [pairCheck]) hlang (C_p := C_p) (d_p := d_p) (K_t := 2 * C_est) (K_m := 2)
    fun x w _ => by
      dsimp only [Function.comp_apply]
      nlinarith only [(hbad_ok x w).2, (hout_ok x w).2]

/-- **PCP-free IKW-regime subexponential `NCᵏ`-`CAPP` for all `k ≥ 1` implies
`NEXP ⊄ ⋃ k, NC k`**. -/
theorem exists_mem_NEXP_notMem_iUnion_NC_of_forall_subexp_NC_CAPP
    (hCAPP : ∀ k : ℕ, 1 ≤ k → HasForallSubexpNCCAPP k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k := by
  by_contra hAll; push Not at hAll
  obtain ⟨k₁, hk₁, hNC⟩ := exists_NEXP_subset_NC_of_NEXP_subset_iUnion_NC hAll
  obtain ⟨L, hL, hnot⟩ := exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP (hCAPP k₁ hk₁)
  exact hnot (hNC L hL)

end SubexpCAPPBridges

end Cslib.Complexity.AlgorithmsToLowerBounds
