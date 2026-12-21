/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core

import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.CenteredBinomial.Concentration
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Offline-Hint SimplePIR Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface with true offline-hint SimplePIR
(motivated by [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], tracked under `#12909`):

* **CRS**: uniform public matrix `A : Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))` (`sampleCRS :=
  LWE.sampleMatrix c (n κ) (w κ)`), database-independent.
* **Client setup upload**: empty (`HasSetupUploadBound 0`).
* **Server preprocessing / DB hint**: deterministic `H = simplePIRHint D A = D * A` sent as
  `Cslib.Matrix.toBinary H` (`HasHintBound (fun κ => r * n κ * w κ)`).
* **Online upload / download**: `c * w κ` bits upload and `r * w κ` bits download per query
  (`HasUploadBound Q (fun κ => c * w κ)` and `HasDownloadBound Q (fun κ => r * w κ)`), independent
  of the LWE secret dimension `n κ`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROfflineOnline`: the offline-hint SimplePIR
  `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRQueryWordLaw`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIRSimQueryWord`: stateless per-query wire law
  and uniform wire simulator on a shared CRS `A`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRStepLWEDist`: word/typed LWE hybrid
  reduction term for `simplePIROfflineOnline`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRFailureBound`: per-query sampled-noise
  failure bound `2 * exp (-(2 ^ (w - B - 1)) ^ 2 / (η * (c * (2 ^ B - 1) ^ 2)))`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_simplePIROfflineOnline`,
  `hasHintBound_simplePIROfflineOnline`, `hasUploadBound_simplePIROfflineOnline`,
  `hasDownloadBound_simplePIROfflineOnline`: exact unframed fixed-width wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_simplePIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`, hence `IsCorrectFor Q` for every `Q`) under the worst-case
  noise margin `2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROnline_failure_le`: per-query sampled-noise
  failure probability of online retrieval, a Hoeffding tail for the row's accumulated
  centered-binomial noise.
* `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrectFor_simplePIROfflineOnline`: `Q`-query
  statistical correctness with error `Q * simplePIRFailureBound c B (w κ) (η κ)` assuming only
  `B < w κ`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROfflineOnline_multiQueryAdvantage_le`:
  concrete `Q`-query adaptive privacy bound on the **shared CRS `A`**, bounding
  `multiQueryAdvantage` by `2 * Q` single-sample `LWE.advantage` terms.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_simplePIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy under `DecisionLWE`.

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious server observing `ServerView`
  `(A, [], Cslib.Matrix.toBinary (simplePIRHint D A), (q_0, ..., q_{Q-1}))` on a single shared
  public matrix `A`; malicious servers and verifiable PIR are outside scope.
* **Fixed parameters and deterministic strategies**: Database dimensions `(r, c, B)`, database `D`,
  and query count `Q` are fixed outside `κ`, and adaptive query selection uses deterministic
  `AdaptiveQueryStrategy` maps observing `(crs, setupUploadWire, hintWire, priorQueryWires)`
  without shared random coins with the server distinguisher.
* **Sampled noise**: `isStatCorrectFor_simplePIROfflineOnline` analyzes the protocol's own
  `sampleCenteredBinomial` noise sampler; its bound is an original Hoeffding estimate for that law,
  not the noise analysis of [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023]. An inline
  example checks parameters (`c = 1024`, `B = 1`, `w = 10`, `η = 1`) where the worst-case margin
  of `isCorrect_simplePIROfflineOnline` fails while the error is at most `2⁻⁶³`. The bound is the
  trivial `2` when `η = 0`, `c = 0` or `B = 0` (Lean's `x / 0 = 0`), although the failure
  probability is then `0`.
* **Shared distribution**: Correctness (`isCorrect_simplePIROfflineOnline`,
  `isStatCorrectFor_simplePIROfflineOnline`) and multi-query
  adaptive privacy (`simplePIROfflineOnline_multiQueryAdvantage_le`,
  `isMultiQueryCompPrivate_simplePIROfflineOnline`) are proved on the exact same
  `simplePIROfflineOnline` execution trace.
* **Original formalization**: Concrete wire layout, multi-query adaptive reduction, and uniform
  strict-PPT lift are original formalizations motivated by
  [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023] and [Regev2009] (no internal theorem
  numbering from external papers is claimed); growing database/query families and honest-party
  machine runtime certificates remain tracked under `#12909`.

## References

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal

/-! ### 1. Offline-Hint SimplePIR Protocol Definition -/

/-- True offline-hint SimplePIR instantiated as an `OfflineOnlineCPIR` protocol:
* `CRS`: public `c × n` matrix `A` over `ZMod (2 ^ w)` (`LWE.sampleMatrix`).
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: deterministic database-dependent offline hint `H = D * A` (`r * n * w`
  bits).
* `query` / `answer` / `reconstruct`: online `c * w` upload, `r * w` download, and rounding
  reconstruction via `simplePIROnlineQuery`, `simplePIROnlineAnswer`, and
  `simplePIROnlineReconstruct`. -/
@[expose] noncomputable def simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  CRS κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientSetupState _ := Unit
  ServerState _ := Unit
  ClientState κ :=
    _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) ×
      _root_.Matrix (Fin r) (Fin (n κ)) (ZMod (2 ^ w κ))
  QueryState κ := Fin (n κ) → ZMod (2 ^ w κ)
  sampleCRS κ := LWE.sampleMatrix c (n κ) (w κ)
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A _ := ((), Cslib.Matrix.toBinary (simplePIRHint D A))
  clientInit κ _ A hintWire := (A, Cslib.Matrix.ofBinary r (n κ) (w κ) hintWire)
  query κ cst idx := do
    let s ← LWE.sampleVector (n κ) (w κ)
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
    return (cst, s, LWE.serializeSecret (simplePIROnlineQuery B cst.1 s e idx.2))
  answer κ D _ qWord :=
    ((), LWE.serializeSecret (simplePIROnlineAnswer D (LWE.decodeSecret c (w κ) qWord)))
  reconstruct κ idx cst s aWord :=
    simplePIROnlineReconstruct B cst.2 s (LWE.decodeSecret r (w κ) aWord) idx.1

/-! ### 2. Concrete Wire Communication Bounds -/

/-- `simplePIROfflineOnline` sends `0` client-to-server offline setup upload bits. -/
theorem hasSetupUploadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [simplePIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `simplePIROfflineOnline` sends `r * n κ * w κ` offline database-hint bits. -/
theorem hasHintBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasHintBound (fun κ => r * n κ * w κ) := by
  intro κ D crs cst0 setupWire _ _
  simp [simplePIROfflineOnline, Cslib.Matrix.length_toBinary]

private theorem simplePIROfflineOnline_wireBounds (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasUploadBound Q (fun κ => c * w κ) ∧
      (simplePIROfflineOnline n w η r c B).HasDownloadBound Q (fun κ => r * w κ) := by
  have htrace : ∀ κ D (is : Fin Q → Fin r × Fin c)
      (tr : ExecutionTrace (simplePIROfflineOnline n w η r c B) κ Q),
      tr ∈ (ProbComp.eval ((simplePIROfflineOnline n w η r c B).runTrace κ D Q is)).support →
      ∀ k : Fin Q, (tr.queryWires k).length ≤ c * w κ ∧ (tr.answerWires k).length ≤ r * w κ := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := c * w κ) (B_down := r * w κ)
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [simplePIROfflineOnline] at hq ⊢
        supp_cases hq with ⟨s, _, e, _, rfl, rfl, rfl⟩
        exact ⟨(LWE.length_serializeSecret _).le, (LWE.length_serializeSecret _).le⟩)
      Q le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- `simplePIROfflineOnline` uploads `c * w κ` bits per online query (independent of `n κ`). -/
theorem hasUploadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasUploadBound Q (fun κ => c * w κ) :=
  (simplePIROfflineOnline_wireBounds n w η r c B Q).1

/-- `simplePIROfflineOnline` downloads `r * w κ` bits per online query (independent of `n κ`). -/
theorem hasDownloadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasDownloadBound Q (fun κ => r * w κ) :=
  (simplePIROfflineOnline_wireBounds n w η r c B Q).2

/-! ### 4. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `simplePIROfflineOnline`**: whenever
`B < w κ` and `2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ` for every `κ`, every supported
`Q`-query execution reconstructs `D (is k)` for every slot `k : Fin Q`. -/
theorem isCorrect_simplePIROfflineOnline {n w η : ℕ → ℕ} {r c B : ℕ}
    (h : ∀ κ, B < w κ ∧ 2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    (simplePIROfflineOnline n w η r c B).IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, st, hst, rfl⟩
  simp only [simplePIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := simplePIROfflineOnline n w η r c B)
    (Inv := fun _ cst _ => cst = (A, simplePIRHint D A))
    (by simp [simplePIROfflineOnline, Cslib.Matrix.ofBinary_toBinary])
    (fun k hk cst sst qs hInv cst' qst qW hq => by
      rcases hInv with rfl
      simp only [simplePIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, he, rfl, rfl, rfl⟩
      have heBound : ∀ m, (e m).natAbs ≤ η κ := fun m =>
        (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) (e m)).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he m)
      dsimp only [simplePIROfflineOnline]
      rw [LWE.decode_serializeSecret, LWE.decode_serializeSecret]
      refine ⟨rfl, ?_⟩
      exact simplePIROnline_correct D A qst e _ _ (h κ).1 heBound (h κ).2)
    Q le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 4a. Sampled-Noise Statistical Correctness -/

/-- **Per-query sampled-noise failure of SimplePIR online retrieval**: over the protocol's own
noise `e ← replicateFin c (sampleCenteredBinomial η)`, row `i` of the answer to a query for column
`j` is misreconstructed with probability at most `2 * exp (-(2 ^ (w - B - 1))² / (η * V))`, for any
`V` bounding the row's squared entries `∑ k, D (i, k) ^ 2` (in particular the row's own value).
This is an original quantitative bound for the library's centered-binomial noise, not a theorem of
[HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023]. -/
theorem simplePIROnline_failure_le {r c n w B η : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (i : Fin r) (j : Fin c) (hBw : B < w) {V : ℝ}
    (hV : ∑ k : Fin c, ((D (i, k)).val : ℝ) ^ 2 ≤ V) :
    (ProbComp.eval (OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η))).toOuterMeasure
        {e | simplePIROnlineReconstruct B (simplePIRHint D A) s
          (simplePIROnlineAnswer D (simplePIROnlineQuery B A s e j)) i ≠ D (i, j)} ≤
      ENNReal.ofReal (2 * Real.exp (-((2 : ℝ) ^ (w - B - 1)) ^ 2 / (η * V))) := by
  refine le_trans ((ProbComp.eval _).toOuterMeasure.mono fun e he => ?_)
    (ProbComp.replicateFin_sampleCenteredBinomial_weightedSum_tail_le
      (fun k => ((D (i, k)).val : ℤ)) (by simpa only [Int.cast_natCast] using hV) (by positivity))
  change ((2 : ℝ) ^ (w - B - 1)) ≤ |((∑ k, ((D (i, k)).val : ℤ) * e k : ℤ) : ℝ)|
  by_contra hlt
  refine he (simplePIROnline_correct_of_rowError_lt D A s e i j hBw ?_)
  have hnat : (∑ k, ((D (i, k)).val : ℤ) * e k).natAbs < 2 ^ (w - B - 1) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hlt
    exact_mod_cast not_le.mp hlt
  calc 2 ^ (B + 1) * (∑ k, ((D (i, k)).val : ℤ) * e k).natAbs
      < 2 ^ (B + 1) * 2 ^ (w - B - 1) := Nat.mul_lt_mul_of_pos_left hnat (by positivity)
    _ = 2 ^ w := by
      rw [← pow_add]
      congr 1
      omega

/-- Per-query sampled-noise failure bound of offline-online SimplePIR:
`2 * exp (-(2 ^ (w - B - 1)) ^ 2 / (η * (c * (2 ^ B - 1) ^ 2)))`. When `η = 0`, `c = 0` or `B = 0`
the denominator is `0` and Lean's `x / 0 = 0` makes the bound the trivial `2`, although the true
failure probability is then `0` (no noise, or an all-zero database). -/
noncomputable def simplePIRFailureBound (c B w η : ℕ) : ℝ≥0 :=
  Real.toNNReal (2 * Real.exp
    (-((2 : ℝ) ^ (w - B - 1)) ^ 2 / (η * (c * ((2 : ℝ) ^ B - 1) ^ 2))))

/-- Real value of `simplePIRFailureBound`. -/
theorem coe_simplePIRFailureBound (c B w η : ℕ) :
    (simplePIRFailureBound c B w η : ℝ) =
      2 * Real.exp (-((2 : ℝ) ^ (w - B - 1)) ^ 2 / (η * (c * ((2 : ℝ) ^ B - 1) ^ 2))) :=
  Real.coe_toNNReal _ (by positivity)

private theorem sum_sq_val_le {r c B : ℕ} (D : Fin r × Fin c → Fin (2 ^ B)) (i : Fin r) :
    ∑ k : Fin c, ((D (i, k)).val : ℝ) ^ 2 ≤ c * ((2 : ℝ) ^ B - 1) ^ 2 := by
  have hle (k : Fin c) : ((D (i, k)).val : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (D (i, k)).isLt
  calc ∑ k : Fin c, ((D (i, k)).val : ℝ) ^ 2 ≤ ∑ _k : Fin c, ((2 : ℝ) ^ B - 1) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (hle k) 2
    _ = c * ((2 : ℝ) ^ B - 1) ^ 2 := by simp

/-- **`Q`-query statistical correctness of offline-online SimplePIR under sampled noise**: with the
protocol's own centered-binomial noise, `Q` (static) queries all decode correctly except with
probability at most `Q * simplePIRFailureBound c B (w κ) (η κ)`. The only hypothesis is `B < w κ`;
no worst-case noise margin is assumed, so this covers parameters where
`isCorrect_simplePIROfflineOnline` does not apply (noise budget growing like `√c` instead of `c`).
At `η = 0`, `c = 0` or `B = 0` the bound is the trivial `Q * 2` (see `simplePIRFailureBound`).
This is an original quantitative bound for the library's centered-binomial instantiation, not a
theorem of [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], whose analysis uses a
different noise law. -/
theorem isStatCorrectFor_simplePIROfflineOnline {n w η : ℕ → ℕ} {r c B : ℕ}
    (hBw : ∀ κ, B < w κ) (Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).IsStatCorrectFor Q
      (fun κ => Q * simplePIRFailureBound c B (w κ) (η κ)) := by
  intro κ D is
  have h := OfflineOnlineCPIR.closeTo_runQueries_of_stepFailure_le
    (P := simplePIROfflineOnline n w η r c B) (D := D) (is := is)
    (ε := simplePIRFailureBound c B (w κ) (η κ))
    (fun _ A cst _ => cst = (A, simplePIRHint D A))
    (fun A _ _ _ _ => by simp [simplePIROfflineOnline, Cslib.Matrix.ofBinary_toBinary])
    (fun A k hk cst sst hInv cst' qst qW hq => by
      simp only [simplePIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, _, rfl, rfl, rfl⟩
      exact hInv)
    (fun A k hk cst sst hInv => by
      subst hInv
      have hlaw : ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).query κ
          (A, simplePIRHint D A) (is ⟨k, hk⟩))).map fun (_, qst, qW) =>
            (simplePIROfflineOnline n w η r c B).reconstruct κ (is ⟨k, hk⟩)
              (A, simplePIRHint D A) qst
              ((simplePIROfflineOnline n w η r c B).answer κ D sst qW).2) =
          (ProbComp.eval (LWE.sampleVector (n κ) (w κ))).bind fun s =>
            (ProbComp.eval (OracleComp.replicateFin c
              (ProbComp.sampleCenteredBinomial (η κ)))).map fun e =>
                simplePIROnlineReconstruct B (simplePIRHint D A) s
                  (simplePIROnlineAnswer D (simplePIROnlineQuery B A s e (is ⟨k, hk⟩).2))
                  (is ⟨k, hk⟩).1 := by
        simp [simplePIROfflineOnline, pmf_norm]
      refine (congrArg (fun μ : PMF (Fin (2 ^ B)) => μ.toOuterMeasure {D (is ⟨k, hk⟩)}ᶜ)
        hlaw).trans_le (PMF.toOuterMeasure_bind_le _ _ _ fun s => ?_)
      rw [PMF.toOuterMeasure_map_apply]
      exact simplePIROnline_failure_le D A s _ _ (hBw κ) (sum_sq_val_le D _))
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using h

-- At `c = 1024`, `B = 1`, `w = 10`, `η = 1` the worst-case margin of
-- `isCorrect_simplePIROfflineOnline` fails, while the bound of
-- `isStatCorrectFor_simplePIROfflineOnline` is `2 * exp (-64) ≤ 2⁻⁶³`.
private example : ¬ (2 ^ (1 + 1) * (1024 * (2 ^ 1 - 1) * 1) < 2 ^ 10) ∧
    (simplePIRFailureBound 1024 1 10 1 : ℝ) ≤ 1 / 2 ^ 63 := by
  refine ⟨by norm_num, ?_⟩
  have h64 : (2 : ℝ) ^ 64 ≤ Real.exp 64 := by
    calc (2 : ℝ) ^ 64 ≤ Real.exp 1 ^ 64 := by
          gcongr
          linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp 64 := by
          rw [← Real.exp_natCast_mul]
          norm_num
  have hexp : -((2 : ℝ) ^ (10 - 1 - 1)) ^ 2 / (((1 : ℕ) : ℝ) * (((1024 : ℕ) : ℝ) *
      ((2 : ℝ) ^ 1 - 1) ^ 2)) = -64 := by norm_num
  rw [coe_simplePIRFailureBound, hexp, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos 64) (by positivity)]
  linarith

/-! ### 5. Concrete Adaptive `Q`-Query Privacy on Shared CRS `A` -/

/-- Stateless per-query wire sampler for `simplePIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def simplePIRQueryWordLaw {r : ℕ} (n w η c B : ℕ)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  return LWE.serializeSecret (simplePIROnlineQuery B A s e idx.2)

/-- Index-independent uniform query wire simulator for `simplePIROfflineOnline`. -/
@[expose] noncomputable def simplePIRSimQueryWord (c w : ℕ) : ProbComp (List Bool) :=
  LWE.serializeSecret <$> LWE.sampleVector c w

private theorem eval_simplePIRSimQueryWord_eq_sampleList (c w : ℕ) :
    ProbComp.eval (simplePIRSimQueryWord c w) = ProbComp.eval (BitString.sampleList (c * w)) := by
  simp only [simplePIRSimQueryWord, ProbComp.eval_map, LWE.eval_sampleVector,
    BitString.eval_sampleList, LWE.map_toBinary_rowVec_uniform]

private theorem simplePIROfflineOnline_stateless (n w η : ℕ → ℕ) (r c B κ : ℕ) :
    ∀ (crs : (simplePIROfflineOnline n w η r c B).CRS κ)
      (cst0 : (simplePIROfflineOnline n w η r c B).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin r × Fin c),
      let cst := (simplePIROfflineOnline n w η r c B).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((simplePIROfflineOnline n w η r c B).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B crs idx)).map
          (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [simplePIROfflineOnline, simplePIRQueryWordLaw, pmf_norm]

/-- Single-slot LWE hybrid distinguisher on shared CRS `A` and fixed database `D` for slot
`t : Fin Q`. -/
@[expose] noncomputable def simplePIRStepLWEDist (n w η : ℕ → ℕ) (r c B κ Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool)
    (t : Fin Q)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin c → ZMod (2 ^ w κ)) : ProbComp Bool := do
  let hintWire := Cslib.Matrix.toBinary (simplePIRHint D A)
  let hist ← OfflineOnlineCPIR.runIdealLoop (simplePIRSimQueryWord c (w κ)) t.val
  let idx_t := strat.choose t A [] hintWire hist
  let q_t := LWE.serializeSecret
    (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0)
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := simplePIROfflineOnline n w η r c B) A [] hintWire strat
    (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B A)
    (t.val + 1) (Q - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], hintWire, fun k => qs (Fin.cast (by omega) k)⟩

private theorem eval_simplePIR_hybridStepGame_eq_lwe {n w η : ℕ → ℕ} {r c B κ Q : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool)
    (t : Fin Q) (bit : Bool) :
    (simplePIROfflineOnline n w η r c B).hybridStepGame κ D Q strat
        (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B)
        (fun _ => simplePIRSimQueryWord c (w κ)) Adv t bit =
      if bit then
        LWE.randomGame (simplePIRStepLWEDist n w η r c B κ Q D strat Adv t)
      else
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat Adv t) := by
  cases bit
  · simp only [OfflineOnlineCPIR.hybridStepGame, LWE.realGame, LWE.eval_realExperiment,
      simplePIRStepLWEDist, simplePIROfflineOnline, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      LWE.eval_sampleMatrix, ← LWE.eval_errorVector_mod c (w κ) (η κ), simplePIRQueryWordLaw,
      LWE.eval_sampleVector, simplePIROnlineQuery]
    pmf_swap
  · simp only [OfflineOnlineCPIR.hybridStepGame, LWE.randomGame, LWE.eval_randomExperiment,
      simplePIRStepLWEDist, simplePIROfflineOnline, ↓reduceIte, pmf_norm, LWE.eval_sampleMatrix,
      simplePIRSimQueryWord, LWE.eval_sampleVector]
    refine congrArg (PMF.bind _) (funext fun A => ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun hist => ?_)
    let shift : Fin c → ZMod (2 ^ w κ) :=
      fun k => if k = (strat.choose t A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) hist).2
        then lweBlockScale (w κ) B else 0
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift) fun u => _).symm

/-- **Concrete `Q`-query adaptive privacy bound for `simplePIROfflineOnline` on shared CRS `A`**:
for every database `D`, adaptive strategies `strat₀, strat₁`, and distinguisher `Adv`, the
multi-query adaptive distinguishing advantage is bounded by `2 * Q` single-sample `LWE.advantage`
terms over the shared matrix `A`. -/
theorem simplePIROfflineOnline_multiQueryAdvantage_le (n w η : ℕ → ℕ) (r c B κ Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (strat₀ strat₁ : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool) :
    (simplePIROfflineOnline n w η r c B).multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat₀ Adv t)) +
      (∑ t : Fin Q,
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat₁ Adv t)) := by
  have h := OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
    (P := simplePIROfflineOnline n w η r c B) (D := D) (strat₀ := strat₀) (strat₁ := strat₁)
    (sim := fun _ => simplePIRSimQueryWord c (w κ)) (Adv := Adv)
    (simplePIROfflineOnline_stateless n w η r c B κ)
  refine h.trans_eq ?_
  congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [eval_simplePIR_hybridStepGame_eq_lwe strat₀ Adv t false,
      eval_simplePIR_hybridStepGame_eq_lwe strat₀ Adv t true]
    rfl
  · rw [eval_simplePIR_hybridStepGame_eq_lwe strat₁ Adv t false,
      eval_simplePIR_hybridStepGame_eq_lwe strat₁ Adv t true]
    rfl

/-! ### 6. Asymptotic Uniform Strict-PPT Multi-Query Adaptive Privacy -/

/-- Extract the serialized CRS matrix word `Cslib.Matrix.toBinary A` from a serialized LWE
augmented matrix `[b | A]`. -/
def extractSimplePIRCRSWord (c n w : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun row =>
    (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w matWord row (col + 1))

/-- `extractSimplePIRCRSWord` recovers `Cslib.Matrix.toBinary A` from
`Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)`. -/
theorem extractSimplePIRCRSWord_eq {c n w : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    extractSimplePIRCRSWord c n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      Cslib.Matrix.toBinary A := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [extractSimplePIRCRSWord, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val, LWE.binaryEntry_toBinary_augmentedMatrix_succ]

/-- Row-wise raw integer dot product `(D * A)_{i, col}` computed from the serialized CRS word
`crsWord`. -/
private def simplePIRHintEntry {r c : ℕ} (n w B : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (crsWord : List Bool) (i : Fin r) (col : ℕ) : ℕ :=
  ((List.finRange c).map fun j : Fin c =>
    (D (i, j)).val * Cslib.Matrix.binaryEntry n w crsWord j.val col).sum

/-- Recompute the serialized offline database hint word `Cslib.Matrix.toBinary (simplePIRHint D A)`
in polynomial time from the serialized CRS word `crsWord` and fixed database `D`. -/
private def computeSimplePIRHintWord {r c B : ℕ} (n w : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B)) (crsWord : List Bool) : List Bool :=
  ((List.finRange r).map fun i : Fin r =>
    (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (simplePIRHintEntry n w B D crsWord i col)).flatten

/-- `computeSimplePIRHintWord` matches `Cslib.Matrix.toBinary (simplePIRHint D A)`. -/
private theorem computeSimplePIRHintWord_eq {r c B n w : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) :
    computeSimplePIRHintWord n w D (Cslib.Matrix.toBinary A) =
      Cslib.Matrix.toBinary (simplePIRHint D A) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [computeSimplePIRHintWord, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  simp only [simplePIRHintEntry, ← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul,
    simplePIRHint, lweDbMatrix, _root_.Matrix.mul_apply, Cslib.Matrix.binaryEntry_toBinary]

/-- Extract and add the block-scaled query offset `Δ · e_j` to column `0` of a serialized LWE
augmented matrix `[b | A]`. -/
def extractSimplePIRQueryWord (c n w B j : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun row =>
    Cslib.BitString.lowBits w
      (Cslib.Matrix.binaryEntry (n + 1) w matWord row 0 +
        if decide (row = j) then 2 ^ (w - B) else 0)

/-- `extractSimplePIRQueryWord` recovers the serialized query vector for
`b + Δ · e_j` from `Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)`. -/
theorem extractSimplePIRQueryWord_eq {c n w B : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) (j : Fin c) :
    extractSimplePIRQueryWord c n w B j.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      LWE.serializeSecret (b + fun k => if k = j then lweBlockScale w B else 0) := by
  conv_rhs =>
    unfold LWE.serializeSecret
    change Cslib.Matrix.toBinary
      (_root_.Matrix.of fun _ : Fin 1 => b + fun k => if k = j then lweBlockScale w B else 0)
    rw [Cslib.Matrix.toBinary_eq]
  simp only [extractSimplePIRQueryWord, List.flatMap_def, List.map_range_eq_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  have h0 := LWE.binaryEntry_toBinary_augmentedMatrix_zero A b row
  simp only [lweBlockScale, Nat.cast_add, h0]
  by_cases hrow : row = j
  · subst hrow
    simp
  · have hval : row.val ≠ j.val := fun h => hrow (Fin.ext h)
    simp [hrow, hval]

/-- Row residue modulo `2 ^ w` computed during `computeSimplePIRQueryWord`. -/
private def simplePIRRowRes (n w B j : ℕ) (crsWord sWord : List Bool) (eList : List ℤ)
    (row : ℕ) : ℕ :=
  (((((List.range n).map fun col =>
    Cslib.Matrix.binaryEntry n w crsWord row col *
      Cslib.Matrix.binaryEntry n w sWord 0 col).sum : ℕ) +
      eList.getD row 0 +
      ((if decide (row = j) then 2 ^ (w - B) else 0 : ℕ) : ℤ)) % ((2 ^ w : ℕ) : ℤ)).toNat

/-- Word-level executable computation of `LWE.serializeSecret (simplePIROnlineQuery B A s e j)`
from `crsWord`, `sWord`, and error list `eList`. -/
def computeSimplePIRQueryWord (n w c B j : ℕ) (crsWord sWord : List Bool)
    (eList : List ℤ) : List Bool :=
  (List.range c).flatMap fun row =>
    Cslib.BitString.lowBits w (simplePIRRowRes n w B j crsWord sWord eList row)

/-- `computeSimplePIRQueryWord` matches `LWE.serializeSecret (simplePIROnlineQuery ...)`. -/
theorem computeSimplePIRQueryWord_eq {n w c B : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (sWord : List Bool)
    (e : Fin c → ℤ) (j : Fin c) :
    computeSimplePIRQueryWord n w c B j.val (Cslib.Matrix.toBinary A) sWord (List.ofFn e) =
      LWE.serializeSecret (simplePIROnlineQuery B A (LWE.decodeSecret n w sWord) e j) := by
  conv_rhs =>
    unfold LWE.serializeSecret
    change Cslib.Matrix.toBinary
      (_root_.Matrix.of fun _ : Fin 1 => simplePIROnlineQuery B A (LWE.decodeSecret n w sWord) e j)
    rw [Cslib.Matrix.toBinary_eq]
  simp only [computeSimplePIRQueryWord, List.flatMap_def, List.map_range_eq_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  unfold simplePIRRowRes
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_intCast, Int.toNat_natCast,
    ZMod.natCast_zmod_val]
  simp only [simplePIROnlineQuery, lweBlockScale, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    row.isLt, ↓reduceDIte, Option.getD_some, Int.cast_add, Int.cast_natCast, Nat.cast_sum,
    Nat.cast_mul, LWE.decodeSecret]
  by_cases hrow : row = j
  · subst hrow
    simp [_root_.Matrix.mulVec, dotProduct, Cslib.Matrix.ofBinary_apply]
  · have hval : row.val ≠ j.val := fun h => hrow (Fin.ext h)
    simp [hrow, hval, _root_.Matrix.mulVec, dotProduct, Cslib.Matrix.ofBinary_apply]

/-- Polynomial-time word-level query sampler matching `simplePIRQueryWordLaw`. -/
private noncomputable def simplePIRQueryWordSamp (n w η : ℕ → ℕ) (r c B : ℕ)
    (κ : ℕ) (crsWord : List Bool) (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← BitString.sampleList (n κ * w κ)
  let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
  return computeSimplePIRQueryWord (n κ) (w κ) c B idx.2.val crsWord sWord eList

/-- `simplePIRQueryWordSamp` has the exact same law as `simplePIRQueryWordLaw` on serialized
CRS matrices. -/
private theorem eval_simplePIRQueryWordSamp_eq {n w η : ℕ → ℕ} {r c B κ : ℕ}
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (idx : Fin r × Fin c) :
    ProbComp.eval (simplePIRQueryWordSamp n w η r c B κ (Cslib.Matrix.toBinary A) idx) =
      ProbComp.eval (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B A idx) := by
  simp only [simplePIRQueryWordSamp, simplePIRQueryWordLaw, BitString.eval_sampleList,
    ← OracleComp.map_ofFn_replicateFin, LWE.eval_sampleVector,
    ← LWE.map_ofRowWord_uniformList (n κ) (w κ), pmf_norm, computeSimplePIRQueryWord_eq]

/-- `extractSimplePIRCRSWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractSimplePIRCRSWord {α : Type} {input : α ↪ List Bool}
    {n w : α → ℕ} {matWord : α → List Bool} (c : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => extractSimplePIRCRSWord c (n a) (w a) (matWord a)) input encBits := by
  unfold extractSimplePIRCRSWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst input encUnary))) ?_
  have hfirst := (ComputableInPolyTime.fst input encUnary).comp
    (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have hn1 := hn.comp hfirst
  have hw1 := hw.comp hfirst
  have hmat1 := hmat.comp hfirst
  realize_ppt

/-- `computeSimplePIRHintWord` is computable in uniform polynomial time on fixed `D`. -/
@[fun_prop] private theorem computableInPolyTime_computeSimplePIRHintWord {α : Type}
    {input : α ↪ List Bool} {r c B : ℕ} {n w : α → ℕ} {crsWord : α → List Bool}
    (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits) :
    ComputableInPolyTime
      (fun a => computeSimplePIRHintWord (n a) (w a) D (crsWord a)) input encBits := by
  unfold computeSimplePIRHintWord
  refine ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.mapConst (List.finRange r)
    fun i _ => ?_)
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.bitsLow (hw.comp (ComputableInPolyTime.fst _ _)) ?_
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapConst (List.finRange c)
    fun j _ => ?_)
  have hn1 := hn.comp (ComputableInPolyTime.fst input encUnary)
  have hw1 := hw.comp (ComputableInPolyTime.fst input encUnary)
  have hcrs1 := hcrs.comp (ComputableInPolyTime.fst input encUnary)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (D (i, j)).val)
    (ComputableInPolyTime.matrixBinaryEntry hn1 hw1 hcrs1
      (ComputableInPolyTime.const j.val) (ComputableInPolyTime.snd input encUnary))

private theorem computableInPolyTime_rowShift {α : Type} {input : α ↪ List Bool}
    {w j : α → ℕ} (B : ℕ)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun p : α × ℕ => if decide (p.2 = j p.1) then 2 ^ (w p.1 - B) else 0)
      (encProd input encUnary) encNat := by
  have h1 := ComputableInPolyTime.fst input encUnary
  have hrow := ComputableInPolyTime.snd input encUnary
  have hdec : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = j p.1))
      (encProd input encUnary) encBool := by
    simpa only [Function.comp_def, EmbeddingLike.apply_eq_iff_eq] using
      ComputableInPolyTime.decide_eq' hrow.encoding_comp (hj.comp h1).encoding_comp
  exact ComputableInPolyTime.ite' hdec
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_sub' (hw.comp h1) (ComputableInPolyTime.const B)))
    (ComputableInPolyTime.const 0)

/-- `extractSimplePIRQueryWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractSimplePIRQueryWord {α : Type}
    {input : α ↪ List Bool} {n w j : α → ℕ} {matWord : α → List Bool} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => extractSimplePIRQueryWord c (n a) (w a) B (j a) (matWord a)) input encBits := by
  unfold extractSimplePIRQueryWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have hent := ComputableInPolyTime.matrixBinaryEntry
    (ComputableInPolyTime.unary_add' (hn.comp h1) (ComputableInPolyTime.const 1))
    (hw.comp h1) (hmat.comp h1) (ComputableInPolyTime.snd input encUnary)
    (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.bitsLow (hw.comp h1)
    (ComputableInPolyTime.binary_add' hent (computableInPolyTime_rowShift B hw hj))

/-- `computeSimplePIRQueryWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_computeSimplePIRQueryWord {α : Type}
    {input : α ↪ List Bool} {n w j : α → ℕ} {crsWord sWord : α → List Bool}
    {eList : α → List ℤ} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits)
    (hs : ComputableInPolyTime sWord input encBits)
    (he : ComputableInPolyTime eList input (encList encIntBin)) :
    ComputableInPolyTime
      (fun a => computeSimplePIRQueryWord (n a) (w a) c B (j a) (crsWord a) (sWord a) (eList a))
      input encBits := by
  unfold computeSimplePIRQueryWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have hdot : ComputableInPolyTime
      (fun p : α × ℕ => ((List.range (n p.1)).map fun col =>
        Cslib.Matrix.binaryEntry (n p.1) (w p.1) (crsWord p.1) p.2 col *
          Cslib.Matrix.binaryEntry (n p.1) (w p.1) (sWord p.1) 0 col).sum)
      (encProd input encUnary) encNat := by
    simpa only [Function.comp_def, Nat.add_zero] using ComputableInPolyTime.matrixBinaryRowDot
      (hn.comp h1) (hn.comp h1) (hw.comp h1) (hcrs.comp h1) (hs.comp h1)
      (ComputableInPolyTime.snd input encUnary)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) (hn.comp h1)
  have heEntry : ComputableInPolyTime (fun p : α × ℕ => (eList p.1).getD p.2 0)
      (encProd input encUnary) encIntBin := by
    have he' := he.comp h1
    realize_ppt
  have hnum := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_natCast.comp hdot) heEntry)
    (ComputableInPolyTime.intBin_natCast.comp (computableInPolyTime_rowShift B hw hj))
  exact ComputableInPolyTime.bitsLow (hw.comp h1)
    (ComputableInPolyTime.intBin_emodNat' hnum
      (ComputableInPolyTime.binary_two_pow.comp (hw.comp h1)))

/-- `simplePIRQueryWordSamp` is uniform strict-PPT. -/
private theorem isPPT_simplePIRQueryWordSamp {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => simplePIRQueryWordSamp n w η r c B p.1 p.2.1 p.2.2) := by
  have hcol : ComputableInPolyTime
      (fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2.2.val)
      (encProd encUnary (encProd encBits encIdx)) encUnary :=
    ComputableInPolyTime.finite_cases
      (tag := fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2) (tagEncoding := encIdx)
      (branch := fun idx _ => idx.2.val) (by realize_ppt) fun _ => ComputableInPolyTime.const _
  have hs : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => BitString.sampleList (n p.1 * w p.1)) :=
    ComputableInPolyTime.sampleList (by
      have hn1 := hn.comp (ComputableInPolyTime.fst encUnary (encProd encBits encIdx))
      have hw1 := hw.comp (ComputableInPolyTime.fst encUnary (encProd encBits encIdx))
      realize_ppt)
  have he : IsPPTOn (encProd (encProd encUnary (encProd encBits encIdx)) encBits)
      (encList encIntBin)
      (fun x => OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η x.1.1))) :=
    (ComputableInPolyTime.sampleCenteredBinomial
      (hη.comp (by realize_ppt))).replicate (ComputableInPolyTime.const c)
  have hcomp : ComputableInPolyTime
      (fun y : ((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ =>
        computeSimplePIRQueryWord (n y.1.1.1) (w y.1.1.1) c B y.1.1.2.2.2.val
          y.1.1.2.1 y.1.2 y.2)
      (encProd (encProd (encProd encUnary (encProd encBits encIdx)) encBits)
        (encList encIntBin)) encBits :=
    computableInPolyTime_computeSimplePIRQueryWord c B
      (hn.comp (by realize_ppt)) (hw.comp (by realize_ppt)) (hcol.comp (by realize_ppt))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  simpa only [simplePIRQueryWordSamp, bind_pure_comp] using hs.bind_with (he.map_with hcomp)

/-- Word-level LWE distinguisher simulating `simplePIRStepLWEDist` in uniform strict-PPT given
encoded `LWE` sample matrix `matWord`. -/
private noncomputable def simplePIRStepWordDistinguisher (n w η : ℕ → ℕ) (r c B Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin Q) (Adv : Crypto.Distinguisher) : Crypto.Distinguisher := fun κ matWord => do
  let crsWord := extractSimplePIRCRSWord c (n κ) (w κ) matWord
  let hintWord := computeSimplePIRHintWord (n κ) (w κ) D crsWord
  let hist ← OracleComp.replicate t.val (BitString.sampleList (c * w κ))
  let idx_t := fs t (κ, crsWord, [], hintWord, hist)
  let q_t := extractSimplePIRQueryWord c (n κ) (w κ) B idx_t.2.val matWord
  let tailFs := List.ofFn fun u : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffixList
    (simplePIRQueryWordSamp n w η r c B) tailFs κ crsWord [] hintWord (hist ++ [q_t])
  Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], hintWord, qs))

/-- `simplePIRStepWordDistinguisher` is uniform strict-PPT. -/
private theorem isPPT_simplePIRStepWordDistinguisher {n w η : ℕ → ℕ} {r c B Q : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool) (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin Q) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    IsPPT encBool (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv) := by
  let encP := encProd encUnary encBits
  let encX := encProd encP (encList encBits)
  have hhist : IsPPTOn encP (encList encBits)
      (fun p => OracleComp.replicate t.val (BitString.sampleList (c * w p.1))) :=
    (ComputableInPolyTime.sampleList (by
      have _ : ComputableInPolyTime (fun p : ℕ × List Bool => w p.1) encP encUnary :=
        hw.comp (.fst encUnary encBits)
      realize_ppt)).replicate (.const t.val)
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := simplePIRQueryWordSamp n w η r c B)
    (isPPT_simplePIRQueryWordSamp (B := B) encIdx hn hw hη)
    (List.ofFn fun u : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
    fun f hf => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _
  let crsF : ℕ × List Bool → List Bool := fun p => extractSimplePIRCRSWord c (n p.1) (w p.1) p.2
  let hintF : ℕ × List Bool → List Bool :=
    fun p => computeSimplePIRHintWord (n p.1) (w p.1) D (crsF p)
  have hcrs := computableInPolyTime_extractSimplePIRCRSWord c
    (hn.comp (.fst _ _)) (hw.comp (.fst _ _)) (.snd _ _)
  have hhint := computableInPolyTime_computeSimplePIRHintWord D
    (hn.comp (.fst _ _)) (hw.comp (.fst _ _)) hcrs
  have hft : ComputableInPolyTime (fun x : (ℕ × List Bool) × List (List Bool) =>
      fs t (x.1.1, crsF x.1, [], hintF x.1, x.2)) encX encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hidx := ComputableInPolyTime.finite_cases (output := encUnary) (tag := _)
    (tagEncoding := encIdx) (branch := fun idx _ => idx.2.val) hft fun _ => .const _
  have _ := computableInPolyTime_extractSimplePIRQueryWord c B
    (hn.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
    (hw.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))) hidx
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hprep : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool) =>
        (x.1.1, crsF x.1, ([] : List Bool), hintF x.1,
          x.2 ++ [extractSimplePIRQueryWord c (n x.1.1) (w x.1.1) B
            (fs t (x.1.1, crsF x.1, [], hintF x.1, x.2)).2.val x.1.2]))
      encX OfflineOnlineCPIR.encAdaptiveInput := by
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hadvPrep : ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List (List Bool)) × List (List Bool) =>
        (y.1.1.1, OfflineOnlineCPIR.encServerViewWords (crsF y.1.1, [], hintF y.1.1, y.2)))
      (encProd encX (encList encBits)) encP := by
    unfold OfflineOnlineCPIR.encServerViewWords
    realize_ppt
  exact hhist.bind_with ((htail.preprocess hprep).bind_with (hAdv.on.preprocess hadvPrep))

/-- Distributional equality between `simplePIRStepWordDistinguisher` on serialized `LWE` augmented
matrices and `simplePIRStepLWEDist` composed with encoded `ServerView`. -/
private theorem eval_simplePIRStepWordDistinguisher_eq {n w η : ℕ → ℕ} {r c B Q κ : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    {strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q}
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin Q) (Adv : Crypto.Distinguisher)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (b : Fin c → ZMod (2 ^ w κ)) :
    ProbComp.eval (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) =
      ProbComp.eval (simplePIRStepLWEDist n w η r c B κ Q D strat
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := simplePIROfflineOnline n w η r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t A b) := by
  have hQeq : t.val + 1 + (Q - (t.val + 1)) = Q := by omega
  simp only [simplePIRStepWordDistinguisher, simplePIRStepLWEDist, extractSimplePIRCRSWord_eq,
    computeSimplePIRHintWord_eq, pmf_norm,
    OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop_of_eq
      (eval_simplePIRSimQueryWord_eq_sampleList c (w κ)).symm]
  refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
  have hsnoc : List.ofFn hist ++ [extractSimplePIRQueryWord c (n κ) (w κ) B
      (fs t (κ, Cslib.Matrix.toBinary A, [], Cslib.Matrix.toBinary (simplePIRHint D A),
        List.ofFn hist)).2.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))] =
      List.ofFn (Fin.snoc hist (LWE.serializeSecret
        (b + fun k => if k = (strat.choose t A [] (Cslib.Matrix.toBinary (simplePIRHint D A))
          hist).2 then lweBlockScale (w κ) B else 0))) := by
    rw [hfs t A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) hist,
      extractSimplePIRQueryWord_eq, List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsnoc,
    OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn_cast
      (P := simplePIROfflineOnline n w η r c B) (crs := A) (crsWord := Cslib.Matrix.toBinary A)
      (hintWire := Cslib.Matrix.toBinary (simplePIRHint D A))
      (fun i => eval_simplePIRQueryWordSamp_eq A i)
      (fun k h => hfs k A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) h)
      (t.val + 1) (Q - (t.val + 1)) hQeq _,
    PMF.bind_map]
  rfl

/-- Direct efficiency witness for `simplePIRStepLWEDist`. -/
private theorem isPPT_simplePIRStepLWEDist {n w η : ℕ → ℕ} {r c B Q : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool) (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (strat : ∀ κ, AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin Q) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ A b => simplePIRStepLWEDist n w η r c B κ Q D (strat κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := simplePIROfflineOnline n w η r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t A b) := by
  choose fs hfs_pt hfs_eq using hstrat
  have hW : LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ A b => simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) :=
    (isPPT_simplePIRStepWordDistinguisher encIdx D hn hw hη hfs_pt t hAdv).on.preprocess
      (prepare := LWE.Input.words) (ComputableInPolyTime.of_eq fun _ => rfl)
  exact hW.congr fun x =>
    eval_simplePIRStepWordDistinguisher_eq (fun k A s hw h => hfs_eq k x.secParam A s hw h)
      t Adv x.matrix x.target

/-- **Asymptotic uniform strict-PPT multi-query adaptive privacy of `simplePIROfflineOnline`**:
under `DecisionLWE` with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, and
unary-polynomial-time `n, w, η`, `simplePIROfflineOnline` satisfies `IsMultiQueryCompPrivate` for
every database `D`, query count `Q`, and index encoding `encIdx`. -/
theorem isMultiQueryCompPrivate_simplePIROfflineOnline {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (D : Fin r × Fin c → Fin (2 ^ B)) (Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).IsMultiQueryCompPrivate
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx D Q := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  let encCRS (κ : ℕ) := Cslib.Matrix.encBinary c (n κ) (w κ)
  let AdvV (κ : ℕ) (v : ServerView (simplePIROfflineOnline n w η r c B) κ Q) :=
    Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView (P := simplePIROfflineOnline n w η r c B)
      encCRS v)
  let stepD (strat : ∀ κ, AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
      (t : Fin Q) : LWE.Distinguisher n (fun _ => c) w :=
    fun κ A b => simplePIRStepLWEDist n w η r c B κ Q D (strat κ) (AdvV κ) t A b
  have hbound (κ : ℕ) :
      Game.advantage
          (distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q
              (strat₀ κ))).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ))
          (distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q
              (strat₁ κ))).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ)) ≤
        (∑ t : Fin Q, LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) (stepD strat₀ t κ)) +
        (∑ t : Fin Q, LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) (stepD strat₁ t κ)) := by
    have hbind (st : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q) :
        distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView
              κ D Q st)).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ) =
          (ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView
            κ D Q st)).bind fun v => ProbComp.eval (AdvV κ v) := by
      rw [distinguishingGame_eq_bind]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
      rfl
    rw [hbind (strat₀ κ), hbind (strat₁ κ)]
    exact simplePIROfflineOnline_multiQueryAdvantage_le n w η r c B κ Q D (strat₀ κ) (strat₁ κ)
      (AdvV κ)
  have hsum (strat : ∀ κ, AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
      (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime encCRS encIdx strat) :
      Negligible (fun κ => ∑ t : Fin Q, LWE.advantage
        (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) (stepD strat t κ)) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun t _ =>
      hLWE (stepD strat t) (isPPT_simplePIRStepLWEDist encIdx D hn hw hη strat hstrat t hAdv)
  exact negligible_of_le ((hsum strat₀ h0).add (hsum strat₁ h1)) hbound

end Cslib.Crypto.Protocols.PIR.Computational
