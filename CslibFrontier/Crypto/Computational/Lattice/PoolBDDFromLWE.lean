/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.ClassicalBDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.ScaledDualLattice
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.IID

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Pool-Fed Dual and Scaled-Dual `BDD` from Rounded Search-LWE

Independent finite-parameter step toward Regev's worst-case to average-case LWE reduction
(`ROADMAP.md`, `roadmap/cryptography.md`, tracked in `#1213`, after [Regev2009]). This module is
not registered in `CslibFrontierResults/` and claims no theorem-level correspondence with
[Regev2009]; `#1213` remains open.

In `CslibFrontier.Crypto.Computational.Lattice.ClassicalBDDFromLWE`, `bddFromDGSAndLWE` requires a
stateless `dgs : ProbComp (List ℤ)` sampler (whose output probabilities are necessarily rational
and whose efficiency must be classical strict PPT). To consume discrete-Gaussian samples produced
by an arbitrary `PMF` (such as a quantum discrete-Gaussian sampler) and fix a deterministic
polynomial-time `BDD` solver for coherent uncomputation, this module factors out the sample draws
into an explicit pre-sampled pool `pool : List (List ℤ)` of size
`bddPoolSize m basisB distSq = dualLiftRounds basisB distSq * m`:

1. **Pool-fed dual-lattice `BDD` (`bddFromPoolAndLWE`):** runs `qAdicLiftProbIndexed`, feeding the
   `i`-th contiguous block of `m` coordinate vectors from `pool` (defaulting to `[]` if `pool` is
   shorter than `bddPoolSize`) into `sampleRegevRounded (pure ·)` via `List.mapM`, then invoking
   the rounded search-LWE solver `W`. Given strict-PPT `W`, `bddFromPoolAndLWE` is unconditionally
   strict PPT (`isPPTOn_bddFromPoolAndLWE`). When `pool` is drawn i.i.d. from `ProbComp.eval dgs`,
   its marginal output distribution equals `ProbComp.eval (bddFromDGSAndLWE ...)` exactly
   (`bind_iid_eval_bddFromPoolAndLWE`). Approximating the ideal centered discrete Gaussian
   `D_{intLattice B, r}` arbitrarily closely in `CloseTo` by `ProbComp` programs transfers
   `bddFromDGSAndLWE_succProb_ge` to **any** pool law `μ_pool : PMF (List (List ℤ))` within
   `CloseTo` distance `δ_pool` of the ideal i.i.d. pool
   (`bddFromPoolAndLWE_succProb_ge_of_closeTo`), and in particular to `PMF.iid μ` for any
   `μ : PMF (List ℤ)` within `δ_dgs` of `D_{intLattice B, r}` in `intLatticeBasis B hB`
   coordinates (`bddFromPoolAndLWE_iid_succProb_ge`).
2. **Scaled-dual primal `BDD` adapter and seeded extraction (`scaledDualBDDFromPool`):** converts
   a primal `BDD` query on `intLattice (scaledDualBasis B)` (`scaledDualBasis B = B.adjugateᵀ`)
   with target `tScaled` and squared radius `d₀Sq` (passed alongside the **primal** basis `B` in
   `inp : BDDInput`) to a dual query on `(intLattice B)*` by dividing each of the first
   `inp.basisB.numRows` target coordinates by `det = detIntTable inp.basisB` and `inp.distSq` by
   `det ^ 2` (guarded at `det = 0`, returning `List.replicate inp.basisB.numRows 0`), then maps the
   returned dual-basis coordinates `c₀` to `intTableMulVec (scaledDualIntTable inp.basisB) c₀`.
   This yields an unconditional strict-PPT certificate (`isPPTOn_scaledDualBDDFromPool`), a
   `PMF`-general `BDD.IsSolution` bound (`scaledDualBDDFromPool_isSolution_prob_ge`) composing
   `bdd_isValidInstance_scaledDual_iff` and `bdd_isSolution_scaledDual_iff`, and a deterministic
   polynomial-time saved-coin solver (`exists_seeded_scaledDualBDDFromPool`) reusing the existing
   general coin-tape extractor `Cslib.Probability.IsPPTOn.exists_total_seeded_evaluator` (from
   `CslibFrontier.Computability.Probabilistic.CoinTape`) with `Cslib.BitString.uniformList`.
3. **Regev step-injectivity bound (`2 * d₀ < λ₁(intLattice (scaledDualBasis B))`):** reuses the
   existing smoothing-parameter lower bound
   `ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter` (from
   `CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter`) together with
   `minimum_intLattice_scaledDualBasis` to show that for `0 < n`, `0 < q`, `B.det ≠ 0`, `0 < ε`,
   and `√2 * q * η_ε(intLattice B) ≤ r`, the scaled-dual decoding radius
   `d₀ = |det B| * α * q / (√2 * r)` satisfies `2 * d₀ < ZLattice.minimum (intLattice
   (scaledDualBasis B))` whenever `α < √(log (2 / ε) / π)`
   (`two_mul_regevRadius_lt_minimum_scaledDual`), and in particular for all `ε ∈ (0, 1 / 2]` and
   `α ≤ 1 / 2` (`two_mul_regevRadius_lt_minimum_scaledDual_of_le_half`, covering `ε ∈ (0, 1 / 10]`).

Both `bddFromPoolAndLWE` and `scaledDualBDDFromPool` are `noncomputable` (matching
`sampleRegevRounded` and `ProbComp`); their `IsPPTOn` certificates witness uniform finite-control
fair-coin multi-tape Turing machines. Note that `scaledDualBDDFromPool` expects `inp.basisB` to be
the primal basis `B` (not `scaledDualBasis B`), while `inp.target` and `inp.distSq` live in the
scaled-dual metric of `intLattice (scaledDualBasis B)`.

**Remaining gaps:** This module does not generate the discrete-Gaussian pool (via `SampleD` or a
quantum sampling step), amplify the `BDD` success probability across all grid targets in a quantum
superposition, iterate the `DGS` width-reduction loop, or prove the asymptotic `GapSVP` / `SIVP`
reductions of `#1213`.

## Main definitions

* `Cslib.Crypto.encDGSPool`: framed binary encoding `encList (encList encIntBin)` of a pre-sampled
  pool of integer lattice-coordinate vectors.
* `Cslib.Crypto.bddPoolSize`: total number of discrete-Gaussian coordinate draws
  `dualLiftRounds basisB distSq * m` consumed by `bddFromPoolAndLWE`.
* `Cslib.Crypto.bddFromPoolAndLWE`: pool-fed dual-lattice `BDD` reduction from a rounded
  search-LWE solver `W`.
* `Cslib.Crypto.scaledDualBDDFromPool`: primal `BDD` adapter on `intLattice (scaledDualBasis B)`
  wrapping `bddFromPoolAndLWE` with exact rational scaling by `detIntTable` (guarded at `0`) and
  `intTableMulVec` reconstruction via `scaledDualIntTable`.

## Main results

* `Cslib.Crypto.computableInPolyTime_bddPoolSize`: unary polynomial-time certificate for
  `bddPoolSize`.
* `Cslib.Crypto.isPPTOn_bddFromPoolAndLWE`: unconditional strict-PPT certificate for
  `bddFromPoolAndLWE`.
* `Cslib.Crypto.bind_iid_eval_bddFromPoolAndLWE`: exact marginal equivalence between
  `bddFromPoolAndLWE` fed an i.i.d. `ProbComp.eval dgs` pool and `bddFromDGSAndLWE`.
* `Cslib.Crypto.bddFromPoolAndLWE_succProb_ge_of_closeTo`,
  `Cslib.Crypto.bddFromPoolAndLWE_iid_succProb_ge`: `PMF`-general dual-lattice `BDD` recovery
  bounds for an arbitrary `CloseTo`-approximate pool law and for an i.i.d. `PMF` pool.
* `Cslib.Crypto.scaledDualBDDFromPool_of_det_eq_zero`,
  `Cslib.Crypto.isPPTOn_scaledDualBDDFromPool`: singular-basis guard and unconditional strict-PPT
  certificate for `scaledDualBDDFromPool`.
* `Cslib.Crypto.scaledDualBDDFromPool_isSolution_prob_ge`: `PMF`-general `BDD.IsSolution`
  probability bound on `intLattice (scaledDualBasis B)`.
* `Cslib.Crypto.exists_seeded_scaledDualBDDFromPool`: deterministic polynomial-time saved-coin
  evaluator for `scaledDualBDDFromPool` parameterized as `((ctx, coins), target) ↦ v`, exact under
  `Cslib.BitString.uniformList L` for every sufficiently large `L`.
* `Cslib.Crypto.two_mul_regevRadius_lt_minimum_scaledDual`,
  `Cslib.Crypto.two_mul_regevRadius_lt_minimum_scaledDual_of_le_half`: unique-decoding radius
  bounds `2 * d₀ < ZLattice.minimum (intLattice (scaledDualBasis B))` from the smoothing parameter.

## References

Cited as general background; internal theorem, section, and page locators are omitted because they
were not separately inspected against the primary PDFs here:

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009], *Journal of the ACM* 56(6) (2009), 34:1–34:40.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], for the smoothing-parameter lower bound reused via
  `ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable RatTable QAdicLiftInput RegevSamplerInput

/-! ### 1. Pool-Fed Dual-Lattice `BDD` from Rounded Search-LWE -/

/-- Framed binary encoding of a pre-sampled pool of integer lattice-coordinate vectors: an outer
length-delimited `encList` of inner length-delimited `encList`s of signed binary integers
(`encIntBin`), in round-major consumption order. -/
abbrev encDGSPool : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Exact total number of discrete-Gaussian coordinate vectors consumed by `bddFromPoolAndLWE`
across `dualLiftRounds basisB distSq` lifting rounds of `m` samples each. -/
@[expose] def bddPoolSize (m : ℕ) (basisB : IntTable) (distSq : ℚ) : ℕ :=
  dualLiftRounds basisB distSq * m

/-- Extract the `round`-th contiguous block of `m` coordinate vectors from `pool`, padding missing
entries with `[]` so the returned batch always has length `m`. -/
private def poolRoundBatch (m : ℕ) (pool : List (List ℤ)) (round : ℕ) : List (List ℤ) :=
  (List.range m).map fun j => pool.getD (round * m + j) []

/-- Single-round `CVP^(q)` oracle consuming an explicit batch of `m` pre-sampled lattice-coordinate
vectors instead of calling a stateless `dgs : ProbComp (List ℤ)`. -/
private noncomputable def regevModQFromBatch (q : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (basisB : IntTable) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (batch : List (List ℤ)) (t : List ℚ) : ProbComp (List ℤ) := do
  let sampInp := RegevSamplerInput.ofPrecision basisB q (alphaSq / 2) noiseBits t
  let samples ← batch.mapM fun z => sampleRegevRounded (pure z) sampInp
  W samples

/-- Pool-fed dual-lattice `BDD` reduction factoring `bddFromDGSAndLWE`: instead of invoking a
stateless `dgs : ProbComp (List ℤ)`, consumes an explicit pre-sampled list `pool : List (List ℤ)`
of `bddPoolSize m inp.basisB inp.distSq` coordinate vectors (round `i` reads indices
`i * m, ..., i * m + m - 1`, defaulting to `[]` if `pool` is shorter and ignoring any trailing
entries). Here `alphaSq` is the rational squared upper noise width `α²` (halved for fresh noise
`α / √2`), `noiseBits` is the unary scalar-noise precision, and `W` is a rounded search-LWE
solver. -/
noncomputable def bddFromPoolAndLWE (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  qAdicLiftProbIndexed
    (fun i t => regevModQFromBatch q alphaSq noiseBits inp.basisB W (poolRoundBatch m pool i) t)
    ⟨q, dualLiftRounds inp.basisB inp.distSq, intTableDualBasis inp.basisB, inp.target⟩

section PoolPPT

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc QAdicLiftInput.enc RegevSamplerInput.enc

/-- `bddPoolSize` is computable in polynomial time in unary from a unary per-round sample count
`m`, a basis table `basisB`, and a binary rational squared distance bound `distSq`. -/
@[fun_prop]
theorem computableInPolyTime_bddPoolSize {α : Type} {encCtx : α ↪ List Bool}
    {m : α → ℕ} {basisB : α → IntTable} {distSq : α → ℚ}
    (hm : ComputableInPolyTime m encCtx encUnary)
    (hbasisB : ComputableInPolyTime basisB encCtx IntTable.enc)
    (hdistSq : ComputableInPolyTime distSq encCtx encRat) :
    ComputableInPolyTime (fun a => bddPoolSize (m a) (basisB a) (distSq a)) encCtx encUnary := by
  have hrounds : ComputableInPolyTime (fun a => dualLiftRounds (basisB a) (distSq a))
      encCtx encUnary :=
    computableInPolyTime_dualLiftRounds.comp (hbasisB.prod hdistSq)
  realize_ppt [bddPoolSize]

private theorem computableInPolyTime_poolRoundBatch :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × ℕ => poolRoundBatch p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encDGSPool) encUnary) encDGSPool := by
  realize_ppt [poolRoundBatch, encDGSPool]

/-- Unconditional strict-PPT certificate for `bddFromPoolAndLWE`: given binary polytime `q` and
`alphaSq`, unary polytime `m` and `noiseBits`, polytime pre-sampled `pool` and `inp : BDDInput`,
and a strict-PPT rounded search-LWE solver `W`, `bddFromPoolAndLWE` is unconditionally strict PPT
(including degenerate inputs such as `q = 0`, `m = 0`, short/empty `pool`, or singular `basisB`).
All remaining randomness is the classical rounded-Gaussian noise and `W`. -/
@[program_certificate]
theorem isPPTOn_bddFromPoolAndLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m noiseBits : α → ℕ} {alphaSq : α → ℚ}
    {pool : α → List (List ℤ)} {inp : α → BDDInput}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hpool : ComputableInPolyTime pool encCtx encDGSPool)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a =>
        bddFromPoolAndLWE (q a) (m a) (alphaSq a) (noiseBits a) (W a) (pool a) (inp a)) := by
  let encRound := encProd (encProd encCtx encUnary) (encList encRat)
  have hctx : ComputableInPolyTime (fun p : (α × ℕ) × List ℚ => p.1.1) encRound encCtx := by
    realize_ppt
  let mkSampInp : (α × ℕ) × List ℚ → RegevSamplerInput := fun p =>
    RegevSamplerInput.ofPrecision (inp p.1.1).basisB (q p.1.1) (alphaSq p.1.1 / 2)
      (noiseBits p.1.1) p.2
  have hsampInp : ComputableInPolyTime mkSampInp encRound RegevSamplerInput.enc :=
    computableInPolyTime_regevSamplerInput_ofPrecision
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsingle : IsPPTOn (encProd (encList encIntBin) RegevSamplerInput.enc) encLWESample
      (fun p => sampleRegevRounded (pure p.1) p.2) :=
    isPPTOn_sampleRegevRounded_input (id' (encIn := encList encIntBin)).isPPTOn
  have hbatch : ComputableInPolyTime
      (fun p : (α × ℕ) × List ℚ => poolRoundBatch (m p.1.1) (pool p.1.1) p.1.2)
      encRound encDGSPool :=
    computableInPolyTime_poolRoundBatch.comp (show ComputableInPolyTime
      (fun p : (α × ℕ) × List ℚ => ((m p.1.1, pool p.1.1), p.1.2))
      encRound (encProd (encProd encUnary encDGSPool) encUnary) by realize_ppt)
  have hstep : IsPPTOn (encProd encRound (encList encIntBin)) encLWESample
      (fun p => sampleRegevRounded (pure p.2) (mkSampInp p.1)) :=
    hsingle.preprocess
      (prepare := fun p : ((α × ℕ) × List ℚ) × List ℤ => (p.2, mkSampInp p.1))
      (by realize_ppt)
  have hmapM := IsPPTOn.mapMWith
    (program := fun r z => sampleRegevRounded (pure z) (mkSampInp r)) hstep hbatch
  have hO : IsPPTOn encRound (encList encIntBin)
      (fun p => regevModQFromBatch (q p.1.1) (alphaSq p.1.1) (noiseBits p.1.1) (inp p.1.1).basisB
        (W p.1.1) (poolRoundBatch (m p.1.1) (pool p.1.1) p.1.2) p.2) :=
    hmapM.bind_with (hW.preprocess
      ((hctx.comp (fst encRound encLWESamples)).prod (snd encRound encLWESamples)))
  have hprep : ComputableInPolyTime
      (fun a : α => (a, (⟨q a, dualLiftRounds (inp a).basisB (inp a).distSq,
        intTableDualBasis (inp a).basisB, (inp a).target⟩ : QAdicLiftInput)))
      encCtx (encProd encCtx QAdicLiftInput.enc) := by
    realize_ppt
  exact (isPPTOn_qAdicLiftProbIndexed
    (O := fun a i t => regevModQFromBatch (q a) (alphaSq a) (noiseBits a) (inp a).basisB (W a)
      (poolRoundBatch (m a) (pool a) i) t) hO).preprocess hprep

end PoolPPT

section PoolSemantics

private theorem poolRoundBatch_append_zero {m : ℕ} {front back : List (List ℤ)}
    (hlen : front.length = m) :
    poolRoundBatch m (front ++ back) 0 = front := by
  refine List.ext_getElem (by simp [poolRoundBatch, hlen]) fun j hj _ => ?_
  have hjm : j < m := by simpa [poolRoundBatch] using hj
  have hjf : j < front.length := hlen.symm ▸ hjm
  simp only [poolRoundBatch, Nat.zero_mul, Nat.zero_add, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hjf, List.getElem?_eq_getElem hjf,
    Option.getD_some]

private theorem poolRoundBatch_append_succ {m : ℕ} {front back : List (List ℤ)}
    (hlen : front.length = m) (i : ℕ) :
    poolRoundBatch m (front ++ back) (i + 1) = poolRoundBatch m back i := by
  refine List.map_congr_left fun j _ => ?_
  have hge : front.length ≤ (i + 1) * m + j := by
    rw [hlen, Nat.succ_mul]
    omega
  have hsub : (i + 1) * m + j - front.length = i * m + j := by
    rw [hlen, Nat.succ_mul]
    omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]

private theorem poolRoundBatch_eq_getD_ofFn {K m : ℕ} {pool : List (List ℤ)}
    (hlen : pool.length = K * m) (i : ℕ) :
    poolRoundBatch m pool i =
      (List.ofFn fun r : Fin K => poolRoundBatch m pool r.val).getD i (List.replicate m []) := by
  by_cases hi : i < K
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : K ≤ i := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simp [hge])]
    refine List.ext_getElem (by simp [poolRoundBatch]) fun j hj _ => ?_
    have hidx : pool.length ≤ i * m + j := by
      have := Nat.mul_le_mul_right m hge
      omega
    simp [poolRoundBatch, List.getElem?_eq_none hidx]

private theorem iid_map_ofFn_add {α : Type} (μ : PMF α) :
    ∀ (a b : ℕ),
      (PMF.iid μ (a + b)).map List.ofFn =
        ((PMF.iid μ a).map List.ofFn).bind fun front =>
          ((PMF.iid μ b).map List.ofFn).map fun back => front ++ back
  | 0, b => by
    rw [Nat.zero_add, show PMF.iid μ 0 = PMF.pure Fin.elim0 from rfl]
    simp only [pmf_norm, List.ofFn_zero, List.nil_append]
  | a + 1, b => by
    have hs (k : ℕ) : PMF.iid μ (k + 1) = μ.bind fun x => (PMF.iid μ k).map (Fin.cons x) := rfl
    rw [Nat.succ_add, hs, hs]
    simp only [pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
    refine congrArg μ.bind (funext fun x => ?_)
    have h := congrArg (PMF.map (List.cons x)) (iid_map_ofFn_add μ a b)
    simpa only [pmf_norm] using h

private theorem iid_map_poolRoundBatches (μ : PMF (List ℤ)) (m : ℕ) :
    ∀ K : ℕ,
      ((PMF.iid μ (K * m)).map List.ofFn).map
          (fun pool => List.ofFn fun i : Fin K => poolRoundBatch m pool i.val) =
        (PMF.iid ((PMF.iid μ m).map List.ofFn) K).map List.ofFn
  | 0 => by
    have h0 {α : Type} (ν : PMF α) : PMF.iid ν 0 = PMF.pure Fin.elim0 := rfl
    rw [Nat.zero_mul, h0, h0]
    simp [pmf_norm]
  | K + 1 => by
    let ν := (PMF.iid μ m).map List.ofFn
    rw [Nat.succ_mul, Nat.add_comm (K * m) m, iid_map_ofFn_add μ m (K * m),
      show PMF.iid ν (K + 1) = ν.bind fun u => (PMF.iid ν K).map (Fin.cons u) from rfl]
    simp only [ν, pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun u => ?_)
    have hu : (List.ofFn u).length = m := List.length_ofFn
    have hcons (v : Fin (K * m) → List ℤ) :
        poolRoundBatch m (List.ofFn u ++ List.ofFn v) (0 : Fin (K + 1)).val ::
            List.ofFn (fun i : Fin K =>
              poolRoundBatch m (List.ofFn u ++ List.ofFn v) i.succ.val) =
          List.ofFn u :: List.ofFn (fun i : Fin K => poolRoundBatch m (List.ofFn v) i.val) := by
      simp only [Fin.val_zero, Fin.val_succ, poolRoundBatch_append_zero hu,
        poolRoundBatch_append_succ hu]
    simp_rw [hcons]
    have h := congrArg (PMF.map (List.cons (List.ofFn u))) (iid_map_poolRoundBatches μ m K)
    simpa only [pmf_norm] using h

private theorem bind_iid_eval_mapM {α β : Type} (dgs : ProbComp α) (f : α → ProbComp β) :
    ∀ m : ℕ,
      ((PMF.iid (ProbComp.eval dgs) m).map List.ofFn).bind
          (fun batch => ProbComp.eval (batch.mapM f)) =
        ProbComp.eval (OracleComp.replicate m (dgs >>= f))
  | 0 => by
    rw [show PMF.iid (ProbComp.eval dgs) 0 = PMF.pure Fin.elim0 from rfl]
    simp [pmf_norm]
  | m + 1 => by
    rw [show PMF.iid (ProbComp.eval dgs) (m + 1) =
      (ProbComp.eval dgs).bind fun x => (PMF.iid (ProbComp.eval dgs) m).map (Fin.cons x) from rfl]
    simp only [pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.mapM_cons,
      OracleComp.replicate_succ]
    pmf_swap with x y
    have h := congrArg (PMF.map (List.cons y)) (bind_iid_eval_mapM dgs f m)
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using h

/-- **Exact marginal equivalence with `bddFromDGSAndLWE`:** for every `dgs : ProbComp (List ℤ)` and
every input `inp` (including degenerate parameters), drawing `bddPoolSize m inp.basisB inp.distSq`
independent coordinate vectors from `ProbComp.eval dgs` and running `bddFromPoolAndLWE` produces
the exact same output distribution as `bddFromDGSAndLWE`. -/
theorem bind_iid_eval_bddFromPoolAndLWE (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (dgs : ProbComp (List ℤ)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (inp : BDDInput) :
    ((PMF.iid (ProbComp.eval dgs) (bddPoolSize m inp.basisB inp.distSq)).map List.ofFn).bind
        (fun pool => ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool inp)) =
      ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs W inp) := by
  set K := dualLiftRounds inp.basisB inp.distSq
  let liftInp : QAdicLiftInput := ⟨q, K, intTableDualBasis inp.basisB, inp.target⟩
  let O := regevModQFromBatch q alphaSq noiseBits inp.basisB W
  let samp : List ℚ → ProbComp (List ℕ × ℕ) := fun t =>
    sampleRegevRounded dgs (RegevSamplerInput.ofPrecision inp.basisB q (alphaSq / 2) noiseBits t)
  have hrew :
      ((PMF.iid (ProbComp.eval dgs) (K * m)).map List.ofFn).bind
          (fun pool => ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool inp)) =
        (((PMF.iid (ProbComp.eval dgs) (K * m)).map List.ofFn).map
          (fun pool => List.ofFn fun i : Fin K => poolRoundBatch m pool i.val)).bind
          (fun bs => ProbComp.eval
            (qAdicLiftProbIndexed (fun i t => O (bs.getD i (List.replicate m [])) t) liftInp)) := by
    rw [PMF.bind_map, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    simp only [Function.comp_apply, bddFromPoolAndLWE, O, liftInp, K,
      ← poolRoundBatch_eq_getD_ofFn (List.length_ofFn (f := v))]
  rw [bddPoolSize, hrew, iid_map_poolRoundBatches, bddFromDGSAndLWE_eq, bddFromLWE_eq]
  refine bind_iid_eval_qAdicLiftProbIndexed _ (List.replicate m []) O
    (regevModQOracle m samp W) (fun t => ?_) liftInp
  simp only [O, regevModQFromBatch, regevModQOracle, ProbComp.eval_bind, ← PMF.bind_bind]
  rw [bind_iid_eval_mapM, ← sampleRegevRounded_eq_bind]

/-- Every `PMF α` (possibly with infinite support or irrational weights) can be approximated within
any positive `CloseTo` tolerance `η` by a closed `ProbComp α` program (via finite-support
truncation and uniform-grid rounding of atom masses). -/
private theorem exists_probComp_closeTo {α : Type} (μ : PMF α) {η : ℝ} (hη : 0 < η) :
    ∃ p : ProbComp α, CloseTo (ProbComp.eval p) μ (ENNReal.ofReal η) := by
  classical
  obtain ⟨x₀, -⟩ := μ.support_nonempty
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_one.mpr
    (by linarith : 1 - η / 2 < 1)).trans_eq (μ.tsum_coe.symm.trans tsum_eq_iSup_sum))
  let M : ℕ := Nat.ceil (2 * (S.card : ℝ) / η) + 1
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let w : α → ℕ := fun x => Nat.floor ((M : ℝ) * (μ x).toReal)
  let T := Σ x : S, Fin (w x.val)
  have hcard : Fintype.card T ≤ M := (Nat.cast_le (α := ℝ)).mp <| by
    simp only [T, Fintype.card_sigma, Fintype.card_fin, Finset.univ_eq_attach,
      Finset.sum_attach S w, Nat.cast_sum]
    refine (Finset.sum_le_sum fun x _ => Nat.floor_le (by positivity)).trans ?_
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun x _ => μ.apply_ne_top x]
    nlinarith [ENNReal.toReal_le_of_le_ofReal zero_le_one
      (show ∑ x ∈ S, μ x ≤ ENNReal.ofReal 1 by simpa using (sum_le_tsum S).trans_eq μ.tsum_coe)]
  let e := Fintype.equivFin T
  let f : Fin M → α := fun i => if h : i.val < Fintype.card T then (e.symm ⟨i, h⟩).1 else x₀
  refine ⟨f <$> ProbComp.uniform (Fin M), CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)⟩
  have hpt (x : α) : μ x - ProbComp.eval (f <$> ProbComp.uniform (Fin M)) x ≤
      (S : Set α).indicator (fun _ => ENNReal.ofReal (1 / (M : ℝ))) x +
        (S : Set α)ᶜ.indicator μ x := by
    by_cases hx : x ∈ (S : Set α)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_not.mpr hx), add_zero]
      have hcnt : w x ≤ (Finset.univ.filter fun i : Fin M => x = f i).card :=
        (Finset.card_fin _).symm.le.trans <| Finset.card_le_card_of_injOn
          (fun j => Fin.castLE hcard (e ⟨⟨x, hx⟩, j⟩))
          (fun j _ => by simp [f, (e ⟨⟨x, hx⟩, j⟩).isLt])
          fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj (e.injective (Fin.castLE_injective _ h))).2
      have hge : ENNReal.ofReal ((w x : ℝ) / M) ≤
          ProbComp.eval (f <$> ProbComp.uniform (Fin M)) x := by
        simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype,
          ENNReal.ofReal_div_of_pos hMR, ENNReal.ofReal_natCast, PMF.uniformOfFintype_apply,
          Fintype.card_fin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcnt) _
      have hfl : (μ x).toReal ≤ (w x : ℝ) / M + 1 / M := by
        rw [← add_div, le_div_iff₀ hMR, mul_comm]
        linarith [Nat.lt_floor_add_one ((M : ℝ) * (μ x).toReal)]
      exact tsub_le_iff_left.mpr ((ENNReal.ofReal_toReal (μ.apply_ne_top x)).symm.le.trans
        ((ENNReal.ofReal_le_ofReal hfl).trans
          ((ENNReal.ofReal_add (by positivity) (by positivity)).le.trans (add_le_add hge le_rfl))))
    · simp [hx]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add, tsum_eq_sum (s := S) (fun x hx => Set.indicator_of_notMem hx _),
    Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (Finset.mem_coe.mpr hx) _),
    Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← PMF.toOuterMeasure_apply]
  have hgrid : (S.card : ℝ) * (1 / M) ≤ η / 2 := by
    rw [mul_one_div, div_le_iff₀ hMR]
    have h2 : (Nat.ceil (2 * (S.card : ℝ) / η) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_succ _)
    nlinarith [(div_le_iff₀ hη).mp (Nat.le_ceil (2 * (S.card : ℝ) / η))]
  have htail : μ.toOuterMeasure (S : Set α)ᶜ ≤ ENNReal.ofReal (η / 2) :=
    (PMF.toOuterMeasure_compl_le_one_sub μ _
      (by simpa only [PMF.toOuterMeasure_apply_finset] using hS.le)).trans
      (tsub_le_iff_left.mpr (by simpa using ENNReal.ofReal_add_le (p := 1 - η / 2) (q := η / 2)))
  exact (add_le_add (ENNReal.ofReal_le_ofReal hgrid) htail).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- **`PMF`-general pool-level `CloseTo` dual-lattice `BDD` recovery bound:** for any (not
necessarily `ProbComp`-realizable or independent) pool distribution `μ_pool : PMF (List (List ℤ))`
within half-`L¹` distance `δ_pool` of `bddPoolSize m (RowTable.ofMatrix B) dSq` independent draws
from `D_{intLattice B, r}` in `intLatticeBasis B hB` coordinates, and any all-secret rounded
search-LWE solver `W` failing with probability at most `δ_lwe` across
`β ∈ [√alphaSq / √2, √alphaSq]`, `bddFromPoolAndLWE` recovers `List.ofFn c₀` with probability at
least `1 - K * (δ_lwe + m * (3 * ε + (1 / 2) ^ noiseBits)) - δ_pool`, where
`K = dualLiftRounds (RowTable.ofMatrix B) dSq`. -/
theorem bddFromPoolAndLWE_succProb_ge_of_closeTo {n q m noiseBits secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_pool δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_pool : 0 ≤ δ_pool)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (μ_pool : PMF (List (List ℤ)))
    (hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize m (RowTable.ofMatrix B) dSq)).map List.ofFn)
      (ENNReal.ofReal δ_pool))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) - δ_pool ≤
      ((μ_pool.bind fun pool =>
        ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool
          ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  intro K
  let π : PMF (List ℤ) := (discreteGaussian (intLattice B) r hr 0).map
    fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
  let N : ℕ := bddPoolSize m (RowTable.ofMatrix B) dSq
  let inp : BDDInput := ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  let η : ℝ := τ / (2 * (N : ℝ) + 1)
  have hη_pos : 0 < η := div_pos hτ (by positivity)
  obtain ⟨dgs, hdgs⟩ := exists_probComp_closeTo π hη_pos
  have hiid : CloseTo ((PMF.iid π N).map List.ofFn)
      ((PMF.iid (ProbComp.eval dgs) N).map List.ofFn) (ENNReal.ofReal ((N : ℝ) * η)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact (hdgs.symm.iid N).map List.ofFn
  have hclose : CloseTo
      (μ_pool.bind fun pool =>
        ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool inp))
      (ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs W inp))
      (ENNReal.ofReal (δ_pool + (N : ℝ) * η)) := by
    rw [← bind_iid_eval_bddFromPoolAndLWE, ENNReal.ofReal_add hδ_pool (by positivity)]
    exact (hpool.trans hiid).bind_left _
  have hdiff := hclose.abs_toReal_sub_le (by positivity) {List.ofFn c₀}
  have hbase := bddFromDGSAndLWE_succProb_ge (noiseBits := noiseBits) (secParam := secParam)
    hq B hB t₀ c₀ dSq alphaSq halphaSq hr hε hη_pos.le hη hdist hsq dgs hdgs W hW
  have hN_eq : (N : ℝ) = (K : ℝ) * (m : ℝ) := by simp [N, K, bddPoolSize]
  have hmul : η * (2 * (N : ℝ) + 1) = τ := div_mul_cancel₀ τ (by positivity)
  have hKm : (K : ℝ) * ((m : ℝ) * η) = (N : ℝ) * η := by rw [hN_eq, mul_assoc]
  dsimp only at hbase
  linarith [(abs_le.mp hdiff).1]

/-- **`PMF`-general i.i.d. dual-lattice `BDD` recovery bound:** for any single-sample distribution
`μ : PMF (List ℤ)` (no `ProbComp` restriction) within half-`L¹` distance `δ_dgs` of
`D_{intLattice B, r}` in `intLatticeBasis B hB` coordinates, feeding `bddPoolSize` i.i.d. draws
from `μ` into `bddFromPoolAndLWE` achieves the exact same recovery bound
`1 - K * (δ_lwe + m * (3 * ε + (δ_dgs + (1 / 2) ^ noiseBits)))` as `bddFromDGSAndLWE_succProb_ge`.
-/
theorem bddFromPoolAndLWE_iid_succProb_ge {n q m noiseBits secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_dgs δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_dgs : 0 ≤ δ_dgs)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (μ : PMF (List ℤ))
    (hμ : CloseTo μ
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ noiseBits))) ≤
      ((((PMF.iid μ (bddPoolSize m (RowTable.ofMatrix B) dSq)).map List.ofFn).bind fun pool =>
        ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool
          ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  intro K
  set N := bddPoolSize m (RowTable.ofMatrix B) dSq
  have hpool : CloseTo ((PMF.iid μ N).map List.ofFn)
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) N).map List.ofFn)
      (ENNReal.ofReal ((N : ℝ) * δ_dgs)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact (hμ.iid N).map List.ofFn
  have h := bddFromPoolAndLWE_succProb_ge_of_closeTo (noiseBits := noiseBits) (secParam := secParam)
    hq B hB t₀ c₀ dSq alphaSq halphaSq hr hε (by positivity) hη hdist hsq _ hpool W hW
  have hN : (N : ℝ) = (K : ℝ) * (m : ℝ) := by simp [N, K, bddPoolSize]
  dsimp only at h
  rw [hN] at h
  linarith

end PoolSemantics

/-! ### 2. Scaled-Dual Primal `BDD` Adapter and Deterministic Seeded Extraction -/

/-- Primal `BDD` adapter on `intLattice (scaledDualBasis B)` (`scaledDualBasis B = B.adjugateᵀ`)
backed by `bddFromPoolAndLWE`. Here `inp.basisB` holds the **primal** integer basis `B`, while
`inp.target` and `inp.distSq` are the target and squared distance bound in the scaled-dual lattice
`intLattice (scaledDualBasis B)`. When `det = detIntTable inp.basisB` is `0`, returns
`pure (List.replicate inp.basisB.numRows 0)` without dividing by zero or calling `W`; otherwise
scales the first `inp.basisB.numRows` target coordinates (zero-padded if shorter) by `1 / det` and
`inp.distSq` by `1 / det ^ 2`, runs `bddFromPoolAndLWE`, and multiplies the returned dual-basis
coordinates by `scaledDualIntTable inp.basisB` via `intTableMulVec`. -/
noncomputable def scaledDualBDDFromPool (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  let det := detIntTable inp.basisB
  if det = 0 then
    pure (List.replicate inp.basisB.numRows 0)
  else
    let dualInp : BDDInput :=
      { secParam := inp.secParam
        basisB := inp.basisB
        target := (List.range inp.basisB.numRows).map fun i => inp.target.getD i 0 / (det : ℚ)
        distSq := inp.distSq / (det : ℚ) ^ 2 }
    intTableMulVec (scaledDualIntTable inp.basisB) <$>
      bddFromPoolAndLWE q m alphaSq noiseBits W pool dualInp

/-- Singular-basis guard for `scaledDualBDDFromPool`: when `detIntTable inp.basisB = 0`, it returns
the all-zero vector of length `inp.basisB.numRows`. -/
theorem scaledDualBDDFromPool_of_det_eq_zero (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ))
    (inp : BDDInput) (hdet : detIntTable inp.basisB = 0) :
    scaledDualBDDFromPool q m alphaSq noiseBits W pool inp =
      pure (List.replicate inp.basisB.numRows 0) := by
  simp [scaledDualBDDFromPool, hdet]

section ScaledDualPPT

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc BDDInput.enc

private theorem computableInPolyTime_unscaleBDDInput :
    ComputableInPolyTime
      (fun inp : BDDInput =>
        let det := detIntTable inp.basisB
        ({ secParam := inp.secParam
           basisB := inp.basisB
           target := (List.range inp.basisB.numRows).map fun i => inp.target.getD i 0 / (det : ℚ)
           distSq := inp.distSq / (det : ℚ) ^ 2 } : BDDInput))
      BDDInput.enc BDDInput.enc := by
  have _ := rat_intCast
  realize_ppt

/-- Unconditional strict-PPT certificate for `scaledDualBDDFromPool`: given binary polytime `q` and
`alphaSq`, unary polytime `m` and `noiseBits`, polytime `pool` and `inp : BDDInput`, and a
strict-PPT rounded search-LWE solver `W`, `scaledDualBDDFromPool` is unconditionally strict PPT
(including singular `inp.basisB`, `q = 0`, `m = 0`, and short/empty `pool` or `target`). -/
@[program_certificate]
theorem isPPTOn_scaledDualBDDFromPool {α : Type} {encCtx : α ↪ List Bool}
    {q m noiseBits : α → ℕ} {alphaSq : α → ℚ}
    {pool : α → List (List ℤ)} {inp : α → BDDInput}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hpool : ComputableInPolyTime pool encCtx encDGSPool)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a =>
        scaledDualBDDFromPool (q a) (m a) (alphaSq a) (noiseBits a) (W a) (pool a) (inp a)) := by
  have hbasis := BDDInput.enc_basisB_polyTime hinp
  have hcond : ComputableInPolyTime (fun a => decide (detIntTable (inp a).basisB = 0))
      encCtx encBool := by
    have hdet := computableInPolyTime_detIntTable.comp hbasis
    realize_ppt
  have hzero : IsPPTOn encCtx (encList encIntBin)
      (fun a => pure (List.replicate (inp a).basisB.numRows (0 : ℤ))) :=
    (replicate (IntTable.enc_numRows_polyTime hbasis) (const (0 : ℤ))).isPPTOn
  have hdual := isPPTOn_bddFromPoolAndLWE hq hm halphaSq hnoiseBits hpool
    (computableInPolyTime_unscaleBDDInput.comp hinp) hW
  have hpost : ComputableInPolyTime
      (fun p : α × List ℤ => intTableMulVec (scaledDualIntTable (inp p.1).basisB) p.2)
      (encProd encCtx (encList encIntBin)) (encList encIntBin) :=
    computableInPolyTime_intTableMulVec.comp
      ((computableInPolyTime_scaledDualIntTable.comp
        (hbasis.comp (fst encCtx (encList encIntBin)))).prod
        (snd encCtx (encList encIntBin)))
  exact IsPPTOn.ite hcond hzero (hdual.map_with hpost)

/-- Deterministic polynomial-time saved-coin extraction for `scaledDualBDDFromPool`, reusing
`Cslib.Probability.IsPPTOn.exists_total_seeded_evaluator` and reordering inputs to
`((ctx, coins), target)` so a single fixed context-and-coin-tape pair `(a, coins)` yields a
deterministic polynomial-time `List ℚ → List ℤ` solver. For every `a`, `target`, and coin-tape
length `L ≥ c * ((encProd encCtx (encList encRat) (a, target)).length + 1) ^ d`, sampling
`coins` from `Cslib.BitString.uniformList L` reproduces the exact output distribution of
`scaledDualBDDFromPool`; every seed (even shorter ones) stays in its support. -/
theorem exists_seeded_scaledDualBDDFromPool {α : Type} {encCtx : α ↪ List Bool}
    {q m noiseBits secParam : α → ℕ} {alphaSq distSq : α → ℚ}
    {basisB : α → IntTable} {pool : α → List (List ℤ)}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hsecParam : ComputableInPolyTime secParam encCtx encUnary)
    (hbasisB : ComputableInPolyTime basisB encCtx IntTable.enc)
    (hdistSq : ComputableInPolyTime distSq encCtx encRat)
    (hpool : ComputableInPolyTime pool encCtx encDGSPool)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    ∃ (c d : ℕ) (solve : (α × List Bool) × List ℚ → List ℤ),
      ComputableInPolyTime solve
        (encProd (encProd encCtx encBits) (encList encRat)) (encList encIntBin) ∧
      (∀ a target coins,
        solve ((a, coins), target) ∈
          (ProbComp.eval (scaledDualBDDFromPool (q a) (m a) (alphaSq a) (noiseBits a)
            (W a) (pool a) ⟨secParam a, basisB a, target, distSq a⟩)).support) ∧
      ∀ a target L,
        c * ((encProd encCtx (encList encRat) (a, target)).length + 1) ^ d ≤ L →
        (BitString.uniformList L).map (fun coins => solve ((a, coins), target)) =
          ProbComp.eval (scaledDualBDDFromPool (q a) (m a) (alphaSq a) (noiseBits a)
            (W a) (pool a) ⟨secParam a, basisB a, target, distSq a⟩) := by
  let encQ := encProd encCtx (encList encRat)
  have hinp : ComputableInPolyTime
      (fun p : α × List ℚ => (⟨secParam p.1, basisB p.1, p.2, distSq p.1⟩ : BDDInput))
      encQ BDDInput.enc := by
    realize_ppt
  have hW' : IsPPTOn (encProd encQ encLWESamples) (encList encIntBin)
      (fun p => W p.1.1 p.2) :=
    hW.preprocess (prepare := fun p : (α × List ℚ) × List (List ℕ × ℕ) => (p.1.1, p.2))
      (by realize_ppt)
  have hppt := isPPTOn_scaledDualBDDFromPool (encCtx := encQ) (W := fun p => W p.1)
    (q := fun p => q p.1) (m := fun p => m p.1) (alphaSq := fun p => alphaSq p.1)
    (noiseBits := fun p => noiseBits p.1) (pool := fun p => pool p.1)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    hinp hW'
  obtain ⟨c, d, evaluate, heval, hsupp, hlaw⟩ := hppt.exists_total_seeded_evaluator
  have hswap : ComputableInPolyTime
      (fun p : (α × List Bool) × List ℚ => ((p.1.1, p.2), p.1.2))
      (encProd (encProd encCtx encBits) (encList encRat)) (encProd encQ encBits) := by
    realize_ppt
  exact ⟨c, d, fun p => evaluate (p.1.1, p.2) p.1.2, heval.comp hswap,
    fun a target coins => hsupp (a, target) coins,
    fun a target L hL => (hlaw (a, target) L hL).symm⟩

end ScaledDualPPT

/-- **`PMF`-general primal `BDD.IsSolution` bound on `intLattice (scaledDualBasis B)`:** for a
nonsingular integer basis `B`, any rational target list `tScaled : List ℚ` (zero-padded or
truncated to length `n`) forming a valid `BDD` instance on `intLattice (scaledDualBasis B)` at
radius `d₀ ≤ |det B| * √alphaSq * q / (√2 * r)` with `d₀ ^ 2 ≤ d₀Sq`, and any pool distribution
`μ_pool : PMF (List (List ℤ))` within `CloseTo` distance `δ_pool` of `bddPoolSize m
(RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2)` i.i.d. draws from `D_{intLattice B, r}` in
`intLatticeBasis B hB` coordinates, `scaledDualBDDFromPool` outputs a `BDD.IsSolution` with
probability at least `1 - K * (δ_lwe + m * (3 * ε + (1 / 2) ^ noiseBits)) - δ_pool`, where
`K = dualLiftRounds (RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2)`. For an i.i.d. pool from
`μ : PMF (List ℤ)` within `δ_dgs` of the ideal single-sample law, supply
`(hμ.iid _).map List.ofFn` with `δ_pool = K * m * δ_dgs`. -/
theorem scaledDualBDDFromPool_isSolution_prob_ge {n q m noiseBits secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (tScaled : List ℚ) (d₀Sq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {d₀ r ε δ_pool δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_pool : 0 ≤ δ_pool)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hvalid : BDD.IsValidInstance (intLattice (scaledDualBasis B)) d₀
      (WithLp.toLp 2 fun i : Fin n => (tScaled.getD i.val 0 : ℝ)))
    (hd₀ : d₀ ≤ |(B.det : ℝ)| * Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hd₀Sq : d₀ ^ 2 ≤ (d₀Sq : ℝ))
    (μ_pool : PMF (List (List ℤ)))
    (hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize m (RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2))).map List.ofFn)
      (ENNReal.ofReal δ_pool))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2)
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) - δ_pool ≤
      ((μ_pool.bind fun pool =>
        ProbComp.eval (scaledDualBDDFromPool q m alphaSq noiseBits W pool
          ⟨secParam, RowTable.ofMatrix B, tScaled, d₀Sq⟩)).toOuterMeasure
        {v | BDD.IsSolution (intLattice (scaledDualBasis B)) d₀
          (WithLp.toLp 2 fun i : Fin n => (tScaled.getD i.val 0 : ℝ))
          (toVecℤ fun i : Fin n => v.getD i.val 0)}).toReal := by
  have hdetR : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hdetAbs : 0 < |(B.det : ℝ)| := abs_pos.mpr hdetR
  let t₀ : Fin n → ℚ := fun i => tScaled.getD i.val 0 / (B.det : ℚ)
  let t₀Vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (t₀ i : ℝ)
  let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (tScaled.getD i.val 0 : ℝ)
  let dDual : ℝ := d₀ / |(B.det : ℝ)|
  have ht_smul : (B.det : ℝ) • t₀Vec = tVec := by
    ext i
    simp only [t₀Vec, tVec, t₀, PiLp.smul_apply, smul_eq_mul, Rat.cast_div, Rat.cast_intCast,
      mul_div_cancel₀ _ hdetR]
  have hd_mul : |(B.det : ℝ)| * dDual = d₀ := mul_div_cancel₀ d₀ hdetAbs.ne'
  obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ :=
    (bdd_isValidInstance_scaledDual_iff hB dDual t₀Vec).mp (by rwa [hd_mul, ht_smul])
  obtain ⟨c₀, rfl, -⟩ := existsUnique_dualLatticeVec_of_mem_dual hB hx₀_mem
  have hdist : ‖t₀Vec - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r) :=
    hx₀_dist.trans ((div_le_iff₀' hdetAbs).mpr (by rwa [← mul_div_assoc, ← mul_assoc]))
  have hsq : ‖t₀Vec - dualLatticeVec B c₀‖ ^ 2 ≤ ((d₀Sq / (B.det : ℚ) ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast]
    refine (pow_le_pow_left₀ (norm_nonneg _) hx₀_dist 2).trans ?_
    rw [show dDual ^ 2 = d₀ ^ 2 / (B.det : ℝ) ^ 2 by rw [div_pow, sq_abs]]
    exact div_le_div_of_nonneg_right hd₀Sq (sq_nonneg _)
  have hprob := bddFromPoolAndLWE_succProb_ge_of_closeTo (noiseBits := noiseBits)
    (secParam := secParam) hq B hB t₀ c₀ (d₀Sq / (B.det : ℚ) ^ 2) alphaSq halphaSq hr hε hδ_pool
    hη hdist hsq μ_pool hpool W hW
  have hmap :
      (μ_pool.bind fun pool => ProbComp.eval (scaledDualBDDFromPool q m alphaSq noiseBits W pool
        ⟨secParam, RowTable.ofMatrix B, tScaled, d₀Sq⟩)) =
      (μ_pool.bind fun pool => ProbComp.eval (bddFromPoolAndLWE q m alphaSq noiseBits W pool
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, d₀Sq / (B.det : ℚ) ^ 2⟩)).map
        (intTableMulVec (RowTable.ofMatrix (scaledDualBasis B))) := by
    rw [PMF.map_bind]
    exact congrArg μ_pool.bind (funext fun _ => by
      simp only [scaledDualBDDFromPool, detIntTable_ofMatrix, hB, ↓reduceIte,
        scaledDualIntTable_ofMatrix, RowTable.numRows_ofMatrix, List.map_range_eq_ofFn,
        ProbComp.eval_map, t₀])
  rw [hmap, PMF.toOuterMeasure_map_apply]
  refine hprob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro raw rfl
  have hcoord : (fun i : Fin n =>
      (intTableMulVec (RowTable.ofMatrix (scaledDualBasis B)) (List.ofFn c₀)).getD i.val 0) =
      scaledDualBasis B *ᵥ c₀ := funext fun i => by
    rw [intTableMulVec_getD _ (scaledDualBasis B) rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt _ a.isLt b.isLt)]
    exact congrArg (fun v => (scaledDualBasis B *ᵥ v) i) (funext fun j => by simp)
  change BDD.IsSolution (intLattice (scaledDualBasis B)) d₀ tVec _
  rw [hcoord, toVecℤ_scaledDualBasis_mulVec hB c₀, ← hd_mul, ← ht_smul]
  exact (bdd_isSolution_scaledDual_iff hB dDual t₀Vec (dualLatticeVec B c₀)).mpr
    ⟨dualLatticeVec_mem_dual hB c₀, hx₀_dist⟩

/-! ### 3. Smoothing-Parameter Unique-Decoding Bridge on `intLattice (scaledDualBasis B)` -/

/-- **Regev unique-decoding radius bound on `intLattice (scaledDualBasis B)`:** reusing
`ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter` and
`minimum_intLattice_scaledDualBasis`, for `0 < n`, `0 < q`, nonsingular `B`, `0 < ε`,
`α < √(log (2 / ε) / π)`, and `√2 * q * η_ε(intLattice B) ≤ r`, the scaled-dual `BDD` radius
`d₀ = |det B| * α * q / (√2 * r)` satisfies `2 * d₀ < ZLattice.minimum (intLattice
(scaledDualBasis B))`. Note `0 < r` is derived from `0 < q` and `smoothingParameter_pos`, while
`0 < n` is required because `ZLattice.minimum ⊥ = 0`. -/
theorem two_mul_regevRadius_lt_minimum_scaledDual {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {α ε r : ℝ} (hε : 0 < ε)
    (hα : α < Real.sqrt (Real.log (2 / ε) / Real.pi))
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r) :
    2 * (|(B.det : ℝ)| * α * (q : ℝ) / (Real.sqrt 2 * r)) <
      ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
      simp at h0⟩⟩
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule _
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule _
  have hmin_pos : 0 < ZLattice.minimum D := ZLattice.minimum_pos (ZLattice.ne_bot D)
  have hη_pos : 0 < smoothingParameter (intLattice B) ε := smoothingParameter_pos _ hε
  have hlb : Real.sqrt (Real.log (2 / ε) / Real.pi) ≤
      smoothingParameter (intLattice B) ε * ZLattice.minimum D :=
    (div_le_iff₀ hmin_pos).mp (sqrt_log_div_minimum_dual_le_smoothingParameter (intLattice B) hε)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hη
  have hdet : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have h2qη : 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt 2 * r := by
    have hmul := mul_le_mul_of_nonneg_left hη hsq2.le
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    nlinarith
  have hcore : 2 * α * (q : ℝ) < ZLattice.minimum D * (Real.sqrt 2 * r) := by
    have h1 := mul_lt_mul_of_pos_left (hα.trans_le hlb) (by positivity : (0 : ℝ) < 2 * (q : ℝ))
    have h2 := mul_le_mul_of_nonneg_right h2qη hmin_pos.le
    linarith
  rw [minimum_intLattice_scaledDualBasis hB, mul_div_assoc', div_lt_iff₀ (mul_pos hsq2 hr)]
  have hscaled := mul_lt_mul_of_pos_left hcore hdet
  linarith

/-- Concrete-constant specialization of `two_mul_regevRadius_lt_minimum_scaledDual`: for every
`ε ∈ (0, 1 / 2]` (in particular every `ε ∈ (0, 1 / 10]`) and every `α ≤ 1 / 2`, since
`exp (π / 4) < exp 1 < 4 ≤ 2 / ε`, the scaled-dual `BDD` radius
`d₀ = |det B| * α * q / (√2 * r)` satisfies `2 * d₀ < ZLattice.minimum (intLattice
(scaledDualBasis B))`. -/
theorem two_mul_regevRadius_lt_minimum_scaledDual_of_le_half {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {α ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hα : α ≤ 1 / 2)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r) :
    2 * (|(B.det : ℝ)| * α * (q : ℝ) / (Real.sqrt 2 * r)) <
      ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  have h2ε : (4 : ℝ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hexp : Real.exp (Real.pi / 4) < 2 / ε :=
    (Real.exp_lt_exp.mpr (show Real.pi / 4 < 1 by linarith [Real.pi_lt_four])).trans_le
      (by linarith [Real.exp_one_lt_d9])
  have hlog : Real.pi / 4 < Real.log (2 / ε) :=
    (Real.lt_log_iff_exp_lt (div_pos two_pos hε0)).mpr hexp
  have hdiv : (1 / 2 : ℝ) ^ 2 < Real.log (2 / ε) / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt (Real.log (2 / ε) / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) hdiv
  exact two_mul_regevRadius_lt_minimum_scaledDual hn hq hB hε0 (hα.trans_lt hsqrt) hη

end Cslib.Crypto

end

/-! ### 4. Unconditional Non-Vacuity and Boundary Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped ENNReal _root_.Matrix

private lemma constZero_rerand_succProb_ge (n : ℕ) (s : Fin n → ZMod 2) (β : ℝ) :
    1 - (1 - 1 / (2 : ℝ) ^ n + (n : ℝ) * (2 : ℕ) / (2 : ℝ) ^ 8) ≤
      (((PMF.pi fun _ : Fin 1 => discreteLWESample 2 s (roundedGaussian 2 β)).bind fun X =>
        ProbComp.eval (rerandomizeLWESolver n 2 8 (fun _ => pure (List.replicate n 0))
          (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod 2) = s j}).toReal := by
  refine succProb_rerandomizeLWESolver_ge s (roundedGaussian 2 β)
    (fun _ => pure (List.replicate n 0)) ?_
  have hge : PMF.uniformOfFintype (Fin n → ZMod 2) 0 ≤
      ((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun _ =>
          (ProbComp.eval (pure (List.replicate n (0 : ℤ)) : ProbComp (List ℤ))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod 2) = s' j)) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : Fin n → ZMod 2))
    simp [PMF.bind_const, List.getD_eq_getElem?_getD]
  have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
  have hu : (PMF.uniformOfFintype (Fin n → ZMod 2) 0).toReal = 1 / (2 : ℝ) ^ n := by
    simp [PMF.uniformOfFintype_apply, one_div]
  linarith

private lemma smoothing_le_of_col_norm_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (k : ℕ) {C r : ℝ} (hr : 0 ≤ r) (hcol : ∀ j : Fin n, ‖intCol B j‖ ≤ C)
    (hbd : Real.sqrt 2 * 2 * Real.sqrt ((k + Nat.clog 2 (n + 1) + 3 : ℕ) : ℝ) * C ≤ r) :
    Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ k) ≤ r := by
  have hfac : (0 : ℝ) < Real.sqrt 2 * 2 := by positivity
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hsm := smoothingParameter_halfPow_le_of_gramSchmidt
    ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) (L := intLattice B) rfl k
    (s := r / (Real.sqrt 2 * 2)) (div_nonneg hr hfac.le) fun j => by
      rw [le_div_iff₀ hfac]
      have hgs : ‖gramSchmidt ℝ (intCol B) j‖ ≤ C :=
        (norm_gramSchmidt_le ℝ (intCol B) j).trans (hcol j)
      have hsq := Real.sqrt_nonneg ((k + Nat.clog 2 (n + 1) + 3 : ℕ) : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left hgs (mul_nonneg hfac.le hsq)]
  have h := (le_div_iff₀ hfac).mp hsm
  cast_linarith

-- Boundary witness: `det = 0` guard on a singular 2×2 matrix, `n = 0` pool sizes and probability-1
-- `scaledDualBDDFromPool` recovery, and failure of `2 * d₀ < minimum` at `n = 0` (showing `0 < n`
-- is necessary).
private example :
    let Bsing : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 2, 4]
    let B0 : Matrix (Fin 0) (Fin 0) ℤ := default
    scaledDualBDDFromPool 2 3 (1 / 4) 4 (fun _ => pure [9, 9]) []
        ⟨0, RowTable.ofMatrix Bsing, [1, 2], 1⟩ = pure [0, 0] ∧
      bddPoolSize 0 (RowTable.ofMatrix B0) 1 = 0 ∧
      bddPoolSize 3 (RowTable.ofMatrix B0) 1 = 3 ∧
      (1 : ℝ) ≤
        (((PMF.pure ([] : List (List ℤ))).bind fun pool =>
          ProbComp.eval (scaledDualBDDFromPool 2 0 (1 / 4) 0 (fun _ => pure []) pool
            ⟨0, RowTable.ofMatrix B0, [], 0⟩)).toOuterMeasure
          {v | BDD.IsSolution (intLattice (scaledDualBasis B0)) 0
            (WithLp.toLp 2 fun i : Fin 0 => (([] : List ℚ).getD i.val 0 : ℝ))
            (toVecℤ fun i : Fin 0 => v.getD i.val 0)}).toReal ∧
      ¬ (2 * (|(B0.det : ℝ)| * (1 / 2) * ((2 : ℕ) : ℝ) / (Real.sqrt 2 * 1)) <
        ZLattice.minimum (intLattice (scaledDualBasis B0))) := by
  intro Bsing B0
  have hsing : detIntTable (RowTable.ofMatrix Bsing) = 0 := by
    rw [detIntTable_ofMatrix]
    decide
  have hB0 : B0.det ≠ 0 := by decide
  have hK0 : dualLiftRounds (RowTable.ofMatrix B0) 1 = 1 := by
    have hf : intTableFrobSq (RowTable.ofMatrix B0) = 0 := by decide
    rw [dualLiftRounds, hf]
    norm_num
  refine ⟨?_, by simp [bddPoolSize], by simp [bddPoolSize, hK0], ?_, ?_⟩
  · rw [scaledDualBDDFromPool_of_det_eq_zero _ _ _ _ _ _ _ hsing]
    simp [RowTable.numRows_ofMatrix]
  · have hη0 : Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B0) (1 / 10) ≤ 1 := by
      rw [smoothingParameter_eq_zero_of_subsingleton (intLattice B0) (by norm_num)]
      norm_num
    have hpool0 : CloseTo (PMF.pure ([] : List (List ℤ)))
        ((PMF.iid ((discreteGaussian (intLattice B0) 1 one_pos 0).map
            fun v => List.ofFn fun j => (intLatticeBasis B0 hB0).repr v j)
          (bddPoolSize 0 (RowTable.ofMatrix B0) (0 / (B0.det : ℚ) ^ 2))).map List.ofFn)
        (ENNReal.ofReal 0) := by
      rw [bddPoolSize, mul_zero, show ∀ ν : PMF (List ℤ), PMF.iid ν 0 = PMF.pure Fin.elim0 from
        fun _ => rfl]
      simp [pmf_norm]
    have hprob := scaledDualBDDFromPool_isSolution_prob_ge (q := 2) (m := 0) (noiseBits := 0)
      (secParam := 0) le_rfl B0 hB0 [] 0 (1 / 4) (by norm_num) (d₀ := 0) (r := 1) (ε := 1 / 10)
      (δ_pool := 0) (δ_lwe := 0) one_pos (by norm_num) le_rfl hη0
      ⟨0, Submodule.zero_mem _, by simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]⟩
      (by positivity) (by norm_num) _ hpool0 (fun _ => pure []) fun s _ _ => by
        simp [PMF.bind_const, PMF.toOuterMeasure_pure_apply]
    simpa using hprob
  · have hmin0 : ZLattice.minimum (intLattice (scaledDualBasis B0)) = 0 := by
      rw [show intLattice (scaledDualBasis B0) = ⊥ from Subsingleton.elim _ _]
      exact ZLattice.minimum_bot
    rw [hmin0, not_lt]
    positivity

-- 1-D negative-determinant witness (`B = !![-2]`, `det = -2`, `scaledDualBasis B = !![1]`):
-- exercises `bddFromPoolAndLWE_iid_succProb_ge` and `scaledDualBDDFromPool_isSolution_prob_ge`
-- directly on the exact (non-`ProbComp`) `discreteGaussian` `PMF` at `r = 24`, plus the
-- unique-decoding radius bound `2 * d₀ < minimum`.
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    let hB : B.det ≠ 0 := by decide
    let π : PMF (List ℤ) := (discreteGaussian (intLattice B) 24 (by norm_num) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    let W := rerandomizeLWESolver 1 2 8 (fun _ => pure [0])
    (2 / 5 : ℝ) ≤
        ((((PMF.iid π 1).map List.ofFn).bind fun pool =>
          ProbComp.eval (bddFromPoolAndLWE 2 1 (1 / 256) 10 W pool
            ⟨0, RowTable.ofMatrix B, [-(599 / 400)], 1 / 160000⟩)).toOuterMeasure {[3]}).toReal ∧
      (2 / 5 : ℝ) ≤
        ((((PMF.iid π 1).map List.ofFn).bind fun pool =>
          ProbComp.eval (scaledDualBDDFromPool 2 1 (1 / 256) 10 W pool
            ⟨0, RowTable.ofMatrix B, [599 / 200], 1 / 40000⟩)).toOuterMeasure
          {v | BDD.IsSolution (intLattice (scaledDualBasis B)) (1 / 200)
            (WithLp.toLp 2 fun i : Fin 1 => (([599 / 200] : List ℚ).getD i.val 0 : ℝ))
            (toVecℤ fun i : Fin 1 => v.getD i.val 0)}).toReal ∧
      2 * (|(B.det : ℝ)| * (1 / 16) * ((2 : ℕ) : ℝ) / (Real.sqrt 2 * 24)) <
        ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  intro B hB π W
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 12) ≤ 24 :=
    smoothing_le_of_col_norm_le B hB 12 (C := 2) (by norm_num) (fun j => by
        rw [Fin.eq_zero j, EuclideanSpace.norm_eq]
        simp [B, intCol]) <| by
      have h16 : Real.sqrt ((12 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ) ≤ 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [show Nat.clog 2 2 = 1 by decide]⟩
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ((12 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ)]
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 160000) = 1 := by
    rw [dualLiftRounds, show intTableFrobSq (RowTable.ofMatrix B) = 4 by decide]
    norm_num
  refine ⟨?_, ?_, two_mul_regevRadius_lt_minimum_scaledDual_of_le_half one_pos (by decide) hB
    (by positivity) (by norm_num) (by norm_num) hη⟩
  · have hnorm : ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(599 / 400)] : Fin 1 → ℚ) i : ℝ)) -
        dualLatticeVec B ![3]‖ ≤ 1 / 400 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, Matrix.cons_val_zero,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply, Matrix.inv_def,
        Matrix.adjugate_fin_one, Matrix.det_fin_one]
      norm_num
    have hdist := hnorm.trans (show (1 / 400 : ℝ) ≤
        Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) / (Real.sqrt 2 * 24) by
      rw [h256, le_div_iff₀ (by positivity)]
      cast_linarith)
    have hprob := bddFromPoolAndLWE_iid_succProb_ge (q := 2) (m := 1) (noiseBits := 10)
      (secParam := 0) le_rfl B hB ![-(599 / 400)] ![3] (1 / 160000) (1 / 256) (by norm_num)
      (by norm_num) (by positivity) le_rfl hη hdist
      ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by norm_num))
      π (by simp [π]) W (fun s β _ => constZero_rerand_succProb_ge 1 s β)
    dsimp only at hprob
    rw [bddPoolSize, hK, mul_one] at hprob
    exact le_trans (by norm_num) hprob
  · have hdSq : (1 / 40000 : ℚ) / (B.det : ℚ) ^ 2 = 1 / 160000 := by norm_num [B]
    have hvalid : BDD.IsValidInstance (intLattice (scaledDualBasis B)) (1 / 200)
        (WithLp.toLp 2 fun i : Fin 1 => (([599 / 200] : List ℚ).getD i.val 0 : ℝ)) :=
      ⟨toVecℤ (scaledDualBasis B *ᵥ ![3]), (mem_intLattice_iff _ _).mpr ⟨![3], rfl⟩, by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        simp [B, scaledDualBasis, Matrix.adjugate_fin_one, Matrix.mulVec, dotProduct, toVecℤ]
        norm_num⟩
    have hd0 : (1 / 200 : ℝ) ≤
        |(B.det : ℝ)| * Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) / (Real.sqrt 2 * 24) := by
      rw [show B.det = -2 by decide, h256, le_div_iff₀ (by positivity)]
      norm_num
      linarith
    have hprob := scaledDualBDDFromPool_isSolution_prob_ge (q := 2) (m := 1) (noiseBits := 10)
      (secParam := 0) le_rfl B hB [599 / 200] (1 / 40000) (1 / 256) (by norm_num)
      (by norm_num) (by positivity) le_rfl hη hvalid hd0 (by norm_num)
      ((PMF.iid π 1).map List.ofFn) (by
        rw [hdSq, bddPoolSize, hK, mul_one, ENNReal.ofReal_zero]
        exact CloseTo.refl _) W (fun s β _ => constZero_rerand_succProb_ge 1 s β)
    dsimp only at hprob
    rw [hdSq, hK] at hprob
    exact le_trans (by norm_num) hprob

-- 2-D skewed, non-symmetric, negative-determinant witness (`B = !![1, 2; 3, 0]`, `det = -6`,
-- `scaledDualBasis B = !![0, -3; -2, 1]`): exercises `scaledDualBDDFromPool_isSolution_prob_ge`
-- (checking adjugate transpose and signed division) and
-- `two_mul_regevRadius_lt_minimum_scaledDual_of_le_half` at `ε = 1 / 10`, `α = 1 / 2`, tight `r`.
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]
    let hB : B.det ≠ 0 := by decide
    let π : PMF (List ℤ) := (discreteGaussian (intLattice B) 60 (by norm_num) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    let W := rerandomizeLWESolver 2 2 8 (fun _ => pure [0, 0])
    (1 / 5 : ℝ) ≤
        ((((PMF.iid π 1).map List.ofFn).bind fun pool =>
          ProbComp.eval (scaledDualBDDFromPool 2 1 (1 / 256) 10 W pool
            ⟨0, RowTable.ofMatrix B, [6001 / 1000, -4], 1 / 1000000⟩)).toOuterMeasure
          {v | BDD.IsSolution (intLattice (scaledDualBasis B)) (1 / 1000)
            (WithLp.toLp 2 fun i : Fin 2 => (([6001 / 1000, -4] : List ℚ).getD i.val 0 : ℝ))
            (toVecℤ fun i : Fin 2 => v.getD i.val 0)}).toReal ∧
      2 * (|(B.det : ℝ)| * (1 / 2) * ((5 : ℕ) : ℝ) /
          (Real.sqrt 2 * (Real.sqrt 2 * (5 : ℕ) * smoothingParameter (intLattice B) (1 / 10)))) <
        ZLattice.minimum (intLattice (scaledDualBasis B)) := by
  intro B hB π W
  refine ⟨?_, two_mul_regevRadius_lt_minimum_scaledDual_of_le_half (by decide) (by decide) hB
    (by norm_num) (by norm_num) le_rfl le_rfl⟩
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : Real.sqrt 2 * (2 : ℕ) * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 12) ≤ 60 := by
    refine smoothing_le_of_col_norm_le B hB 12 (C := 4) (by norm_num) (fun j => ?_) ?_
    · rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      fin_cases j <;> simp [B, intCol, Fin.sum_univ_two] <;> norm_num
    · have hclog : Nat.clog 2 3 = 2 := by decide
      have h17 : Real.sqrt ((17 : ℕ) : ℝ) ≤ 5 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [show 2 + 1 = 3 from rfl, hclog, show 12 + 2 + 3 = 17 from rfl]
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ((17 : ℕ) : ℝ)]
  have hdet : B.det = -6 := by decide
  have hdSq : (1 / 1000000 : ℚ) / (B.det : ℚ) ^ 2 = 1 / 36000000 := by norm_num [hdet]
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 36000000) = 1 := by
    have hf : intTableFrobSq (RowTable.ofMatrix B) = 14 := by decide
    rw [dualLiftRounds, hf]
    norm_num
  have hvalid : BDD.IsValidInstance (intLattice (scaledDualBasis B)) (1 / 1000)
      (WithLp.toLp 2 fun i : Fin 2 => (([6001 / 1000, -4] : List ℚ).getD i.val 0 : ℝ)) := by
    refine ⟨toVecℤ (scaledDualBasis B *ᵥ ![1, -2]),
      (mem_intLattice_iff _ _).mpr ⟨![1, -2], rfl⟩, ?_⟩
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp [B, scaledDualBasis, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, toVecℤ,
      Fin.sum_univ_two]
    norm_num
  have hd0 : (1 / 1000 : ℝ) ≤
      |(B.det : ℝ)| * Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) / (Real.sqrt 2 * 60) := by
    rw [hdet, h256, le_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hpool : CloseTo ((PMF.iid π 1).map List.ofFn)
      ((PMF.iid π (bddPoolSize 1 (RowTable.ofMatrix B)
        ((1 / 1000000 : ℚ) / (B.det : ℚ) ^ 2))).map List.ofFn) (ENNReal.ofReal 0) := by
    rw [hdSq, bddPoolSize, hK, mul_one, ENNReal.ofReal_zero]
    exact CloseTo.refl _
  have hprob := scaledDualBDDFromPool_isSolution_prob_ge (q := 2) (m := 1) (noiseBits := 10)
    (secParam := 0) le_rfl B hB [6001 / 1000, -4] (1 / 1000000) (1 / 256) (by norm_num)
    (by norm_num) (by positivity) le_rfl hη hvalid hd0 (by norm_num) _ hpool W
    (fun s β _ => constZero_rerand_succProb_ge 2 s β)
  dsimp only at hprob
  rw [hdSq, hK] at hprob
  exact le_trans (by norm_num) hprob

-- Unconditional strict-PPT and seeded deterministic-evaluator witness with an input-reading
-- `wordSolverToListSolver` wrapped in `rerandomizeLWESolver`, varying over `(inp, pool)`.
private example :
    let encCtx := encProd BDDInput.enc encDGSPool
    let W := rerandomizeLWESolver 2 5 4 (wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    ∃ (c d : ℕ) (solve : ((BDDInput × List (List ℤ)) × List Bool) × List ℚ → List ℤ),
      ComputableInPolyTime solve
        (encProd (encProd encCtx encBits) (encList encRat)) (encList encIntBin) ∧
      ∀ (a : BDDInput × List (List ℤ)) (target : List ℚ) (L : ℕ),
        c * ((encProd encCtx (encList encRat) (a, target)).length + 1) ^ d ≤ L →
        (BitString.uniformList L).map (fun coins => solve ((a, coins), target)) =
          ProbComp.eval (scaledDualBDDFromPool 5 3 (1 / 256) 10 W a.2
            ⟨a.1.secParam, a.1.basisB, target, a.1.distSq⟩) := by
  intro encCtx W
  have hword : IsPPTOn (encProd encCtx encBits) encBits (fun p => pure (p.2.take 4)) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : (BDDInput × List (List ℤ)) × List Bool => p.2.take 4)
      (encProd encCtx encBits) encBits).isPPTOn
  have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4))
    (ComputableInPolyTime.const 5) hword
  have hrerand := isPPTOn_rerandomizeLWESolver
    (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)
    hlist
  have hinp := ComputableInPolyTime.fst BDDInput.enc encDGSPool
  have hpool := ComputableInPolyTime.snd BDDInput.enc encDGSPool
  obtain ⟨c, d, solve, hsolve, -, hlaw⟩ := exists_seeded_scaledDualBDDFromPool
    (W := fun _ => W) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.const (1 / 256 : ℚ)) (ComputableInPolyTime.const 10)
    (BDDInput.enc_secParam_polyTime hinp) (BDDInput.enc_basisB_polyTime hinp)
    (BDDInput.enc_distSq_polyTime hinp) hpool hrerand
  exact ⟨c, d, solve, hsolve, hlaw⟩

end Witnesses
