/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.Security.Adversary
import CslibFrontier.Crypto.Computational.ProxySignature.Security.OrderBounds
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Warrant-Based Proxy Signature Security under Discrete Logarithm in the ROM

This module proves asymptotic single-honest-proxy malicious-proxy warrant EUF-CMA security
(`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.warrantEufCma_proxyNativeROMScheme`)
for the unweighted word-level two-Schnorr proxy signature variant (inspired by Kim-Park-Won,
ICICS 1997, omitting the delegation-challenge weight on `skP` and `pkP`, and omitting `pkO` from
`Hw` and `(pkO, pkP)` from `Hm`)
(`Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantNativeROMScheme`) in the random oracle
model under the discrete logarithm assumption (`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`) for
fixed honestly generated `(pkO, pkP)` and deterministic group setups `PMF.pure (description n)`.

## Reduction architecture

Building on `typedProxyWarrantEufCmaGame_le_sampled` and `proxyForkPass` from
`ProxySignature.ForkPass`, the proof is decomposed into focused submodules under
`CslibFrontier/Crypto/Computational/ProxySignature/Security/`:

* `Security.Adversary`: strict-PPT two-order forking discrete-log adversary
  `proxyForkingAdversary` and its uniform PPT certificate `isPPTOn_proxyForkingAdversary`.
* `Security.ForkCore`: named reduction context (`ForkCtx`, `ProxySample`), discrete-log extraction
  algebra, unified two-run transcript alignment, direct `Probability.Forking.le_add_sqrt_fork`
  bridge, and three-way query-order partition (`E₀`, `E₁`, `E₂`).
* `Security.OrderBounds`: Order-1 (`iM < iW`, `eM ≠ 0`) single-step forking and Order-2 (`iW < iM`)
  `Forking.glue` tape patching, inner forking, and outer challenge rewinding bounds combined into
  `wonProb_proxySample_le`.
* This module averages `wonProb_proxySample_le` over the sampled key/transcript law, relates the
  ideal forking game to `discreteLogGame` via `GameHop` (`peel_binds`), and derives the concrete
  and asymptotic EUF-CMA bounds.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyForkingAdversary`: the certified strict-PPT
  two-order forking discrete-log adversary (re-exported from `Security.Adversary`).

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyForkingAdversary`: strict-PPT
  certificate for `proxyForkingAdversary` (re-exported from `Security.Adversary`).
* `DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_of_closeTo`:
  conditional saved-coin helper at fixed `(n, d)` and replay parameters.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_le`:
  concrete quantitative EUF-CMA advantage bound in terms of `discreteLogGame` and `2 ^ (-m)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.warrantEufCma_proxyNativeROMScheme`:
  asymptotic EUF-CMA security under `PrimeOrderGroupFamily.DiscreteLog`.

## References

* [BellareNeven2006]
* [PointchevalStern2000]
* [Schnorr1991]
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Crypto.ProxySignature Cslib.Crypto.ProxySignature.Internal
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Sample law, ideal forking game, and reduction to `discreteLogGame` -/

private theorem summable_toReal_mul_le {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (h0 : ∀ a, 0 ≤ f a) (hC : ∀ a, f a ≤ C) :
    Summable fun a => (μ a).toReal * f a :=
  Probability.PMF.summable_toReal_mul_of_abs_le μ f (C := C) fun a _ =>
    (abs_of_nonneg (h0 a)).trans_le (hC a)

private theorem tsum_toReal_mul_add_mul {α : Type*} (μ : PMF α) (a b : ℝ) {f g : α → ℝ}
    (hf : Summable fun s => (μ s).toReal * f s) (hg : Summable fun s => (μ s).toReal * g s) :
    (∑' s, (μ s).toReal * (a * f s + b * g s)) =
      a * (∑' s, (μ s).toReal * f s) + b * (∑' s, (μ s).toReal * g s) := by
  have hfun : (fun s => (μ s).toReal * (a * f s + b * g s)) =
      fun s => a * ((μ s).toReal * f s) + b * ((μ s).toReal * g s) := funext fun _ => by ring
  rw [hfun, (hf.mul_left a).tsum_add (hg.mul_left b), tsum_mul_left, tsum_mul_left]

private noncomputable def proxySampleLaw (ctx : ForkCtx) :
    PMF (ProxySample ctx.F ctx.d ctx.m) :=
  (PMF.uniformOfFintype (ZMod (ctx.F.order ctx.d))).bind fun xO =>
    (PMF.uniformOfFintype (ZMod (ctx.F.order ctx.d))).bind fun xP =>
      (BitString.uniformList ctx.budget).bind fun coins =>
        ((PMF.iid (Protocols.SigmaProtocol.simulateConversation
          (PrimeOrderGroupFamily.schnorrSampledSimulate ctx.n ctx.d (m := ctx.m))
          (xO • ctx.F.generator ctx.d)) (2 * ctx.budget)).map List.ofFn).map
          fun trs => ⟨xO, xP, coins, trs⟩

private theorem mem_support_proxySampleLaw {ctx : ForkCtx}
    {s : ProxySample ctx.F ctx.d ctx.m} (hs : s ∈ (proxySampleLaw ctx).support) :
    ctx.budget ≤ s.trs.length := by
  simp only [proxySampleLaw, PMF.support_bind, Set.mem_iUnion, exists_prop] at hs
  rcases hs with ⟨_, _, _, _, _, _, hmap⟩
  rw [PMF.support_map, Set.mem_image] at hmap
  rcases hmap with ⟨trs, htrs, rfl⟩
  rw [PMF.support_map, Set.mem_image] at htrs
  rcases htrs with ⟨f, _, rfl⟩
  simp only [List.length_ofFn]
  omega

private theorem uniformList_one_bind_headD {α : Type*} (f : Bool → PMF α) :
    (BitString.uniformList 1).bind (fun bits => f (bits.headD false)) =
      (PMF.uniformOfFintype Bool).bind f := by
  simp [BitString.uniformList_succ, BitString.uniformList_zero]

private theorem sum_fin_dyadic_hit {Q : ℕ} (ctx : ForkCtx) (xO : ZMod (ctx.F.order ctx.d))
    (p : ℕ → ProbComp (List Bool)) :
    ∑ i : Fin Q, ctx.dlogHit xO (p i.val) ≤
      ∑ j : Fin (Probability.dyadicSize Q),
        ctx.dlogHit xO (if j.val < Q then p j.val else pure []) := by
  have hlt : (∑ j : Fin (Probability.dyadicSize Q),
        if j.val < Q then ctx.dlogHit xO (p j.val) else 0) =
      ∑ i : Fin Q, ctx.dlogHit xO (p i.val) := by
    by_cases hQ : Q = 0
    · subst hQ
      simp
    · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
      have hDne : (Probability.dyadicSize Q : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le hQpos (Probability.lt_dyadicSize Q).le).ne'
      have h := Probability.mul_uniform_eq_padded_ite Q (Probability.dyadicSize Q)
        hQpos (Probability.lt_dyadicSize Q).le (fun k => ctx.dlogHit xO (p k))
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hQ), mul_div_cancel₀ _ hDne] at h
      exact h.symm
  rw [← hlt]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val < Q
  · simp [hj]
  · simp [hj, ForkCtx.dlogHit, ENNReal.toReal_nonneg]

private noncomputable def proxyForkKeyGame (ctx : ForkCtx)
    (keyLaw : PMF (List Bool × List Bool)) : Game :=
  (PMF.uniformOfFintype (ZMod (ctx.F.order ctx.d))).bind fun xO =>
    (ProbComp.eval (BitString.sampleList 1)).bind fun modeBits =>
      keyLaw.bind fun kp =>
        (ProbComp.eval (BitString.sampleList ctx.budget)).bind fun tape =>
          (ProbComp.eval (OracleComp.replicate (2 * ctx.budget)
            (ctx.F.schnorrSimulatedTranscript ctx.n ctx.d
              (ctx.F.encode ctx.d (xO • ctx.F.generator ctx.d)) ctx.m))).bind fun trs =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex ctx.Q)).bind fun g =>
              let keysWord := encProxyWarrantKeys
                { pkO := ctx.F.encode ctx.d (xO • ctx.F.generator ctx.d),
                  pkP := kp.1, skP := kp.2 }
              let prog := if g < ctx.Q then
                  if modeBits.headD false then
                    proxyForkE2 ctx.F ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.m ctx.d ctx.n
                      keysWord tape trs g
                  else
                    proxyForkE1 ctx.F ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.m ctx.d ctx.n
                      keysWord tape trs
                else pure []
              (ProbComp.eval prog).map fun s =>
                decide ((ofBits s : ZMod (ctx.F.order ctx.d)) = xO)

private theorem ideal_proxyForkKeyGame_le_discreteLogGame (ctx : ForkCtx) (width : ℕ → ℕ)
    (hmw : width ctx.n = ctx.m) :
    (Game.succProbability (proxyForkKeyGame ctx
      (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d)) : ℝ) ≤
      (Game.succProbability (ctx.F.discreteLogGame (fun _ => PMF.pure ctx.d)
        (ctx.F.proxyForkingAdversary ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD width) ctx.n) :
          ℝ) + 1 / 2 ^ ctx.n := by
  have heq : ctx.F.discreteLogGame (fun _ => PMF.pure ctx.d)
      (ctx.F.proxyForkingAdversary ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD width) ctx.n =
      proxyForkKeyGame ctx (ProbComp.eval (ctx.F.schnorrSigKeyGen ctx.n ctx.d)) := by
    simp only [PrimeOrderGroupFamily.discreteLogGame, proxyForkingAdversary, proxyForkKeyGame,
      ForkCtx.Q, ForkCtx.budget, hmw, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
    rfl
  have hclose : CloseTo
      (proxyForkKeyGame ctx (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d))
      (ctx.F.discreteLogGame (fun _ => PMF.pure ctx.d)
        (ctx.F.proxyForkingAdversary ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD width) ctx.n)
      (1 / 2 ^ ctx.n : ℝ≥0) := by
    rw [heq]
    unfold proxyForkKeyGame
    peel_binds
    exact (ctx.F.toPrimeOrderGroupFamily.closeTo_schnorrSigKeyGen ctx.n ctx.d).bind_left _
  have hbound := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using hbound

private theorem ideal_proxyForkKeyGame_eq_bind_sampleLaw (ctx : ForkCtx) :
    proxyForkKeyGame ctx (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d) =
      (proxySampleLaw ctx).bind fun s =>
        (PMF.uniformOfFintype Bool).bind fun mode =>
          (PMF.uniformOfFintype (Fin (Probability.dyadicSize ctx.Q))).bind fun g =>
            let prog := if g.val < ctx.Q then
                if mode then ctx.progE2 s g.val else ctx.progE1 s
              else pure []
            (ProbComp.eval prog).map fun w =>
              decide ((ofBits w : ZMod (ctx.F.order ctx.d)) = s.xO) := by
  unfold proxyForkKeyGame proxySampleLaw PrimeOrderGroupFamily.schnorrIdealKeyGen
    ForkCtx.progE1 ForkCtx.progE2 ForkCtx.keysWord
  simp only [BitString.eval_sampleList, eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_sampleDyadicIndex, pmf_norm, Function.comp_def]
  pmf_swap
  symm
  rw [← uniformList_one_bind_headD]

private theorem ideal_fork_pt_le (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) :
    let D := Probability.dyadicSize ctx.Q
    (ctx.Q : ℝ) / (2 * D : ℝ) * ctx.winE1 s + 1 / (2 * D : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW ≤
      (((PMF.uniformOfFintype Bool).bind fun mode =>
        (PMF.uniformOfFintype (Fin D)).bind fun g =>
          (ProbComp.eval (if g.val < ctx.Q then
            if mode then ctx.progE2 s g.val else ctx.progE1 s
            else pure [])).map
            (fun w => decide ((ofBits w : ZMod (ctx.F.order ctx.d)) = s.xO))) true).toReal := by
  intro D
  rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  ennreal_to_real
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Probability.PMF.bind_apply_toReal, Fintype.card_fin, ← Finset.mul_sum, ↓reduceIte,
    Bool.false_eq_true]
  have hsumT : ∑ gW : Fin ctx.Q, ctx.winE2 s gW ≤
      ∑ g : Fin D, ctx.dlogHit s.xO (if g.val < ctx.Q then ctx.progE2 s g.val else pure []) :=
    sum_fin_dyadic_hit (Q := ctx.Q) ctx s.xO (ctx.progE2 s)
  have hsumF : (ctx.Q : ℝ) * ctx.winE1 s ≤
      ∑ g : Fin D, ctx.dlogHit s.xO (if g.val < ctx.Q then ctx.progE1 s else pure []) := by
    simpa only [ForkCtx.winE1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      sum_fin_dyadic_hit (Q := ctx.Q) ctx s.xO (fun _ => ctx.progE1 s)
  have hcomb : 2⁻¹ * ((D : ℝ)⁻¹ * ∑ gW : Fin ctx.Q, ctx.winE2 s gW) +
      2⁻¹ * ((D : ℝ)⁻¹ * ((ctx.Q : ℝ) * ctx.winE1 s)) ≤
      2⁻¹ * ((D : ℝ)⁻¹ * ∑ g : Fin D, ctx.dlogHit s.xO
        (if g.val < ctx.Q then ctx.progE2 s g.val else pure [])) +
      2⁻¹ * ((D : ℝ)⁻¹ * ∑ g : Fin D, ctx.dlogHit s.xO
        (if g.val < ctx.Q then ctx.progE1 s else pure [])) := by
    gcongr
  rw [show (ctx.Q : ℝ) / (2 * D : ℝ) * ctx.winE1 s +
        1 / (2 * D : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW =
      2⁻¹ * ((D : ℝ)⁻¹ * ∑ gW : Fin ctx.Q, ctx.winE2 s gW) +
        2⁻¹ * ((D : ℝ)⁻¹ * ((ctx.Q : ℝ) * ctx.winE1 s)) by ring]
  exact hcomb.trans_eq (by simp [ForkCtx.dlogHit, ENNReal.toReal_inv])

private theorem proxySampleLaw_ideal_lower_bounds (ctx : ForkCtx) :
    let wAdv := (Game.succProbability (proxyForkKeyGame ctx
      (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d)) : ℝ)
    (∑' s, (proxySampleLaw ctx s).toReal * ctx.winE1 s) ≤ 6 * wAdv ∧
      (∑' s, (proxySampleLaw ctx s).toReal * ∑ gW : Fin ctx.Q, ctx.winE2 s gW) ≤
        6 * (ctx.Q : ℝ) * wAdv := by
  intro wAdv
  let D := Probability.dyadicSize ctx.Q
  have hQ2 := ctx.two_le_Q
  have hQpos : (0 : ℝ) < ctx.Q := by exact_mod_cast (by omega : 0 < ctx.Q)
  have h2D_le : (2 * D : ℝ) ≤ 6 * ctx.Q := by
    have hd : D ≤ 2 * (ctx.Q + 1) := Probability.dyadicSize_le ctx.Q
    exact_mod_cast (by omega : 2 * D ≤ 6 * ctx.Q)
  have hs1 := summable_toReal_mul_le (proxySampleLaw ctx) (f := ctx.winE1) (C := 1)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => Probability.PMF.toReal_apply_le_one _ _)
  have hs2 := summable_toReal_mul_le (proxySampleLaw ctx)
    (f := fun s => ∑ gW : Fin ctx.Q, ctx.winE2 s gW) (C := ctx.Q)
    (fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => (Finset.sum_le_sum fun _ _ =>
      Probability.PMF.toReal_apply_le_one _ true (α := Bool)).trans_eq (by simp))
  have hid_le : ((ctx.Q : ℝ) / (2 * D : ℝ)) * (∑' s, (proxySampleLaw ctx s).toReal * ctx.winE1 s) +
      (1 / (2 * D : ℝ)) * (∑' s, (proxySampleLaw ctx s).toReal * ∑ gW : Fin ctx.Q, ctx.winE2 s gW) ≤
      wAdv := by
    rw [← tsum_toReal_mul_add_mul (proxySampleLaw ctx) _ _ hs1 hs2]
    dsimp only [wAdv]
    rw [Game.coe_succProbability, ideal_proxyForkKeyGame_eq_bind_sampleLaw,
      Probability.PMF.bind_apply_toReal_tsum]
    refine Summable.tsum_le_tsum
      (fun s => mul_le_mul_of_nonneg_left (ideal_fork_pt_le ctx s) ENNReal.toReal_nonneg)
      (((hs1.mul_left ((ctx.Q : ℝ) / (2 * D : ℝ))).add
          (hs2.mul_left (1 / (2 * D : ℝ)))).congr fun _ => by ring)
      (summable_toReal_mul_le _ (C := 1) (fun _ => ENNReal.toReal_nonneg)
        (fun _ => Probability.PMF.toReal_apply_le_one _ _))
  set S1 := ∑' s, (proxySampleLaw ctx s).toReal * ctx.winE1 s
  set S2 := ∑' s, (proxySampleLaw ctx s).toReal * ∑ gW : Fin ctx.Q, ctx.winE2 s gW
  have h10 : 0 ≤ S1 := tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h20 : 0 ≤ S2 := tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hDpos : (0 : ℝ) < 2 * D := by
    have := Probability.dyadicSize_pos ctx.Q
    positivity
  have hw0 : 0 ≤ wAdv := NNReal.coe_nonneg _
  have h1 : (ctx.Q : ℝ) * S1 ≤ (2 * D : ℝ) * wAdv := by
    have hq : (ctx.Q : ℝ) / (2 * D : ℝ) * S1 ≤ wAdv := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * D : ℝ)) h20]
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos] at hq
    linarith
  have h2 : S2 ≤ (2 * D : ℝ) * wAdv := by
    have hq : 1 / (2 * D : ℝ) * S2 ≤ wAdv := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (ctx.Q : ℝ) / (2 * D : ℝ)) h10]
    rw [one_div_mul_eq_div, div_le_iff₀ hDpos] at hq
    linarith
  exact ⟨le_of_mul_le_mul_left (by nlinarith) hQpos, by nlinarith⟩

private theorem proxy_e2_inner_le (Q m : ℕ) (x : ℝ) (hxQ : x ≤ Q) :
    (Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * x) ≤ 2 * (Q : ℝ) ^ 3 := by
  have hdiv : (Q : ℝ) ^ 3 / 2 ^ m ≤ (Q : ℝ) ^ 3 :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hsq : √((Q : ℝ) * x) ≤ Q :=
    (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hxQ (Nat.cast_nonneg _)).trans_eq
      (by ring))).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hmul : (Q : ℝ) ^ 2 * √((Q : ℝ) * x) ≤ (Q : ℝ) ^ 3 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  linarith

private theorem tsum_nested_sqrt_e2_le {α : Type*} (μ : PMF α) (Q : ℕ) {m : ℕ}
    (wE2 : α → Fin Q → ℝ) (h0 : ∀ s gW, 0 ≤ wE2 s gW) (h1 : ∀ s gW, wE2 s gW ≤ 1)
    {W : ℝ} (hW : (∑' s, (μ s).toReal * ∑ gW : Fin Q, wE2 s gW) ≤ W) :
    (∑' s, (μ s).toReal * √((Q : ℝ) ^ 3 / 2 ^ m +
        (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))) ≤
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * W)) := by
  have hsum_le (s : α) : ∑ gW : Fin Q, wE2 s gW ≤ Q :=
    (Finset.sum_le_sum (s := Finset.univ) fun gW _ => h1 s gW).trans_eq (by simp)
  have hmidB (s : α) : (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW ≤ (Q : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hsum_le s) (Nat.cast_nonneg _)).trans_eq (by ring)
  have houter := Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ (2 * (Q : ℝ) ^ 3)
    (f := fun s => (Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))
    (fun _ => by positivity) (fun s => proxy_e2_inner_le Q m _ (hsum_le s))
  have hinner := Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ ((Q : ℝ) ^ 2)
    (f := fun s => (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)
    (fun s => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun gW _ => h0 s gW)) hmidB
  have hs_b := summable_toReal_mul_le μ (f := fun s => √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))
    (C := Q) (fun _ => Real.sqrt_nonneg _) fun s =>
      (Real.sqrt_le_sqrt (hmidB s)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  rw [Probability.PMF.tsum_toReal_mul_affine μ _ _ hs_b] at houter
  rw [show (fun s => (μ s).toReal * ((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)) =
      fun s => (Q : ℝ) * ((μ s).toReal * ∑ gW : Fin Q, wE2 s gW) from funext fun _ => by ring,
    tsum_mul_left] at hinner
  refine houter.trans ?_
  gcongr
  exact hinner.trans (by gcongr)

private theorem tsum_wonProb_proxySample_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d) :
    let wAdv := (Game.succProbability (proxyForkKeyGame ctx
      (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d)) : ℝ)
    (∑' s, (proxySampleLaw ctx s).toReal *
      (((OracleComp.interpret OracleComp.countingUniform (ctx.prog s)).run 0).map
        (fun r => r.1.won) true).toReal) ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m + 2 * (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
        (ctx.Q : ℝ) * √(6 * wAdv) +
        √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m + (ctx.Q : ℝ) ^ 2 * √(6 * (ctx.Q : ℝ) ^ 2 * wAdv)) := by
  intro wAdv
  let μ := proxySampleLaw ctx
  let c0 : ℝ := (ctx.Q : ℝ) / 2 ^ ctx.m + 2 * (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m
  let f2 s := √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m +
    (ctx.Q : ℝ) ^ 2 * √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW))
  have hs2 := summable_toReal_mul_le μ (f := fun s => √(ctx.winE1 s)) (C := 1)
    (fun _ => Real.sqrt_nonneg _) fun _ =>
      Real.sqrt_le_one.mpr (Probability.PMF.toReal_apply_le_one _ _)
  have hs3 := summable_toReal_mul_le μ (f := f2) (C := √(2 * (ctx.Q : ℝ) ^ 3))
    (fun _ => Real.sqrt_nonneg _) fun _ => Real.sqrt_le_sqrt (proxy_e2_inner_le ctx.Q ctx.m _
      ((Finset.sum_le_sum fun _ _ =>
        Probability.PMF.toReal_apply_le_one _ true (α := Bool)).trans_eq (by simp)))
  have hpt : _ ≤ ∑' s, (μ s).toReal * (c0 + (ctx.Q : ℝ) * √(ctx.winE1 s) + f2 s) :=
    Probability.PMF.tsum_toReal_mul_mono_support μ
      (summable_toReal_mul_le μ (C := 1) (fun _ => ENNReal.toReal_nonneg)
        (fun _ => Probability.PMF.toReal_apply_le_one _ _))
      ((((Probability.PMF.summable_toReal μ).mul_right c0).add (hs2.mul_left _)).add hs3 |>.congr
        fun _ => by ring)
      fun s hs => wonProb_proxySample_le ctx hm s (mem_support_proxySampleLaw hs)
  have hsplit : (∑' s, (μ s).toReal * (c0 + (ctx.Q : ℝ) * √(ctx.winE1 s) + f2 s)) =
      c0 + (ctx.Q : ℝ) * (∑' s, (μ s).toReal * √(ctx.winE1 s)) + ∑' s, (μ s).toReal * f2 s := by
    have hs12 : Summable fun s => (μ s).toReal * (c0 + (ctx.Q : ℝ) * √(ctx.winE1 s)) :=
      (((Probability.PMF.summable_toReal μ).mul_right c0).add (hs2.mul_left _)).congr
        fun _ => by ring
    simpa only [one_mul, Probability.PMF.tsum_toReal_mul_affine μ c0 (ctx.Q : ℝ) hs2] using
      tsum_toReal_mul_add_mul μ 1 1 hs12 hs3
  have hlower := proxySampleLaw_ideal_lower_bounds ctx
  have he1 : ∑' s, (μ s).toReal * √(ctx.winE1 s) ≤ √(6 * wAdv) :=
    (Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ 1 (fun _ => ENNReal.toReal_nonneg)
      (fun _ => Probability.PMF.toReal_apply_le_one _ _)).trans (Real.sqrt_le_sqrt hlower.1)
  have he2 : ∑' s, (μ s).toReal * f2 s ≤
      √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m + (ctx.Q : ℝ) ^ 2 * √(6 * (ctx.Q : ℝ) ^ 2 * wAdv)) := by
    refine (tsum_nested_sqrt_e2_le μ ctx.Q ctx.winE2 (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => Probability.PMF.toReal_apply_le_one _ _) hlower.2).trans_eq ?_
    congr 4
    ring
  rw [hsplit] at hpt
  have he1_mul := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg ctx.Q)
  refine hpt.trans ?_
  dsimp only [c0]
  linarith [he1_mul, he2]

private theorem succProbability_typedProxy_ideal_le (ctx : ForkCtx)
    (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d) :
    let wAdv := (Game.succProbability (proxyForkKeyGame ctx
      (ctx.F.toPrimeOrderGroupFamily.schnorrIdealKeyGen ctx.d)) : ℝ)
    (Game.succProbability (typedProxyWarrantEufCmaGame
        (ctx.F.proxyWarrantWordROMScheme ctx.d ctx.m) ctx.forger) : ℝ) ≤
      (ctx.budget * (2 * ctx.budget) : ℝ) / ctx.F.order ctx.d +
        (2 * ctx.budget : ℝ) / 2 ^ ctx.n +
        (ctx.Q : ℝ) / 2 ^ ctx.m + 2 * (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
        (ctx.Q : ℝ) * √(6 * wAdv) +
        √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m +
          (ctx.Q : ℝ) ^ 2 * √(6 * (ctx.Q : ℝ) ^ 2 * wAdv)) := by
  intro wAdv
  have hbase := ctx.F.typedProxyWarrantEufCmaGame_le_sampled ctx.n ctx.d ctx.forger ctx.callBounded
  have hlaw : ((PMF.uniformOfFintype (ZMod (ctx.F.order ctx.d))).bind fun xO =>
      (PMF.uniformOfFintype (ZMod (ctx.F.order ctx.d))).bind fun xP =>
      ctx.forger.coins.bind fun coins =>
      ((PMF.iid (Protocols.SigmaProtocol.simulateConversation
        (PrimeOrderGroupFamily.schnorrSampledSimulate ctx.n ctx.d (m := ctx.m))
        (xO • ctx.F.generator ctx.d)) (ctx.budget + ctx.budget)).map List.ofFn).bind fun trs =>
      ((OracleComp.interpret OracleComp.countingUniform
        (ctx.F.typedProxyProgram ctx.d ctx.m ctx.forger
          (xO • ctx.F.generator ctx.d, xP • ctx.F.generator ctx.d, xP) coins trs)).run 0).map
        fun r => r.1.won) =
      (proxySampleLaw ctx).bind fun s =>
        ((OracleComp.interpret OracleComp.countingUniform (ctx.prog s)).run 0).map
          fun r => r.1.won := by
    simp only [proxySampleLaw, ForkCtx.forger, proxyWarrantDecodedForger, savedCoinForger,
      pmf_norm, Function.comp_def]
    rw [show ctx.budget + ctx.budget = 2 * ctx.budget from (two_mul _).symm]
    rfl
  rw [hlaw] at hbase
  have hqne : (ctx.F.order ctx.d : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ctx.F.prime_order ctx.d).ne_zero
  ennreal_to_real at hbase
  rw [← Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum, ← two_mul ctx.budget]
    at hbase
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat, mul_one_div,
    Nat.cast_mul, Nat.cast_ofNat, ← div_eq_mul_inv] at hbase
  linarith [hbase, tsum_wonProb_proxySample_le ctx hm]

/-! ### Public concrete and asymptotic warrant EUF-CMA bounds -/

/-- Conditional saved-coin word-ROM EUF-CMA helper at a single security parameter `n`: transports
statistical closeness between `adv` and `savedCoinForger machine` to the two-order forking bound. -/
theorem succProbability_wordProxyWarrantEufCmaGame_of_closeTo
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (hn : 2 ^ width n ≤ F.order (description n))
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hclose : CloseTo
      (wordProxyWarrantEufCmaGame (encBitString (width n))
        (F.proxyWarrantNativeROMScheme n (description n) (width n)) adv)
      (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme (description n) (width n))
        (F.proxyWarrantDecodedForger (description n)
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
      ((savedCoinBudget c e keyC keyD n + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0))) :
    let d := description n
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + 2
    let wDL := (Game.succProbability (F.discreteLogGame
      (fun j => PMF.pure (description j))
      (F.proxyForkingAdversary machine c e keyC keyD width) n) : ℝ)
    (Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
      (F.proxyWarrantNativeROMScheme n d m) adv) : ℝ) ≤
      (B * (2 * B) : ℝ) / F.order d + (3 * B + 2 : ℝ) / 2 ^ n +
        (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m +
        (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) +
        √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) := by
  intro d m B Q wDL
  let ctx : ForkCtx := ⟨F, k, Control, machine, c, e, keyC, keyD, n, m, d⟩
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hideal := succProbability_typedProxy_ideal_le ctx hn
  dsimp only [ctx, ForkCtx.budget, ForkCtx.Q, ForkCtx.forger] at hideal
  have hdl : (Game.succProbability (proxyForkKeyGame ctx
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ) ≤ wDL + 1 / 2 ^ n :=
    ideal_proxyForkKeyGame_le_discreteLogGame ctx width rfl
  have hδ : ((((B + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) = ((B : ℝ) + 2) / 2 ^ n := by
    push_cast
    ring
  have hmono : (Q : ℝ) * √(6 * (Game.succProbability (proxyForkKeyGame ctx
        (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)) +
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 *
        (Game.succProbability (proxyForkKeyGame ctx
          (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ))) ≤
      (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) +
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) := by
    gcongr
  rw [hδ] at hworld
  have hpow : (2 * B : ℝ) / 2 ^ n + ((B : ℝ) + 2) / 2 ^ n = (3 * B + 2 : ℝ) / 2 ^ n := by ring
  linarith [hworld, hideal, hmono, hpow]

/-- **Concrete word-ROM EUF-CMA reduction bound** for `proxyWarrantNativeROMScheme`:
every uniform oracle-PPT word forger `program` has a concrete Turing-machine discrete-log
extractor `proxyForkingAdversary machine c e keyC keyD width` whose `discreteLogGame`
advantage `wDL` bounds `wordProxyWarrantEufCmaGame` success probability at every `n` where
`2 ^ width n ≤ F.order (description n)`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_le
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      ∀ n, 2 ^ width n ≤ F.order (description n) →
        let d := description n
        let m := width n
        let B := savedCoinBudget c e keyC keyD n
        let Q := B + 2
        let wDL := (Game.succProbability (F.discreteLogGame
          (fun k => PMF.pure (description k))
          (F.proxyForkingAdversary machine c e keyC keyD width) n) : ℝ)
        (Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
          (F.proxyWarrantNativeROMScheme n d m) (program n)) : ℝ) ≤
          (B * (2 * B) : ℝ) / F.order d + (3 * B + 2 : ℝ) / 2 ^ n +
            (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m +
            (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) +
            √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) := by
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordProxyWarrantEufCmaGame description hdescription width hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, fun n hn =>
    F.succProbability_wordProxyWarrantEufCmaGame_of_closeTo description width machine c e keyC keyD
      n hn (program n) (hgame n).2⟩

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Unweighted two-Schnorr warrant-certified proxy signatures are EUF-CMA secure against a
single malicious proxy signer in the random-oracle model under the discrete-logarithm assumption**
(unweighted two-Schnorr variant omitting Kim-Park-Won ICICS 1997's delegation-challenge weight on
`skP` and `pkP`, and omitting `pkO` from `Hw` and `(pkO, pkP)` from `Hm`; compare
Mambo-Usuda-Okamoto 1996, Boldyreva-Palacio-Warinschi IACR ePrint 2003/096 /
*Journal of Cryptology* 25 (2012), [PointchevalStern2000], [BellareNeven2006], and
[Schnorr1991]). Fix a deterministic group family `fun n => PMF.pure (description n)` with
polynomial-length descriptions and a poly-time challenge width `width` satisfying
`2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`. Under
`F.DiscreteLog (fun n => PMF.pure (description n))`, `proxyWarrantNativeROMScheme` satisfies
`ProxyWarrantEUFCMA`: for fixed honestly generated `(pkO, pkP)`, every uniform oracle-PPT forger
holding `(pkO, pkP, skP)` (without rogue-key/multi-proxy `pkP` choice) with adaptive `Delegate`
and shared random-oracle access wins `wordProxyWarrantEufCmaGame` with negligible probability.

Proof summary: `succProbability_wordProxyWarrantEufCmaGame_le` builds the uniform PPT
two-fork discrete-logarithm extractor `proxyForkingAdversary`, whose negligible `discreteLogGame`
advantage propagates through the two-pass nested square-root bound via `negligible`. -/
theorem DiscreteLog.warrantEufCma_proxyNativeROMScheme
    {F : DecodablePrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    F.ProxyWarrantEUFCMA description width := by
  intro program hprogram
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hbound0⟩ :=
    F.succProbability_wordProxyWarrantEufCmaGame_le description hdescription width hprogram
  have hadversary := F.isPPTOn_proxyForkingAdversary machine c e keyC keyD width hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) (program n))
      (PMF.pure false) : ℝ) ≤
      savedCoinBudget c e keyC keyD n * (2 * savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 2) / 2 ^ width n +
        2 * (savedCoinBudget c e keyC keyD n + 2) ^ 2 / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + 2) * √(6 *
          (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
            (F.proxyForkingAdversary machine c e keyC keyD width) n) + 1 / 2 ^ n)) +
        √((savedCoinBudget c e keyC keyD n + 2) ^ 3 / 2 ^ width n +
          (savedCoinBudget c e keyC keyD n + 2) ^ 2 * √(6 *
            (savedCoinBudget c e keyC keyD n + 2) ^ 2 *
            (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
              (F.proxyForkingAdversary machine c e keyC keyD width) n) + 1 / 2 ^ n))) := by
    intro n
    rw [Game.advantage_pure_false]
    have hstep := hbound0 n (hwq n)
    have hq : (savedCoinBudget c e keyC keyD n *
        (2 * savedCoinBudget c e keyC keyD n) : ℝ) / F.order (description n) ≤
        savedCoinBudget c e keyC keyD n * (2 * savedCoinBudget c e keyC keyD n) / 2 ^ width n :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq n)
    cast_linarith [hstep, hq]
  negligible using hbound

end PrimeOrderGroupFamily

end Cslib.Crypto
