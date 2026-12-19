/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.Security.ForkCore
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Order.Chebyshev

/-!
# Quantitative Order-1 (`iM < iW`) and Order-2 (`iW < iM`) Forking Bounds for Proxy Signatures

Internal proof module under `Cslib.Crypto.ProxySignature.Internal` combining both query-order
reductions into the pointwise sample bound `wonProb_proxySample_le`:

* **Order 1 (`iM < iW`, `eM ≠ 0`):** one-step forking (`toReal_map_le_fork` on `algE1`) recovers
  `xO` via `proxyForkE1`.
* **Order 2 (`iW < iM`):** answer-tape patching via `Forking.glue` and `shiftFinEquiv`, inner
  forking (`toReal_map_le_fork` on `algE2`), and outer challenge rewinding
  (`Probability.Rewinding.le_inv_add_sqrt_twice`) at `t₁ ≠ t₂` recover `xO` via `proxyForkE2`.

## Main results

* `Cslib.Crypto.ProxySignature.Internal.wonProb_proxySample_le`: combined pointwise winning bound
  on a fixed sampled state `s` in terms of `ForkCtx.winE1` and `ForkCtx.winE2`.
-/

public section

namespace Cslib.Crypto.ProxySignature.Internal

open scoped NNReal ENNReal
open Cslib.Crypto Cslib.Crypto.ProxySignature Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily Cslib.Probability
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM

/-! ### Order 1 (`iM < iW`, `eM ≠ 0`) single-step forking -/

private theorem fin_sum_sqrt_le {Q : ℕ} (f : Fin Q → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin Q, √(f i) ≤ √((Q : ℝ) * ∑ i : Fin Q, f i) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ i : Fin Q, √(f i)) ^ 2
      ≤ (Finset.univ : Finset (Fin Q)).card * ∑ i : Fin Q, (√(f i)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (Q : ℝ) * ∑ i : Fin Q, f i := by
        simp only [Finset.card_fin]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hf i)

private noncomputable def algE1 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gM : Fin ctx.Q) (_ : Unit) (h : Fin ctx.Q → BitString ctx.m) : Option (Fin ctx.Q) × Unit :=
  let r := ctx.run s h
  let pos := if order1HitAt ctx s gM h then r.1.posW else none
  (OracleComp.validIndex ctx.Q r.2.length pos, ())

private noncomputable def proxyE1ExtractOf (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (ans₁ ans₁' : Fin ctx.Q → BitString ctx.m) : List Bool :=
  let out₁ := proxyForkOutWords ctx.Q (ctx.run s ans₁)
  let jW := out₁.tagW - 1
  let out₂ := proxyForkOutWords ctx.Q
    (ctx.run s (fun i => if i.val < jW then ans₁ i else ans₁' i))
  ctx.F.proxyExtractOriginalSk ctx.d
    (ofBits out₁.chalM * ofBits out₁.chalW).bits out₁.sigS
    (ofBits out₂.chalM * ofBits out₂.chalW).bits out₂.sigS

private theorem eval_proxyForkE1_eq (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (htrs : ctx.budget ≤ s.trs.length) :
    ProbComp.eval (ctx.progE1 s) =
      ((unifTape ctx.Q ctx.m).bind fun ans₁ =>
        (unifTape ctx.Q ctx.m).map fun ans₁' => proxyE1ExtractOf ctx s ans₁ ans₁') := by
  unfold ForkCtx.progE1 proxyForkE1 proxyE1ExtractOf
  rw [show savedCoinBudget ctx.c ctx.e ctx.keyC ctx.keyD ctx.n + 2 = ctx.Q from rfl]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ans₁ => ?_)
  rw [ctx.evalPass s htrs ans₁, PMF.pure_bind]
  refine congrArg _ (funext fun ans₁' => ?_)
  rw [listOfFn_splice_words, ctx.evalPass s htrs _, PMF.pure_bind]
  rfl

private theorem algE1_valid_spec (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gM : Fin ctx.Q) (h : Fin ctx.Q → BitString ctx.m) {j : Fin ctx.Q}
    (hsome : (algE1 ctx s gM () h).1 = some j) :
    let r := ctx.run s h
    r.1.won = true ∧ r.1.posM = some gM.val ∧ r.1.chalM ≠ (fun _ => false) ∧
      r.1.posW = some j.val ∧ gM.val < j.val ∧ j.val < r.2.length := by
  obtain ⟨hp, hlen⟩ := OracleComp.validIndex_eq_some hsome
  split_ifs at hp with hc
  simp only [order1HitAt, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hw, hm⟩, hcM⟩, ⟨iW, hW, hlt⟩⟩ := hc
  obtain rfl : iW = j.val := Option.some.inj (hW.symm.trans hp)
  exact ⟨hw, hm, hcM, hW, hlt, hlen⟩

private theorem extractE1_of_onTapes (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (gM : Fin ctx.Q)
    (ans₁ ans₁' : Fin ctx.Q → BitString ctx.m)
    (hon : (Forking.onTapes (algE1 ctx s gM) () ans₁ ans₁').isSome = true) :
    (ctx.run s ans₁).1.posM = some gM.val ∧
      (ofBits (proxyE1ExtractOf ctx s ans₁ ans₁') : ZMod (ctx.F.order ctx.d)) = s.xO := by
  obtain ⟨j, hidx₁, hidx₂, hne⟩ := of_onTapes_isSome hon
  obtain ⟨hw₁, hm₁, hcM₁, hW₁, hlt₁, hlen₁⟩ := algE1_valid_spec ctx s gM ans₁ hidx₁
  obtain ⟨hw₂, hm₂, -, hW₂, -, -⟩ :=
    algE1_valid_spec ctx s gM (Forking.splice j ans₁ ans₁') hidx₂
  have htake : (List.ofFn ans₁).take (max j.val gM.val) =
      (List.ofFn (Forking.splice j ans₁ ans₁')).take (max j.val gM.val) := by
    rw [Nat.max_eq_left hlt₁.le, Forking.ofFn_splice,
      List.take_append_of_le_length (by simp [j.isLt.le]), List.take_take, min_self]
  obtain ⟨-, hcW₁, hcW₂, hcM₁', hcM₂', hv₁, hv₂⟩ :=
    typedProxy_fork_pair_eq ctx s htake hw₁ hW₁ hm₁ hw₂ hW₂ hm₂
  have hsp_gM : Forking.splice j ans₁ ans₁' gM = ans₁ gM := by
    simp [Forking.splice, Fin.lt_def, hlt₁]
  have hsp_j : Forking.splice j ans₁ ans₁' j = ans₁' j := by simp [Forking.splice]
  have htag : (proxyForkOutWords ctx.Q (ctx.run s ans₁)).tagW - 1 = j.val := by
    simp only [proxyForkOutWords, hw₁, hW₁, ↓reduceIte, OracleComp.validIndex, forkIndexCode,
      Option.bind_some, j.isLt, hlen₁, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hfun : (fun i : Fin ctx.Q =>
      if i.val < (proxyForkOutWords ctx.Q (ctx.run s ans₁)).tagW - 1 then ans₁ i else ans₁' i) =
      Forking.splice j ans₁ ans₁' := by
    funext i
    rw [htag]
    rfl
  refine ⟨hm₁, ?_⟩
  dsimp only [proxyE1ExtractOf]
  rw [hfun]
  simp only [proxyForkOutWords, hcW₁, hcW₂, hcM₁', hcM₂', hsp_gM, hsp_j]
  rw [hsp_gM, hsp_j] at hv₂
  exact ctx.F.smul_generator_injective ctx.d
    (extractE1_smul_eq ctx.F ctx.d hm hne (hcM₁' ▸ hcM₁) hv₁ hv₂)

private theorem sum_onTapes_forkE1_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (ans₁ ans₁' : Fin ctx.Q → BitString ctx.m) :
    (∑ gM : Fin ctx.Q,
      if (Forking.onTapes (algE1 ctx s gM) () ans₁ ans₁').isSome then (1 : ℝ≥0∞) else 0) ≤
    if (ofBits (proxyE1ExtractOf ctx s ans₁ ans₁') : ZMod (ctx.F.order ctx.d)) = s.xO
      then 1 else 0 := by
  by_cases hex : ∃ gM : Fin ctx.Q, (Forking.onTapes (algE1 ctx s gM) () ans₁ ans₁').isSome = true
  · obtain ⟨gM₀, hg₀⟩ := hex
    obtain ⟨hpos₀, hext₀⟩ := extractE1_of_onTapes ctx hm s gM₀ ans₁ ans₁' hg₀
    have huniq : ∀ gM : Fin ctx.Q, gM ≠ gM₀ →
        (Forking.onTapes (algE1 ctx s gM) () ans₁ ans₁').isSome = false := fun gM hne =>
      Bool.eq_false_iff.mpr fun ht =>
        hne (Fin.ext (Option.some.inj
          ((extractE1_of_onTapes ctx hm s gM ans₁ ans₁' ht).1.symm.trans hpos₀)))
    rw [Finset.sum_eq_single gM₀ (fun gM _ hg => by simp [huniq gM hg])
      (fun h => absurd (Finset.mem_univ gM₀) h)]
    simp [hg₀, hext₀]
  · simp only [not_exists, Bool.not_eq_true] at hex
    rw [Finset.sum_eq_zero fun gM _ => by simp [hex gM]]
    exact zero_le

private theorem prob_forkE1_sum_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) :
    ∑ gM : Fin ctx.Q, ((Forking.fork (PMF.pure ()) (algE1 ctx s gM)).map
        Option.isSome true).toReal ≤ ctx.winE1 s := by
  have hf_eq (gM : Fin ctx.Q) :
      (Forking.fork (PMF.pure ()) (algE1 ctx s gM)).map Option.isSome true =
      ((unifTape ctx.Q ctx.m).bind fun ans₁ =>
        (unifTape ctx.Q ctx.m).map fun ans₁' =>
          (Forking.onTapes (algE1 ctx s gM) () ans₁ ans₁').isSome) true := by
    simp only [Forking.fork, pmf_norm]
    rfl
  have hsum_enn : ∑ gM : Fin ctx.Q,
      (Forking.fork (PMF.pure ()) (algE1 ctx s gM)).map Option.isSome true ≤
      (ProbComp.eval (ctx.progE1 s)).map
        (fun w => decide ((ofBits w : ZMod (ctx.F.order ctx.d)) = s.xO)) true := by
    simp_rw [hf_eq]
    rw [eval_proxyForkE1_eq ctx s htrs]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, Probability.PMF.map_apply_true]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [← Finset.mul_sum]
    refine Probability.PMF.tsum_mul_mono_support _ fun ans₁ _ => ?_
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [← Finset.mul_sum]
    refine Probability.PMF.tsum_mul_mono_support _ fun ans₁' _ => ?_
    simpa only [Function.comp_def, decide_eq_true_eq] using
      sum_onTapes_forkE1_le ctx hm s ans₁ ans₁'
  ennreal_to_real at hsum_enn
  exact hsum_enn

private theorem prob_order1Hit_sum_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) :
    ∑ gM : Fin ctx.Q, ((unifTape ctx.Q ctx.m).map (order1HitAt ctx s gM) true).toReal ≤
      (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m + (ctx.Q : ℝ) * √(ctx.winE1 s) := by
  let frk : Fin ctx.Q → ℝ := fun gM =>
    ((Forking.fork (PMF.pure ()) (algE1 ctx s gM)).map Option.isSome true).toReal
  have hsingle (gM : Fin ctx.Q) :
      ((unifTape ctx.Q ctx.m).map (order1HitAt ctx s gM) true).toReal ≤
        (ctx.Q : ℝ) / 2 ^ ctx.m + √((ctx.Q : ℝ) * frk gM) := by
    refine toReal_map_le_fork (algE1 ctx s gM) (order1HitAt ctx s gM) fun h hord => ?_
    have hord' := hord
    simp only [order1HitAt, Bool.and_eq_true, decide_eq_true_eq] at hord'
    obtain ⟨⟨⟨hw, _⟩, _⟩, ⟨iW, hW, _⟩⟩ := hord'
    have hlen := (ctx.isQueryBounded s).length_runWithAnswers_le (fun _ => false) (List.ofFn h)
    obtain ⟨iW₀, _, hW₀, _, _, hiW₀, _⟩ := ctx.run_won_spec s h hw
    obtain rfl : iW₀ = iW := Option.some.inj (hW₀.symm.trans hW)
    simp [algE1, hord, hW, OracleComp.validIndex, hiW₀, hiW₀.trans_le hlen]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun gM _ => hsingle gM
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hsqrt : ∑ gM : Fin ctx.Q, √((ctx.Q : ℝ) * frk gM) ≤ (ctx.Q : ℝ) * √(ctx.winE1 s) :=
    calc ∑ gM : Fin ctx.Q, √((ctx.Q : ℝ) * frk gM)
        = √(ctx.Q : ℝ) * ∑ gM : Fin ctx.Q, √(frk gM) := by
          simp only [Real.sqrt_mul (Nat.cast_nonneg _), ← Finset.mul_sum]
      _ ≤ √(ctx.Q : ℝ) * √((ctx.Q : ℝ) * ∑ gM : Fin ctx.Q, frk gM) := by
          gcongr
          exact fin_sum_sqrt_le frk fun _ => ENNReal.toReal_nonneg
      _ ≤ √(ctx.Q : ℝ) * √((ctx.Q : ℝ) * ctx.winE1 s) := by
          gcongr
          exact prob_forkE1_sum_le ctx hm s htrs
      _ = (ctx.Q : ℝ) * √(ctx.winE1 s) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg _)]
  linarith [hsum, hsqrt, show (ctx.Q : ℝ) * ((ctx.Q : ℝ) / 2 ^ ctx.m) =
      (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m by ring]

/-! ### Answer-tape patching via `Forking.glue` and cyclic suffix shift -/

private def shiftFinEquiv {H : Type} {q : ℕ} (gW : Fin q) : (Fin q → H) ≃ (Fin q → H) where
  toFun r i := r (i - ⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩)
  invFun r i := r (i + ⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩)
  left_inv r := by
    cases q with
    | zero => exact gW.elim0
    | succ q' => exact funext fun i => congrArg r (add_sub_cancel_right i _)
  right_inv r := by
    cases q with
    | zero => exact gW.elim0
    | succ q' => exact funext fun i => congrArg r (sub_add_cancel i _)

private theorem shiftFinEquiv_apply_of_lt {H : Type} {q : ℕ} (gW i : Fin q) (hi : gW.val < i.val)
    (r : Fin q → H) : shiftFinEquiv gW r i = r ⟨i.val - (gW.val + 1), by omega⟩ := by
  have hlt : gW.val + 1 < q := by omega
  have hle : (⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩ : Fin q).val ≤ i.val := by
    simp only [Nat.mod_eq_of_lt hlt]
    omega
  refine congrArg r (Fin.ext ?_)
  rw [Fin.coe_sub_iff_le.2 hle]
  simp [Nat.mod_eq_of_lt hlt]

private def patchAnswers {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H) (t : H)
    (r : Fin q → H) : Fin q → H :=
  Forking.glue gW pre t (shiftFinEquiv gW r)

@[local simp]
private theorem patchAnswers_self {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H) (t : H)
    (r : Fin q → H) : patchAnswers gW pre t r gW = t :=
  Forking.glue_self gW pre t (shiftFinEquiv gW r)

@[local grind =]
private theorem patchAnswers_of_lt {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H) (t : H)
    (r : Fin q → H) {i : Fin q} (hi : i.val < gW.val) : patchAnswers gW pre t r i = pre i := by
  simp [patchAnswers, Forking.glue, Fin.lt_def, hi]

@[local grind =]
private theorem patchAnswers_of_gt {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H) (t : H)
    (r : Fin q → H) {i : Fin q} (hi : gW.val < i.val) :
    patchAnswers gW pre t r i = r ⟨i.val - (gW.val + 1), by omega⟩ := by
  have hlt : ¬i < gW := not_lt.mpr (Fin.le_def.mpr hi.le)
  have hne : i ≠ gW := fun h => Nat.ne_of_gt hi (congrArg Fin.val h)
  simp [patchAnswers, Forking.glue, hlt, hne, shiftFinEquiv_apply_of_lt gW i hi]

private theorem uniform_patchAnswers_bind {H : Type} [Fintype H] [Nonempty H] {q : ℕ}
    (gW : Fin q) {β : Type} (f : (Fin q → H) → PMF β) :
    (PMF.uniformOfFintype (Fin q → H)).bind f =
      (PMF.uniformOfFintype (Fin q → H)).bind fun pre =>
        (PMF.uniformOfFintype H).bind fun t =>
          (PMF.uniformOfFintype (Fin q → H)).bind fun r => f (patchAnswers gW pre t r) := by
  rw [← Forking.bind_glue gW]
  refine congrArg _ (funext fun pre => congrArg _ (funext fun t => ?_))
  relabel_uniform ← shiftFinEquiv gW

private theorem ofFn_patchAnswers {H : Type} {q : ℕ} (gW : Fin q) (pre r : Fin q → H) (t : H) :
    List.ofFn (patchAnswers gW pre t r) =
      (List.ofFn pre).take gW.val ++ t :: (List.ofFn r).take (q - (gW.val + 1)) := by
  have hpre : ((List.ofFn pre).take gW.val).length = gW.val := by
    simp [List.length_take, gW.isLt.le]
  refine List.ext_getElem (by grind) fun i hi₁ _ => ?_
  simp only [List.length_ofFn] at hi₁
  simp only [List.getElem_ofFn]
  rcases lt_trichotomy i gW.val with hlt | rfl | hgt
  · rw [List.getElem_append_left (by simp [hpre, hlt]), List.getElem_take, List.getElem_ofFn]
    grind
  · rw [List.getElem_append_right (by simp [hpre])]
    simp [hpre]
  · rw [List.getElem_append_right (by grind)]
    have hidx : i - ((List.ofFn pre).take gW.val).length = (i - (gW.val + 1)) + 1 := by omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_take, List.getElem_ofFn]
    grind

private theorem patchWords_eq_listMap_ofFn {q m : ℕ} (gW : Fin q)
    (pre r : Fin q → BitString m) (t : BitString m) :
    ((List.ofFn pre).map List.ofFn).take gW.val ++
        List.ofFn t :: ((List.ofFn r).map List.ofFn).take (q - (gW.val + 1)) =
      (List.ofFn (patchAnswers gW pre t r)).map List.ofFn := by
  rw [ofFn_patchAnswers, List.map_append, List.map_cons, List.map_take, List.map_take]

private theorem take_patchAnswers_splice_eq {H : Type} {q : ℕ} (gW j : Fin q)
    (pre r r' : Fin q → H) (t : H) {iM : ℕ} (hiM : iM ≤ j.val + (gW.val + 1)) (hle : iM ≤ q) :
    (List.ofFn (patchAnswers gW pre t r)).take iM =
      (List.ofFn (patchAnswers gW pre t (Forking.splice j r r'))).take iM := by
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hle] at hi₁
  simp only [List.getElem_take, List.getElem_ofFn]
  rcases lt_trichotomy i gW.val with hlt | rfl | hgt
  · grind
  · simp
  · rw [patchAnswers_of_gt gW pre t r hgt, patchAnswers_of_gt gW pre t _ hgt]
    simp [Forking.splice, Fin.lt_def, show i - (gW.val + 1) < j.val by omega]

/-! ### Order 2 (`iW < iM`) inner forking and outer challenge rewinding -/

private noncomputable def algE2 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) (pre : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m)
    (_ : Unit) (r : Fin ctx.Q → BitString ctx.m) : Option (Fin ctx.Q) × Unit :=
  let full := ctx.run s (patchAnswers gW pre t r)
  let pos := if order2HitAt ctx s gW (patchAnswers gW pre t r) then
      full.1.posM.map (fun iM => iM - (gW.val + 1)) else none
  (OracleComp.validIndex ctx.Q (full.2.length - (gW.val + 1)) pos, ())

private theorem algE2_valid_spec (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW j : Fin ctx.Q) (pre r₀ : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m)
    (hsome : (algE2 ctx s gW pre t () r₀).1 = some j) :
    let full := ctx.run s (patchAnswers gW pre t r₀)
    let iM := j.val + (gW.val + 1)
    full.1.won = true ∧ full.1.posW = some gW.val ∧ full.1.posM = some iM ∧
      gW.val < iM ∧ iM < full.2.length ∧ iM < ctx.Q := by
  obtain ⟨hp, hlen⟩ := OracleComp.validIndex_eq_some hsome
  split_ifs at hp with hc
  simp only [order2HitAt, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hw, hW⟩, ⟨iM, hM, hlt⟩⟩ := hc
  rw [hM, Option.map_some] at hp
  have hiM_eq : iM = j.val + (gW.val + 1) := by
    have := Option.some.inj hp
    omega
  subst hiM_eq
  have hiM_lt : j.val + (gW.val + 1) < (ctx.run s (patchAnswers gW pre t r₀)).2.length := by omega
  have hbd := (ctx.isQueryBounded s).length_runWithAnswers_le (fun _ => false)
    (List.ofFn (patchAnswers gW pre t r₀))
  exact ⟨hw, hW, hM, by omega, hiM_lt, hiM_lt.trans_le hbd⟩

private noncomputable def proxyE2InnerOf (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) (pre r r' : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m) :
    List Bool × List Bool :=
  let outA := proxyForkOutWords ctx.Q (ctx.run s (patchAnswers gW pre t r))
  let j := outA.tagM - (gW.val + 2)
  let outB := proxyForkOutWords ctx.Q
    (ctx.run s (patchAnswers gW pre t (fun i => if i.val < j then r i else r' i)))
  (outA.chalW, ctx.F.proxyExtractOriginalSk ctx.d outA.chalM outA.sigS outB.chalM outB.sigS)

private theorem eval_proxyForkInnerBranch_eq (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (htrs : ctx.budget ≤ s.trs.length) (gW : Fin ctx.Q) (pre : Fin ctx.Q → BitString ctx.m)
    (t : BitString ctx.m) :
    ProbComp.eval (proxyForkInnerBranch ctx.F ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.m
        ctx.d ctx.n (ctx.keysWord s.xO s.xP) s.coins (s.trs.map transcriptWords) gW.val
        ((List.ofFn pre).map List.ofFn) (List.ofFn t)) =
      ((unifTape ctx.Q ctx.m).bind fun r =>
        (unifTape ctx.Q ctx.m).map fun r' => proxyE2InnerOf ctx s gW pre r r' t) := by
  unfold proxyForkInnerBranch proxyE2InnerOf
  rw [show savedCoinBudget ctx.c ctx.e ctx.keyC ctx.keyD ctx.n + 2 = ctx.Q from rfl]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun r => congrArg _ (funext fun r' => ?_))
  rw [patchWords_eq_listMap_ofFn, ctx.evalPass s htrs (patchAnswers gW pre t r), PMF.pure_bind]
  rw [listOfFn_splice_words, patchWords_eq_listMap_ofFn, ctx.evalPass s htrs _, PMF.pure_bind]
  rfl

private theorem eval_proxyForkE2_eq (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (htrs : ctx.budget ≤ s.trs.length) (gW : Fin ctx.Q) :
    ProbComp.eval (ctx.progE2 s gW.val) =
      ((unifTape ctx.Q ctx.m).bind fun pre =>
        (PMF.uniformOfFintype (BitString ctx.m)).bind fun t₁ =>
        (PMF.uniformOfFintype (BitString ctx.m)).bind fun t₂ =>
        (unifTape ctx.Q ctx.m).bind fun r₁ => (unifTape ctx.Q ctx.m).bind fun r₁' =>
        (unifTape ctx.Q ctx.m).bind fun r₂ => (unifTape ctx.Q ctx.m).map fun r₂' =>
          let p₁ := proxyE2InnerOf ctx s gW pre r₁ r₁' t₁
          let p₂ := proxyE2InnerOf ctx s gW pre r₂ r₂' t₂
          ctx.F.proxyExtractOriginalSk ctx.d p₁.1 p₁.2 p₂.1 p₂.2) := by
  unfold ForkCtx.progE2 proxyForkE2
  rw [show savedCoinBudget ctx.c ctx.e ctx.keyC ctx.keyD ctx.n + 2 = ctx.Q from rfl]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun pre => congrArg _ (funext fun t₁ =>
    congrArg _ (funext fun t₂ => ?_)))
  rw [eval_proxyForkInnerBranch_eq ctx s htrs gW pre t₁]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun r₁ => congrArg _ (funext fun r₁' => ?_))
  rw [eval_proxyForkInnerBranch_eq ctx s htrs gW pre t₂]
  simp only [pmf_norm, Function.comp_def]
  rfl

private theorem extractInner_of_onTapesE2 (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (gW : Fin ctx.Q)
    (pre r r' : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m)
    (hon : (Forking.onTapes (algE2 ctx s gW pre t) () r r').isSome = true) :
    let p := proxyE2InnerOf ctx s gW pre r r' t
    p.1 = List.ofFn t ∧
      ∃ K : ctx.F.Carrier ctx.d,
        (ctx.run s pre).2[gW.val]? =
          some (proxyHwPoint ((ctx.run s (patchAnswers gW pre t r)).1.warrant,
            ctx.F.encode ctx.d (s.xP • ctx.F.generator ctx.d), ctx.F.encode ctx.d K)) ∧
        (ofBits p.2 : ZMod (ctx.F.order ctx.d)) • ctx.F.generator ctx.d =
          K + (ofBits (List.ofFn t) : ZMod (ctx.F.order ctx.d)) • (s.xO • ctx.F.generator ctx.d) +
            s.xP • ctx.F.generator ctx.d := by
  obtain ⟨j, hidx₁, hidx₂, hne⟩ := of_onTapes_isSome hon
  obtain ⟨hwA, hWA, hMA, hlt, hlenA, hiMq⟩ := algE2_valid_spec ctx s gW j pre r t hidx₁
  obtain ⟨hwB, hWB, hMB, -, -, -⟩ :=
    algE2_valid_spec ctx s gW j pre (Forking.splice j r r') t hidx₂
  let iM : Fin ctx.Q := ⟨j.val + (gW.val + 1), hiMq⟩
  have htake : (List.ofFn (patchAnswers gW pre t r)).take (max gW.val iM.val) =
      (List.ofFn (patchAnswers gW pre t (Forking.splice j r r'))).take (max gW.val iM.val) := by
    rw [Nat.max_eq_right hlt.le]
    exact take_patchAnswers_splice_eq gW j pre r r' t (by simp) hiMq.le
  obtain ⟨hqWA, hcWA, -, hcMA, hcMB, hvA, hvB⟩ :=
    typedProxy_fork_pair_eq ctx s htake hwA hWA hMA hwB hWB hMB
  have hpiM_A : patchAnswers gW pre t r iM = r j := by grind
  have hpiM_B : patchAnswers gW pre t (Forking.splice j r r') iM = r' j := by
    rw [patchAnswers_of_gt gW pre t _ hlt]
    rw [show (⟨iM.val - (gW.val + 1), by omega⟩ : Fin ctx.Q) = j from Fin.ext (by simp [iM])]
    simp [Forking.splice]
  simp only [patchAnswers_self, hpiM_A, hpiM_B] at hcWA hcMA hcMB hvA hvB
  obtain ⟨K, hKenc, hZ⟩ := extractInner_smul_eq ctx.F ctx.d hm hne hvA hvB
  have hpreQ : (ctx.run s pre).2[gW.val]? =
      some (proxyHwPoint ((ctx.run s (patchAnswers gW pre t r)).1.warrant,
        ctx.F.encode ctx.d (s.xP • ctx.F.generator ctx.d), ctx.F.encode ctx.d K)) := by
    have hqeq : (ctx.run s (patchAnswers gW pre t r)).2[gW.val]? = (ctx.run s pre).2[gW.val]? := by
      have hpreTake := ctx.take_run_queries s
        (show (List.ofFn (patchAnswers gW pre t r)).take gW.val = (List.ofFn pre).take gW.val from
          Forking.take_ofFn_glue gW pre t _)
      simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] using
        congrArg (·[gW.val]?) hpreTake
    rw [← hqeq, hqWA, hKenc]
  have htag : (proxyForkOutWords ctx.Q (ctx.run s (patchAnswers gW pre t r))).tagM -
      (gW.val + 2) = j.val := by
    simp only [proxyForkOutWords, hwA, hMA, ↓reduceIte, OracleComp.validIndex, Option.bind_some,
      hiMq, hlenA, and_self, ↓reduceDIte, forkIndexCode]
    omega
  have hsp_fun : (fun i : Fin ctx.Q => if i.val <
      (proxyForkOutWords ctx.Q (ctx.run s (patchAnswers gW pre t r))).tagM - (gW.val + 2)
      then r i else r' i) = Forking.splice j r r' := by
    funext i
    rw [htag]
    rfl
  refine ⟨by simp only [proxyE2InnerOf, proxyForkOutWords, hcWA], K, hpreQ, ?_⟩
  dsimp only [proxyE2InnerOf]
  rw [hsp_fun]
  simp only [proxyForkOutWords, hcMA, hcMB]
  exact hZ

private theorem extractE2_of_twice (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (gW : Fin ctx.Q)
    (pre r₁ r₁' r₂ r₂' : Fin ctx.Q → BitString ctx.m) (t₁ t₂ : BitString ctx.m) (hne : t₁ ≠ t₂)
    (h1 : (Forking.onTapes (algE2 ctx s gW pre t₁) () r₁ r₁').isSome = true)
    (h2 : (Forking.onTapes (algE2 ctx s gW pre t₂) () r₂ r₂').isSome = true) :
    let p₁ := proxyE2InnerOf ctx s gW pre r₁ r₁' t₁
    let p₂ := proxyE2InnerOf ctx s gW pre r₂ r₂' t₂
    (ofBits (ctx.F.proxyExtractOriginalSk ctx.d p₁.1 p₁.2 p₂.1 p₂.2) : ZMod (ctx.F.order ctx.d)) =
      s.xO := by
  obtain ⟨hp1, K₁, hq1, hZ1⟩ := extractInner_of_onTapesE2 ctx hm s gW pre r₁ r₁' t₁ h1
  obtain ⟨hp2, K₂, hq2, hZ2⟩ := extractInner_of_onTapesE2 ctx hm s gW pre r₂ r₂' t₂ h2
  have hw := proxyHwPoint.injective (Option.some.inj (hq1.symm.trans hq2))
  obtain rfl : K₁ = K₂ := ctx.F.encode_injective ctx.d (Prod.mk.inj (Prod.mk.inj hw).2).2
  dsimp only
  rw [hp1, hp2]
  exact ctx.F.smul_generator_injective ctx.d (extractE2_smul_eq ctx.F ctx.d hm hne hZ1 hZ2)

private noncomputable def rewindingAnswer (q m : ℕ) :
    (Fin q → BitString m) → BitString m → PMF ((Fin q → BitString m) × (Fin q → BitString m)) :=
  fun _ _ => (unifTape q m).bind fun r => (unifTape q m).map fun r' => (r, r')

private noncomputable def rewindingOk (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) (pre : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m)
    (rr' : (Fin ctx.Q → BitString ctx.m) × (Fin ctx.Q → BitString ctx.m)) : Bool :=
  (Forking.onTapes (algE2 ctx s gW pre t) () rr'.1 rr'.2).isSome

private noncomputable abbrev rewindingOnce (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) : PMF Bool :=
  Rewinding.once (unifTape ctx.Q ctx.m) (fun _ => PMF.uniformOfFintype (BitString ctx.m))
    (rewindingAnswer ctx.Q ctx.m) (rewindingOk ctx s gW)

private noncomputable abbrev rewindingTwice (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) : PMF Bool :=
  Rewinding.twice (unifTape ctx.Q ctx.m) (fun _ => PMF.uniformOfFintype (BitString ctx.m))
    (rewindingAnswer ctx.Q ctx.m) (rewindingOk ctx s gW)

private theorem twiceE2_le_eval_proxyForkE2 (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) (gW : Fin ctx.Q) :
    (rewindingTwice ctx s gW true).toReal ≤ ctx.winE2 s gW := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [eval_proxyForkE2_eq ctx s htrs gW]
  simp only [rewindingTwice, Rewinding.twice, rewindingAnswer, pmf_norm, PMF.bind_apply,
    Probability.PMF.map_apply_true]
  refine Probability.PMF.tsum_mul_mono_support _ fun pre _ =>
    Probability.PMF.tsum_mul_mono_support _ fun t₁ _ =>
    Probability.PMF.tsum_mul_mono_support _ fun t₂ _ =>
    Probability.PMF.tsum_mul_mono_support _ fun r₁ _ =>
    Probability.PMF.tsum_mul_mono_support _ fun r₁' _ =>
    Probability.PMF.tsum_mul_mono_support _ fun r₂ _ =>
    Probability.PMF.tsum_mul_mono_support _ fun r₂' _ => ?_
  by_cases hc : (rewindingOk ctx s gW pre t₁ (r₁, r₁') &&
      rewindingOk ctx s gW pre t₂ (r₂, r₂') && (t₁ != t₂)) = true
  · simp only [Bool.and_eq_true, bne_iff_ne] at hc
    have hext := extractE2_of_twice ctx hm s gW pre r₁ r₁' r₂ r₂' t₁ t₂ hc.2 hc.1.1 hc.1.2
    simp only [hc.1.1, hc.1.2, bne_iff_ne.mpr hc.2, Bool.and_self, PMF.pure_apply, ↓reduceIte,
      decide_eq_true_eq, hext, le_rfl]
  · simp [Bool.eq_false_iff.mpr hc]

private theorem prob_order2HitAt_avg_le (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) :
    ((unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m + √((ctx.Q : ℝ) * (rewindingOnce ctx s gW true).toReal) := by
  let μ := (unifTape ctx.Q ctx.m).bind fun pre =>
    (PMF.uniformOfFintype (BitString ctx.m)).map fun t => (pre, t)
  have hmap : (unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true =
      (μ.bind fun pt => (unifTape ctx.Q ctx.m).map
        (fun r => order2HitAt ctx s gW (patchAnswers gW pt.1 pt.2 r))) true := by
    rw [PMF.map, uniform_patchAnswers_bind gW]
    simp only [μ, pmf_norm, Function.comp_def]
    rfl
  let frk : (Fin ctx.Q → BitString ctx.m) × BitString ctx.m → ℝ := fun pt =>
    ((Forking.fork (PMF.pure ()) (algE2 ctx s gW pt.1 pt.2)).map Option.isSome true).toReal
  have hpatch (pre : Fin ctx.Q → BitString ctx.m) (t : BitString ctx.m) :
      ((unifTape ctx.Q ctx.m).map
        (fun r => order2HitAt ctx s gW (patchAnswers gW pre t r)) true).toReal ≤
        (ctx.Q : ℝ) / 2 ^ ctx.m + √((ctx.Q : ℝ) * frk (pre, t)) := by
    refine toReal_map_le_fork (algE2 ctx s gW pre t)
      (fun r => order2HitAt ctx s gW (patchAnswers gW pre t r)) fun r hord => ?_
    have hord' := hord
    simp only [order2HitAt, Bool.and_eq_true, decide_eq_true_eq] at hord'
    obtain ⟨⟨hw, _⟩, ⟨iM, hM, hlt⟩⟩ := hord'
    have hbd : (ctx.run s (patchAnswers gW pre t r)).2.length ≤ ctx.Q :=
      (ctx.isQueryBounded s).length_runWithAnswers_le (fun _ => false)
        (List.ofFn (patchAnswers gW pre t r))
    obtain ⟨_, iM₀, _, hM₀, -, -, hiM₀, _⟩ := ctx.run_won_spec s (patchAnswers gW pre t r) hw
    obtain rfl : iM₀ = iM := Option.some.inj (hM₀.symm.trans hM)
    simp [algE2, hord, hM, OracleComp.validIndex, show iM₀ - (gW.val + 1) < ctx.Q by omega,
      show iM₀ - (gW.val + 1) < (ctx.run s (patchAnswers gW pre t r)).2.length - (gW.val + 1) by
        omega]
  have hpt : ((unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m + ∑ pt, (μ pt).toReal * √((ctx.Q : ℝ) * frk pt) := by
    rw [hmap, Probability.PMF.bind_apply_toReal]
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      fun (pt : (Fin ctx.Q → BitString ctx.m) × BitString ctx.m) _ =>
        mul_le_mul_of_nonneg_left (hpatch pt.1 pt.2) (ENNReal.toReal_nonneg (a := μ pt))
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul] using hsum
  have hsq := Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ (ctx.Q : ℝ)
    (f := fun pt => (ctx.Q : ℝ) * frk pt)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (fun _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (Probability.PMF.toReal_apply_le_one _ _))
  simp only [tsum_fintype] at hsq
  have honce : ∑ pt, (μ pt).toReal * ((ctx.Q : ℝ) * frk pt) =
      (ctx.Q : ℝ) * (rewindingOnce ctx s gW true).toReal := by
    have heq : μ.bind (fun pt => (Forking.fork (PMF.pure ()) (algE2 ctx s gW pt.1 pt.2)).map
        Option.isSome) = rewindingOnce ctx s gW := by
      simp only [μ, rewindingOnce, Rewinding.once, rewindingAnswer, rewindingOk, Forking.fork,
        pmf_norm]
    rw [← heq, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [hpt, honce ▸ hsq]

private theorem prob_order2HitAt_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) (gW : Fin ctx.Q) :
    ((unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m +
        √((ctx.Q : ℝ) / 2 ^ ctx.m + (ctx.Q : ℝ) * √(ctx.winE2 s gW)) := by
  have havg := prob_order2HitAt_avg_le ctx s gW
  have hrew := Rewinding.le_inv_add_sqrt_twice (unifTape ctx.Q ctx.m)
    (rewindingAnswer ctx.Q ctx.m) (rewindingOk ctx s gW)
  have htw := twiceE2_le_eval_proxyForkE2 ctx hm s htrs gW
  rw [show (1 : ℝ) / (Fintype.card (BitString ctx.m) : ℝ) = 1 / 2 ^ ctx.m by
    simp [Fintype.card_bool, Fintype.card_fin]] at hrew
  have hmul : (ctx.Q : ℝ) * (rewindingOnce ctx s gW true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m + (ctx.Q : ℝ) * √(ctx.winE2 s gW) :=
    calc (ctx.Q : ℝ) * (rewindingOnce ctx s gW true).toReal
        ≤ (ctx.Q : ℝ) * (1 / 2 ^ ctx.m + √(ctx.winE2 s gW)) := by
          gcongr
          exact hrew.trans (by gcongr)
      _ = (ctx.Q : ℝ) / 2 ^ ctx.m + (ctx.Q : ℝ) * √(ctx.winE2 s gW) := by ring
  exact havg.trans (by gcongr)

private theorem prob_order2Hit_sum_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) :
    ∑ gW : Fin ctx.Q, ((unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true).toReal ≤
      (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
        √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m +
          (ctx.Q : ℝ) ^ 2 * √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW)) := by
  let inner : Fin ctx.Q → ℝ := fun gW => (ctx.Q : ℝ) / 2 ^ ctx.m + (ctx.Q : ℝ) * √(ctx.winE2 s gW)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun gW _ =>
    prob_order2HitAt_le ctx hm s htrs gW
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hconst : (ctx.Q : ℝ) * ((ctx.Q : ℝ) / 2 ^ ctx.m) = (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m := by ring
  have hinner : ∑ gW : Fin ctx.Q, inner gW ≤
      (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
        (ctx.Q : ℝ) * √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW) := by
    simp only [inner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsq := fin_sum_sqrt_le (ctx.winE2 s) fun _ => ENNReal.toReal_nonneg
    linarith [hconst, mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg ctx.Q)]
  have hsqrt : ∑ gW : Fin ctx.Q, √(inner gW) ≤
      √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m + (ctx.Q : ℝ) ^ 2 *
        √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW)) :=
    calc ∑ gW : Fin ctx.Q, √(inner gW)
        ≤ √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, inner gW) :=
          fin_sum_sqrt_le inner fun _ => by positivity
      _ ≤ √((ctx.Q : ℝ) * ((ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
            (ctx.Q : ℝ) * √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW))) := by gcongr
      _ = _ := by
          congr 1
          ring
  linarith [hsum, hconst, hsqrt]

/-- Combined pointwise bound on `typedProxyProgram` winning probability for any sampled state `s`
with at least `ctx.budget` presampled delegation transcripts, uniting the `E₀`, `E₁`, and `E₂`
branches. -/
theorem wonProb_proxySample_le (ctx : ForkCtx) (hm : 2 ^ ctx.m ≤ ctx.F.order ctx.d)
    (s : ProxySample ctx.F ctx.d ctx.m) (htrs : ctx.budget ≤ s.trs.length) :
    (((OracleComp.interpret OracleComp.countingUniform (ctx.prog s)).run 0).map
        (fun r => r.1.won) true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m + 2 * (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m +
        (ctx.Q : ℝ) * √(ctx.winE1 s) +
        √((ctx.Q : ℝ) ^ 3 / 2 ^ ctx.m +
          (ctx.Q : ℝ) ^ 2 * √((ctx.Q : ℝ) * ∑ gW : Fin ctx.Q, ctx.winE2 s gW)) := by
  linarith [prob_typedProxy_won_le ctx s, prob_order1Hit_sum_le ctx hm s htrs,
    prob_order2Hit_sum_le ctx hm s htrs,
    show (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m + (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m =
      2 * (ctx.Q : ℝ) ^ 2 / 2 ^ ctx.m by ring]

end Cslib.Crypto.ProxySignature.Internal
