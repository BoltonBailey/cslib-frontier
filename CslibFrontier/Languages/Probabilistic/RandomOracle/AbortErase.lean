/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Sum
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SuppCases

/-!
# Two-Channel Programmable-ROM Hybrid Accumulation and Aborted-Write Erasure

Provides protocol-agnostic two-channel random-oracle programming and abort-erasure lemmas for
adaptive distinguishers querying a left proving/signing oracle `.inl` (returning `Option Prf`) and
a right lazy random oracle `.inr` (`memoize dist`).

Unlike single-entry rejected-write erasure
(`CslibFrontier.Crypto.Game.CloseTo.RejectedProgramming`), `closeTo_erase_aborted_entries` and
`closeTo_twoChannel_rom_erase` handle multi-entry batches tagged by a `δ`-unpredictable key (such as
a commitment or per-attempt salt), yielding the tight bound `qp * (μ * qp + qro) * δ` without a
factor-of-2 loss on `qp * qro`.

## Main definitions

* `Cslib.RandomOracle.TwoChannelCallBounded`: separate left-channel (`qp`) and right-channel
  (`qro`) query budgets on a sum oracle specification.
* `Cslib.RandomOracle.prependEntriesHandler`: two-channel ROM handler prepending sampled entry
  batches on `.inl` and answering `.inr` via `memoize dist`.

## Main results

* `Cslib.RandomOracle.closeTo_prependEntriesHandler`: replacing the `.inl` sampling kernel of
  `prependEntriesHandler` within `ε` shifts output laws by at most `qp * ε`.
* `Cslib.RandomOracle.closeTo_twoChannel_rom`: backward two-channel hybrid accumulation for
  adaptive ROM distinguishers.
* `Cslib.RandomOracle.closeTo_erase_aborted_entries`: erasing an aborted attempt's key-tagged
  entry batch shifts a `qro`-hash-query continuation by at most `qro * δ`.
* `Cslib.RandomOracle.closeTo_twoChannel_rom_erase`: combined real-to-erased adaptive ROM hop with
  bound `qp * (μ * qp + qro) * δ`.
-/

public section

namespace Cslib.RandomOracle

open Cslib Cslib.Probability Cslib.OracleComp
open scoped BigOperators ENNReal

/-- Separate left-channel (`qp`) and right-channel (`qro`) query budgets for an `OracleComp` over a
two-channel sum oracle specification. -/
@[expose] def TwoChannelCallBounded {Req Q Ans V α : Type}
    (prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) (qp qro : ℕ) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog qp ∧
    IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog qro

/-- Generic two-channel programmable-ROM handler: `.inl req` samples `(ans, entries)` from
`step req` and prepends `entries` to the cache; `.inr q` queries the lazy memoized oracle
`memoize dist q`. -/
@[expose] noncomputable def prependEntriesHandler {Req Q V Ans : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Ans × List (Q × V))) :
    (q : Req ⊕ Q) → StateT (List (Q × V)) PMF (((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) q)
  | .inl req => fun cs => (step req).map fun (a, es) => (a, es ++ cs)
  | .inr q => memoize dist q

/-- Replacing the `.inl` sampling kernel of `prependEntriesHandler` by one within `ε` in `CloseTo`
shifts any `qp`-left-query program's output distribution by at most `qp * ε`. -/
theorem closeTo_prependEntriesHandler {Req Q V Ans α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step₁ step₂ : Req → PMF (Ans × List (Q × V))) {ε : ℝ≥0∞}
    (hstep : ∀ req, CloseTo (step₁ req) (step₂ req) ε)
    {prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α} {qp : ℕ}
    (hqp : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog qp) (cs : List (Q × V)) :
    CloseTo
      (((interpret (prependEntriesHandler dist step₁) prog).run cs).map Prod.fst)
      (((interpret (prependEntriesHandler dist step₂) prog).run cs).map Prod.fst)
      ((qp : ℝ≥0∞) * ε) := by
  have h := closeTo_run_interpret_simulation (Sum.elim (fun _ => 1) (fun _ => 0))
    (prependEntriesHandler dist step₁) (prependEntriesHandler dist step₂) PMF.pure ε
    (fun q st => by
      simp only [PMF.pure_map, Prod.mk.eta, PMF.pure_bind, PMF.bind_pure]
      rcases q with req | xq
      · simpa only [prependEntriesHandler, Sum.elim_inl, Nat.cast_one, one_mul] using
          (hstep req).map (fun (a, es) => (a, es ++ st))
      · simp only [prependEntriesHandler, Sum.elim_inr, Nat.cast_zero, zero_mul]
        exact CloseTo.refl _)
    prog hqp cs
  simpa only [PMF.pure_map, Prod.mk.eta, PMF.pure_bind, PMF.bind_pure] using h.map Prod.fst

/-- Two-channel hybrid accumulation for adaptive ROM games: if each `.inl` call grows the cache by
at most `μ` entries and differs from `hProg` by `(cs.length + qro) * δ` against any `qro`-hash-call
continuation, then `qp` left calls and `qro` hash calls differ by at most
`qp * (cs.length + μ * qp + qro) * δ`. -/
theorem closeTo_twoChannel_rom {Req Q V Ans α : Type} [DecidableEq Q]
    (μ : ℕ) (δ : ℝ≥0∞) (dist : Q → PMF V)
    (hReal hProg : (q : Req ⊕ Q) → StateT (List (Q × V)) PMF
      (((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) q))
    (hInrR : ∀ q cs, hReal (.inr q) cs = memoize dist q cs)
    (hInrP : ∀ q cs, hProg (.inr q) cs = memoize dist q cs)
    (hLen : ∀ req cs r, r ∈ (hReal (.inl req) cs).support → r.2.length ≤ cs.length + μ)
    (hStep : ∀ req cs
      (cont : Ans → OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) qro,
      (∀ a, IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (cont a) qro) →
      CloseTo
        ((hReal (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
        ((hProg (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
        ((cs.length + qro : ℕ) * δ))
    (prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) :
    ∀ {qp qro : ℕ} (_ : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog qp)
      (_ : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog qro) (cs : List (Q × V)),
      CloseTo (((interpret hReal prog).run cs).map Prod.fst)
        (((interpret hProg prog).run cs).map Prod.fst)
        ((qp * (cs.length + μ * qp + qro) : ℕ) * δ) := by
  induction prog with
  | pure _ => exact fun _ _ _ => (CloseTo.refl _).mono zero_le
  | liftBind q cont ih =>
    intro qp qro hqp hqro cs
    obtain ⟨hple, hpcont⟩ := IsCostBounded.liftBind_iff.mp hqp
    obtain ⟨hhle, hhcont⟩ := IsCostBounded.liftBind_iff.mp hqro
    change CloseTo (((interpret hReal (OracleComp.query q >>= cont)).run cs).map Prod.fst)
      (((interpret hProg (OracleComp.query q >>= cont)).run cs).map Prod.fst) _
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind,
      PMF.map_bind]
    rcases q with req | xq
    · simp only [Sum.elim_inl, Nat.sub_zero] at hple hpcont hhcont
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hple
      have h1 : CloseTo
          ((hReal (.inl req) cs).bind fun r => ((interpret hReal (cont r.1)).run r.2).map Prod.fst)
          ((hReal (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
          ((k * (cs.length + μ * (k + 1) + qro) : ℕ) * δ) :=
        CloseTo.bind_right _ fun r hr =>
          (ih r.1 (by simpa using hpcont r.1) (hhcont r.1) r.2).mono <|
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by
              have := hLen req cs r hr
              rw [Nat.mul_succ]
              omega))) zero_le
      refine (h1.trans (hStep req cs cont qro hhcont)).mono ?_
      rw [← add_mul, ← Nat.cast_add]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (by omega) _
    · simp only [Sum.elim_inr, Nat.sub_zero] at hhle hpcont hhcont
      rw [hInrR, hInrP]
      exact CloseTo.bind_right _ fun r hr =>
        (ih r.1 (hpcont r.1) (hhcont r.1) r.2).mono (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by
            have := RandomOracle.length_le_of_mem_support_memoize dist xq cs hr
            omega))) zero_le)

private theorem avg_bind_tsub_le {α ι : Type*} (nu : PMF α) (d : PMF ι)
    (u v : ι → α → ℝ≥0∞) {B : ℝ≥0∞} (h : ∀ i, ∑' a, nu a * (u i a - v i a) ≤ B) :
    ∑' a, nu a * ((∑' i, d i * u i a) - (∑' i, d i * v i a)) ≤ B := by
  calc _ ≤ ∑' a, nu a * ∑' i, d i * (u i a - v i a) := tsum_le_tsum fun a =>
          mul_le_mul_of_nonneg_left (by
            rw [tsub_le_iff_left, ← tsum_add]
            exact tsum_le_tsum fun i => by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left le_add_tsub zero_le) zero_le
    _ = ∑' i, d i * ∑' a, nu a * (u i a - v i a) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun i => tsum_congr fun a => mul_left_comm _ _ _
    _ ≤ ∑' i, d i * B := tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (h i) zero_le
    _ = B := by rw [ENNReal.tsum_mul_right, d.tsum_coe, one_mul]

private theorem drop_avg_rom_erase {Req Q V Ans Key α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Ans × List (Q × V))) (key : Q → Key)
    (nu : PMF (Key × List (Q × V))) {δ : ℝ≥0∞}
    (hnu : ∀ k : Key, (nu.map Prod.fst) k ≤ δ)
    (hTag : ∀ ke ∈ nu.support, ∀ e ∈ ke.2, key e.1 = ke.1)
    {prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α} {qro : ℕ}
    (hq : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog qro)
    (pre cs : List (Q × V)) (E : Set α) :
    ∑' ke, nu ke *
      ((((interpret (prependEntriesHandler dist step) prog).run (pre ++ (ke.2 ++ cs))).map
          Prod.fst).toOuterMeasure E -
       (((interpret (prependEntriesHandler dist step) prog).run (pre ++ cs)).map
          Prod.fst).toOuterMeasure E) ≤ (qro : ℝ≥0∞) * δ := by
  classical
  induction hq generalizing pre cs with
  | pure a _ =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_map, tsub_self,
      mul_zero, tsum_zero, zero_le]
  | liftBind q cont k _ ih =>
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    simp only [StateT.run]
    rcases q with req | xq
    · simp only [Sum.elim_inl, add_zero, prependEntriesHandler, PMF.bind_map, Function.comp_def,
        PMF.toOuterMeasure_bind_apply]
      exact avg_bind_tsub_le nu (step req) _ _ fun (a, es') => by
        simpa only [List.append_assoc, StateT.run] using ih a (es' ++ pre) cs
    · simp only [Sum.elim_inr, prependEntriesHandler]
      let runC v s := ((interpret (prependEntriesHandler dist step) (cont v)).run s).map Prod.fst
      let tail (ke : Key × List (Q × V)) : ℝ≥0∞ := ((pre ++ cs).lookup xq).elim
        (((dist xq).bind fun v => runC v ((xq, v) :: pre ++ (ke.2 ++ cs))).toOuterMeasure E -
          ((dist xq).bind fun v => runC v ((xq, v) :: pre ++ cs)).toOuterMeasure E)
        fun v => (runC v (pre ++ (ke.2 ++ cs))).toOuterMeasure E -
          (runC v (pre ++ cs)).toOuterMeasure E
      have htail : ∑' ke, nu ke * tail ke ≤ (k : ℝ≥0∞) * δ := by
        cases h : (pre ++ cs).lookup xq with
        | some v => simpa only [tail, h, Option.elim_some] using ih v pre cs
        | none =>
          simp only [tail, h, Option.elim_none, PMF.toOuterMeasure_bind_apply]
          exact avg_bind_tsub_le nu (dist xq) _ _ fun v => ih v ((xq, v) :: pre) cs
      have hhit : ∑' ke, nu ke * (if key xq = ke.1 then (1 : ℝ≥0∞) else 0) ≤ δ := by
        simpa only [PMF.map_apply, mul_ite, mul_one, mul_zero] using hnu (key xq)
      calc _ ≤ ∑' ke, (nu ke * (if key xq = ke.1 then 1 else 0) + nu ke * tail ke) :=
            tsum_le_tsum fun ke => by
              by_cases hmem : ke ∈ nu.support
              · rw [← mul_add]
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                by_cases hke : key xq = ke.1
                · simp only [hke, ↓reduceIte]
                  exact (tsub_le_self.trans (Probability.PMF.toOuterMeasure_le_one _ E)).trans
                    le_self_add
                · simp only [hke, ↓reduceIte, zero_add, tail]
                  have hlk : (pre ++ (ke.2 ++ cs)).lookup xq = (pre ++ cs).lookup xq := by
                    simp only [List.lookup_append,
                      List.lookup_eq_none_of_forall_ne fun e he heq =>
                        hke ((congrArg key heq).symm.trans (hTag ke hmem e he)), Option.none_or]
                  cases hl : (pre ++ cs).lookup xq with
                  | some v =>
                    rw [memoize_of_some _ _ _ v (hlk.trans hl), memoize_of_some _ _ _ v hl]
                    simp only [pmf_norm, runC, StateT.run, Option.elim_some, le_refl]
                  | none =>
                    rw [memoize_of_none _ _ _ (hlk.trans hl), memoize_of_none _ _ _ hl]
                    simp only [pmf_norm, List.cons_append, runC, StateT.run, Option.elim_none,
                      le_refl]
              · simp [(nu.apply_eq_zero_iff ke).mpr hmem]
        _ ≤ δ + (k : ℝ≥0∞) * δ := by
            rw [tsum_add]
            exact add_le_add hhit htail
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * δ := by
            simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Single-attempt abort-erasure step: when an interactive run returns `(key, entries, op)` with a
`δ`-unpredictable key tagging all `entries`, erasing `entries` from the cache whenever `op = none`
is within `qro * δ` in `CloseTo` against any `qro`-hash-query continuation. -/
theorem closeTo_erase_aborted_entries {Req Q V Key Prf α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Option Prf × List (Q × V))) (key : Q → Key)
    (raw : PMF (Key × List (Q × V) × Option Prf)) {δ : ℝ≥0∞}
    (hU : ∀ k : Key, (raw.map Prod.fst) k ≤ δ)
    (hTag : ∀ k es op, (k, es, op) ∈ raw.support → ∀ e ∈ es, key e.1 = k)
    (cs : List (Q × V))
    (cont : Option Prf → OracleComp ((fun _ : Req => Option Prf) ⊕ₒ (fun _ : Q => V)) α)
    {qro : ℕ} (hqro : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (cont none) qro) :
    let runE (a : Option Prf) (s : List (Q × V)) : PMF α :=
      ((interpret (prependEntriesHandler dist step) (cont a)).run s).map Prod.fst
    CloseTo
      (raw.bind fun (_, es, op) => runE op (es ++ cs))
      (raw.bind fun (_, es, op) => op.elim (runE none cs) fun p => runE (some p) (es ++ cs))
      ((qro : ℝ≥0∞) * δ) := by
  intro runE E
  let nu : PMF (Key × List (Q × V)) := raw.map fun (k, es, _) => (k, es)
  have hnuTag : ∀ ke ∈ nu.support, ∀ e ∈ ke.2, key e.1 = ke.1 := by
    rintro ke hke
    supp_cases hke [nu] with ⟨⟨k, es, op⟩, hr, rfl⟩
    exact hTag k es op hr
  let gap (es : List (Q × V)) : ℝ≥0∞ :=
    (runE none (es ++ cs)).toOuterMeasure E - (runE none cs).toOuterMeasure E
  have hsum : (∑' r : Key × List (Q × V) × Option Prf, raw r * gap r.2.1) =
      ∑' ke, nu ke * gap ke.2 := by
    symm
    simp only [nu, PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    exact tsum_congr fun ⟨k, es, _⟩ => by
      rw [tsum_eq_single (k, es) (fun _ h => by simp only [h, ↓reduceIte, zero_mul])]
      simp only [↓reduceIte]
  simp only [PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum fun ⟨_, es, op⟩ => ?_ : _ ≤ ∑' r : Key × List (Q × V) × Option Prf,
    (raw r * (r.2.2.elim (runE none cs) fun p => runE (some p) (r.2.1 ++ cs)).toOuterMeasure E +
      raw r * gap r.2.1)).trans ?_
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases op with
    | some _ => exact le_self_add
    | none => exact le_add_tsub
  · rw [tsum_add, hsum]
    exact add_le_add le_rfl (drop_avg_rom_erase dist step key nu
      (by simpa only [nu, PMF.map_comp, Function.comp_def] using hU) hnuTag hqro [] cs E)

/-- Combined real-to-erased adaptive two-channel ROM hop: composes `closeTo_twoChannel_rom` with
per-attempt prior-cache collision bounds (`hPrior`) and `closeTo_erase_aborted_entries`, yielding
the total bound `qp * (μ * qp + qro) * δ` from an empty initial cache. -/
theorem closeTo_twoChannel_rom_erase {Req Q V Key Prf α : Type} [DecidableEq Q]
    (μ : ℕ) (δ : ℝ≥0∞) (dist : Q → PMF V) (key : Q → Key) (valid : Req → Bool)
    (hReal : (q : Req ⊕ Q) → StateT (List (Q × V)) PMF
      (((fun _ : Req => Option Prf) ⊕ₒ (fun _ : Q => V)) q))
    (step : Req → PMF (Option Prf × List (Q × V)))
    (raw : Req → PMF (Key × List (Q × V) × Option Prf))
    (hInrR : ∀ q cs, hReal (.inr q) cs = memoize dist q cs)
    (hLen : ∀ req cs r, r ∈ (hReal (.inl req) cs).support → r.2.length ≤ cs.length + μ)
    (hInvalid : ∀ req, valid req = false →
      (∀ cs, hReal (.inl req) cs = PMF.pure (none, cs)) ∧ step req = PMF.pure (none, []))
    (hU : ∀ req, valid req = true → ∀ k : Key, ((raw req).map Prod.fst) k ≤ δ)
    (hTag : ∀ req, valid req = true → ∀ k es op, (k, es, op) ∈ (raw req).support →
      ∀ e ∈ es, key e.1 = k)
    (hPrior : ∀ req, valid req = true → ∀ cs,
      CloseTo (hReal (.inl req) cs)
        ((raw req).map fun (_, es, op) => (op, es ++ cs)) ((cs.length : ℝ≥0∞) * δ))
    (hStep : ∀ req, valid req = true →
      step req = (raw req).map fun (_, es, op) => op.elim (none, []) fun p => (some p, es))
    {prog : OracleComp ((fun _ : Req => Option Prf) ⊕ₒ (fun _ : Q => V)) α} {qp qro : ℕ}
    (hB : TwoChannelCallBounded prog qp qro) :
    CloseTo (((interpret hReal prog).run []).map Prod.fst)
      (((interpret (prependEntriesHandler dist step) prog).run []).map Prod.fst)
      ((qp * (μ * qp + qro) : ℕ) * δ) := by
  have h := closeTo_twoChannel_rom μ δ dist hReal (prependEntriesHandler dist step)
    hInrR (fun _ _ => rfl) hLen
    (fun req cs cont qro' hhcont => by
      cases hv : valid req
      · obtain ⟨hR, hS⟩ := hInvalid req hv
        simp only [prependEntriesHandler, hR, hS, PMF.pure_map, List.nil_append]
        exact (CloseTo.refl _).mono zero_le
      · let runE a s := ((interpret (prependEntriesHandler dist step) (cont a)).run s).map Prod.fst
        have h1 : CloseTo ((hReal (.inl req) cs).bind fun r => runE r.1 r.2)
            ((raw req).bind fun (_, es, op) => runE op (es ++ cs)) ((cs.length : ℝ≥0∞) * δ) := by
          simpa only [pmf_norm] using (hPrior req hv cs).bind_left fun r => runE r.1 r.2
        have h2 := closeTo_erase_aborted_entries dist step key (raw req) (hU req hv) (hTag req hv)
          cs cont (hhcont none)
        have hRhs : ((prependEntriesHandler dist step (.inl req) cs).bind fun r => runE r.1 r.2) =
            (raw req).bind fun (_, es, op) =>
              op.elim (runE none cs) fun p => runE (some p) (es ++ cs) := by
          simp only [prependEntriesHandler, hStep req hv, pmf_norm]
          exact congrArg (PMF.bind _) (funext fun
            | (_, _, none) => rfl
            | (_, _, some _) => rfl)
        change CloseTo _ _ _
        rw [hRhs]
        refine (h1.trans h2).mono (le_of_eq ?_)
        rw [← add_mul, ← Nat.cast_add])
    prog hB.1 hB.2 []
  simpa only [List.length_nil, zero_add] using h

end Cslib.RandomOracle
