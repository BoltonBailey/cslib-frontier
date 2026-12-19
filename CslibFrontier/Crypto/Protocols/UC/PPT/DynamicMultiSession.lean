/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT randomized-hop reduction for dynamic-SID multi-session UC composition

Library infrastructure toward #5293 and #6043 (no cited result): certifies a uniform strict-PPT
randomized-hop reduction environment `dynUniformHopEnv` for dynamic-SID multi-session UC
composition (`CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession`) that samples a dyadic hop
index `j ← sampleDyadicIndex (b κ + 1)` and executes `dynSessionHopEnv` at `j` when
`j < b κ + 1` (outputting `false` on padding indices).

## Modelling notes

* **Uniform randomized hop vs. per-instance `dynSessionHopEnv`.** In
  `CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession`, `dynSessionHopEnv` hardcodes a
  fixed `(κ, z, b, j₀)` instance and cannot be certified uniformly in `(κ, z)`. Here
  `dynUniformHopEnv` draws `j` uniformly from `Fin (dyadicSize (b κ + 1))` using fair coins
  (`ProbComp.sampleDyadicIndex`) and runs the allocated eager hybrid reduction for slot `j` when
  `j < b κ + 1`. `eval_run_dynUniformHopEnv_eq` proves that for every closed single-session
  machine `M`, `κ`, and `z`, running `M` against `dynUniformHopEnv` equals the dyadic-averaged
  execution of `M` against `dynSessionHopEnv` (with `PMF.pure false` on padding indices).
* **Exact telescoping factor `dyadicSize (b κ + 1)`.** Because padding indices `j ≥ b κ + 1`
  output `false` in both worlds, `advantage_composeDyn_eq_dyadicSize_mul` obtains the exact
  identity relating the composed advantage to `dyadicSize (b κ + 1)` times the single-session
  advantage of `dynUniformHopEnv`, with `dyadicSize (b κ + 1) ≤ 2 * (b κ + 2)`.
* **Separate call-budget and strict-PPT premises.** As elsewhere in `UC/PPT`, no implication is
  claimed between `PolyBounded` query budgets and strict-PPT word-model certificates, nor to
  Canetti's ITM dynamic multi-session theorem ([Canetti2020], Theorem 22; `#11047`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynUniformHopEnv`: uniform randomized-hop reduction environment for
  dynamic-SID multi-session composition.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_dynUniformHopEnv_eq`: exact `PMF Bool` equality relating
  `dynUniformHopEnv` to the dyadic mixture of `dynSessionHopEnv` for every closed machine `M`.
* `Cslib.Crypto.Protocols.UC.advantage_composeDyn_eq_dyadicSize_mul`: exact telescoping
  advantage identity for `dynUniformHopEnv`.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.dynUniformHopEnv`: uniform strict-PPT efficiency
  certificate for `dynUniformHopEnv`.
* `Cslib.Crypto.Protocols.UC.negligible_advantage_composeDyn_of_isPPT`: asymptotic computational
  dynamic-SID multi-session UC composition theorem applying single-session indistinguishability
  to `dynUniformHopEnv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Uniform randomized-hop reduction and exact distributional / advantage identities -/

section UniformHop

/-- Uniform randomized-hop reduction environment for dynamic-SID multi-session composition: given a
dynamic slot budget `b : ℕ → ℕ`, it draws `j ← sampleDyadicIndex (b κ + 1)` and, whenever
`j < b κ + 1`, runs the single-hop hybrid distinguisher for `(b κ + 1)` allocated slots at hop `j`
(returning `false` on padding indices `j ≥ b κ + 1`). -/
@[expose] noncomputable def dynUniformHopEnv {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ z => do
    let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (b κ + 1))
    if hj : j < b κ + 1 then
      SSP.hybridDistinguisher
        (fun _ => corruptRouter C (π κ C))
        (fun _ => execMachine φ S κ C)
        ((SSP.allocMachine SID (b κ) _).link (absorbDynHybrid C ρ Z κ z))
        ⟨j, hj⟩
    else
      pure false

/-- Running any closed single-session machine `M` against `dynUniformHopEnv` at `(κ, z)` produces
the exact dyadic-index mixture of running `M` against `dynSessionHopEnv` on `j < b κ + 1`, with
`PMF.pure false` on padding indices `j ≥ b κ + 1`. -/
theorem eval_run_dynUniformHopEnv_eq {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (M : Machine OracleSpec.empty
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (C : Finset (Fin n))
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (M.run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval =
      (ProbComp.sampleDyadicIndex (b κ + 1)).eval.bind fun j =>
        if hj : j < b κ + 1 then
          (M.run (dynSessionHopEnv C ρ π φ S Z κ z (b κ) ⟨j, hj⟩ κ z)).eval
        else
          PMF.pure false := by
  change (Machine.closeProgram (ProbOracleComp.sample M.init >>= fun s =>
      Prod.fst <$> M.runFrom (dynUniformHopEnv C ρ π φ S Z b κ z) s)).eval = _
  simp only [dynUniformHopEnv, Machine.runFrom_bind, Machine.runFrom_sample,
    bind_map_left, map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind]
  pmf_swap with j
  by_cases hj : j < b κ + 1
  · simp only [dite_eq_left hj, dynSessionHopEnv, and_self, ite_true, Machine.run, Machine.link,
      Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  · simp only [dite_eq_right hj, Machine.runFrom_pure, map_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.bind_const]

private theorem succProbability_dyadicMix {m : ℕ} (f : Fin m → Cslib.Crypto.Game) :
    ((Cslib.Crypto.Game.succProbability
      ((ProbComp.sampleDyadicIndex m).eval.bind fun j =>
        if hj : j < m then f ⟨j, hj⟩ else PMF.pure false) : ℝ≥0) : ℝ) =
      (Probability.dyadicSize m : ℝ)⁻¹ * ∑ j : Fin m, ((f j).succProbability : ℝ) := by
  have hpos : (0 : ℝ≥0∞) < Probability.dyadicSize m := by
    exact_mod_cast Probability.dyadicSize_pos m
  have hlt : m < Probability.dyadicSize m := Probability.lt_dyadicSize m
  have henn :
      (((ProbComp.sampleDyadicIndex m).eval.bind fun j =>
        if hj : j < m then f ⟨j, hj⟩ else PMF.pure false) true) =
      (Probability.dyadicSize m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, f j true := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Function.comp_apply,
      ← Finset.mul_sum]
    congr 1
    have hsplit :
        (∑ k : Fin (Probability.dyadicSize m),
          (if hk : k.val < m then f ⟨k.val, hk⟩ else PMF.pure false) true) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (Probability.dyadicSize m) => k.val < m),
          (if hk : k.val < m then f ⟨k.val, hk⟩ else PMF.pure false) true := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [dite_eq_right hk, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    rw [hsplit]
    symm
    refine Finset.sum_nbij
      (fun j : Fin m => (⟨j.val, j.isLt.trans hlt⟩ : Fin (Probability.dyadicSize m)))
      (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt])
      (fun j₁ _ j₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun j _ => by simp only [dite_eq_left j.isLt])
  rw [← Cslib.Crypto.Game.coe_succProbability_ennreal] at henn
  ennreal_to_real at henn
  simpa only [← Cslib.Crypto.Game.coe_succProbability_ennreal, ENNReal.coe_toReal] using henn

/-- **Exact telescoping identity for `dynUniformHopEnv`:** when `absorbDynHybrid C ρ Z κ z` is
`b κ`-query-bounded, the dynamic-SID composed advantage equals `dyadicSize (b κ + 1)` times the
single-session distinguishing advantage of `dynUniformHopEnv`. -/
theorem advantage_composeDyn_eq_dyadicSize_mul {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) (κ : ℕ) (z : List Bool)
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (b κ)) :
    advantage (composeDyn ρ π) (composeDyn ρ φ)
        (dummyAdversary n _ _) (dynHybridSim S) C Z κ z =
      (Probability.dyadicSize (b κ + 1) : ℝ≥0) *
        advantage π φ (dummyAdversary n _ _) S C (dynUniformHopEnv C ρ π φ S Z b) κ z := by
  let R := corruptRouter C (π κ C)
  let I := execMachine φ S κ C
  let D := (SSP.allocMachine SID (b κ) _).link (absorbDynHybrid C ρ Z κ z)
  let H (k : ℕ) : ℝ :=
    ((Cslib.Crypto.Game.succProbability ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R)
      (fun _ => I) k)).run D).eval : ℝ≥0) : ℝ)
  have hreal : (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z κ z).eval =
      ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R) (fun _ => I) 0)).run
        D).eval := by
    rw [Game.hybridFamily_zero, exec_composeDyn_dummy, dynSessionRouter,
      SSP.eval_run_parFinLazy_eq_parFin_alloc _ (b κ) hb]
  have hideal : (exec (composeDyn ρ φ) (dynHybridSim S) C Z κ z).eval =
      ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R)
        (fun _ => I) (b κ + 1))).run D).eval := by
    rw [Game.hybridFamily_self]
    exact eval_exec_composeDyn_dynHybridSim_eq_parFin ρ φ S C Z κ z hb
  have hU_R : (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b) κ z).eval =
      (ProbComp.sampleDyadicIndex (b κ + 1)).eval.bind fun j =>
        if hj : j < b κ + 1 then
          ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R) (fun _ => I) j)).run D).eval
        else PMF.pure false := by
    rw [exec_dummyAdversary, eval_run_dynUniformHopEnv_eq]
    refine congrArg (PMF.bind _) (funext fun j => ?_)
    by_cases hj : j < b κ + 1
    · simp only [dite_eq_left hj, dynSessionHopEnv, and_self, ite_true, SSP.hybridDistinguisher]
      rw [← Machine.run_comp, SSP.eval_run_hybridReduction_comp,
        Game.update_hybridFamily_real (fun _ : Fin (b κ + 1) => R) (fun _ => I) ⟨j, hj⟩]
    · simp only [dite_eq_right hj]
  have hU_I : (exec φ S C (dynUniformHopEnv C ρ π φ S Z b) κ z).eval =
      (ProbComp.sampleDyadicIndex (b κ + 1)).eval.bind fun j =>
        if hj : j < b κ + 1 then
          ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R)
            (fun _ => I) (j + 1))).run D).eval
        else PMF.pure false := by
    rw [exec, eval_run_dynUniformHopEnv_eq]
    refine congrArg (PMF.bind _) (funext fun j => ?_)
    by_cases hj : j < b κ + 1
    · simp only [dite_eq_left hj, dynSessionHopEnv, and_self, ite_true, SSP.hybridDistinguisher]
      rw [← Machine.run_comp, SSP.eval_run_hybridReduction_comp,
        Game.update_hybridFamily_ideal (fun _ : Fin (b κ + 1) => R) (fun _ => I) ⟨j, hj⟩]
    · simp only [dite_eq_right hj]
  have hpos : (Probability.dyadicSize (b κ + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos _).ne'
  refine Game.advantage_eq_mul_of_sub_eq ?_
  rw [hreal, hideal, hU_R, hU_I]
  change H 0 - H (b κ + 1) = _
  rw [succProbability_dyadicMix (fun j : Fin (b κ + 1) =>
      ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R) (fun _ => I) j.val)).run
        D).eval),
    succProbability_dyadicMix (fun j : Fin (b κ + 1) =>
      ((SSP.parFin (Game.hybridFamily (fun _ : Fin (b κ + 1) => R)
        (fun _ => I) (j.val + 1))).run D).eval)]
  change H 0 - H (b κ + 1) =
    (Probability.dyadicSize (b κ + 1) : ℝ) *
      ((Probability.dyadicSize (b κ + 1) : ℝ)⁻¹ * ∑ j : Fin (b κ + 1), H j.val -
        (Probability.dyadicSize (b κ + 1) : ℝ)⁻¹ * ∑ j : Fin (b κ + 1), H (j.val + 1))
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul, ← Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun k => H k - H (k + 1)), Finset.sum_range_sub']

end UniformHop

/-! ### Uniform strict-PPT certificate for `dynUniformHopEnv` -/

section Certificate

private def allocSlotNat {SID : Type} [DecidableEq SID] (m : ℕ) (seen : List SID) (sid : SID) :
    ℕ × List SID :=
  let k := seen.idxOf sid
  if k < seen.length then
    (if k < m + 1 then k else m, seen)
  else if seen.length < m then
    (seen.length, seen ++ [sid])
  else
    (m, seen)

private theorem idxOf?_eq_some_iff_idxOf {α : Type} [DecidableEq α] (l : List α) (a : α) :
    l.idxOf? a = if l.idxOf a < l.length then some (l.idxOf a) else none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst h; simp [List.idxOf?_cons]
    · have hne : (x == a) = false := beq_false_of_ne h
      simp only [List.idxOf?_cons, List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, Nat.succ_lt_succ_iff, ih]
      split_ifs <;> rfl

private theorem allocSlotNat_eq_allocSlot {SID : Type} [DecidableEq SID]
    (m : ℕ) (seen : List SID) (sid : SID) :
    (allocSlotNat m seen sid).1 = (SSP.allocSlot m seen sid).1.val ∧
      (allocSlotNat m seen sid).2 = (SSP.allocSlot m seen sid).2 := by
  unfold allocSlotNat SSP.allocSlot
  rw [idxOf?_eq_some_iff_idxOf]
  by_cases hlt : seen.idxOf sid < seen.length
  · simp only [hlt, ↓reduceIte]
    by_cases hkm : seen.idxOf sid < m + 1 <;> simp [hkm]
  · simp only [hlt, ↓reduceIte]
    by_cases hlen : seen.length < m <;> simp [hlen]

private theorem computable_allocSlotNat {SID : Type} [DecidableEq SID]
    (encSID : SID ↪ List Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List SID) × SID => allocSlotNat x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary (encList encSID)) encSID)
      (encProd encUnary (encList encSID)) := by
  have hk : ComputableInPolyTime (fun x : (ℕ × List SID) × SID => x.1.2.idxOf x.2)
      (encProd (encProd encUnary (encList encSID)) encSID) encUnary :=
    ComputableInPolyTime.idxOfWithInput (by realize_ppt) (by realize_ppt)
  unfold allocSlotNat
  realize_ppt

private theorem length_encList_allocSlotNat_le {SID : Type} [DecidableEq SID]
    (encSID : SID ↪ List Bool) (m : ℕ) (seen : List SID) (sid : SID) :
    (encList encSID (allocSlotNat m seen sid).2).length ≤
      (encList encSID seen).length + 2 * (encSID sid).length + 1 := by
  dsimp only [allocSlotNat]
  by_cases h1 : seen.idxOf sid < seen.length
  · simp only [ite_eq_left h1]; omega
  · by_cases h2 : seen.length < m
    · simp only [ite_eq_right h1, ite_eq_left h2, encList_append, List.length_append,
        encList_cons, encList_nil, length_delimit, List.length_nil]
      omega
    · simp only [ite_eq_right h1, ite_eq_right h2]; omega

private theorem eval_pi_hopSplit {α : Type} (pI pR : ProbComp α) (a₀ : α) :
    ∀ {m j : ℕ} (hj : j < m + 1),
      (ProbComp.eval (OracleComp.pi fun k : Fin (m + 1) =>
        if k.val < j then pI else if j < k.val then pR else pure a₀)).map
        (fun f =>
          (List.ofFn fun i : Fin j => f ⟨i.val, by omega⟩,
           List.ofFn fun i : Fin (m - j) => f ⟨j + 1 + i.val, by omega⟩)) =
      ProbComp.eval (do
        let lI ← OracleComp.replicate j pI
        let lR ← OracleComp.replicate (m - j) pR
        pure (lI, lR)) := by
  intro m j
  induction j generalizing m with
  | zero =>
    intro _
    rw [OracleComp.pi_succ]
    have h0 : (if (0 : Fin (m + 1)).val < 0 then pI
        else if 0 < (0 : Fin (m + 1)).val then pR else pure a₀) = pure a₀ := by simp
    have htail : (fun i : Fin m =>
        if i.succ.val < 0 then pI else if 0 < i.succ.val then pR else pure a₀) =
        fun _ => pR := funext fun i => by simp
    rw [h0, htail, pure_bind, ← OracleComp.replicateFin_eq_pi, ProbComp.eval_map, PMF.map_comp]
    have hrep := congrArg ProbComp.eval (OracleComp.map_ofFn_replicateFin m pR)
    rw [ProbComp.eval_map] at hrep
    simp only [OracleComp.replicate_zero, pure_bind, Nat.sub_zero, ProbComp.eval_bind,
      ProbComp.eval_pure]
    change _ = (ProbComp.eval (OracleComp.replicate m pR)).map (fun lR => ([], lR))
    rw [← hrep, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun f => Prod.ext (by simp) ?_)
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < m := by simpa using hi
    have hfin : (⟨0 + 1 + i, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨i, hi'⟩ := by
      ext
      simp [Nat.add_comm]
    simp only [Function.comp_apply, List.getElem_ofFn, hfin, Fin.cons_succ]
  | succ j ih =>
    intro hj
    cases m with
    | zero => omega
    | succ m =>
      rw [OracleComp.pi_succ]
      have h0 : (if (0 : Fin (m + 2)).val < j + 1 then pI
          else if j + 1 < (0 : Fin (m + 2)).val then pR else pure a₀) = pI :=
        ite_eq_left (Nat.zero_lt_succ j)
      have htail : (fun i : Fin (m + 1) =>
          if i.succ.val < j + 1 then pI else if j + 1 < i.succ.val then pR else pure a₀) =
          (fun i : Fin (m + 1) =>
            if i.val < j then pI else if j < i.val then pR else pure a₀) :=
        funext fun i => by simp [Fin.val_succ]
      rw [h0, htail, OracleComp.replicate_succ, bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind,
        PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      have hih := ih (m := m) (by omega)
      simp only [ProbComp.eval_map, PMF.map_comp, bind_map_left, ProbComp.eval_bind,
        ProbComp.eval_pure, Nat.succ_sub_succ_eq_sub, Fin.val_cast] at hih ⊢
      let lhsFn : (Fin (m + 1) → α) → List α × List α := fun f =>
        (List.ofFn fun i : Fin (j + 1) =>
            Fin.cons (α := fun _ => α) x f (⟨i.val, Nat.lt_trans i.isLt hj⟩ : Fin (m + 2)),
         List.ofFn fun i : Fin (m - j) =>
            Fin.cons (α := fun _ => α) x f (⟨j + 1 + 1 + i.val, by omega⟩ : Fin (m + 2)))
      have hfn : lhsFn = (fun p : List α × List α => (x :: p.1, p.2)) ∘
          (fun f : Fin (m + 1) → α =>
            (List.ofFn fun i : Fin j =>
                f (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_of_succ_lt_succ hj)⟩ : Fin (m + 1)),
             List.ofFn fun i : Fin (m - j) =>
                f (⟨j + 1 + i.val, by omega⟩ : Fin (m + 1)))) := by
        funext f
        dsimp only [lhsFn]
        refine Prod.ext (by rw [List.ofFn_succ]; rfl) ?_
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        have hi' : i < m - j := by simpa using hi
        have hfin : (⟨j + 1 + 1 + i, by omega⟩ : Fin (m + 2)) =
            Fin.succ ⟨j + 1 + i, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        simp only [Function.comp_apply, List.getElem_ofFn, hfin, Fin.cons_succ]
      change PMF.map lhsFn _ = _
      rw [hfn, ← PMF.map_comp, hih, PMF.map_bind]
      simp only [pmf_norm]

private abbrev DynHopCaller : Type :=
  EnvParam × (ℕ × (List (List Bool) × List (List Bool)))

private abbrev encDynHopCaller : DynHopCaller ↪ List Bool :=
  encProd encEnvParam (encProd encUnary (encProd (encList encBits) (encList encBits)))

private abbrev DynHopState (SID : Type) : Type :=
  List SID × (List (List Bool) × List (List Bool))

private abbrev encDynHopState {SID : Type} (encSID : SID ↪ List Bool) :
    DynHopState SID ↪ List Bool :=
  encProd (encList encSID) (encProd (encList encBits) (encList encBits))

private noncomputable def dynHopWordHandler {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (x : DynHopCaller)
    (req : iE.Channel × List Bool) (st : DynHopState SID) :
    FunctionOracleComp iE.Channel (List Bool × DynHopState SID) :=
  let e := x.1
  let j := x.2.1
  let sid := dSID.decode (undelimit req.2)
  let innerReq := dropDelimited req.2
  let alloc := allocSlotNat (b e.secParam) st.1 sid
  let slot := alloc.1
  let seen' := alloc.2
  if slot < j then
    (fun res => (res.1, (seen', (st.2.1.set slot res.2, st.2.2)))) <$>
      ProbOracleComp.sample
        ((wordHandle (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE idealCert.codec
          ⟨e.secParam, 0, ∅⟩ (req.1, innerReq) (st.2.1.getD slot [])).run (fun _ => pure []))
  else if slot = j then
    (fun r => (r, (seen', st.2))) <$>
      (iE.reply (iE.decodeQuery req.1 innerReq) <$>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (iE.decodeQuery req.1 innerReq)))
  else
    let idx := slot - j - 1
    (fun res => (res.1, (seen', (st.2.1, st.2.2.set idx res.2)))) <$>
      ProbOracleComp.sample
        ((wordHandle (n := 0) (fun κ _ => real κ) WordInterface.empty iE realCert.codec
          ⟨e.secParam, 0, ∅⟩ (req.1, innerReq) (st.2.2.getD idx [])).run (fun _ => pure []))

private theorem isOraclePPTOn_dynHopWordHandler_simStep {SID : Type}
    {encSID : SID ↪ List Bool} {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {M : SSP.Package OracleSpec.empty E}
    (cert : PPTCertificate (n := 0) (fun κ _ => M κ) WordInterface.empty iE)
    {idxFn : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID → ℕ}
    {listFn : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID → List (List Bool)}
    {updFn : (DynHopCaller × (iE.Channel × List Bool) × DynHopState SID) × List Bool →
      DynHopState SID}
    (hidx : ComputableInPolyTime idxFn
      (encProd encDynHopCaller
        (encProd (encProd (encFinite iE.Channel) encBits) (encDynHopState encSID))) encUnary)
    (hlist : ComputableInPolyTime listFn
      (encProd encDynHopCaller
        (encProd (encProd (encFinite iE.Channel) encBits) (encDynHopState encSID)))
      (encList encBits))
    (hupd : ComputableInPolyTime updFn
      (encProd (encProd encDynHopCaller
        (encProd (encProd (encFinite iE.Channel) encBits) (encDynHopState encSID))) encBits)
      (encDynHopState encSID)) :
    IsOraclePPTOn (Operation := iE.Channel)
      (encProd encDynHopCaller
        (encProd (encProd (encFinite iE.Channel) encBits) (encDynHopState encSID)))
      (encProd encBits (encDynHopState encSID))
      (fun y =>
        (fun res => (res.1, updFn (y, res.2))) <$>
          ProbOracleComp.sample
            ((wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE cert.codec
              ⟨y.1.1.secParam, 0, ∅⟩ (y.2.1.1, dropDelimited y.2.1.2)
              ((listFn y).getD (idxFn y) [])).run (fun _ => pure []))) := by
  let encH := encProd encDynHopCaller
    (encProd (encProd (encFinite iE.Channel) encBits) (encDynHopState encSID))
  have hprep : ComputableInPolyTime
      (fun y : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID =>
        ((⟨y.1.1.secParam, 0, ∅⟩ : PPTParam 0),
          (y.2.1.1, dropDelimited y.2.1.2), (listFn y).getD (idxFn y) []))
      encH (encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits) := by
    unfold encH encHandlerCall encDynHopCaller encDynHopState
    realize_ppt
  have hrun := (cert.handle.isPPTOn_runEmptyOracle.preprocess hprep).isOraclePPTOn
    (Operation := iE.Channel)
  exact hrun.map_with (f := fun y res => (res.1, updFn (y, res.2))) (by
    unfold encH encDynHopCaller encDynHopState
    realize_ppt)

private theorem isOraclePPTOn_dynHopWordHandler {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary) :
    IsOraclePPTOn (Operation := iE.Channel)
      (encHandlerCall encDynHopCaller (encFinite iE.Channel) (encDynHopState encSID))
      (encProd encBits (encDynHopState encSID))
      (fun y => dynHopWordHandler dSID realCert idealCert b y.1 y.2.1 y.2.2) := by
  unfold encHandlerCall encDynHopCaller encDynHopState
  let encH := encProd
    (encProd encEnvParam (encProd encUnary (encProd (encList encBits) (encList encBits))))
    (encProd (encProd (encFinite iE.Channel) encBits)
      (encProd (encList encSID) (encProd (encList encBits) (encList encBits))))
  let allocOf (y : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID) : ℕ × List SID :=
    allocSlotNat (b y.1.1.secParam) y.2.2.1 (dSID.decode (undelimit y.2.1.2))
  have hdecSID := dSID.computableInPolyTime
  have halloc : ComputableInPolyTime allocOf encH (encProd encUnary (encList encSID)) := by
    have ha := computable_allocSlotNat encSID
    unfold allocOf encH
    realize_ppt
  have hset : ∀ (lFn : (DynHopCaller × (iE.Channel × List Bool) × DynHopState SID) × List Bool →
        List (List Bool))
      (iFn : (DynHopCaller × (iE.Channel × List Bool) × DynHopState SID) × List Bool → ℕ),
      ComputableInPolyTime lFn (encProd encH encBits) (encList encBits) →
      ComputableInPolyTime iFn (encProd encH encBits) encUnary →
      ComputableInPolyTime (fun p => (lFn p).set (iFn p) p.2)
        (encProd encH encBits) (encList encBits) :=
    fun _ _ hl hi => ComputableInPolyTime.listSetWithInput encBits hl hi (by realize_ppt)
  have hsetI := hset (fun p => p.1.2.2.2.1) (fun p => (allocOf p.1).1)
    (by realize_ppt) (by realize_ppt)
  have hsetR := hset (fun p => p.1.2.2.2.2) (fun p => (allocOf p.1).1 - p.1.1.2.1 - 1)
    (by realize_ppt) (by realize_ppt)
  have hIdealStep := isOraclePPTOn_dynHopWordHandler_simStep (encSID := encSID) idealCert
    (idxFn := fun y => (allocOf y).1) (listFn := fun y => y.2.2.2.1)
    (updFn := fun p => ((allocOf p.1).2, (p.1.2.2.2.1.set (allocOf p.1).1 p.2, p.1.2.2.2.2)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hFwdStep : IsOraclePPTOn (Operation := iE.Channel) encH
      (encProd encBits (encDynHopState encSID))
      (fun y => (fun r => (r, ((allocOf y).2, y.2.2.2))) <$>
        (iE.reply (iE.decodeQuery y.2.1.1 (dropDelimited y.2.1.2)) <$>
          ProbOracleComp.lowerWith iE y.1.1.replyBound
            (ProbOracleComp.query (iE.decodeQuery y.2.1.1 (dropDelimited y.2.1.2))))) :=
    (iE.isOraclePPTOn_lowerWith_decodeQuery
      (ch := fun y : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID => y.2.1.1)
      (word := fun y => dropDelimited y.2.1.2) (limit := fun y => y.1.1.replyBound)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).map_with
      (f := fun y r => (r, ((allocOf y).2, y.2.2.2))) (by realize_ppt)
  have hRealStep := isOraclePPTOn_dynHopWordHandler_simStep (encSID := encSID) realCert
    (idxFn := fun y => (allocOf y).1 - y.1.2.1 - 1) (listFn := fun y => y.2.2.2.2)
    (updFn := fun p => ((allocOf p.1).2,
      (p.1.2.2.2.1, p.1.2.2.2.2.set ((allocOf p.1).1 - p.1.1.2.1 - 1) p.2)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  refine (IsOraclePPTOn.cond
      (condition := fun y : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID =>
        decide ((allocOf y).1 < y.1.2.1))
      (by realize_ppt) hIdealStep
      (IsOraclePPTOn.cond
        (condition := fun y : DynHopCaller × (iE.Channel × List Bool) × DynHopState SID =>
          decide ((allocOf y).1 = y.1.2.1))
        (by realize_ppt) hFwdStep hRealStep)).congr fun y _ _ _ => ?_
  simp only [dynHopWordHandler, allocOf, decide_eq_true_eq]

private theorem runWith_empty_eq_map_run {α : Type}
    (p : FunctionOracleComp WordInterface.empty.Channel α) :
    ProbOracleComp.runWith (State := Unit)
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim) p () =
      (ProbComp.eval (p.run (fun _ => pure []))).map (·, ()) := by
  induction p using OracleComp.induction with
  | pure a =>
    change ProbOracleComp.runWith (State := Unit) _ (pure a) () =
      (ProbComp.eval ((pure a : FunctionOracleComp WordInterface.empty.Channel α).run _)).map
        (·, ())
    simp only [ProbOracleComp.runWith_pure, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.pure_map]
  | query_bind q cont ih =>
    rcases q with k | ⟨e, _⟩
    · have hk : PFunctor.FreeM.bind (OracleComp.query (Sum.inl k :
            ℕ ⊕ (WordInterface.empty.Channel × List Bool))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      simp only [hk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.map_bind,
        PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun a => ih a)
    · exact e.elim

private theorem preserve_dynHopWordHandler_listSet
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {M : SSP.Package OracleSpec.empty E}
    (cert : PPTCertificate (n := 0) (fun κ _ => M κ) WordInterface.empty iE)
    (κ : ℕ) (c : iE.Channel) (innerReq : List Bool) (l : List (List Bool)) (idx : ℕ)
    (hinv : ∀ u ∈ l, u ∈ Set.range (cert.codec κ ∅).enc)
    {res : List Bool × List Bool}
    (hres : res ∈ (ProbComp.eval
      ((wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE cert.codec
        ⟨κ, 0, ∅⟩ (c, innerReq) (l.getD idx [])).run (fun _ => pure []))).support) :
    (∀ u ∈ l.set idx res.2, u ∈ Set.range (cert.codec κ ∅).enc) ∧
      (encList encBits (l.set idx res.2)).length ≤
        (encList encBits l).length + 2 * cert.growth ⟨κ, 0, ∅⟩ innerReq := by
  have hmemSupp : res ∈ OracleComp.support
      (wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE cert.codec
        ⟨κ, 0, ∅⟩ (c, innerReq) (l.getD idx [])) := by
    have hrun : (res, ()) ∈ (ProbOracleComp.runWith (State := Unit) (fun q => q.1.elim)
        (wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE cert.codec
          ⟨κ, 0, ∅⟩ (c, innerReq) (l.getD idx [])) ()).support := by
      rw [runWith_empty_eq_map_run, PMF.mem_support_map_iff]
      exact ⟨res, hres, rfl⟩
    exact ProbOracleComp.mem_support_of_mem _ hrun
  have hresRange : res.2 ∈ Set.range (cert.codec κ ∅).enc := by
    dsimp only [wordHandle] at hmemSupp
    obtain ⟨x, _, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hmemSupp
    exact ⟨x.2, (Prod.mk.inj hEq).2⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hu with hmem | rfl
    · exact hinv u hmem
    · exact hresRange
  · by_cases hlt : idx < l.length
    · have hget : l[idx]? = some l[idx] := List.getElem?_eq_getElem hlt
      obtain ⟨s₀, hs₀⟩ := hinv l[idx] (List.getElem_mem hlt)
      have hgetD : l.getD idx [] = (cert.codec κ ∅).enc s₀ := by
        rw [List.getD_eq_getElem?_getD, hget]; exact hs₀.symm
      rw [hgetD] at hmemSupp
      have hgrow := cert.preserve ⟨κ, 0, ∅⟩ (c, innerReq) s₀ res hmemSupp
      dsimp only at hgrow
      have hbal := length_encList_set_eq encBits l idx l[idx] res.2 hget
      rw [← hs₀] at hbal
      simp only [encBits_apply] at hbal
      omega
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt)]
      exact Nat.le_add_right _ _

private theorem preserve_dynHopWordHandler {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (x : DynHopCaller) (req : iE.Channel × List Bool) (st : DynHopState SID)
    (hinv : (∀ u ∈ st.2.1, u ∈ Set.range (idealCert.codec x.1.secParam ∅).enc) ∧
      (∀ u ∈ st.2.2, u ∈ Set.range (realCert.codec x.1.secParam ∅).enc))
    (res : List Bool × DynHopState SID)
    (hres : res ∈ OracleComp.support (dynHopWordHandler dSID realCert idealCert b x req st)) :
    ((∀ u ∈ res.2.2.1, u ∈ Set.range (idealCert.codec x.1.secParam ∅).enc) ∧
      (∀ u ∈ res.2.2.2, u ∈ Set.range (realCert.codec x.1.secParam ∅).enc)) ∧
    (encDynHopState encSID res.2).length ≤
      (encDynHopState encSID st).length +
        (4 * (encSID (dSID.decode (undelimit req.2))).length + 2 +
          4 * idealCert.growth ⟨x.1.secParam, 0, ∅⟩ (dropDelimited req.2) +
          2 * realCert.growth ⟨x.1.secParam, 0, ∅⟩ (dropDelimited req.2)) := by
  have hseen := length_encList_allocSlotNat_le encSID (b x.1.secParam) st.1
    (dSID.decode (undelimit req.2))
  dsimp only [dynHopWordHandler] at hres
  split_ifs at hres with h1 h2
  · supp_cases hres [ProbOracleComp.support_sample] with ⟨y, hy, rfl⟩
    obtain ⟨hIinv, hIlen⟩ := preserve_dynHopWordHandler_listSet idealCert x.1.secParam req.1
      (dropDelimited req.2) st.2.1 (allocSlotNat (b x.1.secParam) st.1 _).1 hinv.1 hy
    exact ⟨⟨hIinv, hinv.2⟩, by enc_len [encDynHopState]⟩
  · supp_cases hres [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery] with ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hinv, by enc_len [encDynHopState]⟩
  · supp_cases hres [ProbOracleComp.support_sample] with ⟨y, hy, rfl⟩
    obtain ⟨hRinv, hRlen⟩ := preserve_dynHopWordHandler_listSet realCert x.1.secParam req.1
      (dropDelimited req.2) st.2.2 ((allocSlotNat (b x.1.secParam) st.1 _).1 - x.2.1 - 1)
      hinv.2 hy
    exact ⟨⟨hinv.1, hRinv⟩, by enc_len [encDynHopState]⟩

private def asHybridState {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E} {m j : ℕ} (hj : j < m + 1)
    (table : (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State) :
    (SSP.hybridReduction ⟨j, hj⟩ fun i =>
      Game.hybridFamily (fun _ => real) (fun _ => ideal) j i.val).State :=
  table

private def fromHybridState {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E} {m j : ℕ} (hj : j < m + 1)
    (s : (SSP.hybridReduction ⟨j, hj⟩ fun i =>
      Game.hybridFamily (fun _ => real) (fun _ => ideal) j i.val).State) :
    (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State :=
  s

private def encodeHopTable {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E}
    (realCodec : WordCodec real.State) (idealCodec : WordCodec ideal.State)
    {m j : ℕ} (hj : j < m + 1)
    (table : (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State) :
    List (List Bool) × List (List Bool) :=
  (List.ofFn fun i : Fin j =>
      idealCodec.enc (by
        have hlt : (⟨i.val, by have := i.isLt; omega⟩ : Fin (m + 1)).val < j := i.isLt
        have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin (m + 1)) ≠ ⟨j, hj⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simpa only [Game.hybridFamily, ite_eq_left hlt] using
          table ⟨i.val, by have := i.isLt; omega⟩ hne),
   List.ofFn fun i : Fin (m - j) =>
      realCodec.enc (by
        have hnlt : ¬ (⟨j + 1 + i.val, by have := i.isLt; omega⟩ : Fin (m + 1)).val < j := by
          dsimp; omega
        have hne : (⟨j + 1 + i.val, by have := i.isLt; omega⟩ : Fin (m + 1)) ≠ ⟨j, hj⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simpa only [Game.hybridFamily, ite_eq_right hnlt] using
          table ⟨j + 1 + i.val, by have := i.isLt; omega⟩ hne))

private theorem eval_map_encodeHopTable {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E}
    (realCodec : WordCodec real.State) (idealCodec : WordCodec ideal.State)
    {m j : ℕ} (hj : j < m + 1) :
    ((SSP.hybridReduction ⟨j, hj⟩ fun i =>
        Game.hybridFamily (fun _ => real) (fun _ => ideal) j i.val).init.eval).map
      (encodeHopTable realCodec idealCodec hj ∘ fromHybridState hj) =
    ProbComp.eval (do
      let lI ← OracleComp.replicate j (idealCodec.enc <$> ideal.init)
      let lR ← OracleComp.replicate (m - j) (realCodec.enc <$> real.init)
      pure (lI, lR)) := by
  let encCoord (k : Fin (m + 1))
      (v : (h : k ≠ ⟨j, hj⟩) →
        (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State) :
      List Bool :=
    if hlt : k.val < j then
      idealCodec.enc (by
        have hne : k ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        simpa only [Game.hybridFamily, ite_eq_left hlt] using v hne)
    else if hgt : j < k.val then
      realCodec.enc (by
        have hne : k ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
        simpa only [Game.hybridFamily, ite_eq_right hlt] using v hne)
    else []
  let splitFn (f : Fin (m + 1) → List Bool) : List (List Bool) × List (List Bool) :=
    (List.ofFn fun i : Fin j => f ⟨i.val, Nat.lt_trans i.isLt hj⟩,
     List.ofFn fun i : Fin (m - j) => f ⟨j + 1 + i.val, by omega⟩)
  have hcomp : encodeHopTable realCodec idealCodec hj ∘ fromHybridState hj =
      splitFn ∘ fun t k => encCoord k (fromHybridState hj t k) := by
    funext t
    refine Prod.ext (List.ext_getElem (by simp [encodeHopTable, splitFn]) fun i hi _ => ?_)
      (List.ext_getElem (by simp [encodeHopTable, splitFn]) fun i hi _ => ?_)
    · simp only [encodeHopTable, splitFn, Function.comp_apply, List.getElem_ofFn, encCoord]
      have hlt : i < j := by simpa [encodeHopTable] using hi
      simp only [dite_eq_left hlt]
    · simp only [encodeHopTable, splitFn, Function.comp_apply, List.getElem_ofFn, encCoord]
      have h1 : ¬ j + 1 + i < j := by omega
      have h2 : j < j + 1 + i := by omega
      simp only [dite_eq_right h1, dite_eq_left h2]
  rw [hcomp, ← PMF.map_comp]
  have hpi :
      ((SSP.hybridReduction ⟨j, hj⟩ fun i =>
        Game.hybridFamily (fun _ => real) (fun _ => ideal) j i.val).init.eval).map
          (fun t k => encCoord k (fromHybridState hj t k)) =
      ProbComp.eval (OracleComp.pi fun k : Fin (m + 1) =>
        if k.val < j then idealCodec.enc <$> ideal.init
        else if j < k.val then realCodec.enc <$> real.init else pure []) := by
    dsimp only [SSP.hybridReduction, SSP.prodOfDep, SSP.hybridReductionDep, fromHybridState]
    rw [← ProbComp.eval_pi_map (β := fun _ => List Bool) _ encCoord]
    refine ProbComp.eval_pi_congr fun k => ?_
    have hbranch : ∀ {M : Machine OracleSpec.empty E}
        (codec : WordCodec M.State) (hne : k ≠ ⟨j, hj⟩)
        (hM : Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k = M),
        (∀ s, encCoord k (fun _ => s) = codec.enc (cast (congrArg Machine.State hM) s)) →
        ProbComp.eval (encCoord k <$> if h : k = ⟨j, hj⟩ then pure (fun h' => (h' h).elim)
          else (fun s _ => s) <$>
            (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).init) =
          ProbComp.eval (codec.enc <$> M.init) := by
      intro M codec hne hM henc
      rw [dite_eq_right hne]
      simp only [ProbComp.eval_map, PMF.map_comp]
      have hmap_eq : ∀ {M₁ M₂ : Machine OracleSpec.empty E} (h : M₁ = M₂)
          (f : M₁.State → List Bool) (g : M₂.State → List Bool),
          (∀ s, f s = g (cast (congrArg Machine.State h) s)) →
            M₁.init.eval.map f = M₂.init.eval.map g := by
        rintro M₁ _ rfl f g hfg
        exact congrArg (fun fn => M₁.init.eval.map fn) (funext hfg)
      exact hmap_eq hM _ _ henc
    by_cases hlt : k.val < j
    · rw [ite_eq_left hlt]
      refine hbranch idealCodec (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
        (by rw [Game.hybridFamily, ite_eq_left hlt]) fun s => ?_
      dsimp only [encCoord]
      rw [dite_eq_left hlt]
      congr 1
    · by_cases hgt : j < k.val
      · rw [ite_eq_right hlt, ite_eq_left hgt]
        refine hbranch realCodec (fun h => Nat.ne_of_gt hgt (congrArg Fin.val h))
          (by rw [Game.hybridFamily, ite_eq_right hlt]) fun s => ?_
        dsimp only [encCoord]
        rw [dite_eq_right hlt, dite_eq_left hgt]
        congr 1
      · have heq : k = ⟨j, hj⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt))
        rw [dite_eq_left heq, ite_eq_right hlt, ite_eq_right hgt, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.pure_map]
        dsimp only [encCoord]
        rw [dite_eq_right hlt, dite_eq_right hgt]
        rfl
  rw [hpi]
  exact eval_pi_hopSplit (idealCodec.enc <$> ideal.init) (realCodec.enc <$> real.init) [] hj

private theorem encodeHopTable_update_lt {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E}
    (realCodec : WordCodec real.State) (idealCodec : WordCodec ideal.State)
    {m j : ℕ} (hj : j < m + 1)
    (table : (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State)
    (slot : Fin (m + 1)) (hlt : slot.val < j)
    (hM : Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j slot = ideal)
    (st' : ideal.State) :
    encodeHopTable realCodec idealCodec hj
      (Function.update table slot fun _ => cast (congrArg Machine.State hM.symm) st') =
      ((encodeHopTable realCodec idealCodec hj table).1.set slot.val (idealCodec.enc st'),
       (encodeHopTable realCodec idealCodec hj table).2) := by
  refine Prod.ext (List.ext_getElem (by simp [encodeHopTable]) fun i hi _ => ?_)
    (List.ext_getElem (by simp [encodeHopTable]) fun i hi _ => ?_)
  · have hi' : i < j := by simpa [encodeHopTable] using hi
    simp only [encodeHopTable, List.getElem_ofFn, List.getElem_set]
    by_cases his : slot.val = i
    · rw [ite_eq_left his]
      rcases slot with ⟨sv, hsv⟩
      dsimp only at his hlt
      subst his
      simp only [Function.update_self, eq_mp_eq_cast, cast_cast, cast_eq]
    · have hfne : (⟨i, by omega⟩ : Fin (m + 1)) ≠ slot := fun h => his (congrArg Fin.val h).symm
      rw [ite_eq_right his, Function.update_of_ne hfne]
  · have hi' : i < m - j := by simpa [encodeHopTable] using hi
    simp only [encodeHopTable, List.getElem_ofFn]
    have hfne : (⟨j + 1 + i, by omega⟩ : Fin (m + 1)) ≠ slot := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hfne]

private theorem encodeHopTable_update_gt {ιE : Type} {E : ιE → Type}
    {real ideal : Machine OracleSpec.empty E}
    (realCodec : WordCodec real.State) (idealCodec : WordCodec ideal.State)
    {m j : ℕ} (hj : j < m + 1)
    (table : (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State)
    (slot : Fin (m + 1)) (hgt : j < slot.val)
    (hM : Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j slot = real)
    (st' : real.State) :
    encodeHopTable realCodec idealCodec hj
      (Function.update table slot fun _ => cast (congrArg Machine.State hM.symm) st') =
      ((encodeHopTable realCodec idealCodec hj table).1,
       (encodeHopTable realCodec idealCodec hj table).2.set
         (slot.val - j - 1) (realCodec.enc st')) := by
  refine Prod.ext (List.ext_getElem (by simp [encodeHopTable]) fun i hi _ => ?_)
    (List.ext_getElem (by simp [encodeHopTable]) fun i hi _ => ?_)
  · have hi' : i < j := by simpa [encodeHopTable] using hi
    simp only [encodeHopTable, List.getElem_ofFn]
    have hfne : (⟨i, by omega⟩ : Fin (m + 1)) ≠ slot := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hfne]
  · have hi' : i < m - j := by simpa [encodeHopTable] using hi
    simp only [encodeHopTable, List.getElem_ofFn, List.getElem_set]
    by_cases his : slot.val - j - 1 = i
    · rw [ite_eq_left his]
      rcases slot with ⟨sv, hsv⟩
      dsimp only at his hgt
      have hsv_eq : sv = j + 1 + i := by omega
      subst hsv_eq
      simp only [Function.update_self, eq_mp_eq_cast, cast_cast, cast_eq]
    · have hfne : (⟨j + 1 + i, by omega⟩ : Fin (m + 1)) ≠ slot := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right his, Function.update_of_ne hfne]

private theorem runWith_wordHandle_empty_eq_closeEval {ιE : Type} {E : ιE → Type}
    {iE : WordInterface E} {M : SSP.Package OracleSpec.empty E}
    (cert : PPTCertificate (n := 0) (fun κ _ => M κ) WordInterface.empty iE)
    (κ : ℕ) (q : ιE) (s : (M κ).State) :
    ProbComp.eval
      ((wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE cert.codec
        ⟨κ, 0, ∅⟩ (iE.channel q, iE.request q) ((cert.codec κ ∅).enc s)).run (fun _ => pure [])) =
    (Machine.closeEval (((M κ).handle q).run s)).map
      fun res => (iE.reply q res.1, (cert.codec κ ∅).enc res.2) := by
  dsimp only [wordHandle]
  generalize hq : iE.decodeQuery (iE.channel q) (iE.request q) = q'
  obtain rfl := hq.symm.trans (iE.decodeQuery_request q)
  rw [(cert.codec κ ∅).decode_enc, ProbOracleComp.run_map, ProbComp.eval_map]
  refine congrArg (PMF.map _) (congrArg ProbComp.eval ?_)
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  exact congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O) _)
    (funext fun q => q.elim)

private def asAllocState {SID : Type} [DecidableEq SID] (m : ℕ) {ιE : Type} (E : ιE → Type)
    (seen : List SID) : (SSP.allocMachine SID m E).State :=
  seen

private theorem allocMachine_link {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {α : Type}
    (prog : ProbOracleComp (SSP.dynSessionSpec SID E) α) :
    (SSP.allocMachine SID m E).link prog =
      Prod.fst <$> (SSP.allocMachine SID m E).runFrom prog (asAllocState m E []) := by
  have hinit : (SSP.allocMachine SID m E).init = pure (asAllocState m E []) := rfl
  dsimp only [Machine.link]
  rw [hinit, ProbOracleComp.sample_pure, pure_bind]

private theorem allocMachine_runFrom_pure {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {α : Type} (a : α) (seen : List SID) :
    (SSP.allocMachine SID m E).runFrom (pure a) (asAllocState m E seen) =
      pure (a, asAllocState m E seen) :=
  Machine.runFrom_pure (SSP.allocMachine SID m E) a (asAllocState m E seen)

private theorem allocMachine_runFrom_sample_bind {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {α β : Type} (p : ProbComp α)
    (cont : α → ProbOracleComp (SSP.dynSessionSpec SID E) β) (seen : List SID) :
    (SSP.allocMachine SID m E).runFrom (ProbOracleComp.sample p >>= cont) (asAllocState m E seen) =
      ProbOracleComp.sample p >>= fun a =>
        (SSP.allocMachine SID m E).runFrom (cont a) (asAllocState m E seen) := by
  rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]

private theorem allocMachine_runFrom_query_bind {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {α : Type} (sid : SID) (eq : ιE)
    (cont : E eq → ProbOracleComp (SSP.dynSessionSpec SID E) α) (seen : List SID) :
    (SSP.allocMachine SID m E).runFrom (ProbOracleComp.query (sid, eq) >>= cont)
        (asAllocState m E seen) =
      ProbOracleComp.query (spec := SSP.sessionSpec (m + 1) E)
          ((SSP.allocSlot m seen sid).1, eq) >>=
        fun r => (SSP.allocMachine SID m E).runFrom (cont r)
          (asAllocState m E (SSP.allocSlot m seen sid).2) := by
  rw [Machine.runFrom_bind, Machine.runFrom_query]
  dsimp only [SSP.allocMachine, StateT.run, asAllocState]
  cases hsp : SSP.allocSlot m seen sid
  simp only [bind_assoc, pure_bind]

private theorem map_sample_closeProgram_of_eq {ιE : Type} {E : ιE → Type}
    {ιF : Type} {F : ιF → Type}
    {M₁ M₂ : Machine OracleSpec.empty E} (h : M₁ = M₂) (q : ιE) (s : M₁.State)
    {β : Type} (f : E q × M₁.State → β) (g : E q × M₂.State → β)
    (hfg : ∀ x, f x = g (x.1, cast (congrArg Machine.State h) x.2)) :
    f <$> ProbOracleComp.sample (spec := F) (Machine.closeProgram ((M₁.handle q).run s)) =
      g <$> ProbOracleComp.sample (spec := F)
        (Machine.closeProgram ((M₂.handle q).run (cast (congrArg Machine.State h) s))) := by
  cases h
  exact congrArg (· <$> _) (funext hfg)

private theorem hybridReduction_handle_ne {ιE : Type} {E : ιE → Type}
    {real ideal M : Machine OracleSpec.empty E} {m j : ℕ} (hj : j < m + 1)
    (table : (k : Fin (m + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j k).State)
    (slot : Fin (m + 1)) (hne : slot ≠ ⟨j, hj⟩) (eq : ιE)
    (hM : Game.hybridFamily (fun _ : Fin (m + 1) => real) (fun _ => ideal) j slot = M) :
    ((SSP.hybridReduction ⟨j, hj⟩ fun i =>
        Game.hybridFamily (fun _ => real) (fun _ => ideal) j i.val).handle (slot, eq)).run
        (asHybridState hj table) =
      (fun x : E eq × M.State =>
          (x.1, asHybridState hj (Function.update table slot
            fun _ => cast (congrArg Machine.State hM.symm) x.2))) <$>
        ProbOracleComp.sample (Machine.closeProgram ((M.handle eq).run
          (cast (congrArg Machine.State hM) (table slot hne)))) := by
  dsimp only [SSP.hybridReduction, SSP.prodOfDep, SSP.hybridReductionDep, StateT.run, asHybridState]
  rw [dite_eq_right hne]
  refine map_sample_closeProgram_of_eq hM eq (table slot hne) _ _ fun x => ?_
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases hk : k = slot
  · subst hk; simp only [Function.update_self]; funext _
    simp only [cast_cast, cast_eq]
  · simp only [Function.update_of_ne hk]

private theorem runWith_dynHop_simStep {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal M : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (mCert : PPTCertificate (n := 0) (fun κ _ => M κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (e : EnvParam) (L : ℕ)
    (hfitM : ∀ q s x, x ∈ (Machine.closeEval (((M e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ L)
    {j : ℕ} (hj : j < b e.secParam + 1) (lI₀ lR₀ : List (List Bool))
    {Ext α : Type} (o : iE.Channel × List Bool → StateT Ext PMF (List Bool))
    (eq : ιE) (cont : E eq → ProbOracleComp (SSP.dynSessionSpec SID E) α)
    (seen' : List SID) (slot : Fin (b e.secParam + 1)) (hne : slot ≠ ⟨j, hj⟩)
    (hM : Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
      (fun _ => ideal e.secParam) j slot = M e.secParam)
    (table : (k : Fin (b e.secParam + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
        (fun _ => ideal e.secParam) j k).State)
    (ext : Ext) (stW : List Bool) (updTable : List Bool → List (List Bool) × List (List Bool))
    (hget : stW = (mCert.codec e.secParam ∅).enc
      (cast (congrArg Machine.State hM) (table slot hne)))
    (hupd : ∀ st' : (M e.secParam).State,
      updTable ((mCert.codec e.secParam ∅).enc st') =
        encodeHopTable (realCert.codec e.secParam ∅) (idealCert.codec e.secParam ∅) hj
          (Function.update table slot fun _ => cast (congrArg Machine.State hM.symm) st'))
    (ih : ∀ r seen''
        (table' : (k : Fin (b e.secParam + 1)) → k ≠ ⟨j, hj⟩ →
          (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
            (fun _ => ideal e.secParam) j k).State) ext',
      ProbOracleComp.runWith o
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (dynHopWordHandler dSID realCert idealCert b (e, (j, (lI₀, lR₀)))))
          (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L (cont r))).run
          (seen'', encodeHopTable (realCert.codec e.secParam ∅)
            (idealCert.codec e.secParam ∅) hj table')) ext' =
      ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iE e.replyBound
          (Prod.fst <$> (SSP.hybridReduction ⟨j, hj⟩ fun i =>
            Game.hybridFamily (fun _ => real e.secParam)
              (fun _ => ideal e.secParam) j i.val).runFrom
            (Prod.fst <$> (SSP.allocMachine SID (b e.secParam) E).runFrom (cont r)
              (asAllocState (b e.secParam) E seen'')) (asHybridState hj table')))
        ext') :
    (ProbOracleComp.runWith o
      ((fun out : List Bool × List Bool => (out.1, (seen', updTable out.2))) <$>
        ProbOracleComp.sample
          ((wordHandle (n := 0) (fun κ _ => M κ) WordInterface.empty iE mCert.codec
            ⟨e.secParam, 0, ∅⟩ (iE.channel eq, iE.request eq) stW).run
            (fun _ => pure []))) ext).bind
      (fun x => ProbOracleComp.runWith o
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (dynHopWordHandler dSID realCert idealCert b (e, (j, (lI₀, lR₀)))))
          (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L
            (cont (iE.decodeReply eq (List.take L x.1.1))))).run x.1.2) x.2) =
    ProbOracleComp.runWith o
      (ProbOracleComp.lowerWith iE e.replyBound
        (Prod.fst <$>
          (((SSP.hybridReduction ⟨j, hj⟩ fun i =>
            Game.hybridFamily (fun _ => real e.secParam)
              (fun _ => ideal e.secParam) j i.val).handle (slot, eq)).run
            (asHybridState hj table) >>= fun x =>
              (SSP.hybridReduction ⟨j, hj⟩ fun i =>
                Game.hybridFamily (fun _ => real e.secParam)
                  (fun _ => ideal e.secParam) j i.val).runFrom
                (Prod.fst <$> (SSP.allocMachine SID (b e.secParam) E).runFrom (cont x.1)
                  (asAllocState (b e.secParam) E seen')) x.2))) ext := by
  rw [hget, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    runWith_wordHandle_empty_eq_closeEval mCert e.secParam eq _,
    hybridReduction_handle_ne hj table slot hne eq hM, bind_map_left, map_bind,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
  simp only [PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  dsimp only [Function.comp_apply, Prod.map]
  rw [List.take_of_length_le (hfitM eq _ x hx), iE.decodeReply_reply, hupd x.2]
  exact ih x.1 seen' _ ext

private theorem runWith_dynHop_query_step {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (e : EnvParam) (L : ℕ)
    (hfitReal : ∀ q s x, x ∈ (Machine.closeEval (((real e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ L)
    (hfitIdeal : ∀ q s x, x ∈ (Machine.closeEval (((ideal e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ L)
    (hfitExt : ∀ q w, (iE.reply q (iE.decodeReply q (List.take e.replyBound w))).length ≤ L)
    {j : ℕ} (hj : j < b e.secParam + 1) (lI₀ lR₀ : List (List Bool))
    {Ext α : Type} (o : iE.Channel × List Bool → StateT Ext PMF (List Bool))
    (sid : SID) (eq : ιE) (cont : E eq → ProbOracleComp (SSP.dynSessionSpec SID E) α)
    (seen : List SID)
    (table : (k : Fin (b e.secParam + 1)) → k ≠ ⟨j, hj⟩ →
      (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
        (fun _ => ideal e.secParam) j k).State)
    (ext : Ext)
    (ih : ∀ r seen'
        (table' : (k : Fin (b e.secParam + 1)) → k ≠ ⟨j, hj⟩ →
          (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
            (fun _ => ideal e.secParam) j k).State) ext',
      ProbOracleComp.runWith o
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (dynHopWordHandler dSID realCert idealCert b (e, (j, (lI₀, lR₀)))))
          (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L (cont r))).run
          (seen', encodeHopTable (realCert.codec e.secParam ∅)
            (idealCert.codec e.secParam ∅) hj table')) ext' =
      ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iE e.replyBound
          (Prod.fst <$> (SSP.hybridReduction ⟨j, hj⟩ fun i =>
            Game.hybridFamily (fun _ => real e.secParam)
              (fun _ => ideal e.secParam) j i.val).runFrom
            (Prod.fst <$> (SSP.allocMachine SID (b e.secParam) E).runFrom (cont r)
              (asAllocState (b e.secParam) E seen')) (asHybridState hj table')))
        ext') :
    ProbOracleComp.runWith o
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (dynHopWordHandler dSID realCert idealCert b (e, (j, (lI₀, lR₀)))))
        (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L
          (ProbOracleComp.query (sid, eq) >>= cont))).run
        (seen, encodeHopTable (realCert.codec e.secParam ∅)
          (idealCert.codec e.secParam ∅) hj table)) ext =
    ProbOracleComp.runWith o
      (ProbOracleComp.lowerWith iE e.replyBound
        (Prod.fst <$> (SSP.hybridReduction ⟨j, hj⟩ fun i =>
          Game.hybridFamily (fun _ => real e.secParam) (fun _ => ideal e.secParam) j i.val).runFrom
          (Prod.fst <$> (SSP.allocMachine SID (b e.secParam) E).runFrom
            (ProbOracleComp.query (sid, eq) >>= cont) (asAllocState (b e.secParam) E seen))
          (asHybridState hj table))) ext := by
  let Mhyb := SSP.hybridReduction ⟨j, hj⟩ fun i =>
    Game.hybridFamily (fun _ => real e.secParam) (fun _ => ideal e.secParam) j i.val
  have hlow : ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L
      (ProbOracleComp.query (sid, eq) >>= cont) =
      (ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel eq, (WordInterface.dynSession dSID iE).request (sid, eq)) >>= fun w =>
        ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L
          (cont (iE.decodeReply eq (List.take L w)))) := by
    rw [ProbOracleComp.lowerWith_bind]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      bind_map_left]
  rw [hlow]
  simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query, StateT.run_bind, map_bind,
    ProbOracleComp.runWith_bind]
  have halloc := allocSlotNat_eq_allocSlot (b e.secParam) seen sid
  have hrhs_step := allocMachine_runFrom_query_bind (b e.secParam) E sid eq cont seen
  cases hsp : SSP.allocSlot (b e.secParam) seen sid with
  | mk slot seen' =>
    rw [hsp] at halloc hrhs_step
    have hLHS_dec :
        dSID.decode (undelimit ((WordInterface.dynSession dSID iE).request (sid, eq))) = sid ∧
        dropDelimited ((WordInterface.dynSession dSID iE).request (sid, eq)) = iE.request eq :=
      ⟨by simp [encProd_apply, undelimit_delimit_append, dSID.decode_enc],
        by simp [encProd_apply, dropDelimited_delimit_append]⟩
    let encT := encodeHopTable (realCert.codec e.secParam ∅) (idealCert.codec e.secParam ∅) hj table
    have hget_cast : ∀ {M : Machine OracleSpec.empty E} (codec : WordCodec M.State)
        (hne : slot ≠ ⟨j, hj⟩)
        (hM : Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
          (fun _ => ideal e.secParam) j slot = M)
        (k : Fin (b e.secParam + 1)) (hk : k ≠ ⟨j, hj⟩)
        (he : (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
          (fun _ => ideal e.secParam) j k).State = M.State),
        k = slot →
        codec.enc (cast he (table k hk)) =
          codec.enc (cast (congrArg Machine.State hM) (table slot hne)) := by
      rintro _ _ _ _ _ _ _ rfl
      rfl
    dsimp only [StateT.run, dynHopWordHandler]
    rw [hLHS_dec.1, hLHS_dec.2, halloc.1, halloc.2, hrhs_step, map_bind, Machine.runFrom_bind,
      Machine.runFrom_query]
    by_cases hlt : slot.val < j
    · have hne : slot ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      have hM : Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
          (fun _ => ideal e.secParam) j slot = ideal e.secParam := by
        rw [Game.hybridFamily, ite_eq_left hlt]
      rw [ite_eq_left hlt]
      refine runWith_dynHop_simStep dSID realCert idealCert idealCert b e L hfitIdeal hj lI₀ lR₀
        o eq cont seen' slot hne hM table ext _ (fun u => (encT.1.set slot.val u, encT.2)) ?_
        (fun st' => (encodeHopTable_update_lt _ _ hj table slot hlt hM st').symm) ih
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [encodeHopTable, List.length_ofFn]; exact hlt)]
      simp only [Option.getD_some, encodeHopTable, List.getElem_ofFn, eq_mp_eq_cast]
    · by_cases heq : slot.val = j
      · have hfeq : slot = ⟨j, hj⟩ := Fin.ext heq
        rw [ite_eq_right hlt, ite_eq_left heq]
        have hMhyb_h : (Mhyb.handle (slot, eq)).run (asHybridState hj table) =
            (fun a => (a, asHybridState hj table)) <$> ProbOracleComp.query (spec := E) eq := by
          subst hfeq
          dsimp only [Mhyb, SSP.hybridReduction, SSP.prodOfDep, SSP.hybridReductionDep, StateT.run,
            asHybridState]
          rw [dite_eq_left rfl]
        rw [hMhyb_h, bind_map_left, map_bind, ProbOracleComp.lowerWith_bind, iE.decodeQuery_request]
        have hlowQ : ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query eq) =
            (fun w => iE.decodeReply eq (List.take e.replyBound w)) <$>
              ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
                (iE.channel eq, iE.request eq) := rfl
        rw [hlowQ, bind_map_left, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
        simp only [PMF.bind_map]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨w, ext'⟩ _ => ?_
        dsimp only [Function.comp_apply, Prod.map]
        rw [List.take_of_length_le (hfitExt eq w), iE.decodeReply_reply]
        exact ih (iE.decodeReply eq (List.take e.replyBound w)) seen' table ext'
      · have hgt : j < slot.val := by omega
        have hne : slot ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
        have hM : Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
            (fun _ => ideal e.secParam) j slot = real e.secParam := by
          rw [Game.hybridFamily, ite_eq_right hlt]
        rw [ite_eq_right hlt, ite_eq_right heq]
        refine runWith_dynHop_simStep dSID realCert idealCert realCert b e L hfitReal hj lI₀ lR₀
          o eq cont seen' slot hne hM table ext _
          (fun u => (encT.1, encT.2.set (slot.val - j - 1) u)) ?_
          (fun st' => (encodeHopTable_update_gt _ _ hj table slot hgt hM st').symm) ih
        have hidx_lt : slot.val - j - 1 < b e.secParam - j := by omega
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [encodeHopTable, List.length_ofFn]; exact hidx_lt)]
        simp only [Option.getD_some, encodeHopTable, List.getElem_ofFn, eq_mp_eq_cast]
        exact hget_cast (realCert.codec e.secParam ∅) hne hM _ _ _
          (Fin.ext (show j + 1 + (slot.val - j - 1) = slot.val by omega))

private theorem runWith_dynHopWordHandler_eq {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (e : EnvParam) (L : ℕ)
    (hfitReal : ∀ q s x, x ∈ (Machine.closeEval (((real e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ L)
    (hfitIdeal : ∀ q s x, x ∈ (Machine.closeEval (((ideal e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ L)
    (hfitExt : ∀ q w, (iE.reply q (iE.decodeReply q (List.take e.replyBound w))).length ≤ L)
    {j : ℕ} (hj : j < b e.secParam + 1) (lI₀ lR₀ : List (List Bool))
    {Ext α : Type} (o : iE.Channel × List Bool → StateT Ext PMF (List Bool))
    (prog : ProbOracleComp (SSP.dynSessionSpec SID E) α) :
    ∀ (seen : List SID)
      (table : (k : Fin (b e.secParam + 1)) → k ≠ ⟨j, hj⟩ →
        (Game.hybridFamily (fun _ : Fin (b e.secParam + 1) => real e.secParam)
          (fun _ => ideal e.secParam) j k).State)
      (ext : Ext),
      ProbOracleComp.runWith o
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (dynHopWordHandler dSID realCert idealCert b (e, (j, (lI₀, lR₀)))))
          (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) L prog)).run
          (seen, encodeHopTable (realCert.codec e.secParam ∅)
            (idealCert.codec e.secParam ∅) hj table)) ext =
      ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iE e.replyBound
          (Prod.fst <$> (SSP.hybridReduction ⟨j, hj⟩ fun i =>
            Game.hybridFamily (fun _ => real e.secParam)
              (fun _ => ideal e.secParam) j i.val).runFrom
            (Prod.fst <$> (SSP.allocMachine SID (b e.secParam) E).runFrom prog
              (asAllocState (b e.secParam) E seen)) (asHybridState hj table))) ext := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro seen table ext
    rw [allocMachine_runFrom_pure, map_pure, Machine.runFrom_pure]
    simp only [ProbOracleComp.lowerWith_pure, OracleComp.interpret_pure, StateT.run_pure, map_pure,
      ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    intro seen table ext
    rcases q with k | ⟨sid, eq⟩
    · have hk : PFunctor.FreeM.bind (OracleComp.query (Sum.inl k : ℕ ⊕ (SID × ιE))) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, allocMachine_runFrom_sample_bind]
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
        OracleComp.interpret_bind, ProbOracleComp.interpret_sample, ProbComp.unifFin,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_lift, map_bind, bind_map_left,
        Machine.runFrom_bind, Machine.runFrom_sample, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
      exact congrArg (PMF.bind _) (funext fun a => ih a seen table ext)
    · have hq : PFunctor.FreeM.bind (OracleComp.query (Sum.inr (sid, eq) : ℕ ⊕ (SID × ιE))) cont =
          (ProbOracleComp.query (sid, eq) >>= cont) := rfl
      rw [hq]
      exact runWith_dynHop_query_step dSID realCert idealCert b e L hfitReal hfitIdeal hfitExt
        hj lI₀ lR₀ o sid eq cont seen table ext ih

private theorem exists_replyCap_of_real_ideal {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (hrealR : real.IsReplyBounded WordInterface.empty iE)
    (hidealR : ideal.IsReplyBounded WordInterface.empty iE) :
    ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
      (∀ e q s (x : E q × (real e.secParam).State),
        x ∈ (Machine.closeEval (((real e.secParam).handle q).run s)).support →
        (iE.reply q x.1).length ≤ cap e) ∧
      (∀ e q s (x : E q × (ideal e.secParam).State),
        x ∈ (Machine.closeEval (((ideal e.secParam).handle q).run s)).support →
        (iE.reply q x.1).length ≤ cap e) ∧
      (∀ e q w, (iE.reply q (iE.decodeReply q (List.take e.replyBound w))).length ≤ cap e) := by
  obtain ⟨bR, hbR, hleR⟩ := hrealR
  obtain ⟨bI, hbI, hleI⟩ := hidealR
  obtain ⟨bExt, hbExt, hleExt⟩ := iE.exists_polyBounded_reply_take (n := 0)
  obtain ⟨cR, dR, hR⟩ := hbR.exists_le
  obtain ⟨cI, dI, hI⟩ := hbI.exists_le
  obtain ⟨cE, dE, hE⟩ := hbExt.exists_le
  let cap (e : EnvParam) : ℕ :=
    cR * ((encPPTParam 0 ⟨e.secParam, 0, ∅⟩).length + 1) ^ dR +
      cI * ((encPPTParam 0 ⟨e.secParam, 0, ∅⟩).length + 1) ^ dI +
      cE * ((encPPTParam 0 ⟨e.secParam, e.replyBound, ∅⟩).length + 1) ^ dE
  have hcap : ComputableInPolyTime cap encEnvParam encUnary := by
    have h0 : ComputableInPolyTime (fun e : EnvParam => (⟨e.secParam, 0, ∅⟩ : PPTParam 0))
        encEnvParam (encPPTParam 0) := by realize_ppt
    have h1 : ComputableInPolyTime
        (fun e : EnvParam => (⟨e.secParam, e.replyBound, ∅⟩ : PPTParam 0))
        encEnvParam (encPPTParam 0) := by realize_ppt
    have hl0 := (ComputableInPolyTime.encoding_length (encPPTParam 0)).comp h0
    have hl1 := (ComputableInPolyTime.encoding_length (encPPTParam 0)).comp h1
    dsimp only [cap]; realize_ppt
  refine ⟨cap, hcap, fun e q s x hx => ?_, fun e q s x hx => ?_, fun e q w => ?_⟩
  · have h1 := hleR ⟨e.secParam, 0, ∅⟩ q s x
      (SSP.mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hx)
    have h2 := hR ⟨e.secParam, 0, ∅⟩
    dsimp only [cap] at *; omega
  · have h1 := hleI ⟨e.secParam, 0, ∅⟩ q s x
      (SSP.mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hx)
    have h2 := hI ⟨e.secParam, 0, ∅⟩
    dsimp only [cap] at *; omega
  · have h1 := hleExt ⟨e.secParam, e.replyBound, ∅⟩ q w
    have h2 := hE ⟨e.secParam, e.replyBound, ∅⟩
    dsimp only [cap] at *; omega

private noncomputable def dynHopWordRun {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (A : SSP.Distinguisher (SSP.dynSessionSpec SID E))
    (b : ℕ → ℕ) (cap : EnvParam → ℕ) (x : DynHopCaller) :
    FunctionOracleComp iE.Channel Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (dynHopWordHandler dSID realCert idealCert b x))
    (ProbOracleComp.lowerWith (WordInterface.dynSession dSID iE) (cap x.1)
      (A x.1.secParam x.1.aux))).run
    ([], (x.2.2.1.map fun u => (idealCert.codec x.1.secParam ∅).enc
            ((idealCert.codec x.1.secParam ∅).decode u),
          x.2.2.2.map fun u => (realCert.codec x.1.secParam ∅).enc
            ((realCert.codec x.1.secParam ∅).decode u)))

private theorem isOraclePPTOn_dynHopWordRun {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    {A : SSP.Distinguisher (SSP.dynSessionSpec SID E)}
    (hA : A.IsPPT (WordInterface.dynSession dSID iE))
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary)
    {cap : EnvParam → ℕ} (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := iE.Channel) encDynHopCaller encBool
      (dynHopWordRun dSID realCert idealCert A b cap) := by
  have hP0 : ComputableInPolyTime
      (fun p : DynHopCaller × List Bool => ((⟨p.1.1.secParam, 0, ∅⟩ : PPTParam 0), p.2))
      (encProd encDynHopCaller encBits) (encProd (encPPTParam 0) encBits) := by
    unfold encDynHopCaller
    realize_ppt
  have hinitFn : ComputableInPolyTime
      (fun x : DynHopCaller =>
        (([] : List SID),
          (x.2.2.1.map fun u => (idealCert.codec x.1.secParam ∅).enc
              ((idealCert.codec x.1.secParam ∅).decode u),
           x.2.2.2.map fun u => (realCert.codec x.1.secParam ∅).enc
              ((realCert.codec x.1.secParam ∅).decode u))))
      encDynHopCaller (encDynHopState encSID) := by
    have hL1 : ComputableInPolyTime (fun x : DynHopCaller => x.2.2.1)
        encDynHopCaller (encList encBits) := by
      unfold encDynHopCaller
      realize_ppt
    have hL2 : ComputableInPolyTime (fun x : DynHopCaller => x.2.2.2)
        encDynHopCaller (encList encBits) := by
      unfold encDynHopCaller
      realize_ppt
    exact (ComputableInPolyTime.const []).prod
      ((ComputableInPolyTime.mapWithInput hL1 (idealCert.normalize.comp hP0)).prod
        (ComputableInPolyTime.mapWithInput hL2 (realCert.normalize.comp hP0)))
  have hprep : ComputableInPolyTime
      (fun x : DynHopCaller => (⟨x.1.secParam, cap x.1, x.1.aux⟩ : EnvParam))
      encDynHopCaller encEnvParam := by
    unfold encDynHopCaller
    realize_ppt
  let g (x : DynHopCaller) (w : List Bool) : ℕ :=
    4 * (encSID (dSID.decode (undelimit w))).length + 2 +
      4 * idealCert.growth ⟨x.1.secParam, 0, ∅⟩ (dropDelimited w) +
      2 * realCert.growth ⟨x.1.secParam, 0, ∅⟩ (dropDelimited w)
  have hgrowth : Turing.MultiTapeTM.PolyBounded
      (fun pair : DynHopCaller × List Bool => (encProd encDynHopCaller encBits pair).length)
      (fun pair => g pair.1 pair.2) := by
    have hsidP : ComputableInPolyTime
        (fun pair : DynHopCaller × List Bool => encSID (dSID.decode (undelimit pair.2)))
        (encProd encDynHopCaller encBits) encBits := by
      have := dSID.computableInPolyTime.encoding_comp
      unfold encDynHopCaller
      realize_ppt
    have hargP : ComputableInPolyTime
        (fun pair : DynHopCaller × List Bool =>
          ((⟨pair.1.1.secParam, 0, ∅⟩ : PPTParam 0), dropDelimited pair.2))
        (encProd encDynHopCaller encBits) (encProd (encPPTParam 0) encBits) := by
      unfold encDynHopCaller
      realize_ppt
    have hsidB := hsidP.polyBounded_length
    have hIG := idealCert.growth_poly.comp hargP.polyBounded_length
    have hRG := realCert.growth_poly.comp hargP.polyBounded_length
    dsimp only [g]
    growth_poly [hsidB, hIG, hRG]
  exact (hA.run_interpret_preprocess_open_of_bounded_growth
      (operationEncoding := encFinite iE.Channel) (stateEncoding := encDynHopState encSID)
      (growth := g)
      hprep (isOraclePPTOn_dynHopWordHandler dSID realCert idealCert hb) hinitFn
      (fun x st =>
        (∀ u ∈ st.2.1, u ∈ Set.range (idealCert.codec x.1.secParam ∅).enc) ∧
        (∀ u ∈ st.2.2, u ∈ Set.range (realCert.codec x.1.secParam ∅).enc))
      (fun x =>
        ⟨fun u hu => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
          exact ⟨_, rfl⟩,
         fun u hu => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
          exact ⟨_, rfl⟩⟩)
      hgrowth
      (fun x req st hinv res hres =>
        preserve_dynHopWordHandler dSID realCert idealCert b x req st hinv res hres)).map
      (ComputableInPolyTime.fst encBool (encDynHopState encSID))

private noncomputable def dynHopSamplePair {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (b : ℕ → ℕ) (ej : EnvParam × ℕ) : ProbComp (List (List Bool) × List (List Bool)) := do
  let lI ← OracleComp.replicate ej.2
    ((idealCert.codec ej.1.secParam ∅).enc <$> (ideal ej.1.secParam).init)
  let lR ← OracleComp.replicate (b ej.1.secParam - ej.2)
    ((realCert.codec ej.1.secParam ∅).enc <$> (real ej.1.secParam).init)
  pure (lI, lR)

private theorem isPPTOn_dynHopSamplePair {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary) :
    IsPPTOn (encProd encEnvParam encUnary) (encProd (encList encBits) (encList encBits))
      (dynHopSamplePair realCert idealCert b) := by
  have hP0 : ComputableInPolyTime (fun ej : EnvParam × ℕ => (⟨ej.1.secParam, 0, ∅⟩ : PPTParam 0))
      (encProd encEnvParam encUnary) (encPPTParam 0) := by realize_ppt
  have hIinit := idealCert.init.preprocess hP0
  have hRinit := realCert.init.preprocess hP0
  have hRrep := (hRinit.replicate (count := fun ej : EnvParam × ℕ => b ej.1.secParam - ej.2)
    (by realize_ppt)).preprocess
      (ComputableInPolyTime.fst (encProd encEnvParam encUnary) (encList encBits))
  have hSecond : IsPPTOn (encProd (encProd encEnvParam encUnary) (encList encBits))
      (encProd (encList encBits) (encList encBits))
      (fun p => do
        let lR ← OracleComp.replicate (b p.1.1.secParam - p.1.2)
          ((realCert.codec p.1.1.secParam ∅).enc <$> (real p.1.1.secParam).init)
        pure (p.2, lR)) :=
    hRrep.bind_with (second := fun p lR => pure (p.2, lR))
      ((by realize_ppt : ComputableInPolyTime
        (fun q : ((EnvParam × ℕ) × List (List Bool)) × List (List Bool) => (q.1.2, q.2))
        (encProd (encProd (encProd encEnvParam encUnary) (encList encBits)) (encList encBits))
        (encProd (encList encBits) (encList encBits))).isPPTOn)
  exact (hIinit.replicate (count := fun ej : EnvParam × ℕ => ej.2) (by realize_ppt)).bind_with
    (second := fun ej lI => do
      let lR ← OracleComp.replicate (b ej.1.secParam - ej.2)
        ((realCert.codec ej.1.secParam ∅).enc <$> (real ej.1.secParam).init)
      pure (lI, lR))
    hSecond

private theorem isOraclePPTOn_dynHopWordProg {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    {A : SSP.Distinguisher (SSP.dynSessionSpec SID E)}
    (hA : A.IsPPT (WordInterface.dynSession dSID iE))
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary)
    {cap : EnvParam → ℕ} (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnary) encBool
      (fun ej : EnvParam × ℕ => do
        let pair ← ProbOracleComp.sample (dynHopSamplePair realCert idealCert b ej)
        dynHopWordRun dSID realCert idealCert A b cap (ej.1, (ej.2, pair))) := by
  have hSub := isOraclePPTOn_dynHopWordRun dSID realCert idealCert hA hb hcap
  have hSamplePair := (isPPTOn_dynHopSamplePair realCert idealCert hb).isOraclePPTOn
    (Operation := iE.Channel)
  have hreassoc : ComputableInPolyTime
      (fun p : (EnvParam × ℕ) × (List (List Bool) × List (List Bool)) => (p.1.1, (p.1.2, p.2)))
      (encProd (encProd encEnvParam encUnary) (encProd (encList encBits) (encList encBits)))
      encDynHopCaller := by
    unfold encDynHopCaller
    realize_ppt
  exact (hSamplePair.keep_input.bind (hSub.preprocess hreassoc)).congr fun ej _ o ext => by
    simp only [bind_map_left]

private theorem runWith_dynUniformHop_congr
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    {real ideal : SSP.Package OracleSpec.empty E}
    (realCert : PPTCertificate (n := 0) (fun κ _ => real κ) WordInterface.empty iE)
    (idealCert : PPTCertificate (n := 0) (fun κ _ => ideal κ) WordInterface.empty iE)
    (A : SSP.Distinguisher (SSP.dynSessionSpec SID E))
    (b : ℕ → ℕ) (cap : EnvParam → ℕ)
    (hfitReal : ∀ e q s (x : E q × (real e.secParam).State),
      x ∈ (Machine.closeEval (((real e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ cap e)
    (hfitIdeal : ∀ e q s (x : E q × (ideal e.secParam).State),
      x ∈ (Machine.closeEval (((ideal e.secParam).handle q).run s)).support →
      (iE.reply q x.1).length ≤ cap e)
    (hfitExt : ∀ e q w, (iE.reply q (iE.decodeReply q (List.take e.replyBound w))).length ≤ cap e)
    (e : EnvParam) {Ext : Type} (o : iE.Channel × List Bool → StateT Ext PMF (List Bool))
    (ext : Ext) :
    ProbOracleComp.runWith o
      (do
        let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (b e.secParam + 1))
        if decide (j < b e.secParam + 1) then
          do
            let pair ← ProbOracleComp.sample (dynHopSamplePair realCert idealCert b (e, j))
            dynHopWordRun dSID realCert idealCert A b cap (e, (j, pair))
        else pure false) ext =
    ProbOracleComp.runWith o
      (ProbOracleComp.lowerWith iE e.replyBound (do
        let j ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (b e.secParam + 1))
        if hj : j < b e.secParam + 1 then
          SSP.hybridDistinguisher (fun _ => real e.secParam) (fun _ => ideal e.secParam)
            ((SSP.allocMachine SID (b e.secParam) E).link (A e.secParam e.aux)) ⟨j, hj⟩
        else pure false)) ext := by
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, decide_eq_true_eq]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  by_cases hj : j < b e.secParam + 1
  · simp only [ite_eq_left hj, dite_eq_left hj, dynHopSamplePair, dynHopWordRun,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_apply]
    rw [← eval_map_encodeHopTable (realCert.codec e.secParam ∅) (idealCert.codec e.secParam ∅) hj,
      PMF.bind_map]
    dsimp only [SSP.hybridDistinguisher]
    rw [allocMachine_link]
    dsimp only [Machine.link]
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun table => ?_)
    dsimp only [Function.comp_apply]
    let encT := encodeHopTable (realCert.codec e.secParam ∅) (idealCert.codec e.secParam ∅) hj
      (fromHybridState hj table)
    have hnormEq :
        (([] : List SID),
          (encT.1.map (fun u => (idealCert.codec e.secParam ∅).enc
              ((idealCert.codec e.secParam ∅).decode u)),
           encT.2.map (fun u => (realCert.codec e.secParam ∅).enc
              ((realCert.codec e.secParam ∅).decode u)))) = ([], encT) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        simp [encT, encodeHopTable, List.map_ofFn, Function.comp_def,
          (idealCert.codec e.secParam ∅).decode_enc, (realCert.codec e.secParam ∅).decode_enc]
    rw [hnormEq]
    exact runWith_dynHopWordHandler_eq dSID realCert idealCert b e (cap e)
      (hfitReal e) (hfitIdeal e) (hfitExt e) hj _ _ o _ [] (fromHybridState hj table) ext
  · simp only [Function.comp_apply, ite_eq_right hj, dite_eq_right hj,
      ProbOracleComp.lowerWith_pure]

/-- Uniform strict-PPT efficiency certificate for `dynUniformHopEnv`: when `b` is unary
polynomial-time, `Z` and `ρ` are strict PPT (with `ρ` reply-bounded), the real subroutine `π` is
strict PPT and reply-bounded, and the simulated ideal subroutine `execMachine φ S · C` is strict
PPT and reply-bounded, `dynUniformHopEnv C ρ π φ S Z b` is `Environment.IsPPT`. -/
theorem Environment.IsPPT.dynUniformHopEnv
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary)
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq₁ : WordPort NQ₁ NR₁}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.dynNet dSID net (WordPort.sum subParty nq₁))))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφS : SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁))) :
    (UC.dynUniformHopEnv C ρ π φ S Z b).IsPPT subParty (WordPort.sum subParty nq₁) := by
  let iE := WordInterface.exec subParty (WordPort.sum subParty nq₁)
  let real : SSP.Package OracleSpec.empty _ := fun κ => corruptRouter C (π κ C)
  let ideal : SSP.Package OracleSpec.empty _ := fun κ => execMachine φ S κ C
  obtain ⟨realCert⟩ := (hπ.corruptRouter hsubParty).toPackage C
  obtain ⟨idealCert⟩ := hφS
  obtain ⟨cap, hcap, hfitReal, hfitIdeal, hfitExt⟩ :=
    exists_replyCap_of_real_ideal (hπR.routeCorrupt.toPackage C) hφSR
  have hAbs := DynHybridProtocol.IsPPT.absorbDynHybrid dSID C hparty hZ hρ hρR
  let hopProg (e : EnvParam) (j : ℕ) : FunctionOracleComp iE.Channel Bool := do
    let pair ← ProbOracleComp.sample (dynHopSamplePair realCert idealCert b (e, j))
    dynHopWordRun dSID realCert idealCert (absorbDynHybrid C ρ Z) b cap (e, (j, pair))
  have hHop : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnary) encBool
      (fun ej => hopProg ej.1 ej.2) :=
    isOraclePPTOn_dynHopWordProg dSID realCert idealCert hAbs hb hcap
  have hcmp : ComputableInPolyTime
      (fun ej : EnvParam × ℕ => decide (ej.2 < b ej.1.secParam + 1))
      (encProd encEnvParam encUnary) encBool := by realize_ppt
  have hCond := (IsOraclePPTOn.cond hcmp hHop
    (ComputableInPolyTime.const false).isOraclePPTOn)
  have hSampleJ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encUnary
      (fun e : EnvParam =>
        ProbOracleComp.sample (ProbComp.sampleDyadicIndex (b e.secParam + 1))) :=
    (isPPTOn_sampleDyadicIndex (by realize_ppt :
      ComputableInPolyTime (fun e : EnvParam => b e.secParam + 1)
        encEnvParam encUnary)).isOraclePPTOn
  exact (hSampleJ.bind_with (second := fun e j =>
      if decide (j < b e.secParam + 1) then hopProg e j else pure false) hCond).congr
    fun e _ o ext =>
      runWith_dynUniformHop_congr dSID realCert idealCert (absorbDynHybrid C ρ Z) b cap
        hfitReal hfitIdeal hfitExt e o ext

end Certificate

/-! ### Computational dynamic-SID multi-session UC composition headline -/

section Composition

/-- **Computational dynamic-SID multi-session UC composition.** If `ρ` and `Z` are polynomially
call-bounded and strict PPT (with `ρ` reply-bounded), the real subroutine `π` and simulated ideal
subroutine `execMachine φ S · C` are strict PPT and reply-bounded, and `π` is computationally
indistinguishable from `(φ, S)` against every strict-PPT single-session environment, then
`composeDyn ρ π` with `dummyAdversary` is computationally indistinguishable from `composeDyn ρ φ`
with `dynHybridSim S` against `Z`. -/
theorem negligible_advantage_composeDyn_of_isPPT
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {z : ℕ → List Bool} {pρ pZ : Polynomial ℕ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq₁ : WordPort NQ₁ NR₁}
    (hρ_q : ρ.PolyBounded pρ) (hZ_q : Z.PolyBounded pZ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.dynNet dSID net (WordPort.sum subParty nq₁))))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφS : SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Negligible (fun κ => advantage π φ (dummyAdversary n _ _) S C D κ (z κ))) :
    Negligible (fun κ =>
      advantage (composeDyn ρ π) (composeDyn ρ φ)
        (dummyAdversary n _ _) (dynHybridSim S) C Z κ (z κ)) := by
  let b : ℕ → ℕ := fun κ => (absorbPoly pZ pρ).eval κ
  have hb : ComputableInPolyTime b encUnary encUnary :=
    ComputableInPolyTime.unary_eval (absorbPoly pZ pρ)
  have hneg := hsingle _ (hZ.dynUniformHopEnv dSID C hb hparty hsubParty hρ hρR hπ hπR hφS hφSR)
  negligible using fun κ =>
    le_of_eq (advantage_composeDyn_eq_dyadicSize_mul ρ π φ S C Z b κ (z κ)
      (absorbDynHybrid_polyBounded C hρ_q hZ_q κ (z κ)))

end Composition

end Cslib.Crypto.Protocols.UC
