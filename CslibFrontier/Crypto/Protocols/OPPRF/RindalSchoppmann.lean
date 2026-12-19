/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic
public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Hybrid
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Field.ZMod -- shake: keep

/-!
# Two-Stage Rindal–Schoppmann VOLE-Based OPPRF: Corrupt-Receiver PROM Security

Proves full joint semi-honest corrupt-receiver (sender privacy) programmable random-oracle (PROM)
security for the two-stage ideal-VOLE oblivious programmable pseudorandom function (OPPRF)
defined in `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic`, motivated by
[RindalSchoppmann2021] and [GarimellaPinkasRosulekTrieuYanai2021]. This is an original
formalization; no correspondence to a numbered theorem of the cited papers is claimed.

The companion modules provide:
* `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic`: protocol definitions,
  explicit NPROM/PROM simulators, error bounds, and marginal corrupt-sender (receiver privacy)
  NPROM security (`rsOpprf_ideal_receiver_marginal_privacy_nprom_bound`, over `[CommRing F]`).
* `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Stage1`: key-matching helpers,
  clean-hybrid cache-list constructors, and Stage-1 lazy-RO evaluation.
* `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Hybrid`: clean hybrid equivalence and
  pure statistical TV output correctness (`rsOpprf_correct_closeTo`, over `[CommRing F]`).

## Scope and limitations

* **Field hypothesis for sender privacy:** Whereas definitions, receiver privacy, and TV output
  correctness hold over any finite `[CommRing F]`, `rsOpprf_ideal_sender_privacy_prom_bound`
  assumes `[Field F]` so that any nonzero `decode P_base kᵢ - hValS_unm i` determines a unique
  `Δ ∈ F` for each unmatched sender key `kᵢ`.
* **Fixed injective inputs, ideal VOLE, and concrete query-bounded security:** Inherits the scope
  documented in `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic` (ideal VOLE
  correlation `voleIdealDist`, fixed injective `(sIn.keys, rIn)`, `qD`-query-bounded
  computationally unbounded distinguishers, concrete non-asymptotic bounds; composition with
  Silent-VOLE / Gilboa Base-VOLE and uniform efficiency are tracked under #13167 and #5293).

## Main results

* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_ideal_sender_privacy_prom_bound`: full joint semi-honest
  corrupt-receiver (sender privacy) PROM security bound `rsOpprfReceiverBound` against the
  explicit 0-query non-adaptive PROM simulator `rsOpprfSimReceiver`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021].
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021].
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal NNReal

/-- Clamping `rsOpprfCorrectBound` plus the simulator hop error at `1` yields at most
`rsOpprfReceiverBound`. -/
theorem rsOpprf_correctBound_add_sim_le_receiverBound {K F SeedBase SeedProg : Type}
    [Ring F] [Fintype F] [Nonempty F] {C nS nR mBase mProg : ℕ}
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (qD : ℕ) :
    (min (rsOpprfCorrectBound C baseOkvs progOkvs +
      (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F)) 1).toNNReal ≤
    rsOpprfReceiverBound C baseOkvs progOkvs qD := by
  refine ENNReal.coe_le_coe.mp ?_
  rw [ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne,
    rsOpprfCorrectBound, add_assoc]
  have hmin : min (baseOkvs.failBound + progOkvs.failBound +
        (((if C ≤ 1 then 0 else Nat.choose (nR + nS) 2 : ℕ) : ℝ≥0∞) / Fintype.card F +
          (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F))) 1 ≤
      min baseOkvs.failBound 1 + min progOkvs.failBound 1 +
        (((if C ≤ 1 then 0 else Nat.choose (nR + nS) 2 : ℕ) : ℝ≥0∞) / Fintype.card F +
          (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F)) := by
    rcases le_or_gt 1 baseOkvs.failBound with ha | ha
    · rw [min_eq_right ha]; exact (min_le_right _ _).trans (le_self_add.trans le_self_add)
    · rcases le_or_gt 1 progOkvs.failBound with hb | hb
      · rw [min_eq_right hb]; exact (min_le_right _ _).trans (le_add_self.trans le_self_add)
      · rw [min_eq_left ha.le, min_eq_left hb.le]; exact min_le_left _ _
  refine hmin.trans ?_
  simp only [rsOpprfReceiverBound, ENNReal.coe_add,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne,
    add_assoc, le_rfl]

section SenderPrivacy

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [Field F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- Drop `rsOpprfUnmFinList` from the clean hybrid cache outside `Bad₁` (`∀ i : RsOpprfUnmS,
decode P_base kᵢ ≠ hValS_unm i`) via `RandomOracle.closeTo_runWith_answer_of_hit_le` over uniform
`delta`, incurring only `qD / |F|` (independent of `nS` because `.finalize` is key-bound and
`sIn.keys` is injective). -/
private theorem rsOpprf_drop_unmFin
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys)
    (v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (T : Fin C → Fin mProg → F) (fresh : Fin nR → Fin C → F)
    (hnoBad1 : ∀ i : RsOpprfUnmS sIn rIn,
      (baseOkvs.okvsOfSeed seedBase).decode ((baseOkvs.detEncode seedBase rIn hValR).getD 0)
        (sIn.keys i.val) ≠ hValS_unm i)
    {qD : ℕ} (prog : ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (hqD : prog.IsQueryBounded qD) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let outR := rsOpprfIdealOut sIn rIn fresh
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
    let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
    let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
    CloseTo
      ((PMF.uniformOfFintype F).bind fun delta =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) prog
          (RandomOracle.ofList (patch ++
            rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR hValS_unm
              oprfS_unm T ++ up ++ okv))).map Prod.fst)
      ((ProbOracleComp.runWith (RandomOracle.answer dist) prog
        (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst)
      ((qD : ℝ≥0∞) / Fintype.card F) := by
  intro dist outR patch up okv
  let P_base := (baseOkvs.detEncode seedBase rIn hValR).getD 0
  let uS : F → RsOpprfUnmS sIn rIn → F := fun delta i =>
    (baseOkvs.okvsOfSeed seedBase).decode v (sIn.keys i.val) +
      delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)
  let S : F → Set (RsOpprfQuery K F) := fun delta =>
    {q | ∃ i : RsOpprfUnmS sIn rIn, q = RsOpprfQuery.finalize (sIn.keys i.val) (uS delta i)}
  have hagree : ∀ delta ∈ (PMF.uniformOfFintype F).support, ∀ q, q ∉ S delta →
      RandomOracle.ofList (patch ++
        rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR hValS_unm
          oprfS_unm T ++ up ++ okv) q =
      RandomOracle.ofList (patch ++ up ++ okv) q := fun delta _ q hq => by
    simp only [RandomOracle.ofList, List.lookup_append]
    have hnone : (rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
        hValS_unm oprfS_unm T).lookup q = none :=
      List.lookup_eq_none_of_forall_ne fun y hy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact fun hqe => hq ⟨i, hqe.symm⟩
    simp [hnone]
  have hhit : ∀ q, (PMF.uniformOfFintype F).toOuterMeasure {delta | q ∈ S delta} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := fun q => by
    cases q with
    | okvsVal _ => simp [S]
    | prgExpand _ _ => simp [S]
    | finalize k x =>
      by_cases hex : ∃ i : RsOpprfUnmS sIn rIn, sIn.keys i.val = k
      · obtain ⟨i₀, hi₀⟩ := hex
        let diff := (baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i₀.val) - hValS_unm i₀
        have hdiff : diff ≠ 0 := sub_ne_zero.mpr (hnoBad1 i₀)
        let d₀ := (x - (baseOkvs.okvsOfSeed seedBase).decode v (sIn.keys i₀.val)) * diff⁻¹
        have hsub : {delta : F | RsOpprfQuery.finalize k x ∈ S delta} ⊆ {d₀} := by
          intro delta ⟨i, hi⟩
          obtain ⟨hk, hx⟩ := RsOpprfQuery.finalize.inj hi
          have hii : i = i₀ := Subtype.ext (hsInj (hk.symm.trans hi₀.symm))
          subst hii
          have heq : delta * diff =
              x - (baseOkvs.okvsOfSeed seedBase).decode v (sIn.keys i.val) := by
            dsimp only [uS, diff] at hx ⊢
            rw [hx]
            ring
          exact Set.mem_singleton_iff.mpr (by rw [← mul_inv_cancel_right₀ hdiff delta, heq])
        refine (MeasureTheory.measure_mono hsub).trans ?_
        rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      · have hemp : {delta : F | RsOpprfQuery.finalize k x ∈ S delta} = ∅ := by
          ext delta
          simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro i hi; exact hex ⟨i, (RsOpprfQuery.finalize.inj hi).1.symm⟩
        simp [hemp]
  simpa only [div_eq_mul_inv] using
    RandomOracle.closeTo_runWith_answer_of_hit_le dist (PMF.uniformOfFintype F) _ _ S
      (Fintype.card F : ℝ≥0∞)⁻¹ hagree hhit prog hqD

/-- Drop `rsOpprfUnmPrgList` from the clean hybrid cache via
`RandomOracle.closeTo_runWith_answer_of_hit_le` over uniform `oprfS_unm`, incurring `0` when
`C ≤ 1` and `(qD * nS) / |F|` when `C ≥ 2`. -/
private theorem rsOpprf_drop_unmPrg
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfR : Fin nR → F) (T : Fin C → Fin mProg → F) (fresh : Fin nR → Fin C → F)
    {qD : ℕ} (prog : ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (hqD : prog.IsQueryBounded qD) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let outR := rsOpprfIdealOut sIn rIn fresh
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
    let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
    CloseTo
      ((PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) prog
          (RandomOracle.ofList (patch ++
            rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T ++ okv))).map Prod.fst)
      ((ProbOracleComp.runWith (RandomOracle.answer dist) prog
        (RandomOracle.ofList (patch ++ okv))).map Prod.fst)
      (((if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  intro dist outR patch okv
  by_cases hC : C ≤ 1
  · simp only [rsOpprfUnmPrgList, hC, ↓reduceIte, List.append_nil, PMF.bind_const, Nat.cast_zero,
      ENNReal.zero_div]
    exact CloseTo.refl _
  · simp only [hC, ↓reduceIte]
    let S : (RsOpprfUnmS sIn rIn → F) → Set (RsOpprfQuery K F) := fun oprfS_unm =>
      {q | ∃ (i : RsOpprfUnmS sIn rIn) (col : Fin C),
        q = RsOpprfQuery.prgExpand (oprfS_unm i) col.val}
    have hagree : ∀ f ∈ (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).support, ∀ q, q ∉ S f →
        RandomOracle.ofList (patch ++
          rsOpprfUnmPrgList C progOkvs sIn rIn seedProg f T ++ okv) q =
        RandomOracle.ofList (patch ++ okv) q := fun f _ q hq => by
      simp only [RandomOracle.ofList, List.lookup_append]
      have hnone : (rsOpprfUnmPrgList C progOkvs sIn rIn seedProg f T).lookup q = none :=
        List.lookup_eq_none_of_forall_ne fun y hy => by
          simp only [rsOpprfUnmPrgList, hC, ↓reduceIte, List.mem_flatMap, List.mem_map] at hy
          obtain ⟨i, _, col, _, rfl⟩ := hy
          exact fun hqe => hq ⟨i, col, hqe.symm⟩
      simp [hnone]
    have hhit : ∀ q, (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).toOuterMeasure
        {f | q ∈ S f} ≤ (nS : ℝ≥0∞) / Fintype.card F := fun q => by
      cases q with
      | okvsVal _ => simp [S]
      | finalize _ _ => simp [S]
      | prgExpand x col =>
        have hsub : {f : RsOpprfUnmS sIn rIn → F | RsOpprfQuery.prgExpand x col ∈ S f} ⊆
            {f | ∃ i : RsOpprfUnmS sIn rIn, f i ∈ [x]} := by
          intro f ⟨i, _, hi⟩
          exact ⟨i, List.mem_singleton.mpr (RsOpprfQuery.prgExpand.inj hi).1.symm⟩
        refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans ?_
        refine (PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le
          (fun _ : RsOpprfUnmS sIn rIn => [x])).trans ?_
        refine ENNReal.div_le_div_right ?_ _
        simp only [List.length_singleton, Nat.cast_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (by simp))
    have hct := RandomOracle.closeTo_runWith_answer_of_hit_le dist (PMF.uniformOfFintype _)
      _ _ S ((nS : ℝ≥0∞) / Fintype.card F) hagree hhit prog hqD
    refine hct.mono ?_
    rw [Nat.cast_mul, mul_div_assoc]

/-- Drop `rsOpprfOkvsValList` at zero error once `(hValR, hValS_unm)` no longer affect the
distinguisher input or `patch`. -/
private theorem rsOpprf_drop_okvsVal
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (patch : List (RsOpprfQuery K F × F))
    (hpatch_disj : ∀ e ∈ patch, ∀ k, e.1 ≠ RsOpprfQuery.okvsVal k)
    (prog : ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) prog
          (RandomOracle.ofList (patch ++ rsOpprfOkvsValList sIn rIn hValR hValS_unm))).map
            Prod.fst) =
    (ProbOracleComp.runWith (RandomOracle.answer dist) prog
      (RandomOracle.ofList patch)).map Prod.fst := by
  intro dist
  let qsOkv : List (RsOpprfQuery K F) :=
    ((List.finRange nR).map fun j => RsOpprfQuery.okvsVal (rIn j)) ++
      (rsOpprfUnmSList sIn rIn).map fun i => RsOpprfQuery.okvsVal (sIn.keys i.val)
  have h1 :
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (ProbOracleComp.runWith (RandomOracle.answer dist) prog
            (RandomOracle.ofList (patch ++ rsOpprfOkvsValList sIn rIn hValR hValS_unm))).map
              Prod.fst) =
      (RandomOracle.answerList dist qsOkv (RandomOracle.ofList patch)).bind fun c' =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) prog c').map Prod.fst := by
    rw [RandomOracle.answerList_append, PMF.bind_bind]
    have ha1 := RandomOracle.answerList_fresh_fin_inj
      (fun j : Fin nR => RsOpprfQuery.okvsVal (F := F) (rIn j))
      (fun a b h => hrInj (RsOpprfQuery.okvsVal.inj h)) (RandomOracle.ofList patch)
      (fun j => List.lookup_eq_none_of_forall_ne fun e he => hpatch_disj e he (rIn j))
    rw [ha1, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hValR => ?_)
    dsimp only [Function.comp_def]
    have ha2 := RandomOracle.answerList_fresh_nodup_map (rsOpprfUnmSList sIn rIn)
      (rsOpprfUnmSList_nodup sIn rIn) (mem_rsOpprfUnmSList sIn rIn)
      (fun i : RsOpprfUnmS sIn rIn => RsOpprfQuery.okvsVal (F := F) (sIn.keys i.val))
      (fun a b h => Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj h)))
      (fun x => (((List.finRange nR).map fun j =>
          (RsOpprfQuery.okvsVal (rIn j), hValR j)).lookup x).or (RandomOracle.ofList patch x))
      (fun i => by
        have hnone1 : ((List.finRange nR).map fun j =>
            (RsOpprfQuery.okvsVal (F := F) (rIn j), hValR j)).lookup
            (RsOpprfQuery.okvsVal (sIn.keys i.val)) = none :=
          List.lookup_eq_none_of_forall_ne fun p hp => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
            exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn i.val).mp i.property j
              (RsOpprfQuery.okvsVal.inj h)
        have hnoneP : RandomOracle.ofList patch (RsOpprfQuery.okvsVal (sIn.keys i.val)) = none :=
          List.lookup_eq_none_of_forall_ne fun e he => hpatch_disj e he (sIn.keys i.val)
        simp [hnone1, hnoneP])
    rw [ha2, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hValS_unm => ?_)
    dsimp only [Function.comp_def]
    congr 2
    funext q
    simp only [rsOpprfOkvsValList, RandomOracle.ofList, List.lookup_append]
    cases hp : patch.lookup q with
    | some v =>
      have hmem := List.mem_of_lookup_eq_some hp
      have hne1 : ((rsOpprfUnmSList sIn rIn).map fun i =>
          (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)).lookup q = none :=
        List.lookup_eq_none_of_forall_ne fun p hp' => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
          exact fun h => hpatch_disj (q, v) hmem (sIn.keys i.val) h.symm
      have hne2 : ((List.finRange nR).map fun j =>
          (RsOpprfQuery.okvsVal (rIn j), hValR j)).lookup q = none :=
        List.lookup_eq_none_of_forall_ne fun p hp' => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp'
          exact fun h => hpatch_disj (q, v) hmem (rIn j) h.symm
      simp [hne1, hne2]
    | none =>
      cases h1' : ((List.finRange nR).map fun j =>
          (RsOpprfQuery.okvsVal (rIn j), hValR j)).lookup q with
      | none => simp
      | some v =>
        have hmem1 := List.mem_of_lookup_eq_some h1'
        have hne : ((rsOpprfUnmSList sIn rIn).map fun i =>
            (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)).lookup q = none := by
          obtain ⟨j, _, heq⟩ := List.mem_map.mp hmem1
          refine List.lookup_eq_none_of_forall_ne fun p hp' => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
            exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn i.val).mp i.property j
              (RsOpprfQuery.okvsVal.inj ((Prod.mk.inj heq).1.trans h.symm))
        simp [hne]
  rw [h1]
  have hdisc := RandomOracle.runWith_memoize_discard_prog dist
    (qsOkv.mapM fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q) prog patch
  rw [RandomOracle.runWith_memoize_map_fst_eq_answer dist prog patch] at hdisc
  rw [← hdisc]
  simp_rw [RandomOracle.runWith_memoize_map_fst_eq_answer dist prog]
  have hba := RandomOracle.runWith_memoize_bind_answer dist
    (qsOkv.mapM fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q) patch
    (fun _ c => (ProbOracleComp.runWith (RandomOracle.answer dist) prog c).map Prod.fst)
  rw [hba, RandomOracle.runWith_answer_mapM_query dist (0 : F), PMF.bind_map]
  rfl

private theorem rsOpprf_cleanHybrid_drop_unmFin_hop
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys)
    (seedBase : SeedBase) (seedProg : SeedProg) (u v : Fin mBase → F) {qD : ℕ}
    (D : (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit × (Fin nR → Fin C → F))) →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (hD : ∀ x, (D x).IsQueryBounded qD) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    CloseTo
      ((PMF.uniformOfFintype F).bind fun delta =>
        (PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
          (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
            (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
              (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
                (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                  (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                    let outR := rsOpprfIdealOut sIn rIn fresh
                    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                      seedProg T oprfR
                    let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase
                      seedProg hValR hValS_unm oprfS_unm T
                    let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
                    let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
                    (ProbOracleComp.runWith (RandomOracle.answer dist)
                      (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                      (RandomOracle.ofList (patch ++ uf ++ up ++ okv))).map Prod.fst)
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
            (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
              (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                  let outR := rsOpprfIdealOut sIn rIn fresh
                  let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                    seedProg T oprfR
                  let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
                  let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                    (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst)
      ((nS : ℝ≥0∞) / Fintype.card F + (qD : ℝ≥0∞) / Fintype.card F) := by
  intro dist
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  refine CloseTo.bind_right _ fun hValR _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  let P_base := (baseOkvs.detEncode seedBase rIn hValR).getD 0
  let bad1 : Set (RsOpprfUnmS sIn rIn → F) :=
    {hValS_unm | ∃ i : RsOpprfUnmS sIn rIn,
      hValS_unm i ∈ [(baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val)]}
  have hbad1 : (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).toOuterMeasure bad1 ≤
      (nS : ℝ≥0∞) / Fintype.card F := by
    refine (PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le _).trans
      (ENNReal.div_le_div_right ?_ _)
    simp only [List.length_singleton, Nat.cast_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (by simp))
  refine (CloseTo.bind_of_bad (PMF.uniformOfFintype _) bad1 (δ := (qD : ℝ≥0∞) / Fintype.card F)
    fun hValS_unm _ hnb => ?_).mono (add_le_add hbad1 le_rfl)
  have hnoBad1 : ∀ i : RsOpprfUnmS sIn rIn,
      (baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) ≠ hValS_unm i :=
    fun i heq => hnb ⟨i, List.mem_singleton.mpr heq.symm⟩
  peel_binds oprfR oprfS_unm T fresh
  exact rsOpprf_drop_unmFin baseOkvs progOkvs sIn rIn hsInj v seedBase seedProg hValR hValS_unm
    oprfR oprfS_unm T fresh hnoBad1 _ (hD _)

private theorem rsOpprf_cleanHybrid_drop_unmPrg_okvsVal_hop
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (seedBase : SeedBase) (seedProg : SeedProg) (u v : Fin mBase → F) {qD : ℕ}
    (D : (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit × (Fin nR → Fin C → F))) →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (hD : ∀ x, (D x).IsQueryBounded qD) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    CloseTo
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
            (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
              (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                  let outR := rsOpprfIdealOut sIn rIn fresh
                  let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                    seedProg T oprfR
                  let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
                  let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                    (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst)
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
          (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
            let outR := rsOpprfIdealOut sIn rIn fresh
            let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
              seedProg T oprfR
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
              (RandomOracle.ofList patch)).map Prod.fst)
      (((if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  intro dist
  have hswapL :
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
            (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
              (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                  let outR := rsOpprfIdealOut sIn rIn fresh
                  let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                    seedProg T oprfR
                  let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
                  let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                    (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst) =
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
          (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
            (PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
              (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
                (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
                  let outR := rsOpprfIdealOut sIn rIn fresh
                  let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                    seedProg T oprfR
                  let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
                  let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                    (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst) := by
    pmf_swap
  rw [hswapL]
  peel_binds oprfR T fresh
  let outR := rsOpprfIdealOut sIn rIn fresh
  let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
  have hdropPrg : CloseTo
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
            let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
            let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
              (RandomOracle.ofList (patch ++ up ++ okv))).map Prod.fst)
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
            (RandomOracle.ofList (patch ++ rsOpprfOkvsValList sIn rIn hValR hValS_unm))).map
              Prod.fst)
      (((if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) :=
    CloseTo.bind_right _ fun hValR _ => CloseTo.bind_right _ fun hValS_unm _ =>
      rsOpprf_drop_unmPrg baseOkvs progOkvs sIn rIn v seedBase seedProg hValR hValS_unm
        oprfR T fresh _ (hD _)
  have hzero :
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
            (RandomOracle.ofList (patch ++ rsOpprfOkvsValList sIn rIn hValR hValS_unm))).map
              Prod.fst) =
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
        (RandomOracle.ofList patch)).map Prod.fst := by
    refine rsOpprf_drop_okvsVal sIn rIn hsInj hrInj patch (fun e he k => ?_) _
    simp only [patch, rsOpprfReceiverPatch] at he
    by_cases hC : C ≤ 1 <;> simp only [hC, ↓reduceIte] at he
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      intro h
      cases h
    · rcases List.mem_append.mp he with h | h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        intro h'
        cases h'
      · obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
        intro h'
        cases h'
  simpa only [hzero] using hdropPrg

/-- Fixed-`(u, v)` clean-hybrid-to-simulator bound: averaging only over the uniform global key
`delta ←$ F` (with zero uniformity assumption on `(u, v)`), `rsOpprfCleanHybridOfVole` is
`((nS + qD + if C ≤ 1 then 0 else qD * nS) / |F|)`-close to the PROM simulator's oracle view. -/
theorem rsOpprf_cleanHybridOfVole_fixedUV_closeTo_sim
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) {qD : ℕ}
    (D : (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit × (Fin nR → Fin C → F))) →
      ProbOracleComp (fun _ : RsOpprfQuery K F => F) Bool)
    (hD : ∀ x, (D x).IsQueryBounded qD) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    CloseTo
      ((PMF.uniformOfFintype F).bind fun delta =>
        (rsOpprfCleanHybridOfVole baseOkvs progOkvs sIn rIn u v delta).bind fun r =>
          (ProbOracleComp.runWith (RandomOracle.answer dist) (D r.1) r.2).map Prod.fst)
      (baseOkvs.seedDist.bind fun seedBase =>
        progOkvs.seedDist.bind fun seedProg =>
          (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
            (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
              (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                let outR := rsOpprfIdealOut sIn rIn fresh
                let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                  seedProg T oprfR
                (ProbOracleComp.runWith (RandomOracle.answer dist)
                  (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                  (RandomOracle.ofList patch)).map Prod.fst)
      (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  intro dist
  simp only [rsOpprfCleanHybridOfVole, rsOpprfCleanHybridPoint, pmf_norm, Function.comp_def]
  peel_binds seedBase seedProg
  have hbd : (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) =
      ((nS : ℝ≥0∞) / Fintype.card F + (qD : ℝ≥0∞) / Fintype.card F) +
        (((if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) := by
    simp only [Nat.cast_add, ENNReal.add_div]
  rw [hbd]
  game_trans using [
    rsOpprf_cleanHybrid_drop_unmFin_hop baseOkvs progOkvs sIn rIn hsInj seedBase seedProg
      u v D hD,
    rsOpprf_cleanHybrid_drop_unmPrg_okvsVal_hop baseOkvs progOkvs sIn rIn hsInj hrInj
      seedBase seedProg u v D hD]

/-- Semi-honest corrupt-receiver (sender privacy) PROM security of two-stage RS-OPPRF: over any
finite field `F`, for injective `sIn.keys` and `rIn` and any `qD`-query-bounded distinguisher `D`,
the real joint execution is within `rsOpprfReceiverBound C baseOkvs progOkvs qD` of the zero-query
non-adaptive PROM simulator `rsOpprfSimReceiver` running on `rsOpprfFunctionality`. -/
theorem rsOpprf_ideal_sender_privacy_prom_bound
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (baseSeedComp : ProbComp SeedBase) (progSeedComp : ProbComp SeedProg)
    (hbaseSeed : ProbComp.eval baseSeedComp = baseOkvs.seedDist)
    (hprogSeed : ProbComp.eval progSeedComp = progOkvs.seedDist) :
    MPC.TwoPartyPROMAdvBound
      (fun sIn rIn => rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn)
      (rsOpprfFunctionality C nS nR) 1
      (rsOpprfSimReceiver C baseOkvs progOkvs baseSeedComp progSeedComp)
      (fun sIn rIn => Function.Injective sIn.keys ∧ Function.Injective rIn)
      (fun _ _ qD _ => rsOpprfReceiverBound C baseOkvs progOkvs qD) := by
  intro sIn rIn ⟨hsInj, hrInj⟩ qD D hD
  let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
  let runAns : PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
      (PUnit × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) → Game :=
    fun μ => μ.bind fun r =>
      (ProbOracleComp.runWith (RandomOracle.answer dist) (D r.1) r.2).map Prod.fst
  have hreal_eq : Game.runOracleDistinguisher (Cslib.memoize dist)
      (rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn) D =
      runAns ((rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn).map
        fun r => (r.1, RandomOracle.ofList r.2)) := by
    simp only [Game.runOracleDistinguisher, runAns, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r =>
      RandomOracle.runWith_memoize_map_fst_eq_answer dist (D r.1) r.2)
  have hsim_eq : Game.runOracleDistinguisher (Cslib.memoize dist)
      (MPC.twoPartyIdealPROM (rsOpprfFunctionality C nS nR) 1
        (rsOpprfSimReceiver C baseOkvs progOkvs baseSeedComp progSeedComp) sIn rIn) D =
      (PMF.uniformOfFintype (Fin mBase → F)).bind fun u =>
        (PMF.uniformOfFintype (Fin mBase → F)).bind fun v =>
          baseOkvs.seedDist.bind fun seedBase =>
            progOkvs.seedDist.bind fun seedProg =>
              (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
                (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
                  (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun fresh =>
                    let outR := rsOpprfIdealOut sIn rIn fresh
                    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                      seedProg T oprfR
                    (ProbOracleComp.runWith (RandomOracle.answer dist)
                      (D (⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)))
                      (RandomOracle.ofList patch)).map Prod.fst := by
    simp only [Game.runOracleDistinguisher, MPC.twoPartyIdealPROM, rsOpprfFunctionality,
      rsOpprfSimReceiver, MPC.twoPartyTuple_one, Fin.isValue, ProbComp.eval_uniform,
      ProbOracleComp.runWith_sample, hbaseSeed, hprogSeed, pmf_norm, List.nil_append]
    simp_rw [RandomOracle.runWith_memoize_map_fst_eq_answer dist]
    pmf_swap
  have h1 : CloseTo (runAns ((rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn).map
      fun r => (r.1, RandomOracle.ofList r.2)))
      (runAns (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn))
      (rsOpprfCorrectBound C baseOkvs progOkvs) :=
    CloseTo.bind_left
      (rsOpprf_realReceiver_answer_closeTo_clean baseOkvs progOkvs sIn rIn hsInj hrInj) _
  have h2 : CloseTo (runAns (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn))
      (Game.runOracleDistinguisher (Cslib.memoize dist)
        (MPC.twoPartyIdealPROM (rsOpprfFunctionality C nS nR) 1
          (rsOpprfSimReceiver C baseOkvs progOkvs baseSeedComp progSeedComp) sIn rIn) D)
      (((nS + qD + if C ≤ 1 then 0 else qD * nS : ℕ) : ℝ≥0∞) / Fintype.card F) := by
    rw [hsim_eq]
    have hcl : runAns (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn) =
        (PMF.uniformOfFintype (Fin mBase → F)).bind fun u =>
          (PMF.uniformOfFintype (Fin mBase → F)).bind fun v =>
            (PMF.uniformOfFintype F).bind fun delta =>
              (rsOpprfCleanHybridOfVole baseOkvs progOkvs sIn rIn u v delta).bind fun r =>
                (ProbOracleComp.runWith (RandomOracle.answer dist) (D r.1) r.2).map Prod.fst := by
      simp only [runAns, rsOpprfCleanHybrid, rsOpprfCleanHybridFixed, rsOpprfCleanHybridOfVole,
        pmf_norm]
      pmf_swap
    rw [hcl]
    peel_binds u v
    exact rsOpprf_cleanHybridOfVole_fixedUV_closeTo_sim baseOkvs progOkvs sIn rIn hsInj hrInj u v
      D hD
  dsimp only
  rw [Game.oracleDistAdvantage, hreal_eq]
  exact (Game.advantage_le_min_one_toNNReal (h1.trans h2).symm).trans
    (rsOpprf_correctBound_add_sim_le_receiverBound baseOkvs progOkvs qD)

end SenderPrivacy

section Witnesses

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete `C = 1` non-vacuity witness over `ZMod 11` (`nS = 2, nR = 2, qD = 1`) using
Vandermonde OKVS: marginal NPROM receiver-privacy bound `0`, TV correctness bound `0`, and PROM
sender-privacy bound `3 / 11 < 1`. -/
private example :
    let okvs := SeededLinearOKVS.ofVandermonde (ZMod 11) (le_refl 2)
    let sIn : RsOpprfSenderInput (ZMod 11) (ZMod 11) 1 2 :=
      ⟨fun i => (i.val : ZMod 11), fun i _ => ((i.val + 1 : ℕ) : ZMod 11)⟩
    let rIn : Fin 2 → ZMod 11 := fun j => ((j.val + 1 : ℕ) : ZMod 11)
    (Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery (ZMod 11) (ZMod 11) => PMF.uniformOfFintype (ZMod 11))
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : RsOpprfQuery (ZMod 11) (ZMod 11) => PMF.uniformOfFintype (ZMod 11))
        ((rsOpprfSimSender 1 2 2 2 (pure ()) (pure ())).sim sIn PUnit.unit PUnit.unit) [])
      (rsOpprfRealSenderView 1 okvs okvs sIn rIn) (fun _ _ => 0)) ∧
    CloseTo (rsOpprfRealOutputs 1 okvs okvs sIn rIn)
      ((ProbComp.eval (rsOpprfFunctionality 1 2 2 sIn rIn)).map fun r => (r.out₀, r.out₁)) 0 ∧
    (MPC.TwoPartyPROMAdvBound
      (fun s r => rsOpprfRealReceiver 1 okvs okvs s r)
      (rsOpprfFunctionality 1 2 2) 1
      (rsOpprfSimReceiver 1 okvs okvs (pure ()) (pure ()))
      (fun s r => Function.Injective s.keys ∧ Function.Injective r)
      (fun _ _ qD _ => rsOpprfReceiverBound 1 okvs okvs qD)) ∧
    rsOpprfReceiverBound 1 okvs okvs 1 < 1 := by
  intro okvs sIn rIn
  have hsInj : Function.Injective sIn.keys := by
    intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide
  have hrInj : Function.Injective rIn := by
    intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide
  have hnprom := rsOpprf_ideal_receiver_marginal_privacy_nprom_bound (C := 1) okvs okvs
    (pure ()) (pure ())
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]) sIn rIn hrInj
  have hcorr := rsOpprf_correct_closeTo (C := 1) okvs okvs sIn rIn hsInj hrInj
  have hprom := rsOpprf_ideal_sender_privacy_prom_bound (C := 1) okvs okvs (pure ()) (pure ())
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
  refine ⟨by simpa [okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound] using hnprom,
    by simpa [rsOpprfCorrectBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound] using hcorr,
    hprom, ?_⟩
  simp only [rsOpprfReceiverBound, okvs, SeededLinearOKVS.ofVandermonde,
    SeededLinearOKVS.ofFailBound, min_eq_left zero_le_one, ENNReal.toNNReal_zero, zero_add,
    le_refl, ↓reduceIte, Nat.cast_zero, zero_div, add_zero, ZMod.card]
  norm_num

/-- Concrete `C = 2` non-vacuity witness over `ZMod 17` (`nS = 2, nR = 2, qD = 1`, with matching
key `1` and unmatched keys `0` and `2`) using Vandermonde OKVS: marginal NPROM receiver-privacy
bound `0`, TV correctness bound `6 / 17 < 1`, and PROM sender-privacy bound `11 / 17 < 1`. -/
private example :
    let okvs := SeededLinearOKVS.ofVandermonde (ZMod 17) (le_refl 2)
    let sIn : RsOpprfSenderInput (ZMod 17) (ZMod 17) 2 2 :=
      ⟨fun i => (i.val : ZMod 17), fun i col => ((i.val + col.val + 1 : ℕ) : ZMod 17)⟩
    let rIn : Fin 2 → ZMod 17 := fun j => ((j.val + 1 : ℕ) : ZMod 17)
    (Game.OracleAdvBound
      (Cslib.memoize fun _ : RsOpprfQuery (ZMod 17) (ZMod 17) => PMF.uniformOfFintype (ZMod 17))
      (ProbOracleComp.runWith
        (Cslib.memoize fun _ : RsOpprfQuery (ZMod 17) (ZMod 17) => PMF.uniformOfFintype (ZMod 17))
        ((rsOpprfSimSender 2 2 2 2 (pure ()) (pure ())).sim sIn PUnit.unit PUnit.unit) [])
      (rsOpprfRealSenderView 2 okvs okvs sIn rIn) (fun _ _ => 0)) ∧
    CloseTo (rsOpprfRealOutputs 2 okvs okvs sIn rIn)
      ((ProbComp.eval (rsOpprfFunctionality 2 2 2 sIn rIn)).map fun r => (r.out₀, r.out₁))
      (rsOpprfCorrectBound 2 okvs okvs) ∧
    rsOpprfCorrectBound 2 okvs okvs < 1 ∧
    (MPC.TwoPartyPROMAdvBound
      (fun s r => rsOpprfRealReceiver 2 okvs okvs s r)
      (rsOpprfFunctionality 2 2 2) 1
      (rsOpprfSimReceiver 2 okvs okvs (pure ()) (pure ()))
      (fun s r => Function.Injective s.keys ∧ Function.Injective r)
      (fun _ _ qD _ => rsOpprfReceiverBound 2 okvs okvs qD)) ∧
    rsOpprfReceiverBound 2 okvs okvs 1 < 1 := by
  intro okvs sIn rIn
  have hsInj : Function.Injective sIn.keys := by
    intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide
  have hrInj : Function.Injective rIn := by
    intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide
  have hnprom := rsOpprf_ideal_receiver_marginal_privacy_nprom_bound (C := 2) okvs okvs
    (pure ()) (pure ())
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]) sIn rIn hrInj
  have hcorr := rsOpprf_correct_closeTo (C := 2) okvs okvs sIn rIn hsInj hrInj
  have hprom := rsOpprf_ideal_sender_privacy_prom_bound (C := 2) okvs okvs (pure ()) (pure ())
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
    (by simp [okvs, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound])
  refine ⟨by simpa [okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound] using hnprom,
    hcorr, ?_, hprom, ?_⟩
  · simp only [rsOpprfCorrectBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, zero_add, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card]
    rw [show Nat.choose (2 + 2) 2 = 6 by decide,
      ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · simp only [rsOpprfReceiverBound, okvs, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, min_eq_left zero_le_one, ENNReal.toNNReal_zero, zero_add,
      show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, ZMod.card]
    rw [show Nat.choose (2 + 2) 2 = 6 by decide]
    norm_num

end Witnesses

end Cslib.Crypto.Protocols.OPPRF
