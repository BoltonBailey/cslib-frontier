/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Dyadic
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM
public import Mathlib.Data.Fin.Tuple.Take

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Leaf-Index Obliviousness, Overflow, and Capacity Bounds for Path ORAM

This module provides original library extensions toward `#4088` (no `CslibFrontierResults/`
entry): it lifts the non-adaptive leaf-index obliviousness theorem
(`pathORAM_accessPattern_oblivious`) and single-endpoint exponential stash-overflow bound
(`pathORAM_stash_overflow_bound`) of `Cslib.Crypto.Protocols.ORAM.PathORAM` into the concrete game
framework of `Cslib.Crypto.Game` (`Game.IndistinguishableWithin`, `Game.SuccWithin`, and
`Game.Indistinguishable`), extends leaf-index obliviousness to deterministic adaptive operation
schedules, and establishes complementary non-remapping and tree-capacity refutations (rather than
stating registered cited theorems from `[StefanovEtAl2013]` / `[StefanovEtAl2018]`).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveORAMSchedule`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveORAMSchedule.tail`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveORAMRun`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveEvalMem`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveORAMSchedule.toAddrSchedule`: deterministic
  adaptive `q`-step Path ORAM operation schedules, adaptive execution, logical memory evaluation,
  and induced address schedules.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveAccessAdversary`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessGameLeft`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessGameRight`: adaptive chosen-operation
  leaf-index access-pattern experiments indexed by security parameter `n : ℕ`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAdaptiveTrace`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessGameLeft`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessGameRight`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapCollisionAdversary`: non-remapping counterpart
  omitting `posMap` resampling and its explicit two-query repeat distinguisher.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.oramStates`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeOverflowDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.StashOverflowInstance`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.stashOverflowGame`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflowGame`: non-adaptive, pre-populated
  single-endpoint and all-time `q`-step concrete stash-overflow experiments.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveORAMRun_correct_and_posMap`: joint functional
  correctness, invariant preservation, and equivalence between adaptive execution leaf accesses and
  `adaptivePosMapTrace` (defined in `Core`).
* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessDist_eq_uniform`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccess_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccess_indistinguishable`: information-theoretic
  `0`-error leaf-index-only access-pattern indistinguishability for deterministic adaptive schedules
  in the pre-populated `initPathORAMState` model, both concretely and across parameter families
  `L, N, Z, q : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapCollision_advantage_eq`: exact
  `1 - (2 ^ L : ℝ≥0)⁻¹` distinguishing advantage when `posMap` remapping is omitted (`2 ≤ N`);
  combining this equality with `Game.IndistinguishableWithin.not_of_lt` refutes
  `Game.IndistinguishableWithin` below `1 - (2 ^ L : ℝ≥0)⁻¹` whenever `Within` admits
  `noRemapCollisionAdversary` (non-trivial for `1 ≤ L`).
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_allTime_stash_overflow_bound`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.stashOverflow_succWithin`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflow_succWithin`: `Game.SuccWithin`
  concrete overflow bounds for fixed non-adaptive pre-populated executions, including the
  `(q n + 1) * 42 * (3 / 5 : ℝ≥0) ^ R n` all-time union bound.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.singleStepOverflowBound_lt_one_iff`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflow_indistinguishable_pure_false`:
  non-trivial `< 1` regime threshold (`8 ≤ R` single-step) and asymptotic `Game.Indistinguishable`
  recovery against `PMF.pure false` for `PolynomiallyBounded q`, `PolynomiallyLowerBounded R`,
  `∀ᶠ n, N n ≤ 2 ^ L n`, and `∀ᶠ n, 5 ≤ Z n`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.not_stashOverflow_succWithin_of_capacity_lt`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.not_allTimeStashOverflow_succWithin_of_capacity_lt`:
  conditional probability-`1` overflow refutations (`hw : Within n r inst`,
  `Z n * (2 ^ (L n + 1) - 1) + R n < N n`, `ε n r < 1`) refuting omission of side conditions
  `hZ : 5 ≤ Z` (e.g., `Z = 0` with `R < N ≤ 2 ^ L`) and `hN : N ≤ 2 ^ L` (e.g., `Z = 5` with excess
  `N`). In the pre-populated `initPathORAMState` model, the all-time refutation triggers already at
  step `0` (including `q = 0`).

## Scope

* **Leaf-index-only access-pattern model**: As documented in `Core` and `PathORAM`, physical
  transcripts in `adaptiveAccessDist`, `adaptiveAccessGameLeft`, and `adaptiveAccessGameRight`
  expose only accessed leaf indices in `Fin (q n) → Fin (2 ^ L n)` from a pre-populated
  `initPathORAMState` (unencrypted, unpadded server buckets and unbounded client stash), and
  adversaries choose deterministic adaptive operation schedules rather than interactive randomized
  strategies; full [StefanovEtAl2013] / [StefanovEtAl2018] §3.6 ORAM security also couples
  leaf-index obliviousness with the exponential stash-overflow bound under encrypted dummy-padded
  buckets and §3.4 lazy empty-tree initialization (tracked in #13384, #5293). Throughout,
  `Val : Type*` is fixed across `n`.
* **Non-adaptive pre-populated overflow games**: `allTimeOverflowDist`, `stashOverflowGame`, and
  `allTimeStashOverflowGame` evaluate fixed (non-adaptive) operation sequences
  `ops n : Fin (q n) → ORAMOp (N n) Val` starting from pre-populated `initPathORAMState`, and
  `oramStates` / `allTimeOverflowDist` measure post-eviction `stash.length` at steps `0, …, q`
  (excluding the transient mid-step eviction pool of up to `(L + 1) * Z` blocks).
* **Capacity refutations (`Z = 0` / excess `N`) vs. intermediate `1 ≤ Z ≤ 4`**: Using
  `pathORAMInvariant_stash_length_ge` (`Core`), the capacity-deficit refutations depend
  explicitly on admissibility `hw : Within n r inst`, `hcap`, and `hε < 1`, and trigger already
  at step `0` (even `q = 0`) for `allTimeStashOverflowGame`; for `Z = 0` with `N ≤ 2 ^ L` they
  refute omitting `hZ : 5 ≤ Z`, and for `Z = 5` with excess `N` they refute omitting
  `hN : N ≤ 2 ^ L`. For `1 ≤ Z ≤ 4` and `N ≤ 2 ^ L`, the `2 ^ (L + 1) - 1` tree buckets
  accommodate all `N` blocks, so establishing tight probabilistic tail breakdowns requires
  non-worst-case subtree tail estimation.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3`).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped NNReal ENNReal BigOperators
open Cslib.Crypto
open Cslib.Probability.PMF

/-! ### Adaptive Leaf-Index Access-Pattern Obliviousness -/

/-- Adaptive `q`-step Path ORAM operation schedule: step `k` chooses the next read/write operation
in `ORAMOp N Val` as an arbitrary function of both the `k` previously accessed leaves and the `k`
previously returned logical values. -/
abbrev AdaptiveORAMSchedule (L N q : ℕ) (Val : Type*) :=
  (k : Fin q) → (Fin k.val → Fin (2 ^ L)) → (Fin k.val → Val) → ORAMOp N Val

/-- Residual `q`-step adaptive ORAM schedule obtained after observing leaf `p₀` and `out₀`. -/
@[expose] def AdaptiveORAMSchedule.tail {L N q : ℕ} {Val : Type*}
    (sched : AdaptiveORAMSchedule L N (q + 1) Val) (p₀ : Fin (2 ^ L)) (out₀ : Val) :
    AdaptiveORAMSchedule L N q Val :=
  fun j ps outs => sched j.succ (Fin.cons p₀ ps) (Fin.cons out₀ outs)

/-- Multi-step adaptive execution of `oramStep` where each operation may inspect all prior leaf
accesses and returned logical outputs. -/
@[expose] def adaptiveORAMRun {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ) :
    ∀ {q : ℕ}, PathORAMState L N Val → AdaptiveORAMSchedule L N q Val →
      (Fin q → Fin (2 ^ L)) → RunResult L N q Val
  | 0, st, _, _ => ⟨Fin.elim0, Fin.elim0, st⟩
  | _ + 1, st, sched, fresh =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let p₀ := st.posMap op₀.addr
    let step₀ := oramStep cap st op₀ (fresh 0)
    let rest := adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
      (fun i => fresh i.succ)
    ⟨Fin.cons p₀ rest.accesses, Fin.cons step₀.outVal rest.outputs, rest.finalState⟩

/-- Sequential logical memory evaluation of an adaptive operation schedule conditioned on the
observed leaf-access transcript `ps`. -/
@[expose] def adaptiveEvalMem {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → AdaptiveORAMSchedule L N q Val → (Fin q → Fin (2 ^ L)) →
      EvalResult N q Val
  | 0, mem, _, _ => ⟨Fin.elim0, mem⟩
  | _ + 1, mem, sched, ps =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    let rest := adaptiveEvalMem mem₁ (sched.tail (ps 0) out₀) (fun i => ps i.succ)
    ⟨Fin.cons out₀ rest.outputs, rest.finalMem⟩

/-- Pure address schedule induced by an adaptive ORAM operation schedule and initial logical memory
`mem`, resolving logical return values independently of the ORAM position map or tree state. -/
@[expose] def AdaptiveORAMSchedule.toAddrSchedule {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → AdaptiveORAMSchedule L N q Val → AdaptiveAddrSchedule L N q
  | 0, _, _, k, _ => Fin.elim0 k
  | _ + 1, mem, sched, k, ps =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    match k with
    | ⟨0, _⟩ => op₀.addr
    | ⟨m + 1, hk⟩ =>
      (sched.tail (ps ⟨0, Nat.succ_pos m⟩) out₀).toAddrSchedule mem₁
        ⟨m, Nat.lt_of_succ_lt_succ hk⟩ (fun i => ps ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma toAddrSchedule_tail {L N q : ℕ} {Val : Type*} (mem : Fin N → Val)
    (sched : AdaptiveORAMSchedule L N (q + 1) Val) (p₀ : Fin (2 ^ L)) :
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    (sched.toAddrSchedule mem).tail p₀ = (sched.tail p₀ out₀).toAddrSchedule mem₁ := by
  funext j ps
  rcases j with ⟨j, hj⟩
  rfl

/-- Under `ORAMInvariant`, adaptive Path ORAM execution matches `adaptiveEvalMem` in outputs and
final logical memory, preserves `ORAMInvariant`, and agrees on its leaf-access trace and final
position map with `adaptivePosMapTrace` driven by `sched.toAddrSchedule mem₀`. -/
theorem adaptiveORAMRun_correct_and_posMap {L N q : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem₀ st₀) (sched : AdaptiveORAMSchedule L N q Val)
    (fresh : Fin q → Fin (2 ^ L)) :
    let res := adaptiveORAMRun cap st₀ sched fresh
    let eval := adaptiveEvalMem mem₀ sched res.accesses
    let tr := adaptivePosMapTrace (sched.toAddrSchedule mem₀) st₀.posMap fresh
    res.outputs = eval.outputs ∧
      ORAMInvariant cap eval.finalMem res.finalState ∧
      res.accesses = tr.accesses ∧
      res.finalState.posMap = tr.finalPosMap := by
  induction q generalizing mem₀ st₀ with
  | zero =>
    exact ⟨funext fun i => Fin.elim0 i, hinv, funext fun i => Fin.elim0 i, rfl⟩
  | succ q ih =>
    dsimp only [adaptiveORAMRun]
    set op₀ := sched 0 Fin.elim0 Fin.elim0
    set p₀ := st₀.posMap op₀.addr
    obtain ⟨hout₀, hinv₁, _⟩ := oramStep_invariant_preserved hinv op₀ (fresh 0)
    set step₀ := oramStep cap st₀ op₀ (fresh 0)
    set mem₁ := Function.update mem₀ op₀.addr (op₀.writeVal.getD (mem₀ op₀.addr))
    obtain ⟨houts, hinvF, hacc, hpm⟩ :=
      ih hinv₁ (sched.tail p₀ step₀.outVal) (fun i => fresh i.succ)
    have hp₀_addr : op₀.addr = (sched.toAddrSchedule mem₀) 0 Fin.elim0 := rfl
    have hstep_pm : step₀.state.posMap = Function.update st₀.posMap op₀.addr (fresh 0) := rfl
    have hout_eq : step₀.outVal = mem₀ op₀.addr := hout₀
    have htail_addr :
        (sched.tail p₀ step₀.outVal).toAddrSchedule mem₁ =
          (sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr) := by
      rw [hout_eq]
      exact (toAddrSchedule_tail mem₀ sched p₀).symm
    have hacc' : (adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
        (fun i => fresh i.succ)).accesses =
        (adaptivePosMapTrace ((sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr))
          (Function.update st₀.posMap op₀.addr (fresh 0)) (fun i => fresh i.succ)).accesses := by
      simpa [hstep_pm, htail_addr] using hacc
    have hpm' : (adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
        (fun i => fresh i.succ)).finalState.posMap =
        (adaptivePosMapTrace ((sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr))
          (Function.update st₀.posMap op₀.addr (fresh 0))
          (fun i => fresh i.succ)).finalPosMap := by
      simpa [hstep_pm, htail_addr] using hpm
    refine ⟨?_, ?_, ?_, hpm'⟩
    · funext k
      cases k using Fin.cases with
      | zero => simp [adaptiveEvalMem, hout_eq, op₀]
      | succ j => simpa [adaptiveEvalMem, hout_eq] using congrFun houts j
    · simpa [adaptiveEvalMem, Fin.cons_zero, Fin.cons_succ, hout_eq] using hinvF
    · funext k
      cases k using Fin.cases with
      | zero => simp [adaptivePosMapTrace, p₀, ← hp₀_addr]
      | succ j => simpa [adaptivePosMapTrace, ← hp₀_addr] using congrFun hacc' j

/-- Adaptive leaf-access-pattern distribution generated by `Z`-Path ORAM starting from
`initPathORAMState Z pm₀ mem₀` with uniform initial position map and independent uniform fresh
leaves. -/
@[expose] noncomputable def adaptiveAccessDist {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    PMF (Fin q → Fin (2 ^ L)) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      (adaptiveORAMRun (some Z) (initPathORAMState Z pm₀ mem₀) sched fresh).accesses

/-- Starting from `initPathORAMState Z pm₀ mem₀`, the physical leaf-access transcript of any
deterministic adaptive `q`-step Path ORAM operation schedule is distributed uniformly on
`Fin q → Fin (2 ^ L)`, independent of `mem₀`, `Z`, and `sched`. -/
theorem adaptiveAccessDist_eq_uniform {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    adaptiveAccessDist Z mem₀ sched = uniformOfFintype (Fin q → Fin (2 ^ L)) := by
  have h1 : ∀ pm₀ fresh,
      (adaptiveORAMRun (some Z) (initPathORAMState Z pm₀ mem₀) sched fresh).accesses =
        (adaptivePosMapTrace (sched.toAddrSchedule mem₀) pm₀ fresh).accesses := fun pm₀ fresh =>
    (adaptiveORAMRun_correct_and_posMap (initPathORAMState_invariant Z pm₀ mem₀) sched fresh).2.2.1
  have h2 := congrArg (PMF.map PosMapTraceResult.accesses)
    (adaptivePosMapTrace_pmf_eq (sched.toAddrSchedule mem₀))
  dsimp only [adaptiveAccessDist]
  simp only [h1]
  simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] using h2

/-- Chosen-operation deterministic adaptive leaf-index access-pattern adversary family for
depth-`L n`, `N n`-block `Z`-Path ORAM over `q n` steps in the pre-populated `initPathORAMState`
model: specifies two initial logical memories, two deterministic adaptive operation schedules, and a
randomized Boolean distinguisher on the `q n`-step physical leaf-index transcript. -/
structure AdaptiveAccessAdversary (L N q : ℕ → ℕ) (Val : Type*) where
  /-- Initial logical memory in the left world at security parameter `n`. -/
  mem₀ : (n : ℕ) → Fin (N n) → Val
  /-- Initial logical memory in the right world at security parameter `n`. -/
  mem₁ : (n : ℕ) → Fin (N n) → Val
  /-- Deterministic adaptive `q n`-step operation schedule in the left world. -/
  sched₀ : (n : ℕ) → AdaptiveORAMSchedule (L n) (N n) (q n) Val
  /-- Deterministic adaptive `q n`-step operation schedule in the right world. -/
  sched₁ : (n : ℕ) → AdaptiveORAMSchedule (L n) (N n) (q n) Val
  /-- Randomized distinguisher applied to the `q n`-step physical leaf-index transcript. -/
  distinguish : (n : ℕ) → (Fin (q n) → Fin (2 ^ L n)) → Game

/-- Left adaptive leaf-index access-pattern obliviousness game for `Z`-Path ORAM in the
pre-populated `initPathORAMState` model (unencrypted, unpadded buckets; unbounded stash). -/
@[expose] noncomputable def adaptiveAccessGameLeft {L N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ → ℕ) (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (adaptiveAccessDist (Z n) (adv.mem₀ n) (adv.sched₀ n)).bind (adv.distinguish n)

/-- Right adaptive leaf-index access-pattern obliviousness game for `Z`-Path ORAM in the
pre-populated `initPathORAMState` model (unencrypted, unpadded buckets; unbounded stash). -/
@[expose] noncomputable def adaptiveAccessGameRight {L N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ → ℕ) (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (adaptiveAccessDist (Z n) (adv.mem₁ n) (adv.sched₁ n)).bind (adv.distinguish n)

/-- **Concrete adaptive leaf-index access-pattern obliviousness**: in the pre-populated
`initPathORAMState` model with deterministic adaptive schedules, the underlying `adaptiveAccessDist`
transcripts of `adaptiveAccessGameLeft` and `adaptiveAccessGameRight` coincide, yielding
`0` distinguishing error under any `Within` predicate. -/
theorem adaptiveAccess_indistinguishableWithin {L N Z q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → AdaptiveAccessAdversary L N q Val → Prop} :
    Game.IndistinguishableWithin (adaptiveAccessGameLeft (L := L) (N := N) (q := q) Z)
      (adaptiveAccessGameRight (L := L) (N := N) (q := q) Z) Within (fun _ _ => 0) := by
  intro n r adv _
  simp [adaptiveAccessGameLeft, adaptiveAccessGameRight, adaptiveAccessDist_eq_uniform]

/-- **Asymptotic adaptive leaf-index access-pattern obliviousness**: exact `0`-error
indistinguishability of physical leaf-index transcripts in the pre-populated `initPathORAMState`
model with deterministic adaptive schedules recovers `Game.Indistinguishable` across arbitrary
parameter families `L, N, Z, q : ℕ → ℕ` and any admissibility class. -/
theorem adaptiveAccess_indistinguishable {L N Z q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Admissible : AdaptiveAccessAdversary L N q Val → Prop) :
    Game.Indistinguishable (adaptiveAccessGameLeft (L := L) (N := N) (q := q) Z)
      (adaptiveAccessGameRight (L := L) (N := N) (q := q) Z) Admissible :=
  (adaptiveAccess_indistinguishableWithin (L := L) (N := N) (Z := Z) (q := q)
    (Resource := Unit) (Within := fun _ _ _ => True)).indistinguishable
      (fun _ => True)
      (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩)
      fun _ _ => negligible_zero

/-! ### Non-Remapping Sharpness Separation -/

/-- Broken leaf-access trace that omits `posMap` remapping, repeatedly returning `pm₀ op.addr`
while advancing logical memory sequentially. -/
@[expose] def noRemapAdaptiveTrace {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → (Fin N → Fin (2 ^ L)) →
      AdaptiveORAMSchedule L N q Val → (Fin q → Fin (2 ^ L))
  | 0, _, _, _ => Fin.elim0
  | _ + 1, mem, pm₀, sched =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let p₀ := pm₀ op₀.addr
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    Fin.cons p₀ (noRemapAdaptiveTrace mem₁ pm₀ (sched.tail p₀ out₀))

/-- Physical leaf-access distribution when `posMap` remapping is omitted. -/
@[expose] noncomputable def noRemapAccessDist {L N q : ℕ} {Val : Type*}
    (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    PMF (Fin q → Fin (2 ^ L)) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm₀ => noRemapAdaptiveTrace mem₀ pm₀ sched

/-- Left obliviousness game for the non-remapping ORAM baseline. -/
@[expose] noncomputable def noRemapAccessGameLeft {L N q : ℕ → ℕ} {Val : Type*}
    (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (noRemapAccessDist (adv.mem₀ n) (adv.sched₀ n)).bind (adv.distinguish n)

/-- Right obliviousness game for the non-remapping ORAM baseline. -/
@[expose] noncomputable def noRemapAccessGameRight {L N q : ℕ → ℕ} {Val : Type*}
    (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (noRemapAccessDist (adv.mem₁ n) (adv.sched₁ n)).bind (adv.distinguish n)

/-- Explicit two-read collision adversary distinguishing non-remapping ORAM: reads address `0`
twice in the left world (`sched₀`) and distinct addresses `0, 1` in the right world (`sched₁`),
then tests whether both physical leaf indices coincide. Refuting `Game.IndistinguishableWithin`
also requires `Within` admission at parameter `n` and `1 ≤ L` for non-zero advantage. -/
@[expose] noncomputable def noRemapCollisionAdversary (L : ℕ) {N : ℕ} {Val : Type*}
    [Inhabited Val] (hN : 2 ≤ N) :
    AdaptiveAccessAdversary (fun _ => L) (fun _ => N) (fun _ => 2) Val where
  mem₀ := fun _ _ => default
  mem₁ := fun _ _ => default
  sched₀ := fun _ _ _ _ => ⟨⟨0, by omega⟩, none⟩
  sched₁ := fun _ k _ _ => ⟨if k.val = 0 then ⟨0, by omega⟩ else ⟨1, hN⟩, none⟩
  distinguish := fun _ ps => PMF.pure (decide (ps 0 = ps 1))

private lemma noRemapCollision_left_eq_pure_true {L N : ℕ} {Val : Type*} [Inhabited Val]
    (hN : 2 ≤ N) (n : ℕ) :
    noRemapAccessGameLeft (noRemapCollisionAdversary L hN (Val := Val)) n = PMF.pure true := by
  have hconst : (fun pm₀ : Fin N → Fin (2 ^ L) =>
      (noRemapCollisionAdversary L hN (Val := Val)).distinguish n
        (noRemapAdaptiveTrace ((noRemapCollisionAdversary L hN (Val := Val)).mem₀ n) pm₀
          ((noRemapCollisionAdversary L hN (Val := Val)).sched₀ n))) =
      fun _ => PMF.pure true :=
    funext fun pm₀ => by
      simp [noRemapCollisionAdversary, noRemapAdaptiveTrace, AdaptiveORAMSchedule.tail]
  rw [noRemapAccessGameLeft, noRemapAccessDist, PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [hconst, PMF.bind_const]

/-- The explicit non-remapping distinguisher `noRemapCollisionAdversary` achieves exact
advantage `1 - (2 ^ L : ℝ≥0)⁻¹` (strictly positive whenever `1 ≤ L`). -/
theorem noRemapCollision_advantage_eq {L N : ℕ} {Val : Type*} [Inhabited Val]
    (hN : 2 ≤ N) (n : ℕ) :
    Game.advantage (noRemapAccessGameLeft (noRemapCollisionAdversary L hN (Val := Val)) n)
      (noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n) =
      1 - (2 ^ L : ℝ≥0)⁻¹ := by
  have hr_dist : noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n =
      (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        PMF.pure (decide (pm₀ ⟨0, by omega⟩ = pm₀ ⟨1, hN⟩)) := by
    rw [noRemapAccessGameRight, noRemapAccessDist, PMF.bind_map]
    simp only [Function.comp_def, noRemapCollisionAdversary, noRemapAdaptiveTrace,
      AdaptiveORAMSchedule.tail, Fin.cons_zero]
    rfl
  have hr : Game.succProbability
      (noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n) =
      (2 ^ L : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, hr_dist,
      eval_uniformOfFintype_pi_eq_pair (by simp [Fin.ext_iff]),
      Fintype.card_fin, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    norm_cast
  rw [noRemapCollision_left_eq_pure_true, Game.advantage_pure_true_left, Game.failProbability_eq,
    hr]

/-! ### Non-Adaptive Multi-Step Stash Overflow Bounds (`Game.SuccWithin`) and Regime Checks -/

/-- Trajectory of all `q + 1` Path ORAM states visited during a `q`-step execution (`0` is the
initial state `st₀`, and step `k` equals the final state after running the `k`-step prefix). -/
@[expose] def oramStates {L N q : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st₀ : PathORAMState L N Val) (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L))
    (k : Fin (q + 1)) : PathORAMState L N Val :=
  (oramRun cap st₀ (Fin.take k.val (Nat.le_of_lt_succ k.isLt) ops)
    (Fin.take k.val (Nat.le_of_lt_succ k.isLt) fresh)).finalState

/-- Boolean experiment outputting `true` iff at least one intermediate state among steps `0, …, q`
of a fixed non-adaptive pre-populated execution of `Z`-Path ORAM has stash length strictly
exceeding `R`. -/
@[expose] noncomputable def allTimeOverflowDist {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) (R : ℕ) : Game :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      decide (∃ k : Fin (q + 1),
        (oramStates (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh k).stash.length > R)

/-- **Non-adaptive all-time stash-overflow union bound**: for `N ≤ 2 ^ L` and `5 ≤ Z`, the
probability that any state across steps `0, …, q` of a fixed execution from pre-populated
`initPathORAMState` exceeds stash threshold `R` is at most `(q + 1) * 42 * (3 / 5) ^ R`. -/
theorem pathORAM_allTime_stash_overflow_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (hZ : 5 ≤ Z) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (R : ℕ) :
    ((allTimeOverflowDist (L := L) Z mem₀ ops R).toOuterMeasure {true}).toReal ≤
      ((q : ℝ) + 1) * (42 * (3 / 5 : ℝ) ^ R) := by
  classical
  let μ := uniformOfFintype ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L)))
  let B : Fin (q + 1) → Set ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L))) := fun k =>
    {pair | (oramStates (some Z) (initPathORAMState Z pair.1 mem₀) ops pair.2 k).stash.length > R}
  let E : Set ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L))) := ⋃ k, B k
  have hev : (allTimeOverflowDist (L := L) Z mem₀ ops R).toOuterMeasure {true} =
      μ.toOuterMeasure E := by
    have hmap : allTimeOverflowDist (L := L) Z mem₀ ops R =
        μ.map (fun pair => decide (pair ∈ E)) := by
      dsimp only [allTimeOverflowDist, μ]
      rw [uniformOfFintype_bind_map]
      congr 1
      funext pair
      simp [E, B]
    rw [hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext pair
    simp
  have hBk : ∀ k ∈ (Finset.univ : Finset (Fin (q + 1))),
      (μ.toOuterMeasure (B k)).toReal ≤ 42 * (3 / 5 : ℝ) ^ R := fun k _ => by
    have hk : k.val ≤ q := Nat.le_of_lt_succ k.isLt
    have hpush : μ.map (fun pair => oramStates (some Z) (initPathORAMState Z pair.1 mem₀)
        ops pair.2 k) = pathORAMRunDist (L := L) Z mem₀ (Fin.take k.val hk ops) := by
      dsimp only [μ, pathORAMRunDist]
      rw [← uniformOfFintype_bind_map (fun pm₀ fresh =>
        oramStates (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh k)]
      congr 1
      funext pm₀
      rw [← uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hk), PMF.map_comp]
      rfl
    rw [show B k = (fun pair => oramStates (some Z) (initPathORAMState Z pair.1 mem₀)
        ops pair.2 k) ⁻¹' {st | st.stash.length > R} from rfl,
      ← PMF.toOuterMeasure_map_apply, hpush]
    exact pathORAM_stash_overflow_bound hN hZ mem₀ (Fin.take k.val hk ops) R
  rw [hev]
  have hunion := toOuterMeasure_toReal_le_card_mul μ (Finset.univ : Finset (Fin (q + 1))) B
    (E := E) (fun x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨k, Finset.mem_univ k, hk⟩) hBk
  simpa [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hunion

/-- Non-adaptive workload family choosing initial memory and fixed `q n`-step operations at security
parameter `n`. -/
structure StashOverflowInstance (N q : ℕ → ℕ) (Val : Type*) where
  /-- Initial logical memory at security parameter `n`. -/
  mem₀ : (n : ℕ) → Fin (N n) → Val
  /-- Fixed sequence of `q n` read/write operations at security parameter `n`. -/
  ops : (n : ℕ) → Fin (q n) → ORAMOp (N n) Val

/-- Non-adaptive, pre-populated single-endpoint stash-overflow experiment at security parameter
`n`. -/
@[expose] noncomputable def stashOverflowGame {N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (L Z R : ℕ → ℕ) (inst : StashOverflowInstance N q Val) (n : ℕ) : Game :=
  (pathORAMRunDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n)).map fun st =>
    decide (st.stash.length > R n)

/-- Non-adaptive, pre-populated all-time `q n`-step stash-overflow experiment at security
parameter `n`. -/
@[expose] noncomputable def allTimeStashOverflowGame {N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (L Z R : ℕ → ℕ) (inst : StashOverflowInstance N q Val) (n : ℕ) : Game :=
  allTimeOverflowDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **Non-adaptive single-endpoint concrete `Game.SuccWithin` bound**: for `N n ≤ 2 ^ L n` and
`5 ≤ Z n` starting from pre-populated `initPathORAMState`, endpoint stash overflow succeeds with
probability at most `42 * (3 / 5 : ℝ≥0) ^ R n` under any `Within` predicate. -/
theorem stashOverflow_succWithin {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → StashOverflowInstance N q Val → Prop}
    (hN : ∀ n, N n ≤ 2 ^ L n) (hZ : ∀ n, 5 ≤ Z n) :
    Game.SuccWithin (stashOverflowGame L Z R) Within
      (fun n _ => (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R n) := by
  intro n _ inst _
  rw [← NNReal.coe_le_coe, stashOverflowGame, Game.succProbability_map_eq_toOuterMeasure]
  simpa [ENNReal.toReal] using
    pathORAM_stash_overflow_bound (hN n) (hZ n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **Non-adaptive all-time concrete `Game.SuccWithin` union bound**: for `N n ≤ 2 ^ L n` and
`5 ≤ Z n` starting from pre-populated `initPathORAMState`, the probability of overflowing `R n` at
any step `0, …, q n` is at most `(q n + 1) * 42 * (3 / 5 : ℝ≥0) ^ R n` under any `Within`
predicate. -/
theorem allTimeStashOverflow_succWithin {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → StashOverflowInstance N q Val → Prop}
    (hN : ∀ n, N n ≤ 2 ^ L n) (hZ : ∀ n, 5 ≤ Z n) :
    Game.SuccWithin (allTimeStashOverflowGame L Z R) Within
      (fun n _ => ((q n + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R n)) := by
  intro n _ inst _
  rw [← NNReal.coe_le_coe, allTimeStashOverflowGame,
    show (Game.succProbability (allTimeOverflowDist (L := L n) (Z n) (inst.mem₀ n)
        (inst.ops n) (R n)) : ℝ) =
      ((allTimeOverflowDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n) (R n)).toOuterMeasure
        {true}).toReal by simp [Game.coe_succProbability]]
  simpa using pathORAM_allTime_stash_overflow_bound (hN n) (hZ n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **Single-step `< 1` regime threshold**: `42 * (3 / 5 : ℝ≥0) ^ R < 1 ↔ 8 ≤ R`. -/
theorem singleStepOverflowBound_lt_one_iff (R : ℕ) :
    (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R < 1 ↔ 8 ≤ R := by
  constructor
  · intro hlt
    by_contra hnot
    have hpow : (3 / 5 : ℝ≥0) ^ 7 ≤ (3 / 5 : ℝ≥0) ^ R :=
      pow_le_pow_of_le_one (by norm_num) (div_le_one_of_le₀ (by norm_num) (by norm_num))
        (by omega : R ≤ 7)
    have h7 : (1 : ℝ≥0) < (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 7 := by norm_num
    exact not_lt_of_ge (h7.le.trans (by gcongr)) hlt
  · intro hR8
    have hpow : (3 / 5 : ℝ≥0) ^ R ≤ (3 / 5 : ℝ≥0) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (div_le_one_of_le₀ (by norm_num) (by norm_num)) hR8
    have h8 : (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 8 < 1 := by norm_num
    exact (show (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R ≤ 42 * (3 / 5 : ℝ≥0) ^ 8 by gcongr).trans_lt h8

/-- **Concrete-to-asymptotic non-adaptive stash-overflow recovery**: for polynomial workloads `q n`,
polynomially lower-bounded stash thresholds `R n`, eventually `N n ≤ 2 ^ L n`, and eventually
`5 ≤ Z n` in the pre-populated `initPathORAMState` model, non-adaptive all-time stash overflow is
`Game.Indistinguishable` from `PMF.pure false` for any admissibility class. -/
theorem allTimeStashOverflow_indistinguishable_pure_false
    {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (hN : ∀ᶠ n in Filter.atTop, N n ≤ 2 ^ L n) (hZ : ∀ᶠ n in Filter.atTop, 5 ≤ Z n)
    (hq : PolynomiallyBounded q) (hR : PolynomiallyLowerBounded R)
    (Admissible : StashOverflowInstance N q Val → Prop) :
    Game.Indistinguishable (allTimeStashOverflowGame L Z R)
      (fun _ _ => PMF.pure false) Admissible := by
  intro inst _
  have hle : ∀ᶠ n in Filter.atTop,
      ((allTimeStashOverflowGame L Z R inst n).advantage (PMF.pure false) : ℝ) ≤
        ((q n : ℝ) + 1) * (42 * (3 / 5 : ℝ) ^ R n) := by
    filter_upwards [hN, hZ] with n hn hz
    rw [Game.advantage_pure_false, Game.coe_succProbability, ← PMF.toOuterMeasure_apply_singleton]
    exact pathORAM_allTime_stash_overflow_bound hn hz (inst.mem₀ n) (inst.ops n) (R n)
  negligible eventually hle

/-! ### Tree-Capacity Side-Condition Refutations -/

private theorem pathORAMRunDist_stash_overflow_eq_one_of_capacity_lt {L N Z q R : ℕ}
    {Val : Type*} [Inhabited Val] (hcap : Z * (2 ^ (L + 1) - 1) + R < N)
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    (pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R} = 1 := by
  refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun st hst => ?_
  simp only [pathORAMRunDist, PMF.support_bind, Set.mem_iUnion, PMF.mem_support_map_iff] at hst
  rcases hst with ⟨pm₀, -, fresh, -, rfl⟩
  have hge := pathORAMInvariant_stash_length_ge
    (pathORAM_correct (initPathORAMState_invariant Z pm₀ mem₀) ops fresh).2
  change R < _
  omega

/-- Refuting `Game.SuccWithin` for non-adaptive pre-populated `stashOverflowGame` under explicit
admissibility `hw : Within n r inst`, tree-capacity deficit
`Z n * (2 ^ (L n + 1) - 1) + R n < N n`, and `ε n r < 1`. In particular, `Z n = 0` with
`R n < N n ≤ 2 ^ L n` refutes omitting `5 ≤ Z`, and `Z n = 5` with excess `N n` refutes omitting
`N n ≤ 2 ^ L n`. -/
theorem not_stashOverflow_succWithin_of_capacity_lt {L N Z q R : ℕ → ℕ} {Val : Type*}
    [Inhabited Val] {Resource : Type*}
    {Within : ℕ → Resource → StashOverflowInstance N q Val → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (inst : StashOverflowInstance N q Val) (hw : Within n r inst)
    (hcap : Z n * (2 ^ (L n + 1) - 1) + R n < N n) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (stashOverflowGame L Z R) Within ε := by
  refine Game.SuccWithin.not_of_lt n r inst hw ?_
  have hs : Game.succProbability (stashOverflowGame L Z R inst n) = 1 := by
    rw [stashOverflowGame, Game.succProbability_map_eq_toOuterMeasure]
    simp only [decide_eq_true_eq]
    rw [pathORAMRunDist_stash_overflow_eq_one_of_capacity_lt hcap (inst.mem₀ n) (inst.ops n),
      ENNReal.toNNReal_one]
  rwa [hs]

/-- Capacity-based `Game.SuccWithin` refutation for non-adaptive pre-populated
`allTimeStashOverflowGame` under explicit admissibility `hw : Within n r inst`,
`Z n * (2 ^ (L n + 1) - 1) + R n < N n`, and `ε n r < 1`. Since `initPathORAMState` pre-populates
all `N n` blocks before step `0`, overflow triggers at step `0` (already for `q n = 0`). -/
theorem not_allTimeStashOverflow_succWithin_of_capacity_lt {L N Z q R : ℕ → ℕ} {Val : Type*}
    [Inhabited Val] {Resource : Type*}
    {Within : ℕ → Resource → StashOverflowInstance N q Val → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (inst : StashOverflowInstance N q Val) (hw : Within n r inst)
    (hcap : Z n * (2 ^ (L n + 1) - 1) + R n < N n) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (allTimeStashOverflowGame L Z R) Within ε := by
  refine Game.SuccWithin.not_of_lt n r inst hw ?_
  have hgt0 : ∀ pm₀, (initPathORAMState (L := L n) (Z n) pm₀ (inst.mem₀ n)).stash.length >
      R n := fun pm₀ => by
    have hge := pathORAMInvariant_stash_length_ge
      (initPathORAMState_invariant (L := L n) (Z n) pm₀ (inst.mem₀ n))
    omega
  have hall : Game.succProbability (allTimeStashOverflowGame L Z R inst n) = 1 := by
    refine Game.succProbability_eq_one_iff.mpr ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pm₀ _ =>
      Probability.PMF.map_eq_pure_iff.mpr fun fresh _ => decide_eq_true ⟨0, ?_⟩
    simpa [oramStates, oramRun] using hgt0 pm₀
  rwa [hall]

end Cslib.Crypto.Protocols.ORAM.PathORAM
