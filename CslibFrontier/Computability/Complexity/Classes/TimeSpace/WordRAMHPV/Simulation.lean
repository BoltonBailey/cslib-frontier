/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Oracle
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.TryC2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`)

Lowers `Cslib.WordRAM.HPV.evalHPV` to the explicit-stack multi-tape Turing machine body `hpvBody`
via `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`, and drives the resulting
space-bounded evaluator through a binary-exponential horizon-doubling loop via
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith_of_invariant` to establish
`RAMTIME B enc t ⊆ DSPACE enc t` for every `LinearSpaceBasis B` and `t` with `∀ n, n ≤ t n`.

The explicit-stack call-tree lowering is decomposed across `WordRAMHPV/Simulation/`:
`Core` (space caps, `Prop`-valued frame/CPU invariants, and CPS `SimRuns`/`SimStep` combinators),
`Oracle` (`oracleDispatch`), `Base` (`baseBody`/`baseRun`), `MidSplit` (`stepMidSplit` and
`combineRet`), `TryC1` (`tryC1Body`), and `TryC2` (`tryC2Body`).

## Main results

* `Cslib.WordRAM.HPV.evalHPV_inSpace`: for `LinearSpaceBasis B`, `evalHPV` at word width
  `w = logWidth k x.length` and budget `hpvBudgetMax T` is computable in space
  `O(hpvBudgetMax T * (w + Nat.log2 (T + 2) + 1) + 1)`.
* `Cslib.WordRAM.HPV.RAMTIME_subset_DSPACE`: for every `LinearSpaceBasis B`, every encoding `enc`,
  and every `t : ℕ → ℕ` satisfying `∀ n, n ≤ t n`, `RAMTIME B enc t ⊆ DSPACE enc t`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpaceWithOutput Turing.MultiTapeTM.CallStack

/-! ### Top-level recursive lowering (`evalHPV_inSpace`) -/

private lemma evalHPV_calls_strong {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (T_root : ℕ) (hw : 0 < w) (hx : x.length < 2 ^ w) (M : ℕ) :
    EvalSpec p w x T_root M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hOra := oracle_calls hw hx ih
    intro l L R targetA budget σL hBM hL hR htAw hBT hσ hlmem hPot
    exact baseBody_calls hOra ⟨hlmem, hL, hR, htAw, hBT, hσ, hBM, hPot⟩ (fun _ => by omega)
      fun _ _ => tryC2_calls ih hOra ⟨hlmem, hL, hR, htAw, hBT, hσ, hBM, hPot⟩

private lemma evalHPV_root_runs {B : Basis} {r : ℕ} (p : Program B r) {k : ℕ} (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    ∃ res : HPVRet,
      Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame (x, T) []
        ((evalFrame 0 T 0 (hpvBudgetMax T) (initCPU r).toTM, none), (w, 2 ^ w))
        (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
          Nat.log2 (encProd encBits encNat (x, T)).length + 32))
        (res, (w, 2 ^ w)) ∧
      res.toEval r = evalHPV p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) ∧
      res.endCPU.ValidRegs r := by
  set w := logWidth k x.length
  have hx : x.length < 2 ^ w :=
    (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hk))
  obtain ⟨res, hcalls, hv, heq⟩ :=
    evalHPV_calls_strong p w x T (Nat.mul_pos hk (Nat.succ_pos _)) hx (2 * hpvBudgetMax T) [] 0 T 0
      (hpvBudgetMax T) (initCPU r).toTM (by simp) (Nat.zero_le T) le_rfl (Nat.two_pow_pos w) le_rfl
      CPUBounded.init (fun _ h => by cases h) (by simp [nRootCap])
  exact ⟨res, by simpa only [cost_nil, Nat.sub_zero] using hpvCalls_runs hcalls,
    by simpa only [TMCPU.toCPU_toTM, oracleEnv_nil] using heq, hv.cpu.validRegs⟩

private lemma init_hpv_inSpace (r k : ℕ) :
    ComputableInSpaceWithOutput
      (fun q : List Bool × ℕ =>
        (evalFrame 0 q.2 0 (hpvBudgetMax q.2) (initCPU r).toTM,
          (logWidth k q.1.length, 2 ^ logWidth k q.1.length)))
      (encProd encBits encNat) (encProd encHPVFrame (encProd encNat encNat))
      (fun q => logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
        Nat.log2 (encProd encBits encNat q).length + 1) := by
  set S : List Bool × ℕ → ℕ := fun q =>
    logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
      Nat.log2 (encProd encBits encNat q).length + 1
  have _ := ((budget_id (enc := encNat) (.refl _)).comp_logSpace
    (ComputableInLogSpace.snd encBits encNat)).mono_le (S₁ := S) fun q => by dsimp only [S]; omega
  have _ := (hpvBudgetMax_inSpace.comp_logSpace
    (ComputableInLogSpace.snd encBits encNat)).mono_le (S₁ := S) fun q => by dsimp only [S]; omega
  have _ := ((logWidth_inSpace k).comp_logSpace
    (ComputableInLogSpace.fst encBits encNat)).mono_le (S₁ := S) fun q => by
      simp only [encBits_apply, S]; omega
  have _ := ((twoPowLogWidth_inSpace k).comp_logSpace
    (ComputableInLogSpace.fst encBits encNat)).mono_le (S₁ := S) fun q => by
      simp only [encBits_apply, S]; omega
  simp_rw [evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma evalHPV_cap_sum_le {B : Basis} {r k : ℕ} (p : Program B r) (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    let u := unitU w T
    let B₀ := hpvBudgetMax T
    (w + Nat.log2 x.length + (encNat T).length +
      Nat.log2 (encProd encBits encNat (x, T)).length + 1) +
      (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
        Nat.log2 (encProd encBits encNat (x, T)).length + 32)) +
      Nat.log2 (encProd encBits encNat (x, T)).length ≤
      (32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10)) *
        (B₀ * u + 1) := by
  dsimp only
  set w := logWidth k x.length
  set u := unitU w T
  set B₀ := hpvBudgetMax T
  have hB₀ := one_le_hpvBudgetMax T
  have hu := one_le_unitU w T
  have hwu := le_unitU_left w T
  have hlogx : Nat.log2 x.length ≤ w :=
    (Nat.log2_eq_log_two.trans_le (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ hk)
  have hlenT' : (encNat T).length ≤ Nat.log2 (T + 2) + 1 :=
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (Nat.log2_mono_le (by omega)) 1)
  have hlenT : (encNat T).length ≤ u := hlenT'.trans (log2_succ_le_unitU w T)
  have hlogp : Nat.log2 (encProd encBits encNat (x, T)).length ≤ u + 5 := by
    have hlen : (encProd encBits encNat (x, T)).length =
        2 * x.length + ((encNat T).length + 1) := by
      enc_len
    have := Nat.log2_add_le_sum (2 * x.length) ((encNat T).length + 1)
    have := Nat.log2_two_mul_le x.length
    have := Nat.log2_le_self ((encNat T).length + 1)
    simp only [hlen, u, unitU] at *
    omega
  have hu_le : u ≤ B₀ * u := Nat.le_mul_of_pos_left u hB₀
  have hF := Nat.mul_le_mul_left (frameBaseConst p) hu_le
  have hR := Nat.mul_le_mul_left (64 * (r + (encNat (programPCBound p)).length + 10)) hu_le
  unfold nRootCap stepSlope wFrameCap wRetCap
  nlinarith

/-- **Lowered `evalHPV` in multi-tape TM space.** For any `LinearSpaceBasis B`, width multiplier
`k > 0`, and fixed Word-RAM program `p`, there is a function `evalTM` computable on a multi-tape TM
within space `O(hpvBudgetMax T * (logWidth k x.length + Nat.log2 (T + 2) + 1) + 1)` that agrees
with `evalHPV` at word size `logWidth k x.length` and root budget `hpvBudgetMax T`. -/
theorem evalHPV_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r k : ℕ} (hk : 0 < k)
    (p : Program B r) :
    ∃ evalTM : List Bool × ℕ → HPVRet,
      ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
        (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1) ∧
      ∀ q : List Bool × ℕ,
        (evalTM q).toEval r =
          evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r) ∧
        (evalTM q).endCPU.ValidRegs r := by
  classical
  let fPair (q : List Bool × ℕ) : HPVRet × (ℕ × ℕ) :=
    (Classical.choose (evalHPV_root_runs p hk q.1 q.2),
      (logWidth k q.1.length, 2 ^ logWidth k q.1.length))
  have hrec := recWithRuns (init_hpv_inSpace r k) (hpvBody_inSpace hB p) fun q => by
    simpa only [fPair] using (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).1
  refine ⟨fun q => (fPair q).1, (fst' hrec).weaken
    ⟨32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10),
      fun q => (evalHPV_cap_sum_le p hk q.1 q.2).trans (Nat.le_add_right _ _)⟩, fun q =>
    (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).2⟩

/-! ### Horizon-doubling driver and `RAMTIME B enc t ⊆ DSPACE enc t` -/

private lemma natDouble_inLogSpace :
    ComputableInLogSpace (fun n : ℕ => 2 * n) encNat encNat :=
  ComputableInLogSpace.of_isEmpty_ite 0
    (fun n hn => by simp [Nat.bits_eq_nil.mp (by simpa [encNat_apply] using hn)])
    (ComputableInLogSpace.append (ComputableInLogSpace.const (encMid := encBool) false)
      (ComputableInLogSpace.of_eq fun _ : {n : ℕ // (encNat n).isEmpty = false} => rfl)
      fun ⟨n, hn⟩ => by
        have hne : n ≠ 0 := fun h0 => by simp [h0] at hn
        simp only [Function.comp_apply, encNat_apply, encBool_apply, List.singleton_append,
          Nat.bit0_bits n hne]
        rfl)

private def hpvStep (evalTM : List Bool × ℕ → HPVRet) (q : (ℕ × HPVRet) × List Bool) :
    Option (ℕ × HPVRet) :=
  if q.1.2.ok && !q.1.2.endCPU.faulted && q.1.2.endCPU.halted then none
  else some (2 * q.1.1, evalTM (q.2, 2 * q.1.1))

private lemma hpvStep_eq_some_imp {evalTM : List Bool × ℕ → HPVRet} {st st' : ℕ × HPVRet}
    {x : List Bool} (hs : hpvStep evalTM (st, x) = some st') :
    st' = (2 * st.1, evalTM (x, 2 * st.1)) :=
  (by simpa [hpvStep] using hs : _ ∧ (2 * st.1, evalTM (x, 2 * st.1)) = st').2.symm

private lemma hpvStep_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ}
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (hpvStep evalTM) (encProd (encProd encNat encHPVRet) encBits)
      (encSilentOption (encProd encNat encHPVRet))
      (fun q => hpvBudgetMax (2 * q.1.1) *
        (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
        (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1) := by
  set Bs : (ℕ × HPVRet) × List Bool → ℕ := fun q =>
    hpvBudgetMax (2 * q.1.1) * (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
      (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1
  have _ := budget_registers (⟨1, fun q => by dsimp only [Bs]; omega⟩ :
    CoversContext (encProd encNat encHPVRet) encBits Bs)
  have _ := (hevalTM.comp_logSpace
    (ComputableInLogSpace.pair (ComputableInLogSpace.snd (encProd encNat encHPVRet) encBits)
      (natDouble_inLogSpace.comp' ((ComputableInLogSpace.fst encNat encHPVRet).comp'
        (ComputableInLogSpace.fst (encProd encNat encHPVRet) encBits))))).weaken (S₁ := Bs)
    ⟨5, fun q => by
      have := Turing.MultiTapeTM.log2_length_encProd_le (encProd encNat encHPVRet) encBits q
      dsimp only [Bs]; omega⟩
  space [hpvStep, TMCPU.faulted, TMCPU.halted]

private lemma hpvInit_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ} (hk : 0 < k)
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (fun x : List Bool => (1, evalTM (x, 1)))
      encBits (encProd encNat encHPVRet) (fun x => logWidth k x.length + 1) :=
  budget_prod (budget_const 1) <|
    (hevalTM.comp_logSpace (ComputableInLogSpace.pair ComputableInLogSpace.id
      (ComputableInLogSpace.const 1))).weaken ⟨hpvBudgetMax 1 * 4 + 4, fun x => by
        have hlogx : Nat.log2 x.length ≤ logWidth k x.length :=
          (Nat.log2_eq_log_two.trans_le (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ hk)
        simp only [encBits_apply, show (1 + 2).log2 = 1 from rfl]
        nlinarith⟩

private lemma evalTM_of_executes {B : Basis} {r k v m : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {x : List Bool}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) (T : ℕ) :
    (evalTM (x, T)).ok = true ∧
      (m ≤ T → (evalTM (x, T)).endCPU.faulted = false ∧ (evalTM (x, T)).endCPU.halted = true) ∧
      ((evalTM (x, T)).endCPU.faulted = false →
        (evalTM (x, T)).endCPU.halted = true → (evalTM (x, T)).endCPU.pc = v) := by
  set w := logWidth k x.length
  obtain ⟨hnf, hmemB, hhalt, huniq⟩ := execTrace_of_executes hex hfit
  have hE_le : (internalLoads p w (execTrace p w (initCPU r) (initMem x)) 0 T).card ≤ T :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hok := evalHPV_complete p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x)
    (fun _ _ _ _ _ => oracleHPV_nil ..) (fun j _ => hnf j) (fun j _ a => hmemB j a)
    (hpvPhi_le_hpvBudgetMax (by simpa only [Nat.sub_zero] using hE_le))
  have hs := evalHPV_sound p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x)
    (fun _ _ _ _ _ => oracleHPV_nil ..) hok
  have hcpuTM : (evalTM (x, T)).endCPU.toCPU r = (execTrace p w (initCPU r) (initMem x) T).1 := by
    simpa only [HPVRet.toEval, Nat.sub_zero] using
      (congrArg EvalRet.endCPU (hevalTM_eq (x, T))).trans hs.2.1
  refine ⟨by simpa [HPVRet.toEval] using (congrArg EvalRet.ok (hevalTM_eq (x, T))).trans hok,
    fun hmT => ?_,
    fun hnfT hhT => huniq T _ (hcpuTM.symm.trans (by simp [TMCPU.toCPU, hnfT, hhT]))⟩
  have hh := hcpuTM.trans (hhalt T hmT)
  cases hfl : (evalTM (x, T)).endCPU.faulted <;> cases hhl : (evalTM (x, T)).endCPU.halted <;>
    simp_all [TMCPU.toCPU]

private lemma hpvLoop_terminates_aux {B : Basis} {r k c : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {t : ℕ → ℕ}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (x : List Bool) {v m : ℕ} (hm : m ≤ c * t x.length + c)
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) :
    ∀ rem : ℕ, ∀ st : ℕ × HPVRet,
      1 ≤ st.1 → st.1 ≤ 2 * (c * t x.length + c) + 2 → st.2 = evalTM (x, st.1) →
      2 * (c * t x.length + c) + 2 - st.1 ≤ rem →
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, x)).getD st
      ∃ N : ℕ, hpvStep evalTM (G^[N] st, x) = none ∧
        (∀ j < N, (hpvStep evalTM (G^[j] st, x)).isSome = true) ∧
        ∀ j ≤ N, 1 ≤ (G^[j] st).1 ∧ (G^[j] st).1 ≤ 2 * (c * t x.length + c) + 2 ∧
          (G^[j] st).2 = evalTM (x, (G^[j] st).1)
  | 0, st, h1, hle, hev, hrem => by
    have hspec := evalTM_of_executes hevalTM_eq hex hfit st.1
    have ⟨hnf, hh⟩ := hspec.2.1 (by omega)
    exact ⟨0, by simp [hpvStep, hev, hspec.1, hnf, hh], fun _ hj => by omega,
      fun j hj => Nat.le_zero.mp hj ▸ ⟨h1, hle, hev⟩⟩
  | rem + 1, st, h1, hle, hev, hrem => by
    cases hs : hpvStep evalTM (st, x) with
    | none =>
      exact ⟨0, hs, fun _ hj => by omega, fun j hj => Nat.le_zero.mp hj ▸ ⟨h1, hle, hev⟩⟩
    | some st' =>
      have hlt_m : st.1 < m := by
        by_contra hm_le
        have hspec := evalTM_of_executes hevalTM_eq hex hfit st.1
        have ⟨hnf, hh⟩ := hspec.2.1 (Nat.le_of_not_lt hm_le)
        simp [hpvStep, hev, hspec.1, hnf, hh] at hs
      obtain rfl := hpvStep_eq_some_imp hs
      obtain ⟨N, hN, hltN, hbdN⟩ := hpvLoop_terminates_aux hevalTM_eq x hm hex hfit rem
        (2 * st.1, evalTM (x, 2 * st.1)) (by omega) (by omega) rfl (by omega)
      refine ⟨N + 1, by simpa [Function.iterate_succ_apply, hs] using hN, ?_, ?_⟩
      · rintro (_ | j) hj
        · simp [hs]
        · simpa [Function.iterate_succ_apply, hs] using hltN j (by omega)
      · rintro (_ | j) hj
        · exact ⟨h1, hle, hev⟩
        · simpa [Function.iterate_succ_apply, hs] using hbdN j (by omega)

private lemma hpvStep_budget_le {k c c_ev K_mul : ℕ} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n)
    (hK_mul : ∀ n T, T ≤ 2 * ((2 * c + 1) * t n + (2 * c + 1)) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + 1) ≤ K_mul * t n + K_mul)
    {evalTM : List Bool × ℕ → HPVRet}
    (hev_len : ∀ q : List Bool × ℕ,
      (encHPVRet (evalTM q)).length ≤
        c_ev * (hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 2))
    {x : List Bool} {st : ℕ × HPVRet} (h1 : 1 ≤ st.1)
    (hle : st.1 ≤ 2 * (c * t x.length + c) + 2) (hev : st.2 = evalTM (x, st.1)) :
    hpvBudgetMax (2 * st.1) * (logWidth k x.length + Nat.log2 (2 * st.1 + 2) + 1) +
      (encProd encNat encHPVRet st).length + Nat.log2 (encBits x).length + 1 ≤
      (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t x.length +
        (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) := by
  have hM1 := hK_mul x.length st.1 (by nlinarith)
  have hM2 := hK_mul x.length (2 * st.1) (by nlinarith)
  have hlen_ev : (encHPVRet st.2).length ≤ c_ev * (K_mul * t x.length + K_mul + 2) :=
    hev ▸ (hev_len (x, st.1)).trans (Nat.mul_le_mul_left _ (by dsimp only; omega))
  have hlen_st1 : (encNat st.1).length ≤ Nat.log2 (2 * st.1 + 2) + 1 :=
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (Nat.log2_mono_le (by omega)) 1)
  have hu2_ge : Nat.log2 (2 * st.1 + 2) + 1 ≤
      hpvBudgetMax (2 * st.1) * (logWidth k x.length + Nat.log2 (2 * st.1 + 2) + 1) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (one_le_hpvBudgetMax _))
  have hlog_enc : Nat.log2 x.length ≤ t x.length := (Nat.log2_le_self _).trans (ht x.length)
  have hprod : (encProd encNat encHPVRet st).length =
      2 * (encNat st.1).length + (encHPVRet st.2).length + 1 := by enc_len
  simp only [hprod, encBits_apply]
  nlinarith

private lemma hpvLoop_inSpace {B : Basis} {α : Type} {enc : α ↪ List Bool}
    {r k c : ℕ} (hk : 0 < k) (p : Program B r) {evalTM : List Bool × ℕ → HPVRet}
    {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) {A : Set α}
    (hevalTM_space : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1))
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hp : ∀ a : α, ∃ v m : ℕ, m ≤ c * t (enc a).length + c ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) ∧
      Executes (logWidth k (enc a).length) p (State.init ((enc a).map Bool.toNat)) v m ∧
      InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat)) :
    ∃ (f : α → Bool) (S_tot : ℕ),
      ComputableInSpaceWithOutput f enc encBool (fun a => S_tot * t (enc a).length + S_tot) ∧
      ∀ a, a ∈ A ↔ f a = true := by
  classical
  let B_t (a : α) : ℕ := 2 * (c * t (enc a).length + c) + 2
  have hterm (a : α) :=
    let ⟨_, _, hm, _, _, hex, hfit⟩ := hp a
    hpvLoop_terminates_aux hevalTM_eq (enc a) hm hex hfit (B_t a)
      (1, evalTM (enc a, 1)) (by omega) (by omega) rfl (Nat.sub_le _ _)
  let N_of (a : α) : ℕ := Classical.choose (hterm a)
  let G (a : α) (st : ℕ × HPVRet) : ℕ × HPVRet := (hpvStep evalTM (st, enc a)).getD st
  let finalSt (a : α) : ℕ × HPVRet := (G a)^[N_of a] (1, evalTM (enc a, 1))
  have hspec (a : α) := Classical.choose_spec (hterm a)
  have ⟨_, c_ev, _, hev_len⟩ := hevalTM_space
  obtain ⟨K_mul, hK_mul⟩ := hpvBudgetMax_mul_unit_le k (2 * c + 1) 1
  let S_step : ℕ := 3 * K_mul + c_ev * K_mul + 2 * c_ev + 8
  let Inv (a : α) (n : ℕ) (st : ℕ × HPVRet) : Prop :=
    ∃ j ≤ N_of a, st = (G a)^[j] (1, evalTM (enc a, 1)) ∧ n = B_t a - st.1
  refine ⟨fun a => decide ((finalSt a).2.endCPU.pc = 1), k + S_step + 2,
    (budget_comp_linear (show ComputableInSpaceWithOutput
        (fun st : ℕ × HPVRet => decide (st.2.endCPU.pc = 1)) (encProd encNat encHPVRet) encBool
        fun st => (encProd encNat encHPVRet st).length by
          have _ := budget_id (enc := encProd encNat encHPVRet) (.refl _)
          space)
      (loopWith_of_invariant (f := finalSt) (B := fun a => S_step * t (enc a).length + S_step) Inv
        ((hpvInit_inSpace hk hevalTM_space).of_encIn_eq enc fun _ => rfl)
        ((hpvStep_inSpace hevalTM_space).of_encIn_eq
          (encIn' := encProd (encProd encNat encHPVRet) enc)
          (fun q => (q.1, enc q.2)) fun _ => rfl)
        (fun a => ⟨B_t a - 1, 0, Nat.zero_le _, rfl, rfl⟩)
        (fun a _ st st' ⟨j, hj, hst, hn⟩ hstep => by
          have hj_lt : j < N_of a := lt_of_le_of_ne hj fun hEq =>
            Option.some_ne_none st' ((by simpa only [hst, hEq] using hstep :
              hpvStep evalTM (finalSt a, enc a) = some st').symm.trans (hspec a).1)
          obtain rfl := hpvStep_eq_some_imp hstep
          dsimp only [G] at hst
          have hbd := hst ▸ (hspec a).2.2 j hj
          have hbd' := (hspec a).2.2 (j + 1) hj_lt
          simp only [Function.iterate_succ_apply', ← hst, hstep, Option.getD_some] at hbd'
          exact ⟨B_t a - (2 * st.1), by dsimp only [B_t] at hn ⊢; omega, j + 1, hj_lt,
            by simp [G, Function.iterate_succ_apply', ← hst, hstep], rfl⟩)
        (fun a _ st ⟨j, hj, hst, _⟩ hnone => show st = finalSt a from
          (eq_or_lt_of_le hj).elim (fun h => by rw [hst, h]) fun hlt =>
            (by simpa [G, ← hst, hnone] using (hspec a).2.1 j hlt : False).elim)
        (fun a _ _ ⟨j, hj, hst, _⟩ =>
          have hbd := hst ▸ (hspec a).2.2 j hj
          hpvStep_budget_le ht (fun n' T' hT' => hK_mul t n' T' (ht n') hT') hev_len
            hbd.1 hbd.2.1 hbd.2.2))).weaken ⟨1, fun a => ?_⟩, fun a => ?_⟩
  · have hlogw : logWidth k (enc a).length = k * (Nat.log2 (enc a).length + 1) := by
      rw [logWidth, Nat.log2_eq_log_two]
    dsimp only; nlinarith [Nat.log2_le_self (enc a).length, ht (enc a).length]
  · obtain ⟨v, _, _, _, hiff, hex, hfit⟩ := hp a
    obtain ⟨hnone, -, hbd⟩ := hspec a
    obtain ⟨_, hnf, hh⟩ : (finalSt a).2.ok = true ∧ (finalSt a).2.endCPU.faulted = false ∧
        (finalSt a).2.endCPU.halted = true := by
      change (if (finalSt a).2.ok && !(finalSt a).2.endCPU.faulted && (finalSt a).2.endCPU.halted
        then none else some _) = none at hnone
      simpa [and_assoc] using hnone
    have hev : (finalSt a).2 = evalTM (enc a, (finalSt a).1) := (hbd (N_of a) le_rfl).2.2
    simpa only [decide_eq_true_eq, hev,
      (evalTM_of_executes hevalTM_eq hex hfit (finalSt a).1).2.2 (hev ▸ hnf) (hev ▸ hh)] using
      hiff.symm

/-- **Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`).**
For every Word-RAM instruction basis `B` satisfying `LinearSpaceBasis B`, every binary encoding
`enc : α ↪ List Bool`, and every time bound `t : ℕ → ℕ` with `∀ n, n ≤ t n`,
`RAMTIME B enc t ⊆ DSPACE enc t`. -/
theorem RAMTIME_subset_DSPACE {B : Basis} (hB : LinearSpaceBasis B) {α : Type}
    {enc : α ↪ List Bool} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    RAMTIME B enc t ⊆ DSPACE enc t := by
  rintro A ⟨c, k, hk, r, p, hp, _⟩
  obtain ⟨evalTM, hevalTM_space, hevalTM_eq⟩ := evalHPV_inSpace hB hk p
  obtain ⟨f, S_tot, ⟨time, C, hf_ts, _⟩, hf_iff⟩ :=
    hpvLoop_inSpace hk p ht hevalTM_space (fun q => (hevalTM_eq q).1) fun a => by
      have hw : 0 < logWidth k (enc a).length := Nat.mul_pos hk (Nat.succ_pos _)
      have hfit : InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat) :=
        ⟨by
          rw [List.length_map]
          exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hk)),
         fun v hv => let ⟨b, _, hb⟩ := List.mem_map.mp hv
            hb ▸ (Bool.toNat_le b).trans_lt (Nat.one_lt_two_pow_iff.mpr hw.ne')⟩
      obtain ⟨v, m, hex, hm, hv1, hiff⟩ := hp a _ le_rfl hfit
      exact ⟨v, m, hm, hv1, hiff, hex, hfit⟩
  exact mem_DSPACE_iff.mpr ⟨C * S_tot, C * S_tot + C, time,
    decidableInTimeAndSpace_iff.mpr ⟨f, hf_ts.mono (fun _ => le_rfl) fun a => by
      dsimp only
      nlinarith, hf_iff⟩⟩

end Cslib.WordRAM.HPV
