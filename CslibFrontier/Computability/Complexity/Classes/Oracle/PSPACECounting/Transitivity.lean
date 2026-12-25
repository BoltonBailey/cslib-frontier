/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.OracleLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Oracle transitivity for relativized polynomial space

If an oracle language `B` lies in `PSPACE^A`, then every function computable in polynomial space
relative to `B` is computable in polynomial space relative to `A`
(`Cslib.Complexity.ComputableInPolySpaceWithOracle.of_mem_PSPACEWithOracle`).

The simulation maintains a two-level configuration `TwoLevelConfig` consisting of the outer
`B`-oracle machine's `FiniteConfig` together with an optional active `FiniteConfig` of the inner
`A`-oracle decider for `B`. Whenever the outer machine reaches a query instruction, the inner
machine is launched on its pending request and stepped against `A` until it halts; its one-bit
output is then installed into the outer machine via `Turing.MultiTapePTM.receiveBit`. Because the
outer machine's space bound bounds every pending query length by a polynomial in `|input a|`, both
configurations remain polynomially bounded at every step, and
`ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop` compiles the two-level transition system
into a single `MultiTapePTM` witnessing `ComputableInPolySpaceWithOracle A`.

## Main results

* `Cslib.Complexity.ComputableInPolySpaceWithOracle.of_mem_PSPACEWithOracle`: if
  `B ∈ PSPACEWithOracle A encBits`, then `ComputableInPolySpaceWithOracle B` embeds into
  `ComputableInPolySpaceWithOracle A`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
  (oracle Turing machine setup)
-/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeMachine (FiniteConfig)

/-! ### Two-level simulation state -/

/-- Two-level configuration for simulating an outer `B`-oracle machine using an inner `A`-oracle
decider for `B`. -/
private structure TwoLevelConfig (kB kA : ℕ) (StateB StateA : Type) where
  /-- Current configuration of the outer `B`-oracle machine. -/
  outer : FiniteConfig kB Bool StateB Unit
  /-- Active configuration of the inner `A`-oracle decider while answering a query, or `none`. -/
  inner : Option (FiniteConfig kA Bool StateA Unit)

noncomputable section
variable {kB kA : ℕ} {StateB StateA : Type} [Finite StateB] [Finite StateA]

/-- Framed encoding of `TwoLevelConfig` as `(outer, inner)` via `encSilentOption`. -/
private enc_structure encTwoLevelConfig : TwoLevelConfig kB kA StateB StateA where
  outer : (encFiniteConfig (k := kB) (State := StateB) (Oracle := Unit)),
  inner : (encSilentOption (encFiniteConfig (k := kA) (State := StateA) (Oracle := Unit)))

end

attribute [local fun_prop]
  encTwoLevelConfig_outer_polyTime encTwoLevelConfig_inner_polyTime encTwoLevelConfig_mk_polyTime

/-- Initial two-level configuration for input word `x`. -/
private def twoLevelInit {kB kA : ℕ} {StateB StateA : Type}
    (machineB : MultiTapePTM kB Bool StateB Unit) (x : List Bool) :
    TwoLevelConfig kB kA StateB StateA :=
  ⟨FiniteConfig.init machineB.initial x, none⟩

/-- Terminal test: no inner query is running and the outer machine has halted. -/
private def twoLevelDone {kB kA : ℕ} {StateB StateA : Type}
    (st : TwoLevelConfig kB kA StateB StateA) : Bool :=
  st.inner.isNone && st.outer.tapes.state.isNone

/-- Query word forwarded to `A`: the inner machine's pending request when active, else `[]`. -/
private def twoLevelQuery {kB kA : ℕ} {StateB StateA : Type}
    (machineA : MultiTapePTM kA Bool StateA Unit)
    (st : TwoLevelConfig kB kA StateB StateA) : List Bool :=
  match st.inner with
  | some cfgA => machineA.pendingRequest cfgA
  | none => []

/-- One local or oracle-answered transition of the two-level simulator. -/
private def twoLevelStep {kB kA : ℕ} {StateB StateA : Type}
    (machineB : MultiTapePTM kB Bool StateB Unit)
    (machineA : MultiTapePTM kA Bool StateA Unit)
    (p : TwoLevelConfig kB kA StateB StateA × Bool) :
    TwoLevelConfig kB kA StateB StateA :=
  let st := p.1
  match st.inner with
  | none =>
    if st.outer.tapes.state.isNone then st
    else if (machineB.pendingQuery st.outer).isSome then
      ⟨st.outer, some (FiniteConfig.init machineA.initial (machineB.pendingRequest st.outer))⟩
    else
      ⟨machineB.localStep st.outer, none⟩
  | some cfgA =>
    if cfgA.tapes.state.isNone then
      ⟨machineB.receiveBit (st.outer, cfgA.tapes.output.headD false), none⟩
    else
      ⟨st.outer, some (machineA.replyStep cfgA p.2)⟩

/-! ### Polynomial-time certificates for the two-level operations -/

/-- `twoLevelInit` is polynomial-time in the encoded input. -/
private lemma twoLevelInit_polyTime {α : Type} {kB kA : ℕ} {StateB StateA : Type}
    [Finite StateB] [Finite StateA] {input : α ↪ List Bool}
    (machineB : MultiTapePTM kB Bool StateB Unit) :
    ComputableInPolyTime (fun a => twoLevelInit (kA := kA) (StateA := StateA) machineB (input a))
      input encTwoLevelConfig :=
  encTwoLevelConfig_mk_polyTime
    (ComputableInPolyTime.finiteConfig_init
      (ComputableInPolyTime.of_eq (encIn := input) (encOut := encBits) fun _ => rfl)
      machineB.initial)
    (.const none)

/-- `twoLevelDone`, `twoLevelQuery`, and extracting the outer output are polynomial-time. -/
private lemma twoLevelObs_polyTime {kB kA : ℕ} {StateB StateA : Type}
    [Finite StateB] [Finite StateA]
    (machineA : MultiTapePTM kA Bool StateA Unit) :
    ComputableInPolyTime (twoLevelDone (kB := kB) (kA := kA) (StateB := StateB) (StateA := StateA))
      encTwoLevelConfig encBool ∧
    ComputableInPolyTime (twoLevelQuery (kB := kB) (StateB := StateB) machineA)
      encTwoLevelConfig encBits ∧
    ComputableInPolyTime (fun st : TwoLevelConfig kB kA StateB StateA => st.outer.tapes.output)
      encTwoLevelConfig encBits := by
  have _ := machineA.pendingRequest_pt
  have _ : ComputableInPolyTime (Option.isNone (α := StateB))
      (encFinite (Option StateB)) encBool := .of_finite _
  refine ⟨by realize_ppt [twoLevelDone], by realize_ppt [twoLevelQuery], by realize_ppt⟩

/-- `twoLevelStep` is polynomial-time in `(st, bit)`. -/
private lemma twoLevelStep_polyTime {kB kA : ℕ} {StateB StateA : Type}
    [Finite StateB] [Finite StateA]
    (machineB : MultiTapePTM kB Bool StateB Unit)
    (machineA : MultiTapePTM kA Bool StateA Unit) :
    ComputableInPolyTime (twoLevelStep machineB machineA)
      (encProd encTwoLevelConfig encBool) encTwoLevelConfig := by
  have _ := machineB.pendingQuery_pt
  have _ := machineB.pendingRequest_pt
  have _ := machineB.localStep_pt
  have _ := machineB.receiveBit_pt
  have _ := machineA.replyStep_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Unit × StateB))
      (encFinite (Option (Unit × StateB))) encBool := .of_finite _
  have _ : ComputableInPolyTime (Option.isNone (α := StateB))
      (encFinite (Option StateB)) encBool := .of_finite _
  have _ : ComputableInPolyTime (Option.isNone (α := StateA))
      (encFinite (Option StateA)) encBool := .of_finite _
  realize_ppt [twoLevelStep]

/-! ### Exact simulation invariants -/

/-- Completing an inner `machineA` run on query `q` takes `T_A + 1` loop steps and installs the
resulting bit into `outer`, visiting only reachable configurations of `machineA` on `q`. -/
private lemma twoLevelStep_inner_run {kB kA : ℕ} {StateB StateA : Type}
    {A : Set (List Bool)}
    (machineB : MultiTapePTM kB Bool StateB Unit)
    (machineA : MultiTapePTM kA Bool StateA Unit)
    (outer : FiniteConfig kB Bool StateB Unit) (q : List Bool) {T_A : ℕ} {b : Bool}
    (hA_live : ∀ j < T_A, ((machineA.answerStep (languageOracle A))^[j]
      (FiniteConfig.init machineA.initial q)).tapes.state ≠ none)
    (hA_halt : ((machineA.answerStep (languageOracle A))^[T_A]
      (FiniteConfig.init machineA.initial q)).tapes.state = none)
    (hA_out : ((machineA.answerStep (languageOracle A))^[T_A]
      (FiniteConfig.init machineA.initial q)).tapes.output = [b]) :
    let step := oracleLoopStep A twoLevelDone (twoLevelQuery machineA)
      (twoLevelStep machineB machineA)
    let st₀ : TwoLevelConfig kB kA StateB StateA :=
      ⟨outer, some (FiniteConfig.init machineA.initial q)⟩
    step^[T_A + 1] st₀ = ⟨machineB.receiveBit (outer, b), none⟩ ∧
    ∀ j ≤ T_A, step^[j] st₀ =
      ⟨outer, some ((machineA.answerStep (languageOracle A))^[j]
        (FiniteConfig.init machineA.initial q))⟩ := by
  classical
  intro step st₀
  have horacle : languageOracle (Operation := Unit) A = fun p => [decide (p.2 ∈ A)] :=
    funext (languageOracle_apply A)
  have hrun : ∀ j ≤ T_A, step^[j] st₀ =
      ⟨outer, some ((machineA.answerStep (languageOracle A))^[j]
        (FiniteConfig.init machineA.initial q))⟩ := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), Function.iterate_succ_apply']
      set cfg := (machineA.answerStep (languageOracle A))^[j]
        (FiniteConfig.init machineA.initial q)
      have hlive : cfg.tapes.state.isNone = false :=
        Option.isNone_eq_false_iff.mpr (Option.ne_none_iff_isSome.mp
          (hA_live j (Nat.lt_of_succ_le hj)))
      dsimp only [step, oracleLoopStep, twoLevelDone, twoLevelQuery, twoLevelStep]
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlive]
      rw [show machineA.answerStep (languageOracle A) cfg =
          machineA.replyStep cfg (decide (machineA.pendingRequest cfg ∈ A)) by
        simpa only [horacle] using
          (machineA.replyStep_pendingRequest (fun w => decide (w ∈ A)) cfg).symm]
      congr 2
  refine ⟨?_, hrun⟩
  rw [Function.iterate_succ_apply', hrun T_A le_rfl]
  dsimp only [step, oracleLoopStep, twoLevelDone, twoLevelQuery, twoLevelStep]
  simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hA_halt,
    Option.isNone_none, hA_out, List.headD_cons]

/-- Simulating `m` outer steps of `machineB` against `languageOracle B` reaches the exact `m`-th
configuration of `machineB`, visiting only reachable outer configurations and inner configurations
launched on their pending requests. -/
private lemma twoLevelStep_outer_run {kB kA : ℕ} {StateB StateA : Type}
    {A B : Set (List Bool)}
    (machineB : MultiTapePTM kB Bool StateB Unit)
    (machineA : MultiTapePTM kA Bool StateA Unit)
    (hA_dec : ∀ q, ∃ T_A,
      ((machineA.answerStep (languageOracle A))^[T_A]
        (FiniteConfig.init machineA.initial q)).tapes.state = none ∧
      ((machineA.answerStep (languageOracle A))^[T_A]
        (FiniteConfig.init machineA.initial q)).tapes.output =
          open Classical in [decide (q ∈ B)])
    (x : List Bool) (m : ℕ) :
    let step := oracleLoopStep A twoLevelDone (twoLevelQuery machineA)
      (twoLevelStep machineB machineA)
    let st₀ : TwoLevelConfig kB kA StateB StateA := twoLevelInit machineB x
    ∃ N,
      step^[N] st₀ = ⟨(machineB.answerStep (languageOracle B))^[m]
        (FiniteConfig.init machineB.initial x), none⟩ ∧
      ∀ t ≤ N, ∃ m' ≤ m,
        let outer' := (machineB.answerStep (languageOracle B))^[m']
          (FiniteConfig.init machineB.initial x)
        (step^[t] st₀).outer = outer' ∧
        ((step^[t] st₀).inner = none ∨
          ∃ j, (step^[t] st₀).inner = some ((machineA.answerStep (languageOracle A))^[j]
            (FiniteConfig.init machineA.initial (machineB.pendingRequest outer')))) := by
  classical
  intro step st₀
  have horacleB : languageOracle (Operation := Unit) B = fun p => [decide (p.2 ∈ B)] :=
    funext (languageOracle_apply B)
  induction m with
  | zero =>
    exact ⟨0, rfl, fun t ht => ⟨0, le_rfl, by rw [Nat.eq_zero_of_le_zero ht]; rfl,
      Or.inl (by rw [Nat.eq_zero_of_le_zero ht]; rfl)⟩⟩
  | succ m ih =>
    obtain ⟨N, hN, hinv⟩ := ih
    set cfg := (machineB.answerStep (languageOracle B))^[m] (FiniteConfig.init machineB.initial x)
    have hstepB := machineB.answerStep_bit (fun w => decide (w ∈ B)) cfg
    rw [← horacleB] at hstepB
    have hcfg_succ := Function.iterate_succ_apply' (machineB.answerStep (languageOracle B)) m
      (FiniteConfig.init machineB.initial x)
    rw [hcfg_succ]
    have hlift (t : ℕ) (ht : t ≤ N) : ∃ m' ≤ m + 1, _ :=
      let ⟨m', hm', h⟩ := hinv t ht; ⟨m', Nat.le_succ_of_le hm', h⟩
    cases hstate : cfg.tapes.state with
    | none =>
      rw [show machineB.answerStep (languageOracle B) cfg = cfg by
        simp only [MultiTapePTM.answerStep, hstate]]
      exact ⟨N, hN, hlift⟩
    | some _ =>
      cases hq : (machineB.pendingQuery cfg).isSome with
      | false =>
        have hloc : machineB.answerStep (languageOracle B) cfg = machineB.localStep cfg := by
          simpa only [hq, Bool.false_eq_true, ↓reduceIte] using hstepB
        have hN1 : step^[N + 1] st₀ = ⟨machineB.localStep cfg, none⟩ := by
          rw [Function.iterate_succ_apply', hN]
          dsimp only [step, oracleLoopStep, twoLevelDone, twoLevelQuery, twoLevelStep]
          simp only [Option.isNone_none, Bool.true_and, hstate, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte, hq]
        rw [hloc]
        refine ⟨N + 1, hN1, fun t ht => (Nat.le_or_eq_of_le_succ ht).elim (hlift t) fun h =>
          ⟨m + 1, le_rfl, by rw [h, hN1, hcfg_succ, hloc], Or.inl (by rw [h, hN1])⟩⟩
      | true =>
        set q := machineB.pendingRequest cfg
        have hrec : machineB.answerStep (languageOracle B) cfg =
            machineB.receiveBit (cfg, decide (q ∈ B)) := by
          simpa only [hq, ↓reduceIte, q] using hstepB
        obtain ⟨T_A, hT_halt, hT_out⟩ := hA_dec q
        obtain ⟨T₀, hT₀_live, hT₀_halt, hT₀_out⟩ :=
          machineA.exists_minimal_halt_answerStep (languageOracle A) hT_halt hT_out
        have hlaunch : step^[N + 1] st₀ = ⟨cfg, some (FiniteConfig.init machineA.initial q)⟩ := by
          rw [Function.iterate_succ_apply', hN]
          dsimp only [step, oracleLoopStep, twoLevelDone, twoLevelQuery, twoLevelStep]
          simp only [Option.isNone_none, Bool.true_and, hstate, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte, hq, q]
        obtain ⟨hinner_end, hinner_run⟩ :=
          twoLevelStep_inner_run machineB machineA cfg q hT₀_live hT₀_halt hT₀_out
        have hfinal : step^[(T₀ + 1) + (N + 1)] st₀ =
            ⟨machineB.receiveBit (cfg, decide (q ∈ B)), none⟩ := by
          rw [Function.iterate_add_apply, hlaunch]; exact hinner_end
        rw [hrec]
        refine ⟨(T₀ + 1) + (N + 1), hfinal, fun t ht => ?_⟩
        by_cases hleN : t ≤ N
        · exact hlift t hleN
        · by_cases hend : t = (T₀ + 1) + (N + 1)
          · subst hend
            exact ⟨m + 1, le_rfl, by rw [hfinal, hcfg_succ, hrec], Or.inl (by rw [hfinal])⟩
          · set j := t - (N + 1)
            have hst_j : step^[t] st₀ = ⟨cfg, some ((machineA.answerStep (languageOracle A))^[j]
                (FiniteConfig.init machineA.initial q))⟩ := by
              rw [show t = j + (N + 1) by omega, Function.iterate_add_apply, hlaunch]
              exact hinner_run j (by omega)
            exact ⟨m, Nat.le_succ m, by rw [hst_j], Or.inr ⟨j, by rw [hst_j]⟩⟩

/-! ### Public oracle transitivity theorem -/

public section

/-- **Oracle transitivity for polynomial-space computability:** if `B ∈ PSPACE^A`, then every
function computable in polynomial space relative to `B` is computable in polynomial space relative
to `A`. -/
theorem ComputableInPolySpaceWithOracle.of_mem_PSPACEWithOracle {α β : Type}
    {A B : Set (List Bool)} {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hB : B ∈ PSPACEWithOracle A encBits)
    (hf : ComputableInPolySpaceWithOracle B f input output) :
    ComputableInPolySpaceWithOracle A f input output := by
  classical
  obtain ⟨g, ⟨kA, StateA, _, machineA, SA, hSA, hrunA⟩, hgB⟩ := hB
  obtain ⟨kB, StateB, _, machineB, SB, hSB, hrunB⟩ := hf
  have hA_dec : ∀ q, ∃ T_A,
      ((machineA.answerStep (languageOracle A))^[T_A]
        (FiniteConfig.init machineA.initial q)).tapes.state = none ∧
      ((machineA.answerStep (languageOracle A))^[T_A]
        (FiniteConfig.init machineA.initial q)).tapes.output = [decide (q ∈ B)] := fun q => by
    obtain ⟨⟨T_A, hhalt, hout⟩, -, -⟩ := hrunA q
    exact ⟨T_A, hhalt, hout.trans (by
      rw [encBool_apply]
      exact congrArg List.singleton (Bool.eq_iff_iff.mpr (by
        simpa only [decide_eq_true_eq] using (hgB q).symm)))⟩
  obtain ⟨cfB, hcfB⟩ := length_encFiniteConfig_of_polySpaceWithOracle machineB (languageOracle B)
    SB (fun a => output (f a)) hrunB
  obtain ⟨cfA, hcfA⟩ := length_encFiniteConfig_of_polySpaceWithOracle machineA (languageOracle A)
    SA (fun q => encBool (g q)) hrunA
  obtain ⟨cA, dA, hSA_le⟩ := hSA.exists_le
  let B_out : α → ℕ := fun a => cfB * ((input a).length + SB a + 1)
  let B_in : α → ℕ := fun a => cfA * (SB a + cA * (SB a + 1) ^ dA + 1)
  let B_cfg : α → ℕ := fun a => 2 * B_out a + B_in a + 2
  obtain ⟨hDone, hQuery, hExt⟩ := twoLevelObs_polyTime (kB := kB) (StateB := StateB) machineA
  refine ComputableInPolySpaceWithOracle.of_polyTime_oracleLoop
    (encS := encTwoLevelConfig (kB := kB) (kA := kA) (StateB := StateB) (StateA := StateA))
    (init := fun a => twoLevelInit machineB (input a))
    (done := twoLevelDone) (queryWord := twoLevelQuery machineA)
    (step := twoLevelStep machineB machineA) (extract := fun st => st.outer.tapes.output)
    (B := B_cfg) (twoLevelInit_polyTime machineB) hDone hQuery
    (twoLevelStep_polyTime machineB machineA) hExt (by growth_poly) fun a => ?_
  obtain ⟨⟨m, hm_halt, hm_out⟩, -, hspaceB⟩ := hrunB a
  obtain ⟨N, hN_eq, hN_inv⟩ := twoLevelStep_outer_run machineB machineA hA_dec (input a) m
  refine ⟨N, by simp only [hN_eq, twoLevelDone, Option.isNone_none, hm_halt, Bool.and_self],
    by simp only [hN_eq, hm_out], fun t ht => ?_⟩
  obtain ⟨m', -, houter, hinner⟩ := hN_inv t ht
  set outer' := (machineB.answerStep (languageOracle B))^[m']
    (FiniteConfig.init machineB.initial (input a))
  have hout_len : (encFiniteConfig outer').length ≤ B_out a := hcfB a m'
  rcases hinner with hnone | ⟨j, hsome⟩
  · enc_len [encTwoLevelConfig_apply, houter, hnone, B_cfg]
  · have hq_len : (machineB.pendingRequest outer').length ≤ SB a := by
      dsimp only [MultiTapePTM.pendingRequest]
      cases machineB.pendingQuery outer' with
      | none => exact Nat.zero_le _
      | some _ => exact (hspaceB m').2.1
    have hSA_q : SA (machineB.pendingRequest outer') ≤ cA * (SB a + 1) ^ dA :=
      (hSA_le _).trans (Nat.mul_le_mul_left cA
        (Nat.pow_le_pow_left (Nat.add_le_add_right hq_len 1) dA))
    have hin_len : (encFiniteConfig ((machineA.answerStep (languageOracle A))^[j]
        (FiniteConfig.init machineA.initial (machineB.pendingRequest outer')))).length ≤
        B_in a := by
      refine (hcfA (machineB.pendingRequest outer') j).trans (Nat.mul_le_mul_left cfA ?_)
      rw [encBits_apply]; omega
    enc_len [encTwoLevelConfig_apply, houter, hsome, B_cfg]

end

end Cslib.Complexity
