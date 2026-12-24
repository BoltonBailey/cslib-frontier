/-
Copyright (c) 2026 Christian Reitwiessner, Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.QueryMachineProb
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Modular
import CslibFrontier.Computability.Complexity.Classes.LogSpace.QueryCompiler
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON

/-!
# LogSpace Counting, GapL, Modular, Symmetric, and Steve's Class Witnesses

Consolidated concrete machine and boundary witnesses for `UL`, `GapL`, `ModL 1`, `SL`, and `SC`.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.LogSpace.Counting

open Turing MultiTapeCTM
open Cslib.Complexity Turing.MultiTapeTM

private def readBit : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ bit _ _ := [
    .step { inputTape := 0, workTapes := Fin.elim0, output := some (bit.getD false), state := none }
      Empty.elim Empty.elim]

/-- A one-step native witness yields both UL and NL membership, with acceptance determined by
the actual encoded input bit. -/
example : ({true} : Set Bool) ∈ UL encBool ∧ ({true} : Set Bool) ∈ NL encBool := by
  have hUL : ({true} : Set Bool) ∈ UL encBool := by
    let f (b : Bool) : ℕ := if b then 1 else 0
    refine ⟨f, ⟨0, Unit, inferInstance, readBit, 0, ?_⟩, ?_, ?_⟩
    · intro a
      refine ⟨?_, 1, ?_, ?_⟩
      · intro p
        simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]
      · apply HaltsWithin.step (by cases a <;> decide)
        intro index
        apply HaltsWithin.halt
        cases a <;> fin_cases index <;> rfl
      · cases a <;> decide
    · intro a
      cases a <;> decide
    · intro a
      cases a <;> decide
  exact ⟨hUL, UL_subset_NL hUL⟩

private def haltedInput : NondeterministicQueryMachine Bool where
  init := false
  query _ := 0
  next s := s.1
  halted _ := true
  accept := not

/-- The two input bits start halted, and only the false input accepts. -/
example : ({false} : Set Bool) ∈ UL encBool := by
  have hnil (b : Bool) (bits : List Bool) (h : haltedInput.FirstHalting (encBool b) bits b) :
      bits = [] := by
    cases bits with
    | nil => rfl
    | cons c cs =>
      exact Bool.noConfusion ((haltedInput.firstHalting_cons_iff (encBool b) c cs b).mp h).1
  refine haltedInput.mem_UL_of_firstHalting (encS := encBool)
    (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
    (ComputableInSpaceWithOutput.of_finite _)
      (ComputableInSpaceWithOutput.of_finite _) id ?_ ?_ ?_ ?_ ?_
  · exact (ComputableInSpaceWithOutput.of_finite id).weaken
      (.of_le fun b => by simp [encBool_apply])
  · exact ⟨1, fun b bits => by simp [encBool_apply]⟩
  · exact fun _ => ⟨0, fun _ _ => rfl⟩
  · intro b bits hbits other hother
    exact (hnil b bits hbits.1).trans (hnil b other hother.1).symm
  · intro b
    simp only [Set.mem_singleton_iff, NondeterministicQueryMachine.accepts_iff_exists_firstHalting]
    constructor
    · rintro rfl
      exact ⟨[], ⟨rfl, fun n h => by simp at h⟩, rfl⟩
    · rintro ⟨bits, hfirst, haccept⟩
      rw [hnil b bits hfirst] at haccept
      cases b
      · rfl
      · exact Bool.noConfusion haccept

end CslibFrontierTests.LogSpace.Counting

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.GapL

open Cslib.Complexity Turing Turing.MultiTapeCTM Turing.MultiTapeTM

/-- Concrete non-constant `#L`, `GapL`, `C=L`, `coC=L`, and `PL` witnesses built from a 0-tape
1-step counting machine whose indicator separates `true` from `false`, exercising
`SharpL.subsemiring`, `GapL.subring`, `CeqL` union/intersection closure, `CeqL_subset_PL`,
`compl_mem_PL`, and the `#L` characterization of `PL`. -/
example :
    (fun b : Bool => if b then 1 else 0) ∈ SharpL.subsemiring encBool ∧
    (∃ g ∈ GapL.subring encBool, g true = 1 ∧ g false = -1) ∧
    ({true} : Set Bool) ∈ CeqL encBool ∧
    ({true} : Set Bool) ∈ coCeqL encBool ∧
    ({true} : Set Bool) ∈ PL encBool ∧
    ({false} : Set Bool) ∈ PL encBool ∧
    ({true} ∪ {false} : Set Bool) ∈ CeqL encBool ∧
    ({true} ∩ {false} : Set Bool) ∈ CeqL encBool ∧
    ∃ f₁ ∈ SharpL encBool, ∃ f₂ ∈ SharpL encBool,
      ∀ b : Bool, b ∈ ({true} : Set Bool) ↔ f₂ b < f₁ b := by
  let readBitCTM : MultiTapeCTM 0 Bool Unit :=
    { initial := ()
      tr := fun _ bit _ _ => [
        .step { inputTape := 0, workTapes := Fin.elim0,
                output := some (bit.getD false), state := none }
          Empty.elim Empty.elim] }
  have hindSharp : (fun b : Bool => if b then 1 else 0) ∈ SharpL.subsemiring encBool := by
    refine ⟨0, Unit, inferInstance, readBitCTM, 0, fun a => ?_⟩
    refine ⟨fun _ => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space], 1,
      ?_, by cases a <;> decide⟩
    refine HaltsWithin.step (by cases a <;> decide) fun index => HaltsWithin.halt ?_
    cases a <;> cases index with
    | mk val isLt =>
      have h0 : val = 0 := Nat.lt_one_iff.mp isLt
      subst h0
      rfl
  have hind := GapL.natCast_mem hindSharp
  have hT : ({true} : Set Bool) ∈ CeqL encBool :=
    ⟨1 - fun b => ((if b then 1 else 0 : ℕ) : ℤ), GapL.sub_mem GapL.one_mem hind, by decide⟩
  have hF : ({false} : Set Bool) ∈ CeqL encBool :=
    ⟨fun b => ((if b then 1 else 0 : ℕ) : ℤ), hind, by decide⟩
  have hcoCeq : ({true} : Set Bool) ∈ coCeqL encBool :=
    mem_coCeqL_iff_exists_GapL.mpr ⟨_, hind, by decide⟩
  have hPL : ({true} : Set Bool) ∈ PL encBool := CeqL_subset_PL hT
  have hcompl : ({false} : Set Bool) ∈ PL encBool := by
    have heq : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> decide
    rw [heq]
    exact compl_mem_PL hPL
  refine ⟨hindSharp,
    ⟨(2 : Bool → ℤ) * (fun b => ((if b then 1 else 0 : ℕ) : ℤ)) - 1,
      GapL.sub_mem (GapL.mul_mem (GapL.intCast_mem 2) hind) GapL.one_mem, by decide, by decide⟩,
    hT, hcoCeq, hPL, hcompl, union_mem_CeqL hT hF, inter_mem_CeqL hT hF,
    mem_PL_iff_exists_SharpL.mp hPL⟩

/-- Base-case halt checks for `nqmProb`: unhalted states with `accept = true` contribute `0` at
`fuel = 0` (and forever on a non-halting machine), while halted accepting states contribute `1`
at `fuel = 0` and probability is monotone in `fuel`. -/
example :
    let Qrej : NondeterministicQueryMachine Bool :=
      { init := false, query := fun _ => 0, next := fun _ => true, halted := id, accept := not }
    let Qloop : NondeterministicQueryMachine Bool :=
      { init := false, query := fun _ => 0, next := fun _ => false,
        halted := fun _ => false, accept := fun _ => true }
    let Qacc : NondeterministicQueryMachine Bool :=
      { init := false, query := fun _ => 0, next := fun _ => true,
        halted := id, accept := fun _ => true }
    nqmProb Qrej [] false 0 = 0 ∧
    nqmProb Qrej [] false 1 = 0 ∧
    ¬ Qrej.Accepts [] ∧
    (∀ fuel, nqmProb Qloop [] false fuel = 0) ∧
    ¬ Qloop.Accepts [] ∧
    nqmProb Qacc [] true 0 = 1 ∧
    nqmProb Qacc [] false 0 = 0 ∧
    nqmProb Qacc [] false 1 = 1 ∧
    nqmProb Qacc [] false 0 ≤ nqmProb Qacc [] false 1 := by
  intro Qrej Qloop Qacc
  have hrej_not_acc : ¬ Qrej.Accepts [] := by
    rintro ⟨choices, hhalt, hacc⟩
    cases choices with
    | nil =>
      simp [Qrej, NondeterministicQueryMachine.run, NondeterministicQueryMachine.replay] at hhalt
    | cons c cs =>
      have hrun : Qrej.run [] (c :: cs) = true := by
        rw [NondeterministicQueryMachine.run, NondeterministicQueryMachine.replay_cons]
        exact NondeterministicQueryMachine.replay_of_halted Qrej [] (s := true) rfl cs
      rw [hrun] at hacc
      exact Bool.noConfusion hacc
  have hloop_prob : ∀ fuel, nqmProb Qloop [] false fuel = 0 := by
    intro fuel
    induction fuel with
    | zero => exact nqmProb_zero_of_not_halted Qloop [] rfl
    | succ fuel ih =>
      rw [nqmProb_succ_of_not_halted Qloop [] rfl]
      change (nqmProb Qloop [] false fuel + nqmProb Qloop [] false fuel) / 2 = 0
      rw [ih]
      simp
  have hloop_not_acc : ¬ Qloop.Accepts [] := by
    rintro ⟨choices, hhalt, -⟩
    exact Bool.noConfusion hhalt
  refine ⟨rfl, ?_, hrej_not_acc, hloop_prob, hloop_not_acc, rfl, rfl, ?_,
    nqmProb_mono Qacc [] false (Nat.zero_le 1)⟩
  · rw [nqmProb_succ_of_not_halted Qrej [] rfl]
    change (0 + 0) / (2 : ℚ) = 0
    simp
  · rw [nqmProb_succ_of_not_halted Qacc [] rfl]
    change (1 + 1) / (2 : ℚ) = 1
    rw [← two_mul, mul_one, div_self two_ne_zero]

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.GapL

namespace CslibFrontierTests.LogSpace.Modular

open Cslib.Complexity

/-- Every residue modulo one is zero, so modulus one accepts no instance. -/
example {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : A ∈ ModL 1 enc) : A = ∅ := by
  obtain ⟨f, -, hA⟩ := h
  ext a
  simpa [Nat.mod_one] using hA a

end CslibFrontierTests.LogSpace.Modular

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.Randomized.SC

open Cslib Cslib.Complexity Turing MultiTapeMachine Turing.MultiTapeTM

/-- Zero-work-tape randomized machine accepting `[true]` with probability `1/2` and rejecting
every other input with probability `1`. -/
private def oneBitRL : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ sym _ _ coin :=
    .step
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (sym == some true && coin)
        state := none }
      Empty.elim Empty.elim

private theorem stepCoins_oneBitRL (b coin : Bool) :
    oneBitRL.stepCoins [coin] (oneBitRL.toNTM.initCfg (encBool b)) =
      ⟨none, 1, Fin.elim0, Fin.elim0, [b && coin]⟩ := by
  rw [MultiTapePTM.initCfg_toNTM, ← MultiTapePTM.tapes_runClosedConfigFromCoins]
  cases b <;> cases coin <;> exact Cfg.ext_zero_tapes rfl rfl rfl

private theorem runsInSpace_oneBitRL (b : Bool) :
    oneBitRL.toNTM.RunsInSpace (encBool b) (0 * (Nat.log2 (encBool b).length + 1)) :=
  fun cfg =>
    (MultiTapeNTM.RunPath.space_le_sum_card cfg.toRunPath (S := Fin.elim0)
      fun _ _ i => Fin.elim0 i).trans (by simp)

private theorem runsInTime_oneBitRL (b : Bool) :
    oneBitRL.toNTM.RunsInTime (encBool b) 1 := by
  refine (MultiTapePTM.runsInTime_toNTM_iff _).mpr fun final hfinal => ?_
  rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins] at hfinal
  obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
  obtain ⟨coin, rfl⟩ : ∃ coin, coins = [coin] := by
    rw [BitString.mem_support_uniformList_iff, List.length_eq_one_iff] at hcoins
    exact hcoins
  rw [MultiTapePTM.tapes_runClosedConfigFromCoins]
  exact congrArg Cfg.state (stepCoins_oneBitRL b coin)

private theorem acceptCoins_oneBitRL_true :
    oneBitRL.acceptCoins (encBool true) 1 = 1 := by
  rw [MultiTapePTM.acceptCoins, Finset.card_eq_one]
  refine ⟨fun _ => true, Finset.ext fun w => ?_⟩
  have hw : List.ofFn w = [w 0] := by simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hw,
    stepCoins_oneBitRL, Bool.true_and]
  refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · rw [Fin.fin_one_eq_zero i]
    simpa using h
  · subst h
    simp

private theorem acceptCoins_oneBitRL_false :
    oneBitRL.acceptCoins (encBool false) 1 = 0 := by
  rw [MultiTapePTM.acceptCoins, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  have hw : List.ofFn w = [w 0] := by simp
  rw [hw, stepCoins_oneBitRL]
  simp

/-- Genuine one-sided-error `RL` witness for `{true} : Set Bool`. -/
private theorem singleton_true_mem_RL : ({true} : Set Bool) ∈ RL encBool := by
  refine ⟨0, Unit, inferInstance, oneBitRL, 0, fun b => ⟨runsInSpace_oneBitRL b, 1,
    runsInTime_oneBitRL b, ?_, ?_⟩⟩
  · intro hb
    obtain rfl : b = true := hb
    rw [acceptCoins_oneBitRL_true]
    decide
  · intro hb
    cases b
    · exact acceptCoins_oneBitRL_false
    · exact absurd rfl hb

/-- Nisan's theorem places `{true} ∈ RL` inside `SC²`, `SC`, `P`, `PolyL`, and `P ∩ PolyL`,
along with its complement. -/
example :
    ({true} : Set Bool) ∈ SCk 2 encBool ∧
    ({true} : Set Bool) ∈ SC encBool ∧
    ({true} : Set Bool)ᶜ ∈ SCk 2 encBool ∧
    ({true} : Set Bool)ᶜ ∈ SC encBool ∧
    ({true} : Set Bool) ∈ P encBool ∩ PolyL encBool := by
  have hRL : ({true} : Set Bool) ∈ RL encBool := singleton_true_mem_RL
  have hBPL : ({true} : Set Bool) ∈ BPL encBool := RL_subset_BPL hRL
  have hSC2 : ({true} : Set Bool) ∈ SCk 2 encBool := RL_subset_SC_two hRL
  have hSC : ({true} : Set Bool) ∈ SC encBool := BPL_subset_SC hBPL
  exact ⟨hSC2, hSC, compl_mem_SCk hSC2, compl_mem_SC hSC, SC_subset_P_inter_PolyL hSC⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.Randomized.SC

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.SL

open Cslib.Complexity Turing Turing.MultiTapeTM

private def parityFwd (t : SymTransition 0 Bool (Bool × Bool)) : Prop :=
  t.workMove = Fin.elim0 ∧
    ((∃ par b b', t.fromState = (par, false) ∧ t.toState = (xor par b, false) ∧
        t.inputMove = .right (.sym b) b') ∨
      (∃ par, t.fromState = (par, false) ∧ t.toState = (par, true) ∧
        t.inputMove = .stay .rightEnd))

private def paritySTM : MultiTapeSTM 0 Bool (Bool × Bool) where
  q₀ := (false, false)
  accept q := q.1 && q.2
  Tr t := parityFwd t ∨ parityFwd t.inv
  symmetric _ h := h.elim (fun h => .inr (by simpa using h)) .inl

private def parityInv (w : List Bool) (c : SymCfg 0 Bool (Bool × Bool) w) : Prop :=
  c.state.1 = decide ((w.take (c.inputPos.val - 1)).count true % 2 = 1) ∧
    1 ≤ c.inputPos.val ∧ (c.state.2 = true → c.inputPos.val = w.length + 1)

private theorem parityFwd_inv_iff {w : List Bool} {t : SymTransition 0 Bool (Bool × Bool)}
    {c₁ c₂ : SymCfg 0 Bool (Bool × Bool) w} (ht : parityFwd t) (hs : t.Step c₁ c₂) :
    parityInv w c₁ ↔ parityInv w c₂ := by
  rcases ht with ⟨-, ⟨par, b, b', hf, hto, him⟩ | ⟨par, hf, hto, him⟩⟩
  · rcases hs with ⟨h1, h2, hpos, -⟩
    rw [him] at hpos; rcases hpos with ⟨hstep, hsym, -⟩
    have hlo : 1 ≤ c₁.inputPos.val ∧ c₁.inputPos.val ≤ w.length ∧
        w[c₁.inputPos.val - 1]? = some b := by
      by_cases h0 : c₁.inputPos.val = 0
      · simp [inputSymAt, h0] at hsym
      · by_cases hle : c₁.inputPos.val ≤ w.length
        · simp only [inputSymAt, h0, hle, ↓reduceDIte, InputSym.sym.injEq] at hsym
          exact ⟨by omega, hle, by rw [List.getElem?_eq_getElem (by omega), hsym]⟩
        · simp [inputSymAt, h0, hle] at hsym
    have htake : w.take (c₂.inputPos.val - 1) = w.take (c₁.inputPos.val - 1) ++ [b] := by
      rw [show c₂.inputPos.val - 1 = (c₁.inputPos.val - 1) + 1 by omega,
        List.take_add_one, hlo.2.2, Option.toList_some]
    have hcnt : (w.take (c₂.inputPos.val - 1)).count true =
        (w.take (c₁.inputPos.val - 1)).count true + if b then 1 else 0 := by
      rw [htake, List.count_append, List.count_singleton]; cases b <;> rfl
    simp only [parityInv, h1, h2, hf, hto, hcnt, Bool.false_eq_true, false_implies, and_true]
    have hodd : decide (((w.take (c₁.inputPos.val - 1)).count true + if b then 1 else 0) % 2 = 1) =
        xor (decide ((w.take (c₁.inputPos.val - 1)).count true % 2 = 1)) b := by
      by_cases h : (w.take (c₁.inputPos.val - 1)).count true % 2 = 1 <;>
        cases b <;> simp [h] <;> omega
    rw [hodd]
    exact ⟨fun ⟨hp, _⟩ => ⟨by rw [hp], by omega⟩,
      fun ⟨hp, _⟩ => ⟨Bool.xor_left_inj.mp hp, hlo.1⟩⟩
  · rcases hs with ⟨h1, h2, hpos, -⟩
    rw [him] at hpos; rcases hpos with ⟨hpeq, hsym⟩
    have hend : c₁.inputPos.val = w.length + 1 := by
      by_cases h0 : c₁.inputPos.val = 0
      · simp [inputSymAt, h0] at hsym
      · by_cases hle : c₁.inputPos.val ≤ w.length
        · simp [inputSymAt, h0, hle] at hsym
        · have := c₁.inputPos.isLt; omega
    simp only [parityInv, h1, h2, hf, hto, hpeq, hend, Bool.false_eq_true, false_implies,
      true_implies, and_true]

/-- Concrete non-trivial `MultiTapeSTM` witness placing odd bit-string parity in `SL encBits`,
plus an explicit asymmetric `PeekingMultiTapeNTM` failing `IsSymmetric` and step symmetry. -/
example :
    ({w : List Bool | w.count true % 2 = 1} ∈ SL encBits) ∧
    paritySTM.Accepts [true] ∧ ¬ paritySTM.Accepts [true, true] ∧
    paritySTM.Accepts [true, false, true, true] ∧
    ∃ M : PeekingMultiTapeNTM 0 Bool Bool,
      ¬ M.IsSymmetric ∧ ∃ c₁ c₂ : SymCfg 0 Bool Bool [], M.Step c₁ c₂ ∧ ¬ M.Step c₂ c₁ := by
  have hacc_iff (w : List Bool) : paritySTM.Accepts w ↔ w.count true % 2 = 1 := by
    constructor
    · rintro ⟨c, hreach, hacc⟩
      have hinv : parityInv w c := by
        clear hacc
        induction hreach with
        | refl => exact ⟨rfl, le_rfl, fun h => Bool.noConfusion h⟩
        | tail _ hstep ih =>
          obtain ⟨t, ht | ht, hs⟩ := hstep
          · exact (parityFwd_inv_iff ht hs).mp ih
          · exact (parityFwd_inv_iff ht ((t.step_inv_iff _ _).mpr hs)).mpr ih
      have hst : c.state.1 = true ∧ c.state.2 = true := Bool.and_eq_true_iff.mp hacc
      have hpar := hinv.1
      rw [hst.1, hinv.2.2 hst.2, Nat.add_sub_cancel, List.take_length] at hpar
      exact of_decide_eq_true hpar.symm
    · intro hodd
      have hwalk (m : ℕ) (hm : m ≤ w.length) :
          Relation.ReflTransGen paritySTM.Step (paritySTM.initCfg w)
            ⟨(decide ((w.take m).count true % 2 = 1), false), ⟨m + 1, by omega⟩,
              Fin.elim0, Fin.elim0⟩ := by
        induction m with
        | zero =>
          have h0 : (⟨(decide ((w.take 0).count true % 2 = 1), false), ⟨1, by omega⟩,
              Fin.elim0, Fin.elim0⟩ : SymCfg 0 Bool (Bool × Bool) w) = paritySTM.initCfg w :=
            SymCfg.ext rfl (Fin.ext rfl) (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
          exact h0.symm ▸ .refl
        | succ m ih =>
          refine (ih (by omega)).tail ⟨⟨_, _, .right (.sym (w[m]'(by omega)))
            (inputSymAt w ⟨m + 2, by omega⟩), Fin.elim0⟩, .inl ⟨rfl, .inl ⟨_, w[m]'(by omega),
            inputSymAt w ⟨m + 2, by omega⟩, rfl, ?_, rfl⟩⟩, rfl, rfl,
            ⟨rfl, ?_, rfl⟩, fun i => Fin.elim0 i⟩
          · rw [List.take_succ_eq_append_getElem (by omega), List.count_append,
              List.count_singleton]
            generalize w[m]'(by omega) = b
            cases b
            · simp
            · by_cases h : (w.take m).count true % 2 = 1 <;> simp [h] <;> omega
          · simp [inputSymAt, show m + 1 ≤ w.length by omega]
      refine ⟨⟨(true, true), ⟨w.length + 1, by omega⟩, Fin.elim0, Fin.elim0⟩, ?_, rfl⟩
      have hlast := hwalk w.length le_rfl
      rw [List.take_length, decide_eq_true hodd] at hlast
      refine hlast.tail ⟨⟨(true, false), (true, true), .stay .rightEnd, Fin.elim0⟩,
        .inl ⟨rfl, .inr ⟨true, rfl, rfl, rfl⟩⟩, rfl, rfl, ⟨rfl, ?_⟩, fun i => Fin.elim0 i⟩
      simp [inputSymAt]
  let asym : PeekingMultiTapeNTM 0 Bool Bool :=
    { q₀ := false, accept := id
      Tr := fun t => t = ⟨false, true, .stay .rightEnd, Fin.elim0⟩ }
  refine ⟨⟨0, Bool × Bool, inferInstance, paritySTM, 0, fun w =>
      ⟨fun _ => by simp [PeekingMultiTapeNTM.RunPath.totalWorkSpace, MultiTapeNTM.RunPath.space],
        (hacc_iff w).symm⟩⟩,
    (hacc_iff _).mpr rfl, fun h => by have := (hacc_iff _).mp h; simp at this,
    (hacc_iff _).mpr rfl, asym,
    fun h => Bool.noConfusion (congrArg SymTransition.fromState (h _ rfl)),
    ⟨false, 1, Fin.elim0, Fin.elim0⟩, ⟨true, 1, Fin.elim0, Fin.elim0⟩,
    ⟨⟨false, true, .stay .rightEnd, Fin.elim0⟩, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun i => Fin.elim0 i⟩,
    fun ⟨t, ht, hs⟩ => by subst ht; exact Bool.noConfusion hs.1⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.SL
