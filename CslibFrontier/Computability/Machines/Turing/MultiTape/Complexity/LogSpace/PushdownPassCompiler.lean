/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MultiPass
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Shared multi-pass `passTM` compiler for pushdown query machines

Both the nondeterministic log-space pushdown compiler (`VenkateswaranSAC1`) and the deterministic
auxiliary pushdown compiler (`AuxPDASpace`) lower a pushdown query machine whose transition depends
on an extra finite mode/top-of-stack parameter `t : ι` into a shared `(m + 4)`-tape bank running
`Turing.MultiTapeTM.passTM` between boundary configurations
`passTapes V C (delimit (encPass encS ⟨s, 0, none⟩)) fl`.

This module factors out the common raw subroutine compilation, uniform tape embedding, per-pass
streaming transformation, and initializer / pass / finalizer space-and-time certificates.

## Main definitions

* `Turing.QueryMachine.PassMachineSpec`: `ι`-indexed family of pass-based pushdown query-machine
  callbacks with linear-space transition certificates and a space-`S` start state.
* `Turing.QueryMachine.CompiledPassTMs`: compiled initializer, mode-indexed pass, and finalizer
  multi-tape Turing machines sharing one `(m + 4)`-tape bank with `TransformsTapes` bounds.

## Main results

* `Turing.QueryMachine.compile_pushdownPassTMs`: compiles any `PassMachineSpec` over a finite mode
  type `ι` into `CompiledPassTMs` with explicit space and time certificates.
-/

public section

namespace Turing.QueryMachine

open MultiTapeTM Simulation

/-- Specification of a `ι`-indexed family of pass-based pushdown query-machine transitions whose
callbacks run in linear space in the encoded state and whose initial state runs in space `S`. -/
structure PassMachineSpec {α σ : Type} (ι : Type) (enc : α ↪ List Bool) (encS : σ ↪ List Bool)
    (start : α → σ) (S : α → ℕ) where
  /-- Base query machine governing `passNext` and `passFinish`. -/
  qm₀ : QueryMachine σ
  /-- Mode-indexed query machines governing `passEnd` at the end of a pass. -/
  qm : ι → QueryMachine σ
  /-- Next abstract state produced at the end of a pass on input `enc a` and mode `t`. -/
  nextState : α → σ → ι → σ
  /-- Boundary continuation flag word written on the flag tape for state `s`. -/
  flagWord : σ → List Bool
  /-- Output acceptance bit emitted when halting in state `s`. -/
  acc : σ → Bool
  /-- Uniform upper bound (`≤ 10`) on the continuation flag length. -/
  flagBound : ℕ
  /-- The flag-length bound fits inside the tape embedding slack (`≤ 10`). -/
  hflagBound : flagBound ≤ 10
  /-- Every state's flag word obeys `flagBound`. -/
  hflag_len : ∀ s, (flagWord s).length ≤ flagBound
  /-- `qm₀.finish s` is the singleton `[acc s]`. -/
  hqm₀_finish : ∀ s, qm₀.finish s = [acc s]
  /-- `passEnd (qm t)` after streaming `enc a` produces `⟨nextState a s t, 0, none⟩`. -/
  hend : ∀ a s t, qm₀.halted s = false →
    passEnd (qm t) (streamState (⟨s, 0, none⟩ : PassState σ) (passNext qm₀) (enc a)
      (enc a).length) = ⟨nextState a s t, 0, none⟩
  /-- `passNext qm₀` is computable in linear space. -/
  hpassNext :
    ComputableInSpaceWithOutput (passNext qm₀) (encProd (encPass encS) encBool) (encPass encS)
    fun p => (encProd (encPass encS) encBool p).length
  /-- Each `passEnd (qm t)` is computable in linear space. -/
  hpassEnd : ∀ t, ComputableInSpaceWithOutput (passEnd (qm t)) (encPass encS) (encPass encS)
    fun p => (encPass encS p).length
  /-- The flag-word map is computable in linear space in the encoded `PassState`. -/
  hflag :
    ComputableInSpaceWithOutput (fun p : PassState σ => flagWord p.state) (encPass encS) encBits
    fun p => (encPass encS p).length
  /-- `passFinish qm₀` is computable in linear space. -/
  hpassFinish : ComputableInSpaceWithOutput (passFinish qm₀) (encPass encS) encBits
    fun p => (encPass encS p).length
  /-- The start state is computable from `enc a` in space `S a`. -/
  hstart : ComputableInSpaceWithOutput start enc encS S

/-- Compiled finite-control `MultiTapeTM` initializer, mode-indexed `passTM` step machines, and
finalizer on a shared `k`-tape bank with explicit boundary/space certificates. -/
structure CompiledPassTMs {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} (spec : PassMachineSpec ι enc encS start S) (cS : ℕ) where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Finite state type of the initializer `I`. -/
  SI : Type
  /-- Finite state types of the mode-indexed pass machines `P t`. -/
  SP : ι → Type
  /-- Finite state type of the finalizer `F`. -/
  SF : Type
  /-- `SI` is finite. -/
  finiteI : Finite SI
  /-- Each `SP t` is finite. -/
  finiteP : ∀ t, Finite (SP t)
  /-- `SF` is finite. -/
  finiteF : Finite SF
  /-- Initializer Turing machine writing the start state and continuation flag. -/
  I : MultiTapeTM k Bool SI
  /-- Pass Turing machine for transition mode `t : ι`. -/
  P : ∀ t, MultiTapeTM k Bool (SP t)
  /-- Finalizer Turing machine clearing the flag tape and emitting `[spec.acc s]`. -/
  F : MultiTapeTM k Bool SF
  /-- Boundary state tape index. -/
  V : Fin k
  /-- Continuation flag tape index. -/
  C : Fin k
  /-- Uniform linear space constant in `S a`. -/
  c : ℕ
  /-- The state and flag tapes are distinct. -/
  hVC : V ≠ C
  /-- Workspace bound on any boundary configuration of state length `≤ cS * S a`. -/
  wordBound : ∀ {a : α} {s : σ}, (encS s).length ≤ cS * S a →
    ∀ fl : List Bool, fl.length ≤ spec.flagBound → ∀ j : Fin k,
    (passTapes V C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl j).length ≤ c * S a
  /-- Initializer specification. -/
  initial_spec : ∀ a : α, (encS (start a)).length ≤ cS * S a →
    ∃ t, TransformsTapes I
      (fun inp ws => inp = enc a ∧ ws = fun _ => [])
      (fun _ _ ws' e =>
        ws' = passTapes V C (delimit (encPass encS (⟨start a, 0, none⟩ : PassState σ)))
          (spec.flagWord (start a)) ∧ e = [])
      t (c * S a)
  /-- Single-pass specification for mode `t : ι`. -/
  pass_spec : ∀ a : α, ∀ s : σ, ∀ t : ι,
    (encS s).length ≤ cS * S a →
    (encS (spec.nextState a s t)).length ≤ cS * S a →
    spec.qm₀.halted s = false → ∀ fl : List Bool, fl.length ≤ spec.flagBound →
    ∃ time, TransformsTapes (P t)
      (fun inp ws => inp = enc a ∧
        ws = passTapes V C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ ws' e =>
        ws' = passTapes V C
          (delimit (encPass encS (⟨spec.nextState a s t, 0, none⟩ : PassState σ)))
          (spec.flagWord (spec.nextState a s t)) ∧ e = [])
      time (c * S a)
  /-- Finalizer specification. -/
  final_spec : ∀ a : α, ∀ s : σ, (encS s).length ≤ cS * S a →
    ∀ fl : List Bool, fl.length ≤ spec.flagBound →
    ∃ time, TransformsTapes F
      (fun inp ws => inp = enc a ∧
        ws = passTapes V C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ _ e => e = [spec.acc s]) time (c * S a)

namespace PushdownPass

private theorem passTapes_length_le {k : ℕ} (V C : Fin k) (v fl : List Bool) (j : Fin k) :
    (passTapes V C v fl j).length ≤ max v.length fl.length := by
  dsimp only [passTapes]
  by_cases hjC : j = C
  · subst hjC
    simpa only [Function.update_self] using le_max_right _ _
  · by_cases hjV : j = V
    · subst hjV
      simpa only [Function.update_of_ne hjC, Function.update_self] using le_max_left _ _
    · simp only [Function.update_of_ne hjC, Function.update_of_ne hjV, List.length_nil]
      exact Nat.zero_le _

private theorem scan_length_le {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {qm₀ : QueryMachine σ} {S : α → ℕ} {cS : ℕ}
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    {a : α} {s : σ} (hs : (encS s).length ≤ cS * S a)
    (j : ℕ) (hj : j ≤ (enc a).length) :
    (encPass encS (streamState (⟨s, 0, none⟩ : PassState σ)
      (passNext qm₀) (enc a) j)).length ≤ (2 * cS + 7) * S a := by
  rw [streamState_passNext _ _ _ hj]
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hcnt := (length_encNat_le_log2 hj).trans (hlog a)
  refine (length_encPass_le encS _).trans ?_
  nlinarith

private theorem pass_transforms {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} (spec : PassMachineSpec ι enc encS start S)
    {m kE kN kPE kPN kC : ℕ} {SE SN SPE SPN SC : Type}
    {tmE : MultiTapeTM kE Bool SE} {tmN : MultiTapeTM kN Bool SN}
    {tmPE : MultiTapeTM kPE Bool SPE} {tmPN : MultiTapeTM kPN Bool SPN}
    {tmC : MultiTapeTM kC Bool SC}
    {V N W C : Fin (m + 4)} (hVN : V ≠ N) (hVW : V ≠ W) (hNW : N ≠ W) (hVC : V ≠ C)
    {eE : Fin (kE + 2) ↪ Fin (m + 4)} {eN : Fin (kN + 3) ↪ Fin (m + 4)}
    {ePE : Fin (kPE + 2) ↪ Fin (m + 4)} {ePN : Fin (kPN + 3) ↪ Fin (m + 4)}
    {eC : Fin (kC + 3) ↪ Fin (m + 4)}
    {tE sE tN sN : PassState σ × Bool → ℕ} {tPE sPE tPN sPN tC sC : PassState σ → ℕ}
    {L U G Sa : ℕ} {t : ι} {a : α} {s : σ} {fl : List Bool}
    (hL1 : 1 ≤ L) (hsmall : 100 * (L + 1) + m ≤ U) (hG : 1000 * (m + 5) * U ≤ G * Sa)
    (hE₀ : ∀ p : PassState σ × Bool,
      ((tmE.inputFromWord true).extendTapes eE).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (encProd (encPass encS) encBool p))
        (fun _ ws ws' e => ws' = ws ∧ e = []) (tE p) (sE p))
    (hN₀ : ∀ p : PassState σ × Bool,
      ((tmN.onWords true).extendTapes eN).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (encProd (encPass encS) encBool p))
        (fun _ ws ws' e =>
          ws' = Function.update ws N (delimit (encPass encS (passNext spec.qm₀ p))) ∧ e = [])
        (tN p) (sN p))
    (hPE₀ : ∀ p : PassState σ,
      ((tmPE.inputFromWord true).extendTapes ePE).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e => ws' = ws ∧ e = []) (tPE p) (sPE p))
    (hPN₀ : ∀ p : PassState σ,
      ((tmPN.onWords true).extendTapes ePN).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e =>
          ws' = Function.update ws N (delimit (encPass encS (passEnd (spec.qm t) p))) ∧ e = [])
        (tPN p) (sPN p))
    (hC₀ : ∀ p : PassState σ,
      ((tmC.onWords true).extendTapes eC).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e => ws' = Function.update ws C (spec.flagWord p.state) ∧ e = [])
        (tC p) (sC p))
    (hlive : spec.qm₀.halted s = false) (hfl : fl.length ≤ spec.flagBound)
    (hq : ∀ j ≤ (enc a).length,
      (encPass encS (streamState (⟨s, 0, none⟩ : PassState σ)
        (passNext spec.qm₀) (enc a) j)).length ≤ L)
    (hq' : (encPass encS (⟨spec.nextState a s t, 0, none⟩ : PassState σ)).length ≤ L)
    (hsE_le : ∀ j (hj : j < (enc a).length),
      sE (streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a) j,
        (enc a)[j]) ≤ 3 * U + 4 * L + 2 * (m + 4) + 12)
    (hsN_le : ∀ j (hj : j < (enc a).length),
      sN (streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a) j,
        (enc a)[j]) ≤ 10 * U + 12 * L + 5 * (m + 4) + 28)
    (hsPE_le : sPE (streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a)
        (enc a).length) ≤ 10 * U + 4 * L + 3 * (m + 4) + 12)
    (hsPN_le : sPN (streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a)
        (enc a).length) ≤ 30 * U + 4 * (m + 4) + 20)
    (hsC_le : sC (⟨spec.nextState a s t, 0, none⟩ : PassState σ) ≤ 30 * U + 4 * (m + 4) + 20) :
    ∃ time, TransformsTapes
      (passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        ((tmE.inputFromWord true).extendTapes eE) ((tmN.onWords true).extendTapes eN)
        ((tmPE.inputFromWord true).extendTapes ePE) ((tmPN.onWords true).extendTapes ePN)
        ((tmC.onWords true).extendTapes eC) V N W C hVN hVW hNW)
      (fun inp ws => inp = enc a ∧
        ws = passTapes V C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ ws' e =>
        let s' := spec.nextState a s t
        ws' = passTapes V C (delimit (encPass encS (⟨s', 0, none⟩ : PassState σ)))
          (spec.flagWord s') ∧ e = [])
      time (G * Sa) := by
  let q (j : ℕ) := streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a) j
  let s' := spec.nextState a s t
  let q' : PassState σ := ⟨s', 0, none⟩
  have hend : passEnd (spec.qm t) (q (enc a).length) = q' := spec.hend a s t hlive
  have hqn := hq (enc a).length le_rfl
  obtain ⟨T, hT_eq⟩ : ∃ T, T = ∑ j ∈ Finset.range (enc a).length,
      (tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false)) := ⟨_, rfl⟩
  have hT (j : ℕ) (hj : j < (enc a).length) :
      tE (q j, (enc a)[j]) + tN (q j, (enc a)[j]) ≤ T := by
    rw [hT_eq, ← List.getD_eq_getElem _ false hj]
    exact Finset.single_le_sum
      (f := fun j => tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  clear hT_eq
  have hloop := transformsTapesAt_streamLoop_encoded
    (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
    (fun bit => [bit]) (fun _ => List.cons_ne_nil _ _)
    (fun bit rest => by simp [InputReader.read]) hVN hVW hNW
    (⟨s, 0, none⟩ : PassState σ) (enc a) (passNext spec.qm₀)
    (fun _ => ([] : List Bool)) hE₀ hN₀
    (roundCost := fun _ => T + 4 * U)
    (sMax := 13 * U + 16 * L + 7 * (m + 4) + 40) (lMax := L)
    (fun j hj => by
      have ht := hT j hj
      have h₀ := hq j hj.le
      have h₁ := hq (j + 1) hj
      dsimp only [q] at ht h₀ h₁
      simp only [encBool_apply, List.length_singleton]
      linarith only [ht, h₀, h₁, hsmall])
    (fun j hj => by linarith only [hsE_le j hj, hsN_le j hj])
    hq (fun _ _ => by simp only [encBool_apply, List.length_singleton]; exact hL1)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.flatMap_singleton'] at hloop
  have hloop' := hloop.imp (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) le_rfl
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2 * (m + 4)) (by linarith only [hsmall] : _ ≤ 100 * U)) _)
  have hEe := (hPE₀ (q (enc a).length)).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hsPE_le
  have hNe := (hPN₀ (q (enc a).length)).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa only [hend] using h) le_rfl hsPN_le
  have hCm := (hC₀ q').imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hsC_le
  have h := transformsTapes_passTM hVN hVW hNW hVC (enc a)
    (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ)))
    (delimit (encPass encS (q (enc a).length))) [] []
    (delimit (encPass encS q')) fl (spec.flagWord s')
    (by simpa only [streamEmit_const_nil] using hloop') hEe hNe hCm
  refine ⟨_, h.imp (fun _ _ h => h) (fun _ _ _ _ _ h => by simpa only [List.nil_append] using h)
    le_rfl (le_trans ?_ hG)⟩
  have hMU : 2 * (m + 4) * (100 * U) + 200 * U ≤ 1000 * (m + 5) * U := by
    have heq : 2 * (m + 4) * (100 * U) + 200 * U = (200 * m + 1000) * U := by ring
    exact heq ▸ Nat.mul_le_mul_right _ (by omega)
  have h0 := hq 0 (Nat.zero_le _)
  have hfl' := spec.hflag_len s'
  have hfb := spec.hflagBound
  simp only [length_delimit]
  linarith only [hMU, hsmall, h0, hqn, hq', hfl, hfl', hfb]

private structure RawTMs {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} (spec : PassMachineSpec ι enc encS start S) where
  kI : ℕ
  SI : Type
  finiteI : Finite SI
  tmI : MultiTapeTM kI Bool SI
  cI : ℕ
  cfr : ℕ
  cI' : ℕ
  TI : α → ℕ
  htmI : tmI.ComputesFunTidilyInTimeAndSpace enc (encDelimited (encPass encS))
    (id ∘ fun a => (⟨start a, 0, none⟩ : PassState σ))
    (fun a => cI * (TI a + 1) + cfr * ((encPass encS ⟨start a, 0, none⟩).length + 1) +
      cI' * ((encPass encS ⟨start a, 0, none⟩).length + 1))
    (fun a => cI * (S a + 1) + cfr * ((encPass encS ⟨start a, 0, none⟩).length + 1) +
      cI' * ((encPass encS ⟨start a, 0, none⟩).length + 1))
  kE : ℕ
  SE : Type
  finiteE : Finite SE
  tmE : MultiTapeTM kE Bool SE
  cE : ℕ
  htmE : tmE.ComputesFunTidilyInTimeAndSpace (encProd (encPass encS) encBool) encBits
    (Function.const (PassState σ × Bool) []) (fun _ => 2 * cE + 2) (fun _ => 0)
  kN : ℕ
  SN : Type
  finiteN : Finite SN
  tmN : MultiTapeTM kN Bool SN
  cN : ℕ
  cN' : ℕ
  TN : PassState σ × Bool → ℕ
  htmN : tmN.ComputesFunTidilyInTimeAndSpace (encProd (encPass encS) encBool)
    (encDelimited (encPass encS)) (id ∘ passNext spec.qm₀)
    (fun a => cN * (TN a + 1) + cfr * ((encPass encS (passNext spec.qm₀ a)).length + 1) +
      cN' * ((encPass encS (passNext spec.qm₀ a)).length + 1))
    (fun a => cN * ((encProd (encPass encS) encBool a).length + 1) +
      cfr * ((encPass encS (passNext spec.qm₀ a)).length + 1) +
      cN' * ((encPass encS (passNext spec.qm₀ a)).length + 1))
  kF : ℕ
  SF : Type
  finiteF : Finite SF
  tmF : MultiTapeTM kF Bool SF
  cuf : ℕ
  cF : ℕ
  cF' : ℕ
  TF : PassState σ → ℕ
  htmF : tmF.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    (passFinish spec.qm₀ ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cF * (TF (id a) + 1) +
      cF' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cF * ((encPass encS (id a)).length + 1) + cF' * ((encPass encS (id a)).length + 1))
  kPE : ℕ
  SPE : Type
  finitePE : Finite SPE
  tmPE : MultiTapeTM kPE Bool SPE
  cPE : ℕ
  cPE' : ℕ
  htmPE : tmPE.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    (Function.const (PassState σ) [] ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + (2 * cPE + 2) +
      cPE' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + 0 +
      cPE' * ((encPass encS (id a)).length + 1))
  kPN : ι → ℕ
  SPN : ι → Type
  finitePN : ∀ t, Finite (SPN t)
  tmPN : ∀ t, MultiTapeTM (kPN t) Bool (SPN t)
  cPN : ι → ℕ
  cPN₁ : ι → ℕ
  cPN' : ι → ℕ
  TPN : ι → PassState σ → ℕ
  htmPN : ∀ t, (tmPN t).ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS))
    (encDelimited (encPass encS)) (id ∘ passEnd (spec.qm t) ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cPN t * (TPN t (id a) + 1) +
      cPN₁ t * ((encPass encS (id a)).length + 1) +
      cfr * ((encPass encS ((passEnd (spec.qm t) ∘ id) a)).length + 1) +
      cPN' t * ((encPass encS ((passEnd (spec.qm t) ∘ id) a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cPN t * ((encPass encS (id a)).length + 1) + cPN₁ t * ((encPass encS (id a)).length + 1) +
      cfr * ((encPass encS ((passEnd (spec.qm t) ∘ id) a)).length + 1) +
      cPN' t * ((encPass encS ((passEnd (spec.qm t) ∘ id) a)).length + 1))
  kC : ℕ
  SC : Type
  finiteC : Finite SC
  tmC : MultiTapeTM kC Bool SC
  cC : ℕ
  cC' : ℕ
  TC : PassState σ → ℕ
  htmC : tmC.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    ((fun a : PassState σ => spec.flagWord a.state) ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cC * (TC (id a) + 1) +
      cC' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cC * ((encPass encS (id a)).length + 1) + cC' * ((encPass encS (id a)).length + 1))

private theorem compile_raw {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} (spec : PassMachineSpec ι enc encS start S) :
    Nonempty (RawTMs spec) := by
  have hstart' : ComputableInSpaceWithOutput (fun a => (⟨start a, 0, none⟩ : PassState σ)) enc
      (encPass encS) S :=
    encPass_mk_budget encS spec.hstart (.budget_const 0) (.budget_const none)
  obtain ⟨TI, cI, hI, -⟩ := Internal.NormalForm.space hstart'
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd (encPass encS) encBool) (encOut := encBits) ([] : List Bool)
  obtain ⟨cPE, hPE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPass encS) (encOut := encBits) ([] : List Bool)
  obtain ⟨TN, cN, hN, -⟩ := Internal.NormalForm.space spec.hpassNext
  choose TPN cPN hPN _ using fun t => Internal.NormalForm.space (spec.hpassEnd t)
  obtain ⟨TC, cC, hC, -⟩ := Internal.NormalForm.space spec.hflag
  obtain ⟨TF, cF, hF, -⟩ := Internal.NormalForm.space spec.hpassFinish
  obtain ⟨cfr, hfr⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_delimit (f := id)
    (encIn := encPass encS) (encMid := encDelimited (encPass encS)) fun _ => rfl
  obtain ⟨cuf, huf⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_undelimit (f := id)
    (encIn := encDelimited (encPass encS)) (encMid := encPass encS) fun s => by simp
  obtain ⟨cI', hI'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hI
  obtain ⟨cN', hN'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hN
  obtain ⟨cF', hF'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hF huf
  obtain ⟨cPE', hPE'⟩ := ComputableTidilyInTimeAndSpace.comp_linear
    (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hPE) huf
  choose cPN₁ hPN₁ using fun t => ComputableTidilyInTimeAndSpace.comp_linear (hPN t) huf
  choose cPN' hPN' using fun t => ComputableTidilyInTimeAndSpace.comp_linear hfr (hPN₁ t)
  obtain ⟨cC', hC'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hC huf
  obtain ⟨kI, SI, hfinI, tmI, htmI⟩ := hI'
  obtain ⟨kE, SE, hfinE, tmE, htmE⟩ := (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hE)
  obtain ⟨kN, SN, hfinN, tmN, htmN⟩ := hN'
  obtain ⟨kF, SF, hfinF, tmF, htmF⟩ := hF'
  obtain ⟨kPE, SPE, hfinPE, tmPE, htmPE⟩ := hPE'
  choose kPN SPN hfinPN tmPN htmPN using hPN'
  obtain ⟨kC, SC, hfinC, tmC, htmC⟩ := hC'
  exact ⟨{
    kI, SI, finiteI := hfinI, tmI, cI, cfr, cI', TI, htmI
    kE, SE, finiteE := hfinE, tmE, cE, htmE
    kN, SN, finiteN := hfinN, tmN, cN, cN', TN, htmN
    kF, SF, finiteF := hfinF, tmF, cuf, cF, cF', TF, htmF
    kPE, SPE, finitePE := hfinPE, tmPE, cPE, cPE', htmPE
    kPN, SPN, finitePN := hfinPN, tmPN, cPN, cPN₁, cPN', TPN, htmPN
    kC, SC, finiteC := hfinC, tmC, cC, cC', TC, htmC }⟩

private structure EmbeddedTMs {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} (spec : PassMachineSpec ι enc encS start S) (cS : ℕ) where
  raw : RawTMs spec
  m : ℕ
  V : Fin (m + 4)
  N : Fin (m + 4)
  W : Fin (m + 4)
  C : Fin (m + 4)
  hVN : V ≠ N
  hVW : V ≠ W
  hNW : N ≠ W
  hVC : V ≠ C
  eI : Fin (raw.kI + 1) ↪ Fin (m + 4)
  eE : Fin (raw.kE + 2) ↪ Fin (m + 4)
  eN : Fin (raw.kN + 3) ↪ Fin (m + 4)
  eF : Fin (raw.kF + 2) ↪ Fin (m + 4)
  ePE : Fin (raw.kPE + 2) ↪ Fin (m + 4)
  ePN : ∀ t, Fin (raw.kPN t + 3) ↪ Fin (m + 4)
  eC : Fin (raw.kC + 3) ↪ Fin (m + 4)
  heI : eI (Fin.last raw.kI) = V
  heE : eE (Fin.natAdd raw.kE (0 : Fin 2)) = V
  heN : eN (Fin.natAdd (raw.kN + 1) (0 : Fin 2)) = V
  heN' : eN ((Fin.last raw.kN).castAdd 2) = N
  heF : eF (Fin.natAdd raw.kF (0 : Fin 2)) = V
  hePE : ePE (Fin.natAdd raw.kPE (0 : Fin 2)) = V
  hePN : ∀ t, ePN t (Fin.natAdd (raw.kPN t + 1) (0 : Fin 2)) = V
  hePN' : ∀ t, ePN t ((Fin.last (raw.kPN t)).castAdd 2) = N
  heC : eC (Fin.natAdd (raw.kC + 1) (0 : Fin 2)) = V
  heC' : eC ((Fin.last raw.kC).castAdd 2) = C
  D : ℕ
  G : ℕ
  hD_cfr : raw.cfr ≤ D
  hD_cuf : raw.cuf ≤ D
  hD_cI : raw.cI ≤ D
  hD_cE : raw.cE ≤ D
  hD_cPE : raw.cPE ≤ D
  hD_cN : raw.cN ≤ D
  hD_cF : raw.cF ≤ D
  hD_cC : raw.cC ≤ D
  hD_cI' : raw.cI' ≤ D
  hD_cN' : raw.cN' ≤ D
  hD_cF' : raw.cF' ≤ D
  hD_cPE' : raw.cPE' ≤ D
  hD_cPN : ∀ t, raw.cPN t ≤ D
  hD_cPN₁ : ∀ t, raw.cPN₁ t ≤ D
  hD_cPN' : ∀ t, raw.cPN' t ≤ D
  hD_cC' : raw.cC' ≤ D
  hD_m : m + 100 ≤ D
  hkI_m : raw.kI ≤ m
  hkE_m : raw.kE ≤ m
  hkN_m : raw.kN ≤ m
  hkF_m : raw.kF ≤ m
  hkPE_m : raw.kPE ≤ m
  hkC_m : raw.kC ≤ m
  hkPN_m : ∀ t, raw.kPN t ≤ m
  hG_eq : G = 1000 * (m + 5) * D * (2 * cS + 8)

private def EmbeddedTMs.L {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (_E : EmbeddedTMs spec cS) (a : α) : ℕ :=
  (2 * cS + 7) * S a

private def EmbeddedTMs.U {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (E : EmbeddedTMs spec cS) (a : α) : ℕ :=
  E.D * (E.L a + 1)

private theorem embed_raw {α σ ι : Type} [Finite ι] {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S}
    (raw : RawTMs spec) (cS : ℕ) :
    Nonempty (EmbeddedTMs spec cS) := by
  classical
  let := Fintype.ofFinite ι
  let kPNMax := Finset.univ.sup raw.kPN
  let m := raw.kI + raw.kE + raw.kN + raw.kF + raw.kPE + kPNMax + raw.kC + 8
  let V : Fin (m + 4) := ⟨m, by omega⟩
  let N : Fin (m + 4) := ⟨m + 1, by omega⟩
  let W : Fin (m + 4) := ⟨m + 2, by omega⟩
  let C : Fin (m + 4) := ⟨m + 3, by omega⟩
  have ⟨hVN, hVW, hNW, hVC⟩ : V ≠ N ∧ V ≠ W ∧ N ≠ W ∧ V ≠ C := by simp [V, N, W, C, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega) (Fin.last raw.kI) V
  obtain ⟨eE, heE⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kE (0 : Fin 2)) V
  obtain ⟨eN, heN, heN'⟩ := Fin.exists_embedding_eq₂ (K := m + 4) (by omega)
    (i := Fin.natAdd (raw.kN + 1) (0 : Fin 2)) (o := (Fin.last raw.kN).castAdd 2)
    (by simp [Fin.ext_iff]) hVN
  obtain ⟨eF, heF⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kF (0 : Fin 2)) V
  obtain ⟨ePE, hePE⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kPE (0 : Fin 2)) V
  choose ePN hePN hePN' using fun t : ι =>
    Fin.exists_embedding_eq₂ (K := m + 4)
      (by have : raw.kPN t ≤ kPNMax := Finset.le_sup (Finset.mem_univ t); omega)
      (i := Fin.natAdd (raw.kPN t + 1) (0 : Fin 2)) (o := (Fin.last (raw.kPN t)).castAdd 2)
      (by simp [Fin.ext_iff]) hVN
  obtain ⟨eC, heC, heC'⟩ := Fin.exists_embedding_eq₂ (K := m + 4) (by omega)
    (i := Fin.natAdd (raw.kC + 1) (0 : Fin 2)) (o := (Fin.last raw.kC).castAdd 2)
    (by simp [Fin.ext_iff]) hVC
  let cPNMax := Finset.univ.sup fun t => raw.cPN t + raw.cPN₁ t + raw.cPN' t
  let D := raw.cfr + raw.cuf + raw.cI + raw.cE + raw.cPE + raw.cN + raw.cF + raw.cC +
    raw.cI' + raw.cN' + raw.cF' + raw.cPE' + cPNMax + raw.cC' + m + 100
  have hcPN_le (t : ι) : raw.cPN t + raw.cPN₁ t + raw.cPN' t ≤ cPNMax :=
    Finset.le_sup (f := fun t => raw.cPN t + raw.cPN₁ t + raw.cPN' t) (Finset.mem_univ t)
  exact ⟨{
    raw, m, V, N, W, C, hVN, hVW, hNW, hVC, eI, eE, eN, eF, ePE, ePN, eC
    heI, heE, heN, heN', heF, hePE, hePN, hePN', heC, heC', D
    G := 1000 * (m + 5) * D * (2 * cS + 8)
    hD_cfr := by dsimp only [D]; omega
    hD_cuf := by dsimp only [D]; omega
    hD_cI := by dsimp only [D]; omega
    hD_cE := by dsimp only [D]; omega
    hD_cPE := by dsimp only [D]; omega
    hD_cN := by dsimp only [D]; omega
    hD_cF := by dsimp only [D]; omega
    hD_cC := by dsimp only [D]; omega
    hD_cI' := by dsimp only [D]; omega
    hD_cN' := by dsimp only [D]; omega
    hD_cF' := by dsimp only [D]; omega
    hD_cPE' := by dsimp only [D]; omega
    hD_cPN := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cPN₁ := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cPN' := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cC' := by dsimp only [D]; omega
    hD_m := by dsimp only [D]; omega
    hkI_m := by dsimp only [m]; omega
    hkE_m := by dsimp only [m]; omega
    hkN_m := by dsimp only [m]; omega
    hkF_m := by dsimp only [m]; omega
    hkPE_m := by dsimp only [m]; omega
    hkC_m := by dsimp only [m]; omega
    hkPN_m := fun t => by
      have : raw.kPN t ≤ kPNMax := Finset.le_sup (Finset.mem_univ t)
      dsimp only [m]
      omega
    hG_eq := rfl }⟩

private theorem EmbeddedTMs.hmulU {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (E : EmbeddedTMs spec cS) (a : α) {c x : ℕ} (hc : c ≤ E.D) (hx : x ≤ E.L a) :
    c * (x + 1) ≤ E.U a :=
  Nat.mul_le_mul hc (Nat.add_le_add_right hx 1)

private theorem EmbeddedTMs.hmulU2 {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (E : EmbeddedTMs spec cS) (a : α) {c x : ℕ} (hc : c ≤ E.D) (hx : x ≤ E.L a) :
    c * (2 * x + 1 + 1) ≤ 2 * E.U a := by
  calc c * (2 * x + 1 + 1) ≤ E.D * (2 * (E.L a + 1)) := Nat.mul_le_mul hc (by omega)
    _ = 2 * E.U a := by dsimp only [U]; ring

private theorem EmbeddedTMs.hsmallU {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (E : EmbeddedTMs spec cS) {a : α} (hS1 : 1 ≤ S a) :
    100 * (E.L a + 1) + E.m ≤ E.U a := by
  have h1 : 1 ≤ E.L a := Nat.mul_pos (by omega) hS1
  calc 100 * (E.L a + 1) + E.m ≤ (E.m + 100) * (E.L a + 1) := by nlinarith
    _ ≤ E.D * (E.L a + 1) := Nat.mul_le_mul_right _ E.hD_m

private theorem EmbeddedTMs.hG {α σ ι : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {start : α → σ} {S : α → ℕ} {spec : PassMachineSpec ι enc encS start S} {cS : ℕ}
    (E : EmbeddedTMs spec cS) {a : α} (hS1 : 1 ≤ S a) {r : ℕ} (hr : r ≤ 1000 * (E.m + 5)) :
    r * E.U a ≤ E.G * S a := by
  have hLin : E.L a + 1 ≤ (2 * cS + 8) * S a := by dsimp only [L]; linarith
  rw [E.hG_eq]
  dsimp only [U]
  calc r * (E.D * (E.L a + 1)) ≤ 1000 * (E.m + 5) * (E.D * ((2 * cS + 8) * S a)) := by gcongr
    _ = 1000 * (E.m + 5) * E.D * (2 * cS + 8) * S a := by ring

private theorem EmbeddedTMs.wordBound {α σ ι : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {start : α → σ} {S : α → ℕ}
    {spec : PassMachineSpec ι enc encS start S} {cS : ℕ} (E : EmbeddedTMs spec cS)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    {a : α} {s : σ} (hs : (encS s).length ≤ cS * S a)
    (fl : List Bool) (hfl : fl.length ≤ spec.flagBound) (j : Fin (E.m + 4)) :
    (passTapes E.V E.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl j).length ≤
      E.G * S a := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have h0 : (encPass encS (⟨s, 0, none⟩ : PassState σ)).length ≤ E.L a :=
    scan_length_le (qm₀ := spec.qm₀) hlog hs 0 (Nat.zero_le _)
  have hUG : E.U a ≤ E.G * S a := by simpa only [one_mul] using E.hG hS1 (r := 1) (by omega)
  have hU1 := E.hsmallU hS1
  have hfb := spec.hflagBound
  refine (passTapes_length_le E.V E.C _ fl j).trans (max_le ?_ ?_)
  · rw [length_delimit]
    linarith only [h0, hU1, hUG]
  · linarith only [hfl, hfb, hU1, hUG]

private theorem EmbeddedTMs.initial_spec {α σ ι : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {start : α → σ} {S : α → ℕ}
    {spec : PassMachineSpec ι enc encS start S} {cS : ℕ} (E : EmbeddedTMs spec cS)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (hs : (encS (start a)).length ≤ cS * S a) :
    ∃ t, TransformsTapes
      ((E.raw.tmI.outputToWord.extendTapes E.eI).seq ((E.raw.tmC.onWords true).extendTapes E.eC))
      (fun inp ws => inp = enc a ∧ ws = fun _ => [])
      (fun _ _ ws' e =>
        ws' = passTapes E.V E.C (delimit (encPass encS (⟨start a, 0, none⟩ : PassState σ)))
          (spec.flagWord (start a)) ∧ e = [])
      t (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hlen : (encPass encS (⟨start a, 0, none⟩ : PassState σ)).length ≤ E.L a :=
    scan_length_le (qm₀ := spec.qm₀) hlog hs 0 (Nat.zero_le _)
  have hI₀ := (E.raw.htmI a).outputToWord_onTape E.heI
  have hC₀ := (E.raw.htmC (⟨start a, 0, none⟩ : PassState σ)).onWords_extendTapes true E.heC E.heC'
  have hcont := hC₀.imp
    (Q' := fun _ _ ws' e => ws' = passTapes E.V E.C
      (delimit (encPass encS (⟨start a, 0, none⟩ : PassState σ)))
      (spec.flagWord (start a)) ∧ e = [])
    (fun _ _ h => h) (fun _ _ _ _ hw ⟨hw', he⟩ => ⟨by rw [hw', hw]; rfl, he⟩) le_rfl le_rfl
  refine ⟨_, (hI₀.seq_eq hcont).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa [passTapes] using h) le_rfl
    (le_trans ?_ (E.hG hS1 (r := 50) (by omega)))⟩
  have hfl := spec.hflag_len (start a)
  have hfb := spec.hflagBound
  have hcI_le : E.raw.cI * (S a + 1) ≤ E.U a :=
    E.hmulU a E.hD_cI (Nat.le_mul_of_pos_left _ (by omega))
  have h1 := E.hmulU a E.hD_cI' hlen
  have h2 := E.hmulU a E.hD_cfr hlen
  have h3 := E.hmulU a E.hD_cC' hlen
  have h4 := E.hmulU a E.hD_cuf hlen
  have h5 := E.hmulU a E.hD_cC hlen
  have h6 := E.hmulU2 a E.hD_cC' hlen
  have h7 := E.hmulU2 a E.hD_cuf hlen
  have hsmall := E.hsmallU hS1
  have hsub1 : E.m + 4 - (E.raw.kI + 1) ≤ E.m + 4 := Nat.sub_le _ _
  have hsub2 : E.m + 4 - (E.raw.kC + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
  simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, encBits_apply]
  linarith only [hlen, hfl, hfb, hcI_le, h1, h2, h3, h4, h5, h6, h7, hsmall, hsub1, hsub2,
    E.hkI_m, E.hkC_m]

private theorem EmbeddedTMs.pass_spec {α σ ι : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {start : α → σ} {S : α → ℕ}
    {spec : PassMachineSpec ι enc encS start S} {cS : ℕ} (E : EmbeddedTMs spec cS)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (s : σ) (t : ι) (hs : (encS s).length ≤ cS * S a)
    (hs' : (encS (spec.nextState a s t)).length ≤ cS * S a)
    (hlive : spec.qm₀.halted s = false) (fl : List Bool) (hfl : fl.length ≤ spec.flagBound) :
    ∃ time, TransformsTapes
      (passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        ((E.raw.tmE.inputFromWord true).extendTapes E.eE)
        ((E.raw.tmN.onWords true).extendTapes E.eN)
        ((E.raw.tmPE.inputFromWord true).extendTapes E.ePE)
        (((E.raw.tmPN t).onWords true).extendTapes (E.ePN t))
        ((E.raw.tmC.onWords true).extendTapes E.eC) E.V E.N E.W E.C E.hVN E.hVW E.hNW)
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ ws' e =>
        let s' := spec.nextState a s t
        ws' = passTapes E.V E.C (delimit (encPass encS (⟨s', 0, none⟩ : PassState σ)))
          (spec.flagWord s') ∧ e = [])
      time (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hq : ∀ j ≤ (enc a).length,
      (encPass encS (streamState (⟨s, 0, none⟩ : PassState σ) (passNext spec.qm₀) (enc a)
        j)).length ≤ E.L a :=
    scan_length_le (qm₀ := spec.qm₀) hlog hs
  have hqn := hq (enc a).length le_rfl
  have hq' : (encPass encS (⟨spec.nextState a s t, 0, none⟩ : PassState σ)).length ≤ E.L a :=
    scan_length_le (qm₀ := spec.qm₀) hlog hs' 0 (Nat.zero_le _)
  have hsmall := E.hsmallU hS1
  have hend := spec.hend a s t hlive
  refine pass_transforms spec E.hVN E.hVW E.hNW E.hVC (Nat.mul_pos (by omega) hS1) hsmall
    (E.hG hS1 le_rfl) (fun p => (E.raw.htmE p).inputFromWord_extendTapes true E.heE)
    (fun p => (E.raw.htmN p).onWords_extendTapes true E.heN E.heN')
    (fun p => (E.raw.htmPE p).inputFromWord_extendTapes true E.hePE)
    (fun p => (E.raw.htmPN t p).onWords_extendTapes true (E.hePN t) (E.hePN' t))
    (fun p => (E.raw.htmC p).onWords_extendTapes true E.heC E.heC')
    hlive hfl hq hq' ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h₀ := hq j hj.le
    have hsub : E.m + 4 - (E.raw.kE + 2) ≤ E.m + 4 := Nat.sub_le _ _
    rw [length_encProd]
    simp only [encBool_apply, List.length_singleton]
    dsimp only [EmbeddedTMs.L] at h₀ hsmall
    linarith only [h₀, hsmall, hsub, E.hkE_m]
  · intro j hj
    have h₀ := hq j hj.le
    have h₁ := hq (j + 1) hj
    have hu1 := E.hmulU a E.hD_cN' h₁
    have hu2 := E.hmulU a E.hD_cfr h₁
    have hu3 : E.raw.cN * (2 * (encPass encS (streamState (⟨s, 0, none⟩ : PassState σ)
        (passNext spec.qm₀) (enc a) j)).length + 1 + 1 + 1) ≤ 4 * E.U a := by
      calc _ ≤ E.D * (4 * (E.L a + 1)) := Nat.mul_le_mul E.hD_cN (by linarith only [h₀])
        _ = 4 * E.U a := by dsimp only [U]; ring
    have hsub : E.m + 4 - (E.raw.kN + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit,
      ← streamState_succ (⟨s, 0, none⟩ : PassState σ) _ _ hj]
    rw [length_encProd]
    simp only [encBool_apply, List.length_singleton]
    dsimp only [EmbeddedTMs.L] at h₀ h₁ hsmall
    linarith only [h₀, h₁, hu1, hu2, hu3, hsmall, hsub, E.hkN_m]
  · have hu1 := E.hmulU a E.hD_cPE' hqn
    have hu2 := E.hmulU a E.hD_cuf hqn
    have hu3 := E.hmulU2 a E.hD_cPE' hqn
    have hu4 := E.hmulU2 a E.hD_cuf hqn
    have hsub : E.m + 4 - (E.raw.kPE + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [id_eq, encDelimited_apply, length_delimit]
    dsimp only [EmbeddedTMs.L] at hqn hsmall
    linarith only [hqn, hu1, hu2, hu3, hu4, hsmall, hsub, E.hkPE_m]
  · have hu1 := E.hmulU a (E.hD_cPN' t) hq'
    have hu2 := E.hmulU a E.hD_cfr hq'
    have hu3 := E.hmulU a (E.hD_cPN₁ t) hqn
    have hu4 := E.hmulU a E.hD_cuf hqn
    have hu5 := E.hmulU a (E.hD_cPN t) hqn
    have hu6 := E.hmulU2 a (E.hD_cPN₁ t) hqn
    have hu7 := E.hmulU2 a E.hD_cuf hqn
    have hsub : E.m + 4 - (E.raw.kPN t + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, hend]
    dsimp only [EmbeddedTMs.L] at hqn hq' hsmall
    linarith only [hqn, hq', hu1, hu2, hu3, hu4, hu5, hu6, hu7, hsmall, hsub, E.hkPN_m t]
  · have hfl' := spec.hflag_len (spec.nextState a s t)
    have hfb := spec.hflagBound
    have hu1 := E.hmulU a E.hD_cC' hq'
    have hu2 := E.hmulU a E.hD_cuf hq'
    have hu3 := E.hmulU a E.hD_cC hq'
    have hu4 := E.hmulU2 a E.hD_cC' hq'
    have hu5 := E.hmulU2 a E.hD_cuf hq'
    have hsub : E.m + 4 - (E.raw.kC + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, encBits_apply]
    linarith only [hq', hfl', hfb, hu1, hu2, hu3, hu4, hu5, hsmall, hsub, E.hkC_m]

private theorem EmbeddedTMs.final_spec {α σ ι : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} {start : α → σ} {S : α → ℕ}
    {spec : PassMachineSpec ι enc encS start S} {cS : ℕ} (E : EmbeddedTMs spec cS)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (s : σ) (hs : (encS s).length ≤ cS * S a)
    (fl : List Bool) (hfl : fl.length ≤ spec.flagBound) :
    ∃ time, TransformsTapes
      (((clearWork Bool).extendTapes (tapeEmb E.C)).seq
        ((E.raw.tmF.inputFromWord true).extendTapes E.eF))
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ _ e => e = [spec.acc s]) time (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hlen : (encPass encS (⟨s, 0, none⟩ : PassState σ)).length ≤ E.L a :=
    scan_length_le (qm₀ := spec.qm₀) hlog hs 0 (Nat.zero_le _)
  have hclr : TransformsTapes ((clearWork Bool).extendTapes (tapeEmb E.C))
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl)
      (fun _ _ ws' e => ws' = Function.update (fun _ => []) E.V
        (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) ∧ e = [])
      (3 * (fl.length + 1)) (fl.length + 2 + (E.m + 3)) := by
    have hc := (transformsTapes_clearWork (Symbol := Bool) fl).extendTapes (tapeEmb E.C)
    refine hc.imp
      (fun _ ws ⟨_, hws⟩ => by
        rw [hws]
        change passTapes E.V E.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl E.C = fl
        simp [passTapes])
      (fun _ ws ws' em ⟨_, hws⟩ ⟨⟨h0, hem⟩, hrest⟩ => ⟨funext fun i => ?_, hem⟩) le_rfl le_rfl
    by_cases hi : i = E.C
    · subst hi
      have h0' : ws' E.C = [] := congrFun h0 0
      rw [h0', Function.update_of_ne E.hVC.symm]
    · have hnot : i ∉ Set.range (tapeEmb E.C) := fun ⟨j, hj⟩ => hi (by fin_cases j; exact hj.symm)
      rw [hrest i hnot, hws]
      simp [passTapes, hi]
  have hF₀ := (E.raw.htmF (⟨s, 0, none⟩ : PassState σ)).inputFromWord_extendTapes true E.heF
  have hF' := hF₀.imp
    (Q' := fun _ _ ws' e => ws' = Function.update (fun _ => []) E.V
      (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) ∧ e = [spec.acc s])
    (fun _ _ h => h)
    (fun _ _ _ _ hws ⟨hws', hem⟩ =>
      ⟨hws'.trans hws, by simpa [passFinish, spec.hqm₀_finish] using hem⟩)
    le_rfl le_rfl
  refine ⟨_, (hclr.seq_eq hF').imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa only [List.nil_append] using h.2) le_rfl
    (le_trans ?_ (E.hG hS1 (r := 50) (by omega)))⟩
  have hfb := spec.hflagBound
  have hu1 := E.hmulU a E.hD_cF' hlen
  have hu2 := E.hmulU a E.hD_cuf hlen
  have hu3 := E.hmulU a E.hD_cF hlen
  have hu4 := E.hmulU2 a E.hD_cF' hlen
  have hu5 := E.hmulU2 a E.hD_cuf hlen
  have hsmall := E.hsmallU hS1
  have hsub : E.m + 4 - (E.raw.kF + 2) ≤ E.m + 4 := Nat.sub_le _ _
  simp only [id_eq, encDelimited_apply, length_delimit]
  linarith only [hlen, hfl, hfb, hu1, hu2, hu3, hu4, hu5, hsmall, hsub, E.hkF_m]

end PushdownPass

/-- Compile a `PassMachineSpec` into finite-state native `CompiledPassTMs` running `passTM` on a
shared tape bank with uniform space constant `c` in `S`. -/
theorem compile_pushdownPassTMs {α σ ι : Type} [Finite ι]
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {start : α → σ} {S : α → ℕ}
    (spec : PassMachineSpec ι enc encS start S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a) (cS : ℕ) :
    Nonempty (CompiledPassTMs spec cS) := by
  obtain ⟨raw⟩ := PushdownPass.compile_raw spec
  obtain ⟨E⟩ := PushdownPass.embed_raw raw cS
  let : Finite E.raw.SI := E.raw.finiteI
  let : Finite E.raw.SE := E.raw.finiteE
  let : Finite E.raw.SN := E.raw.finiteN
  let : Finite E.raw.SF := E.raw.finiteF
  let : Finite E.raw.SPE := E.raw.finitePE
  let : ∀ t, Finite (E.raw.SPN t) := E.raw.finitePN
  let : Finite E.raw.SC := E.raw.finiteC
  exact ⟨{
    k := E.m + 4
    SI := _
    SP := fun t => _
    SF := _
    finiteI := inferInstance
    -- Nested `Sum`/`Option` state type of the multi-pass `passTM` exceeds the default `maxSize`.
    finiteP := fun t => by set_option synthInstance.maxSize 1024 in infer_instance
    finiteF := inferInstance
    I := (E.raw.tmI.outputToWord.extendTapes E.eI).seq ((E.raw.tmC.onWords true).extendTapes E.eC)
    P := fun t => passTM
      (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
      ((E.raw.tmE.inputFromWord true).extendTapes E.eE)
      ((E.raw.tmN.onWords true).extendTapes E.eN)
      ((E.raw.tmPE.inputFromWord true).extendTapes E.ePE)
      (((E.raw.tmPN t).onWords true).extendTapes (E.ePN t))
      ((E.raw.tmC.onWords true).extendTapes E.eC) E.V E.N E.W E.C E.hVN E.hVW E.hNW
    F := ((clearWork Bool).extendTapes (tapeEmb E.C)).seq
      ((E.raw.tmF.inputFromWord true).extendTapes E.eF)
    V := E.V
    C := E.C
    c := E.G
    hVC := E.hVC
    wordBound := fun hs fl hfl j => E.wordBound hlog hs fl hfl j
    initial_spec := fun a hs => E.initial_spec hlog a hs
    pass_spec := fun a s t hs hs' hlive fl hfl => E.pass_spec hlog a s t hs hs' hlive fl hfl
    final_spec := fun a s hs fl hfl => E.final_spec hlog a s hs fl hfl }⟩

end Turing.QueryMachine
