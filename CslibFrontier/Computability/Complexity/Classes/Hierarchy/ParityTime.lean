/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually

/-!
# The sharp parity time hierarchy

A counted diagonal first guesses a padded certificate, then verifies an encoded run
using the transcript controller. Its accepting count is exact: each certificate
contributes one accepting occurrence when the envelope passes the shortness test and
its binary transcript validates, and zero otherwise. The overhead per simulated row
depends only on the decoded verifier and is paid for by dividing the upper clock
before making the unary budget.

## Main result

* `Cslib.Complexity.ParityTIME_ssubset_ParityTIME_of_isLittleO`: strict inclusion
  at the same-input little-o gap for a time-constructible upper clock.
-/

namespace Cslib.Complexity.Diagonal

open _root_.Turing Turing.MultiTapeTM Turing.MultiTapeCTM Turing.MultiTapeMachine
  Turing.MultiTapeMachine.RepeatUntilBlank Turing.MultiTapeTM.Universal WorkTranscriptRow
open Encoding (delimit undelimit)
open Filter

/-- The divided diagonal's certificate count has a fixed native implementation
within time linear in the input length plus the constructible upper clock. -/
private theorem exists_parityDiagonalCount_mem_SharpTIME {g : ℕ → ℕ} (hg : TimeConstructible g) :
    ∃ overhead : ℕ → ℕ,
      parityDiagonalCount (fun e n => g n / (overhead e + 1) / (e + 1))
        (fun e n => g n / (overhead e + 1)) ∈ SharpTIME encBits (fun n => n + g n) := by
  classical
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, hs⟩ := exists_checkedTranscript
  obtain ⟨K, layout, timed, reset, reserve, hscratch, hfresh⟩ :=
    RoundRefreshTapes.exists_standard r₁ r₂ r₃ r₄ r₅ r₆ r₇ 10
  obtain ⟨Q, hQ, body, clock, bound, hbody, hpoly, _, _, hchecked⟩ :=
    hs layout timed reset hscratch reserve hfresh
  obtain ⟨overhead, hover, hpay⟩ := exists_paritySimulationOverhead hpoly
  let ports := reset.verdictTapes reserve (fun i => (hfresh i).2.1)
  let writer : MultiTapeCTM K Bool (Q ⊕ Unit) := startAtCheck (timed.clock 3) body
  let check : MultiTapeCTM K Bool _ := writer.seq (ofDeterministic (checkTranscript ports))
  have hcheck : Nonblocking check :=
    (hbody.repeatUntilBlank (timed.clock 3)).seq (nonblocking_ofDeterministic _)
  let J (x : List Bool) := g x.length / (overhead (undelimit x).length + 1)
  let L (x : List Bool) := J x / ((undelimit x).length + 1)
  let decision (x v : List Bool) : Bool := shortDesc (undelimit x) &&
    @decide (AcceptsBinaryTranscript (decodeDesc (undelimit (undelimit x))) (delimit x ++ v) (J x))
      (Classical.propDecidable _)
  let verdict (v : List Bool) : Bool := decide (v = [true])
  let ticks (x : List Bool) := 2 * g x.length + 3
  have runCheck (x v : List Bool) :
      let small := parityVerifierCfg (input := delimit x ++ v) 1 timed reserve g overhead x
      let c := small.withState (some check.initial)
      HaltsWithin check (ticks x) c ∧ branchCount check verdict (ticks x) c =
        (decision x v).toNat := by
    intro small c
    by_cases active : shortDesc (undelimit x) = true ∧ 0 < J x
    · obtain ⟨hshort, hJ⟩ := active
      let d := decodeDesc (undelimit (undelimit x))
      obtain ⟨hr, hlive, hcomplete, hwords⟩ := parityVerifierCfg_ready 1 timed reset reserve
        (fun i => (hfresh i).2) g overhead x hshort hJ
      obtain ⟨hclock, hhalt, hcount⟩ := hchecked small d (peekWord none) 0 (J x)
        hr hJ rfl hlive hcomplete hwords
      have hle := (hclock.trans (hpay (undelimit x) (g x.length) hJ)).trans
        (Nat.le_add_right _ 3)
      refine ⟨hhalt.mono hle, ?_⟩
      rw [hhalt.branchCount_eq hle verdict]
      simpa [verdict, decision, hshort, Bool.toNat, Bool.cond_eq_ite, d] using hcount
    · have hskip : shortDesc (undelimit x) ≠ true ∨ J x = 0 := by
        exact (not_and_or.mp active).imp_right Nat.eq_zero_of_not_pos
      have hblank : small.workTapeSymbols ports.completed = none := by
        rw [show ports.completed = timed.clock 4 from reset.verdictTapes_completed ..]
        exact parityVerifierCfg_completion 1 timed reserve (fun i => (hfresh i).2.2.1) g overhead x
      have hm := checkedTranscript_inactive body hbody (timed.clock 3) ports small
        (parityVerifierCfg_inactive 1 timed reserve g overhead x hskip) hblank rfl
      have ht : 3 ≤ ticks x := Nat.le_add_left _ _
      refine ⟨hm.1.mono ht, (hm.1.branchCount_eq ht verdict).trans (hm.2.trans ?_)⟩
      rcases hskip with hshort | hzero
      · simp [decision, Bool.eq_false_of_not_eq_true hshort]
      · simp [decision, hzero, not_acceptsBinaryTranscript_zero]
  obtain ⟨scratch, C, prepTime, P, hP, prep, hprep, hprepares⟩ :=
    exists_parityPrepared timed reserve hg hover
  let mount := parityVerifierTapes K scratch
  let reader : MultiTapeCTM ((K + 5) + scratch) Bool _ := check.inputFromTape.extendTapes mount
  have hreader := hcheck.inputFromTape.extendTapes mount
  let both : MultiTapeCTM ((K + 5) + scratch) Bool _ := prep.seq reader
  have runReader (x v : List Bool) :
      let c := parityPreparedCfg scratch timed reserve g overhead x v
      let start := c.withState (some reader.initial)
      HaltsWithin reader (ticks x) start ∧ branchCount reader verdict (ticks x) start =
        (decision x v).toNat := by
    intro c start
    let small := parityVerifierCfg (input := delimit x ++ v) 1 timed reserve g overhead x
    let cfg := Config.emptyOracleEquiv.symm (small.withState (some check.initial))
    let virtual := InputFromTape.config true cfg x c.inputPos
    have hv : viewCfg mount start = virtual.tapes := by
      have he := parityPreparedCfg_view scratch timed reserve (fun i => (hfresh i).2.1)
        g overhead x v
      exact congrArg (fun z => z.withState (some check.initial)) he
    have he : (virtual.embed mount c.workTapes c.workTapePos).tapes = start := by
      change embed mount virtual.tapes c.workTapes c.workTapePos = start
      rw [← hv]
      exact embed_viewCfg mount start
    have hs := runCheck x v
    rw [← he]
    refine ⟨(hs.1.inputFromTape hcheck true cfg c.inputPos).embed hcheck.inputFromTape
        mount virtual _ _ _, ?_⟩
    change branchCount (check.inputFromTape.extendTapes mount) verdict (ticks x) _ = _
    rw [branchCount_embed, branchCount_inputFromTape]
    exact hs.2
  refine ⟨overhead, mem_SharpTIME.mpr ⟨C + 2, C + 3, _, _, inferInstance, both,
    hprep.seq hreader, fun x => ?_⟩⟩
  have h := hprepares x
  have hp := h.2.1
  have perm := h.2.2
  have hnext (result) (hr : result ∈ prep.runList (prepTime x) (prep.initialConfig x).tapes) :
      reader.HaltsWithin (ticks x) (result.withState (some reader.initial)) := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hr)
    exact (runReader x v).1
  have hb := hp.seq hprep hreader (prep.initialConfig x) (prepTime x) (ticks x) hnext
  have hb' : HaltsWithin both (prepTime x + ticks x) (Cfg.init both.initial x) := hb
  have hw : prepTime x + ticks x ≤ (C + 2) * (x.length + g x.length) + (C + 3) := by
    have htime := h.1
    simp only [ticks, Nat.add_mul, Nat.mul_add, Nat.mul_one] at htime ⊢
    omega
  simp only [encBits_apply]
  refine ⟨hb'.mono hw, ?_⟩
  have he : (fun a : List Bool => a == [true]) = verdict := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp [verdict]
  change branchCount both (fun a => a == [true]) _ (Cfg.init both.initial x) = _
  rw [he, hb'.branchCount_eq hw verdict]
  change branchCount (prep.seq reader) verdict (prepTime x + ticks x)
    (Sequential.left reader (prep.initialConfig x)).tapes = _
  rw [branchCount_seq prep reader _ (prepTime x) (ticks x) hp hnext verdict]
  let count (result : Cfg ((K + 5) + scratch) Bool P x) :=
    branchCount reader verdict (ticks x) (result.withState (some reader.initial))
  have hsum := List.Perm.sum_eq (perm.map count)
  change ((prep.runList (prepTime x) (prep.initialConfig x).tapes).map count).sum = _
  rw [hsum, List.map_map]
  let endpoint (v : List Bool) :=
    (parityPreparedCfg scratch timed reserve g overhead x v).withState (none : Option P)
  have hcoins : ((BitString.enumList (L x)).map (count ∘ endpoint)).sum =
      (BitString.enumList (L x)).countP (decision x) := by
    apply List.sum_map_eq_countP
    intro v _
    dsimp only [Function.comp_apply, count]
    have he : branchCount reader verdict (ticks x) ((endpoint v).withState (some reader.initial)) =
        (decision x v).toNat := (runReader x v).2
    rw [he]
    cases decision x v <;> rfl
  rw [hcoins]
  by_cases hx : shortDesc (undelimit x) = true
  · simp [parityDiagonalCount, L, J, decision, hx]
  · have hn : shortDesc (undelimit x) = false := Bool.eq_false_of_not_eq_true hx
    simp [parityDiagonalCount, decision, hn]

end Cslib.Complexity.Diagonal

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM Filter Diagonal Cslib.ForMathlib.Asymptotics
open scoped Asymptotics

/-- The sharp parity time hierarchy on native counting multi-tape machines.
If the upper clock is time-constructible and the input length plus the lower
clock is little-o of it, the lower parity-time class is strictly smaller. -/
public theorem ParityTIME_ssubset_ParityTIME_of_isLittleO {f g : ℕ → ℕ}
    (hg : TimeConstructible g)
    (hfg : (fun n => ((n + f n : ℕ) : ℝ)) =o[atTop] (fun n => (g n : ℝ))) :
    ParityTIME encBits f ⊂ ParityTIME encBits g := by
  have hev : ∀ᶠ n in atTop, n + f n ≤ g n := by
    simpa only [one_mul, Nat.div_one] using IsLittleO.eventually_nat_mul_le_div hfg 1 1 Nat.one_pos
  obtain ⟨B, hB⟩ := Nat.exists_le_mul_add_of_eventually_le hev
  obtain ⟨overhead, hcount⟩ := exists_parityDiagonalCount_mem_SharpTIME hg
  let budget (e n : ℕ) := g n / (overhead e + 1)
  let cert (e n : ℕ) := budget e n / (e + 1)
  have hupper : parityDiagonalCount cert budget ∈ SharpTIME encBits g := by
    refine SharpTIME_mono_of_le_mul_add (C := B + 1) (t₁ := fun n => n + g n) ?_ hcount
    intro n
    have hb := hB n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hD : parityDiagonal cert budget ∈ ParityTIME encBits g := by
    have h : {x | Odd (parityDiagonalCount cert budget x)} ∈ ParityTIME encBits g :=
      ⟨parityDiagonalCount cert budget, hupper, fun _ => Iff.rfl⟩
    exact compl_mem_ParityTIME h
  refine ⟨?_, fun hsub => ?_⟩
  · rintro A ⟨count, hcount, hA⟩
    exact ⟨count, SharpTIME_mono_of_le_mul_add
      (fun n => (Nat.le_add_left _ _).trans (hB n)) hcount, hA⟩
  · exact (parityDiagonal_div_notMem_ParityTIME_of_isLittleO overhead hfg) (hsub hD)

end Cslib.Complexity
