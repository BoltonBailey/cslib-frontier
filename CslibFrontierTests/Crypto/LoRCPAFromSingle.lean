/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
import CslibFrontier.Crypto.Computational.GoldwasserMicali
import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PPT

/-!
# Tests for Left-or-Right CPA from Single-Challenge Semantic Security

Smoke tests and boundary witnesses for `Cslib.Crypto.Encryption.LoRCPA` and
`Cslib.Crypto.Encryption.LoRCPA.FromSingle`: hybrid endpoint identities, concrete
`dyadicSize (Q n)` and uniform `Q n` advantage equalities, strict-PPT certificates, positive
witness showing an adaptive adversary whose second query length and state update depend directly on
the first oracle ciphertext `c₁` satisfies `LoRAdversaryOf.IsPPT` (and refutes any
transcript-independent length bound), negative boundary witness refuting `LoRAdversaryOf.IsPPT` for
an unbounded-depth transcript-doubling adversary, positive asymptotic
`INDCPAOn`/`INDCPAOf`/`LoRINDCPA`/`WordLoRINDCPA` clients on genuinely correct schemes
(Regev, bitwise Regev under `DecisionLWE`, Goldwasser–Micali `encrypt` and `encryptWord` under
`QuadraticResiduosityHard`, and Paillier under `DCR`), and nonvacuity via a plaintext-leaking
scheme.
-/

set_option linter.privateModule false

namespace LoRCPAFromSingleTests

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM

private def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])
private def constBitEncrypt (_ : ℕ) (_ : List Bool) (_ : Bool) : ProbComp (List Bool) :=
  pure [false]
private def constWordEncrypt (_ : ℕ) (_ _ : List Bool) : ProbComp (List Bool) := pure [false]

private noncomputable def constWordAdv : WordLoRAdversary where
  start _ _ := pure []
  query _ st tr := pure { msg₀ := [(tr.headD []).headD false], msg₁ := [false], state := st }
  guess _ _ tr := pure (tr.length == 3)

private lemma isPPT_constWordAdv : LoRAdversaryOf.IsPPT encBits constWordAdv where
  start := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  query := by
    apply ComputableInPolyTime.isPPTOn
    have htr : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
        (by fun_prop)
    have hbit : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => (x.2.2.headD []).headD false)
        encLoRStageInput encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp htr
    have hmsg0 : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => [(x.2.2.headD []).headD false])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp hbit
    exact encChoiceOut_mk_polyTime encBits
      (encMessagePair_mk_polyTime hmsg0 (ComputableInPolyTime.const [false])) (by fun_prop)
  guess := by
    apply ComputableInPolyTime.isPPTOn
    polytime
  state_growth := ⟨0, 0, 0, fun _ _ _ r hr => by
    simp only [constWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr; simp⟩
  msg_length_le := ⟨0, 4, 0, fun _ _ _ r hr => by
    simp only [constWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    simp [encMessagePair_apply, encProd_apply, encBits_apply]⟩

/-- Hybrid endpoint identities match left (`bit = false`) at `0` and right (`bit = true`) at
`split ≥ Q n`. -/
theorem constHybridEndpoints (n : ℕ) :
    ProbComp.eval (lorHybridGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv 0 n) =
      ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv false n) ∧
    ProbComp.eval (lorHybridGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv 3 n) =
      ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen constWordEncrypt (fun _ => 3) constWordAdv true n) :=
  ⟨eval_lorHybridGameOn_zero _ _ _ _ _ n,
   eval_lorHybridGameOn_of_le _ _ _ _ _ (Nat.le_refl 3)⟩

private def leakBitEncrypt (_ : ℕ) (_ : List Bool) (m : Bool) : ProbComp (List Bool) := pure [m]

/-- Asks `(false, true)` twice and outputs `true` iff both replies are `[true]`. -/
private noncomputable def bothAdv : LoRAdversary where
  start _ _ := pure []
  query _ _ _ := pure { msg₀ := false, msg₁ := true, state := [] }
  guess _ _ tr := pure (tr == [[true], [true]])

private theorem advantage_bothAdv (n : ℕ) :
    Game.advantage
      (ProbComp.eval (lorGame constKeyGen leakBitEncrypt (fun _ => 2) bothAdv false n))
      (ProbComp.eval (lorGame constKeyGen leakBitEncrypt (fun _ => 2) bothAdv true n)) = 1 := by
  simp [lorGameOn, lorDistinguisherOn, lorRunOn, lorStepOn, OracleComp.iterate_succ,
    OracleComp.iterate_zero, constKeyGen, leakBitEncrypt, bothAdv, Game.advantage,
    Game.succProbability]

/-- `advantage_lorGameOn_eq` where neither side vanishes: against the bit-leaking scheme with
`Q n = 2`, the certified `lorToSingle` has advantage exactly `1 / dyadicSize 2 = 1 / 4`. -/
theorem leak_exact_eq (n : ℕ) :
    Game.advantage
      (ProbComp.eval (game constKeyGen leakBitEncrypt
        (lorToSingle (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv) false n))
      (ProbComp.eval (game constKeyGen leakBitEncrypt
        (lorToSingle (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv) true n)) =
      1 / 4 := by
  have h := advantage_lorGameOn_eq (fun _ _ _ _ => true) constKeyGen leakBitEncrypt (fun _ => 2)
    bothAdv n
  have h4 : dyadicSize 2 = 4 := by decide
  rw [advantage_bothAdv, h4] at h
  rw [eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast h.symm

/-- `advantage_lorGameOn_eq_uniform` on the same instance: the uniform mixture of `lorToSingleAt`
over `Fin 2`, the book's `B`, has advantage `1 / 2`, the printed `1 = Q · (1 / 2)`. -/
theorem leak_exact_eq_uniform (n : ℕ) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin 2)).bind fun i =>
        ProbComp.eval (game constKeyGen leakBitEncrypt
          (lorToSingleAt (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv i.val) false n))
      ((PMF.uniformOfFintype (Fin 2)).bind fun i =>
        ProbComp.eval (game constKeyGen leakBitEncrypt
          (lorToSingleAt (fun _ _ _ _ => true) leakBitEncrypt (fun _ => 2) bothAdv i.val) true n)) =
      1 / 2 := by
  have h := advantage_lorGameOn_eq_uniform (fun _ _ _ _ => true) constKeyGen leakBitEncrypt
    (fun _ => 2) bothAdv n
  rw [advantage_bothAdv] at h
  rw [eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast h.symm

/-- `isPPT_lorToSingleAt` and `isPPT_lorToSingle` certify PPT on `constWordAdv` with `Q n = 3`. -/
theorem isPPT_const_lorToSingle :
    (lorToSingleAt (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constWordEncrypt (fun _ => 3) constWordAdv 1).IsPPT encBits ∧
      (lorToSingle (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constWordEncrypt (fun _ => 3) constWordAdv).IsPPT encBits := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      p.2.2.1.length == p.2.2.2.length) (encChallengePairInput encBits) encBool :=
    by polytime
  have henc : IsPPTOn (encKeyedInput encBits) encBits (fun _ => pure [false]) :=
    (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn
  have hQ : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary :=
    ComputableInPolyTime.const 3
  exact ⟨isPPT_lorToSingleAt hvalid henc hQ isPPT_constWordAdv 1,
    isPPT_lorToSingle hvalid henc hQ isPPT_constWordAdv⟩

/-- Positive asymptotic client: constant bit-word encryption satisfies `WordLoRINDCPA` and
unrestricted `LoRINDCPAOf`. -/
theorem const_wordLoRINDCPA :
    WordLoRINDCPA constKeyGen constWordEncrypt (fun _ => 3) ∧
      LoRINDCPAOf encBits constKeyGen constWordEncrypt (fun _ => 3) := by
  have hssW : WordINDCPA constKeyGen constWordEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          constKeyGen constWordEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          if c.msg₀.length == c.msg₁.length then adv.guess n c.state [false]
          else pure false) := by
        simp [gameOn, constWordEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  have hssU : INDCPAOf encBits constKeyGen constWordEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ _ _ => true)
          constKeyGen constWordEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          adv.guess n c.state [false]) := by
        simp [gameOn, constWordEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  have henc : IsPPTOn (encKeyedInput encBits) encBits (fun _ => pure [false]) :=
    (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn
  exact ⟨hssW.wordLoRINDCPA henc (ComputableInPolyTime.const 3),
    hssU.lorINDCPAOf henc (ComputableInPolyTime.const 3)⟩

/-- Positive asymptotic client: constant single-bit encryption satisfies `LoRINDCPA`. -/
theorem const_lorINDCPA : LoRINDCPA constKeyGen constBitEncrypt (fun _ => 3) := by
  have hss : INDCPA constKeyGen constBitEncrypt := fun adv _ =>
    negligible_of_le negligible_zero fun n => by
      have hconst (b : Bool) : ProbComp.eval (gameOn (fun _ _ _ _ => true)
          constKeyGen constBitEncrypt adv b n) = ProbComp.eval (do
          let keys ← constKeyGen n
          let c ← adv.choose n keys.1
          adv.guess n c.state [false]) := by
        simp [gameOn, constBitEncrypt]
      simp [Game.advantage, hconst false, hconst true]
  exact hss.lorINDCPA
    ((ComputableInPolyTime.const ([false] : List Bool)).isPPTOn)
    (ComputableInPolyTime.const 3)

/-- Nonvacuity: plaintext-leaking bit-word encryption fails `WordLoRINDCPA` via a 1-query adversary
distinguishing `[false]` from `[true]`. -/
theorem leak_not_wordLoRINDCPA :
    ¬ WordLoRINDCPA constKeyGen (fun _ _ m => pure m) (fun _ => 1) := by
  let adv : WordLoRAdversary :=
    { start := fun _ _ => pure []
      query := fun _ _ _ => pure { msg₀ := [false], msg₁ := [true], state := [] }
      guess := fun _ _ tr => pure (tr == [[true]]) }
  have hadv : LoRAdversaryOf.IsPPT encBits adv :=
    { start := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      query := (ComputableInPolyTime.const
        ({ msg₀ := [false], msg₁ := [true], state := [] } : ChoiceOut (List Bool))).isPPTOn
      guess := by
        apply ComputableInPolyTime.isPPTOn
        polytime
      state_growth := ⟨0, 0, 0, fun _ _ _ r hr => by
        simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; simp⟩
      msg_length_le := ⟨0, 4, 0, fun _ _ _ r hr => by
        simp only [adv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        simp [encMessagePair_apply, encProd_apply, encBits_apply]⟩ }
  intro hsec
  have hneg := hsec adv hadv
  have hadv1 : ∀ n, Game.advantage
      (ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen (fun _ _ m => pure m) (fun _ => 1) adv false n))
      (ProbComp.eval (lorGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        constKeyGen (fun _ _ m => pure m) (fun _ => 1) adv true n)) = 1 := fun n => by
    simp [lorGameOn, lorDistinguisherOn, lorRunOn, lorStepOn, OracleComp.iterate_succ,
      OracleComp.iterate_zero, constKeyGen, adv, Game.advantage, Game.succProbability]
  have hzero : Filter.Tendsto (fun _ : ℕ => (1 : NNReal)) Filter.atTop (nhds 0) := by
    have h := hneg 0
    simp only [hadv1, pow_zero, one_mul] at h
    exact h
  exact one_ne_zero (tendsto_const_nhds_iff.mp hzero)

/-- Positive adaptive-length witness: a black-box adaptive adversary whose round-2 challenge pair
`(c₁, List.replicate c₁.length false)` and saved-state update `c₁ ++ st` depend directly on the
length of the first oracle ciphertext `c₁` without any hardcoded truncation cap. -/
private def adaptiveSecondQueryAdv : WordLoRAdversary where
  start _ _ := pure []
  query _ st tr := pure <|
    if tr.length == 1 then
      let c₁ := tr.headD []
      { msg₀ := c₁, msg₁ := List.replicate c₁.length false, state := c₁ ++ st }
    else
      { msg₀ := [false], msg₁ := [true], state := st }
  guess _ st tr := pure ((tr.headD []).headD false ^^ st.headD false)

/-- `adaptiveSecondQueryAdv` satisfies `LoRAdversaryOf.IsPPT encBits` at prefix depth `k = 1`,
violates every transcript-independent polynomial challenge-length bound, and produces a certified
strict-PPT single-challenge reduction `lorToSingle` for `Q n = n + 2`. -/
theorem adaptiveSecondQueryAdv_isPPT_and_transcript_dependent :
    LoRAdversaryOf.IsPPT encBits adaptiveSecondQueryAdv ∧
    (¬ ∃ cm dm : ℕ, ∀ n state transcript choice,
      choice ∈ (ProbComp.eval (adaptiveSecondQueryAdv.query n state transcript)).support →
      (encMessagePair encBits choice.toMessagePair).length ≤ cm * (n + state.length + 2) ^ dm) ∧
    (lorToSingle (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      constWordEncrypt (fun n => n + 2) adaptiveSecondQueryAdv).IsPPT encBits := by
  have hadv : LoRAdversaryOf.IsPPT encBits adaptiveSecondQueryAdv := by
    refine ⟨(ComputableInPolyTime.const ([] : List Bool)).isPPTOn, ?_, ?_, ?_, ?_⟩
    · apply ComputableInPolyTime.isPPTOn
      have hcond : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) => x.2.2.length == 1)
          encLoRStageInput encBool := by polytime
      have hc1 : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
          encLoRStageInput encBits :=
        (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
          (by fun_prop)
      have hzeros : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) =>
            List.replicate (x.2.2.headD []).length false)
          encLoRStageInput encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp
          ((ComputableInPolyTime.length encBool (encL := encBits)).comp hc1)
      have hyes : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) =>
            ({ msg₀ := x.2.2.headD [], msg₁ := List.replicate (x.2.2.headD []).length false,
               state := x.2.2.headD [] ++ x.2.1 } : ChoiceOut (List Bool)))
          encLoRStageInput (encChoiceOut encBits) :=
        encChoiceOut_mk_polyTime encBits (encMessagePair_mk_polyTime hc1 hzeros)
          (ComputableInPolyTime.bitsAppend hc1 (by fun_prop))
      have hno : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) =>
            ({ msg₀ := [false], msg₁ := [true], state := x.2.1 } : ChoiceOut (List Bool)))
          encLoRStageInput (encChoiceOut encBits) :=
        encChoiceOut_mk_polyTime encBits
          (encMessagePair_mk_polyTime (ComputableInPolyTime.const [false])
            (ComputableInPolyTime.const [true]))
          (by fun_prop)
      exact ComputableInPolyTime.ite hcond hyes hno
    · apply ComputableInPolyTime.isPPTOn
      have htr : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
          encLoRStageInput encBits :=
        (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
          (by fun_prop)
      have hbit1 : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) => (x.2.2.headD []).headD false)
          encLoRStageInput encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp htr
      have hbit2 : ComputableInPolyTime
          (fun x : ℕ × List Bool × List (List Bool) => x.2.1.headD false)
          encLoRStageInput encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (by fun_prop)
      exact (ComputableInPolyTime.of_finite (encIn := encProd encBool encBool) (encOut := encBool)
        fun p => p.1 ^^ p.2).comp (hbit1.prod hbit2)
    · refine ⟨1, 1, 1, fun n st tr choice hchoice => ?_⟩
      simp only [adaptiveSecondQueryAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
      subst hchoice
      split_ifs with hlen
      · obtain ⟨c₁, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
        rw [transcriptPrefix_of_length_le (by simp)]
        simp only [List.headD_cons, List.length_append, encList_cons, encList_nil, encBits_apply,
          length_delimit, List.length_nil, Nat.pow_one, Nat.one_mul]
        omega
      · simp
    · refine ⟨1, 4, 1, fun n st tr choice hchoice => ?_⟩
      simp only [adaptiveSecondQueryAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
      subst hchoice
      split_ifs with hlen
      · obtain ⟨c₁, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
        rw [transcriptPrefix_of_length_le (by simp)]
        simp only [List.headD_cons, encMessagePair_apply, encProd_apply, encBits_apply,
          encList_cons, encList_nil, List.length_append, length_delimit, List.length_replicate,
          List.length_nil, Nat.pow_one]
        omega
      · simp only [encMessagePair_apply, encProd_apply, encBits_apply, List.length_append,
          length_delimit, List.length_singleton, Nat.pow_one]
        omega
  have hnotIndep : ¬ ∃ cm dm : ℕ, ∀ n state transcript choice,
      choice ∈ (ProbComp.eval (adaptiveSecondQueryAdv.query n state transcript)).support →
      (encMessagePair encBits choice.toMessagePair).length ≤ cm * (n + state.length + 2) ^ dm := by
    rintro ⟨cm, dm, hmsg⟩
    let c₁ : List Bool := List.replicate (cm * 2 ^ dm + 1) false
    have hmem : ({ msg₀ := c₁, msg₁ := List.replicate c₁.length false, state := c₁ } :
          ChoiceOut (List Bool)) ∈
        (ProbComp.eval (adaptiveSecondQueryAdv.query 0 [] [c₁])).support := by
      simp [adaptiveSecondQueryAdv]
    have hle := hmsg 0 [] [c₁] _ hmem
    simp only [encMessagePair_apply, encProd_apply, encBits_apply, List.length_append,
      length_delimit, List.length_nil, List.length_replicate, zero_add, c₁] at hle
    omega
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      p.2.2.1.length == p.2.2.2.length) (encChallengePairInput encBits) encBool := by polytime
  have henc : IsPPTOn (encKeyedInput encBits) encBits (fun _ => pure [false]) :=
    (ComputableInPolyTime.const ([false] : List Bool)).isPPTOn
  have hQ : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary := by fun_prop
  exact ⟨hadv, hnotIndep, isPPT_lorToSingle hvalid henc hQ hadv⟩

/-- Boundary witness: an adaptive adversary that doubles the latest transcript ciphertext
`c ++ c` on every round satisfies uniform strict-PPT `start`, `query`, `guess` and zero
`state_growth`, yet is still rejected by `LoRAdversaryOf.IsPPT.msg_length_le` at every finite
prefix depth `k`, blocking unbounded-depth exponential transcript blowup. -/
private def doublingWordAdv : WordLoRAdversary where
  start _ _ := pure []
  query _ st tr :=
    let m := tr.headD [false] ++ tr.headD [false]
    pure { msg₀ := m, msg₁ := m, state := st }
  guess _ _ _ := pure false

theorem doublingWordAdv_stages_and_not_isPPT :
    Probability.IsPPT encBits doublingWordAdv.start ∧
    IsPPTOn encLoRStageInput (encChoiceOut encBits)
      (fun ⟨n, state, transcript⟩ => doublingWordAdv.query n state transcript) ∧
    IsPPTOn encLoRStageInput encBool
      (fun ⟨n, state, transcript⟩ => doublingWordAdv.guess n state transcript) ∧
    (∃ k cs ds : ℕ, ∀ n state transcript choice,
      choice ∈ (ProbComp.eval (doublingWordAdv.query n state transcript)).support →
      choice.state.length ≤
        state.length +
          cs * (n + (encList encBits (transcriptPrefix k transcript)).length + 2) ^ ds) ∧
    ¬ LoRAdversaryOf.IsPPT encBits doublingWordAdv := by
  refine ⟨(ComputableInPolyTime.const ([] : List Bool)).isPPTOn, ?_,
    (ComputableInPolyTime.const false).isPPTOn, ⟨0, 0, 0, ?_⟩, ?_⟩
  · apply ComputableInPolyTime.isPPTOn
    have htr : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [false])
        encLoRStageInput encBits :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) [false]).comp
        (by fun_prop)
    have hdbl : ComputableInPolyTime
        (fun x : ℕ × List Bool × List (List Bool) =>
          x.2.2.headD [false] ++ x.2.2.headD [false])
        encLoRStageInput encBits :=
      ComputableInPolyTime.bitsAppend htr htr
    exact encChoiceOut_mk_polyTime encBits (encMessagePair_mk_polyTime hdbl hdbl) (by fun_prop)
  · intro _ st tr choice hchoice
    simp only [doublingWordAdv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · intro hadv
    obtain ⟨k, cm, dm, hmsg⟩ := hadv.msg_length_le
    let tr₀ : List (List Bool) := List.replicate k []
    let L : ℕ := (encList encBits tr₀).length
    let c : List Bool := List.replicate (cm * (L + 2) ^ dm + 1) false
    have hmem : ({ msg₀ := c ++ c, msg₁ := c ++ c, state := ([] : List Bool) } :
          ChoiceOut (List Bool)) ∈
        (ProbComp.eval (doublingWordAdv.query 0 [] (c :: tr₀))).support := by
      simp [doublingWordAdv]
    have hle := hmsg 0 [] (c :: tr₀) { msg₀ := c ++ c, msg₁ := c ++ c, state := [] } hmem
    have hpref : transcriptPrefix k (c :: tr₀) = tr₀ := by
      rw [transcriptPrefix_cons_of_le (by simp [tr₀]),
        transcriptPrefix_of_length_le (by simp [tr₀])]
    rw [hpref] at hle
    simp only [encMessagePair_apply, encProd_apply, encBits_apply, List.length_append,
      length_delimit, List.length_nil, List.length_replicate, zero_add, c] at hle
    change _ ≤ cm * (L + 2) ^ dm at hle
    omega

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- Real-scheme client: `INDCPA.lorINDCPA` turns Regev `INDCPA` under `DecisionLWE` into
`Regev.LoRINDCPA`. -/
theorem regev_lorINDCPA_of_decisionLWE {n m w η Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hmargin : ∀ᶠ security in Filter.atTop,
      (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    Regev.LoRINDCPA n m w η Q := by
  have henc : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨security, pk, msg⟩ =>
        Regev.encryptSerialized (n security) (m security) (w security) pk msg) :=
    Regev.isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  exact (Regev.indCPA_of_decisionLWE hn hm hw hmargin hLWE).lorINDCPA henc hQ

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- Real-scheme bit-word client: `WordINDCPA.wordLoRINDCPA` instantiates directly on
`Encryption.bitwiseEncrypt` of Regev under `DecisionLWE` (a genuinely zero-error correct bit-word
scheme over all of `List Bool`, which was previously excluded by `hctLen`). -/
theorem regev_bitwise_wordLoRINDCPA_of_decisionLWE {n m w η Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hmargin : ∀ᶠ security in Filter.atTop,
      (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    WordLoRINDCPA
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (bitwiseEncrypt (fun k => Regev.encryptSerialized (n k) (m k) (w k))) Q := by
  have hkeyGen : IsPPTOn encUnary (encProd encBits encBits)
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k)) :=
    LWE.isPPTOn_keyGenSerialized hn hm hw hη
  have hencBit : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨security, pk, msg⟩ =>
        Regev.encryptSerialized (n security) (m security) (w security) pk msg) :=
    Regev.isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hwordSS : WordINDCPA
      (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (bitwiseEncrypt (fun k => Regev.encryptSerialized (n k) (m k) (w k))) :=
    (Regev.indCPA_of_decisionLWE hn hm hw hmargin hLWE).wordINDCPA_bitwiseEncrypt hkeyGen hencBit
  exact hwordSS.wordLoRINDCPA (isPPTOn_bitwiseEncrypt hencBit) hQ

/-- Real-scheme clients on Goldwasser–Micali (whose ciphertext length depends on `pk.length`, so
both `encrypt` and `encryptWord` previously violated `hctLen`): `INDCPA.lorINDCPA` and
`WordINDCPA.wordLoRINDCPA` apply directly under `QuadraticResiduosityHard`. -/
theorem goldwasserMicali_lorINDCPA_of_qr {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound Q : ℕ → ℕ}
    (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    LoRINDCPA (GoldwasserMicali.blumKeyGen gen) GoldwasserMicali.encrypt Q ∧
      WordLoRINDCPA (GoldwasserMicali.blumKeyGen gen) GoldwasserMicali.encryptWord Q :=
  ⟨(GoldwasserMicali.indcpa_blumGoldwasserMicali hblum hsize hQR).lorINDCPA
      GoldwasserMicali.isPPTOn_encrypt hQ,
   (GoldwasserMicali.wordINDCPA_blumGoldwasserMicali hbound hblum hsize hupper hQR).wordLoRINDCPA
      GoldwasserMicali.isPPTOn_encryptWord hQ⟩

/-- Real-scheme client on Paillier (whose ciphertext length also depends on `pk.length`, previously
violating `hctLen`): `INDCPAOn.lorINDCPAOn` applies directly under `DCR`. -/
theorem paillier_lorINDCPAOn_of_dcr {gen : ℕ → ProbComp BalancedModulus.Desc} {Q : ℕ → ℕ}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    LoRINDCPAOn Paillier.validMessages encNat (Paillier.keyGen gen) Paillier.encrypt Q := by
  have hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => Paillier.validMessages n k m₀ m₁)
      (encChallengePairInput encNat) encBool := by
    let E := encChallengePairInput encNat
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => ofBits p.2.1) E encNat :=
      ComputableInPolyTime.bitsToNat.comp (by dsimp only [E, encChallengePairInput]; fun_prop)
    have hm0 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.1) E encNat := by
      dsimp only [E, encChallengePairInput]; fun_prop
    have hm1 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.2.2.2) E encNat := by
      dsimp only [E, encChallengePairInput]; fun_prop
    simpa only [Paillier.validMessages] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hk)
        (ComputableInPolyTime.binary_lt' hm1 hk)
  exact (Paillier.DCR.indcpaOn_paillier hsize hDCR).lorINDCPAOn hvalid Paillier.isPPTOn_encrypt hQ

end LoRCPAFromSingleTests
