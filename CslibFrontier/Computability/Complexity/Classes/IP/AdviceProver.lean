/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Complexity.Classes.IP.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PolyTime

/-!
# Interactive proofs with a prover computable from short advice

A deterministic prover that answers every message `q`, after the history `h` of the interaction,
with `G (w, (h, q))`, for a polynomial-time function `G` and a short advice word `w`, can be
replaced by Merlin sending `w`: Arthur runs the verifier himself, keeps the history, and answers
its messages by `G`. If the verifier is sound against every prover, so against the prover of every
advice word, this gives a Merlin–Arthur proof system [Babai][Babai1985],
[Arora and Barak, Section 8.2][AroraBarak09].

Fixing the coins `r` of the realizing machine of the verifier
(`Cslib.Probability.IsOraclePPTOn`), the run against the deterministic prover
`Cslib.Complexity.Prover.ofHistoryFun g` is a deterministic fold of the machine over the coins in
which every message is answered by `g` of the history, and the history grows by the message and
its reply (`Cslib.Complexity.Interaction.directRunState`). The acceptance probability against the
prover is the fraction of coin strings on which it accepts
(`Cslib.Complexity.Interaction.acceptProb_ofHistoryFun`). The fold is polynomial-time when `G` is
and the replies are truncated to a polynomial length
(`Cslib.Complexity.Interaction.computableInPolyTime_directRunState`). The theorem assumes that the
honest replies are no longer, so that the truncation changes nothing for them, while for every
other advice word Arthur runs against the truncating prover, which soundness covers. Merlin's
proof in `MA` has a fixed length: it is the advice, framed and padded to a length determined by
the bound on its length (`Cslib.BitString.padWord`).

## Main definitions

* `Cslib.Complexity.Interaction.directRunState`: the deterministic replay of the machine against
  such a prover.

## Main results

* `Cslib.Complexity.Interaction.acceptProb_ofHistoryFun`: acceptance against such a prover is a
  count of coin strings.
* `Cslib.Complexity.mem_MA_of_adviceProver`: an interactive proof whose honest prover is
  computable from short advice puts the problem in `MA`.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Probability

namespace Interaction

open _root_.Turing _root_.Turing.MultiTapeTM

/-- The state of the replay against a history-dependent prover: the configuration and the history
of messages and replies. -/
@[ext] structure AdviceState (k : ℕ) (Control : Type) where
  /-- Current verifier configuration. -/
  config : MultiTapeMachine.FiniteConfig k Bool Control Unit
  /-- Interaction history of prover messages and replies. -/
  history : History

noncomputable section

variable {k : ℕ} {Control : Type} [Finite Control]

/-- Encoding of `AdviceState` as `(config, history)`: framed finite configuration
(`encFiniteConfig`) followed by the interaction history (`encHistory`). -/
enc_structure encAdviceState : AdviceState k Control where
  config : (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)),
  history : encHistory

end

section Direct

variable {k : ℕ} {Control : Type} (M : MultiTapePTM k Bool Control Unit)

/-- What an instruction of a machine does to a configuration and a history when the prover answers
every message `m` after `h` with `g h m`, the machine reading the first `t` bits of the reply. -/
def directBranch (g : History → List Bool → List Bool) (t : ℕ) :
    Option (MultiTapeMachine.Action k Bool Control Unit) → AdviceState k Control →
      AdviceState k Control
  | none, s => s
  | some (.step action symbol move), s => ⟨s.config.step action symbol move, s.history⟩
  | some (.query op next), s =>
    ⟨s.config.receive op next ((g s.history (s.config.channels op).1).take t),
      s.history ++ [((s.config.channels op).1, g s.history (s.config.channels op).1)]⟩

/-- One instruction of `M` with the coin `b`, answering messages by `g`. -/
def directStep (g : History → List Bool → List Bool) (t : ℕ) (s : AdviceState k Control)
    (b : Bool) : AdviceState k Control :=
  directBranch g t (instruction M s.config b) s

/-- The configuration and history of `M` on the input `x` with the coins `r` against the prover
answering every message `m` after `h` by `g h m`: one instruction per coin. -/
def directRunState (g : History → List Bool → List Bool) (x r : List Bool) :
    AdviceState k Control :=
  r.foldl (directStep M g r.length) ⟨MultiTapeMachine.FiniteConfig.init M.initial x, []⟩

/-- The final configuration of `directRunState`. -/
def directRun (g : History → List Bool → List Bool) (x r : List Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit :=
  (directRunState M g x r).config

/-- The handler of the prover `ofHistoryFun g`. -/
private noncomputable abbrev histHandler (g : History → List Bool → List Bool) :
    Unit × List Bool → StateT History PMF (List Bool) :=
  fun q h => PMF.pure (g h q.2, h ++ [(q.2, g h q.2)])

/-- An instruction with a fixed coin against `ofHistoryFun g` is `directStep`. -/
private theorem run_coinStep_ofHistoryFun (g : History → List Bool → List Bool) (t : ℕ)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) (h : History) (b : Bool) :
    (OracleComp.interpret (histHandler g) (coinStep M t cfg b)).run h =
      let s := directStep M g t ⟨cfg, h⟩ b
      PMF.pure (s.config, s.history) := by
  unfold coinStep MultiTapeMachine.finiteStep directStep instruction
  rcases hs : cfg.tapes.state with _ | c
  · simp only [Option.map_none, directBranch, interp_norm, pmf_norm]
  · rcases htr : M.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b with
      ⟨action, symbol, move⟩ | ⟨op, next⟩
    · simp only [Option.map_some, htr, directBranch, interp_norm, pmf_norm, map_pure,
        pure_bind]
    · simp only [Option.map_some, htr, directBranch, interp_norm, pmf_norm, map_pure,
        pure_bind, bind_map_left]
      exact PMF.pure_bind
        (g h (cfg.channels op).1, h ++ [((cfg.channels op).1, g h (cfg.channels op).1)])
        (fun p => PMF.pure (cfg.receive op next (List.take t p.1), p.2))

/-- The instructions with fixed coins against `ofHistoryFun g` are the fold of `directStep`. -/
private theorem run_foldlM_ofHistoryFun (g : History → List Bool → List Bool) (t : ℕ)
    (r : List Bool) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) (h : History) :
    (OracleComp.interpret (histHandler g) (r.foldlM (coinStep M t) cfg)).run h =
      let s := r.foldl (directStep M g t) ⟨cfg, h⟩
      PMF.pure (s.config, s.history) := by
  induction r generalizing cfg h with
  | nil => simp only [List.foldlM_nil, List.foldl_nil, interp_norm, pmf_norm]
  | cons b r ih =>
    simp only [List.foldlM_cons, List.foldl_cons, interp_norm, pmf_norm,
      run_coinStep_ofHistoryFun, PMF.pure_bind, ih]

/-- The program of fixed coins is accepted by `ofHistoryFun g` exactly when `directRun` outputs
`[true]`. -/
theorem acceptFrom_ofHistoryFun_coinProgram (g : History → List Bool → List Bool) {t : ℕ}
    (x r : List Bool) (hr : r.length = t) :
    acceptFrom (Prover.ofHistoryFun g) [] (some (coinProgram M t x r)) =
      if (directRun M g x r).tapes.output = [true] then 1 else 0 := by
  subst hr
  simp only [acceptFrom, coinProgram, interp_norm, pmf_norm, run_foldlM_ofHistoryFun,
    directRun, directRunState, PMF.pure_map, PMF.pure_apply]
  by_cases h : (List.foldl (directStep M g r.length)
      ⟨MultiTapeMachine.FiniteConfig.init M.initial x, []⟩ r).config.tapes.output = [true] <;>
    simp [h]

/-- **Acceptance against `ofHistoryFun g` counts coin strings.** If the verifier `V` is realized
by the run of `M` under the clock `t`, then its acceptance probability against the prover
answering every message `m` after `h` by `g h m` is the fraction of the coin strings of length `t`
on which `directRun` accepts. -/
theorem acceptProb_ofHistoryFun {V : FunctionOracleComp Unit Bool} {t : ℕ} {x : List Bool}
    (hV : ∀ (S : Type) (oracle : Unit × List Bool → StateT S PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encBool <$> V) s =
      ProbOracleComp.runWith oracle (M.runOracle t x) s) (g : History → List Bool → List Bool) :
    acceptProb V (Prover.ofHistoryFun g) =
      ((Finset.univ.filter fun r : Fin t → Bool =>
        (directRun M g x (List.ofFn r)).tapes.output = [true]).card : ENNReal) / (2 ^ t : ℕ) := by
  rw [acceptProb_eq_sum M (by simpa only [ProbOracleComp.runWith_eq_run_interpret] using hV)]
  simp only [acceptFrom_ofHistoryFun_coinProgram M g x _ List.length_ofFn]
  rw [Finset.sum_boole, ENNReal.div_eq_inv_mul]
  push_cast
  rfl

/-! ### The replay is polynomial-time -/

/-- Fixed parameters carried across a deterministic replay fold. -/
private structure DirectParams where
  /-- Unary step count (equal to coin length). -/
  steps : ℕ
  /-- Advice bit string supplied to the prover. -/
  advice : List Bool
  /-- Unary truncation length for prover replies. -/
  replyBound : ℕ

private enc_structure encDirectParams : DirectParams where
  steps : encUnary,
  advice : encBits,
  replyBound : encUnary

/-- Step context pairing fixed replay parameters with the current machine state and history. -/
private structure DirectStepCtx (k : ℕ) (Control : Type) where
  /-- Replay parameters. -/
  params : DirectParams
  /-- Current verifier configuration and interaction history. -/
  state : AdviceState k Control

/-- Step input pairing the replay context with the next coin bit. -/
private structure DirectStepInput (k : ℕ) (Control : Type) where
  /-- Replay parameters and state. -/
  ctx : DirectStepCtx k Control
  /-- Next coin bit. -/
  coin : Bool

/-- Full input to the deterministic replay: verifier input, coins, and advice word. -/
private structure ReplayInput where
  /-- Verifier input word. -/
  input : List Bool
  /-- Random coin string. -/
  coins : List Bool
  /-- Advice bit string. -/
  advice : List Bool

private enc_structure encReplayInput : ReplayInput where
  input : encBits,
  coins : encBits,
  advice : encBits

section PolyTime

variable [Finite Control]

noncomputable section

private enc_structure encDirectStepCtx : DirectStepCtx k Control where
  params : encDirectParams,
  state : (encAdviceState (k := k) (Control := Control))

private enc_structure encDirectStepInput : DirectStepInput k Control where
  ctx : (encDirectStepCtx (k := k) (Control := Control)),
  coin : encBool

end

attribute [local fun_prop] encDirectStepCtx_params_polyTime encDirectStepCtx_state_polyTime
  encDirectStepInput_ctx_polyTime encDirectStepInput_coin_polyTime

omit [Finite Control] in
/-- The invariant of the replay after `i` instructions: bounded storage, and a history of at most
`i` entries whose messages are at most `i` bits long and whose replies are at most `R` bits
long. -/
private def DirectInv (n i t R : ℕ) (s : AdviceState k Control) : Prop :=
  MultiTapeMachine.FiniteConfig.SpaceBound n i t s.config ∧ s.history.length ≤ i ∧
    ∀ e ∈ s.history, e.1.length ≤ i ∧ e.2.length ≤ R

omit M [Finite Control] in
/-- The invariant holds at the start. -/
private theorem directInv_init (t R : ℕ) (state : Control) (input : List Bool) :
    DirectInv (k := k) input.length 0 t R
      ⟨MultiTapeMachine.FiniteConfig.init (Oracle := Unit) state input, []⟩ :=
  ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, le_rfl, nofun⟩

omit [Finite Control] in
/-- An instruction preserves the invariant, whenever the replies are at most `R` bits long. -/
private theorem directStep_inv {n i t R : ℕ} {s : AdviceState k Control}
    (g : History → List Bool → List Bool) (hg : ∀ h q, (g h q).length ≤ R)
    (hs : DirectInv n i t R s) (b : Bool) : DirectInv n (i + 1) t R (directStep M g t s b) := by
  obtain ⟨cfg, h⟩ := s
  obtain ⟨hspace, hlen, hent⟩ := hs
  unfold directStep instruction
  rcases hst : cfg.tapes.state with _ | c
  · simp only [Option.map_none, directBranch]
    exact ⟨hspace.mono le_rfl (by lia) le_rfl, by lia,
      fun e he => ⟨(hent e he).1.trans (by lia), (hent e he).2⟩⟩
  · rcases htr : M.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b with
      ⟨action, symbol, move⟩ | ⟨op, next⟩
    · simp only [Option.map_some, htr, directBranch]
      exact ⟨hspace.step action symbol move, by lia,
        fun e he => ⟨(hent e he).1.trans (by lia), (hent e he).2⟩⟩
    · simp only [Option.map_some, htr, directBranch]
      refine ⟨hspace.receive op next _ (List.length_take_le _ _), by simp; lia, ?_⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨(hent e he).1.trans (by lia), (hent e he).2⟩
      · rw [List.mem_singleton] at he
        subst he
        exact ⟨(hspace.query op).trans (by lia), hg _ _⟩

variable {G : List Bool × (History × List Bool) → List Bool}
  (hG : ComputableInPolyTime G (encReplyInput encBits) encBits)
include hG

/-- A step of the replay is polynomial-time, given the time, the advice and the reply length. -/
private theorem computableInPolyTime_directStep :
    ComputableInPolyTime
      (fun p : DirectStepInput k Control =>
        directStep M
          (fun h q => (G (p.ctx.params.advice, (h, q))).take p.ctx.params.replyBound)
          p.ctx.params.steps p.ctx.state p.coin)
      encDirectStepInput encAdviceState := by
  unfold directStep
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : DirectStepInput k Control => instruction M p.ctx.state.config p.coin)
    (branch := fun tag p => directBranch
      (fun h q => (G (p.ctx.params.advice, (h, q))).take p.ctx.params.replyBound)
      p.ctx.params.steps tag p.ctx.state)
    (tagEncoding := encFinite (Option (MultiTapeMachine.Action k Bool Control Unit))) ?_ ?_
  · have _ := computableInPolyTime_instruction M
    polytime
  · rintro (_ | ⟨action, symbol, move⟩ | ⟨op, next⟩) <;> polytime [directBranch]

private theorem computableInPolyTime_directStep_foldl :
    ComputableInPolyTime
      (fun ((par, s), b) =>
        directStep M
          (fun h q => (G (par.advice, (h, q))).take par.replyBound)
          par.steps s b)
      (encProd (encProd encDirectParams encAdviceState) encBool)
      encAdviceState :=
  (computableInPolyTime_directStep M hG).comp (.of_eq
    (f := fun ((par, s), b) => DirectStepInput.mk ⟨par, s⟩ b)
    fun ((par, s), b) => by
      simp only [encDirectStepInput_apply, encDirectStepInputFields, encDirectStepCtx_apply,
        encDirectStepCtxFields, encProd_apply])

private theorem computableInPolyTime_directRunState_struct (ρ : Polynomial ℕ) :
    ComputableInPolyTime (fun p : ReplayInput =>
      directRunState M
        (fun h q => (G (p.advice, (h, q))).take (ρ.eval p.input.length))
        p.input p.coins)
      encReplayInput encAdviceState := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  have _ : ComputableInPolyTime (fun p : ReplayInput => ρ.eval p.input.length)
      encReplayInput encUnary := by polytime
  unfold directRunState
  refine (ComputableInPolyTime.foldlWith_spec
    (par := fun p : ReplayInput =>
      DirectParams.mk p.coins.length p.advice (ρ.eval p.input.length))
    (list := fun p => p.coins)
    (init := fun p =>
      AdviceState.mk (MultiTapeMachine.FiniteConfig.init M.initial p.input) ([] : History))
    (step := fun par s b =>
      directStep M
        (fun h q => (G (par.advice, (h, q))).take par.replyBound)
        par.steps s b)
    (encP := encDirectParams) (encA := encBool) (encL := encBits)
    (by fun_prop) (by fun_prop) (by fun_prop) (computableInPolyTime_directStep_foldl M hG)
    (fun p consumed s => DirectInv p.input.length consumed.length p.coins.length
      (ρ.eval p.input.length) s)
    (fun p => directInv_init _ _ _ _)
    (fun p consumed s b _ hs => by
      rw [List.length_append, List.length_singleton]
      exact directStep_inv M _ (fun h q => List.length_take_le _ _) hs b)
    (size := fun p =>
      2 * (cf * (3 * (encReplayInput p).length + 1)) + 1 +
      (encReplayInput p).length * (2 * (2 *
        (encReplayInput p).length + 2 * ρ.eval p.input.length + 2) + 1))
    (by growth_poly)
    (fun p consumed s hprefix hs => ?_)).1
  obtain ⟨hspace, hlen, hent⟩ := hs
  have hcfg := hcf _ _ _ _ hspace
  have hcons : consumed.length ≤ p.coins.length := hprefix.length_le
  have hhist := length_encList_le (encProd encBits encBits) s.history
    (b := 2 * consumed.length + 2 * ρ.eval p.input.length + 2) (fun e he => by
      simp only [length_encProd, encBits_apply]
      have := hent e he
      lia)
  have hL : (encReplayInput p).length =
      2 * p.input.length + 1 + (2 * p.coins.length + 1 + p.advice.length) := by
    simp only [encReplayInput_apply, encReplayInputFields, length_encProd, encBits_apply]
  rw [show (encAdviceState s).length =
      2 * (encFiniteConfig s.config).length + 1 + (encHistory s.history).length by
    simp only [encAdviceState_apply, encAdviceStateFields, length_encProd]]
  have h1 := (hcf _ _ _ _ hspace).trans
    (Nat.mul_le_mul_left cf (by lia : _ ≤ 3 * (encReplayInput p).length + 1))
  have h2 := hhist.trans (Nat.mul_le_mul (by lia) (by lia) :
    _ ≤ (encReplayInput p).length *
      (2 * (2 * (encReplayInput p).length + 2 * ρ.eval p.input.length + 2) + 1))
  lia

/-- **The replay is polynomial-time** in the input, the coins and the advice, when the replies are
truncated to `ρ (|x|)` bits for a polynomial `ρ`. -/
theorem computableInPolyTime_directRunState (ρ : Polynomial ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      directRunState M (fun h q => (G (p.2.2, (h, q))).take (ρ.eval p.1.length)) p.1 p.2.1)
      (encProd encBits (encProd encBits encBits)) encAdviceState :=
  (computableInPolyTime_directRunState_struct M hG ρ).comp (.of_eq
    (f := fun (x, r, w) => ReplayInput.mk x r w)
    fun (x, r, w) => by
      simp only [encReplayInput_apply, encReplayInputFields, encProd_apply])

private theorem computableInPolyTime_directRun_accept (ρ : Polynomial ℕ) :
    ComputableInPolyTime (fun p : ReplayInput =>
      decide ((directRun M
        (fun h q => (G (p.advice, (h, q))).take (ρ.eval p.input.length))
        p.input p.coins).tapes.output = [true]))
      encReplayInput encBool := by
  have _ := computableInPolyTime_directRunState_struct M hG ρ
  polytime [directRun]

end PolyTime

end Direct

end Interaction

open Interaction _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **An interactive proof with a prover computable from short advice gives `MA`.** If an
efficient verifier is sound with error `1 / 3` against every prover, and on every member some
advice word `w` of polynomial length makes the deterministic prover answering the message `q`
after the history `h` with `G (w, (h, q))`, for a polynomial-time `G` with polynomially long
replies, accepted with probability at least `2 / 3`, the problem is in `MA`: Merlin sends the
advice and Arthur runs the verifier against that prover, keeping the history himself.

The replies of the prover are required to have length at most `ρ (|enc a|)` on every member, so
that Arthur's computation stays polynomial-time on every proof: he truncates the replies to that
length, which changes nothing for the honest prover and, for any other advice word, gives a prover
against which soundness holds. -/
theorem mem_MA_of_adviceProver {verifier : α → FunctionOracleComp Unit Bool}
    (hppt : IsOraclePPTOn enc encBool verifier)
    (hsound : ∀ a ∉ A, ∀ P : Prover Unit, acceptProb (verifier a) P ≤ 1 / 3)
    {G : List Bool × (History × List Bool) → List Bool}
    (hG : ComputableInPolyTime G (encReplyInput encBits) encBits)
    (ℓ ρ : Polynomial ℕ)
    (hcomplete : ∀ a ∈ A, ∃ w : List Bool, w.length ≤ ℓ.eval (enc a).length ∧
      (∀ h q, (G (w, (h, q))).length ≤ ρ.eval (enc a).length) ∧
      2 / 3 ≤ acceptProb (verifier a) (Prover.ofHistoryFun fun h q => G (w, (h, q)))) :
    A ∈ MA enc := by
  obtain ⟨k, Control, _, M, c, d, hreal⟩ := hppt.exists_halting_polyClock
  let N : Polynomial ℕ := 2 * ℓ + 1
  let T : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hT (a : α) : T.eval (enc a).length = c * ((enc a).length + 1) ^ d := by simp [T]
  have hN (a : α) : N.eval (enc a).length = 2 * ℓ.eval (enc a).length + 1 := by simp [N]
  let V : α × List Bool → Bool := fun z =>
    decide ((directRun M (fun h q => (G (undelimit (z.2.take (N.eval (enc z.1).length)),
      (h, q))).take (ρ.eval (enc z.1).length)) (enc z.1)
        (z.2.drop (N.eval (enc z.1).length))).tapes.output = [true])
  have hVeval (a : α) (y : Fin (N.eval (enc a).length) → Bool) (r : List Bool) :
      V (a, List.ofFn y ++ r) = decide ((directRun M (fun h q =>
        (G (undelimit (List.ofFn y), (h, q))).take (ρ.eval (enc a).length)) (enc a)
          r).tapes.output = [true]) := by
    simp only [V, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  have hcount (a : α) (y : Fin (N.eval (enc a).length) → Bool) :
      acceptProb (verifier a) (Prover.ofHistoryFun fun h q =>
        (G (undelimit (List.ofFn y), (h, q))).take (ρ.eval (enc a).length)) =
        ((Finset.univ.filter fun r : Fin (T.eval (enc a).length) → Bool =>
          V (a, List.ofFn y ++ List.ofFn r) = true).card : ENNReal) /
          (2 ^ T.eval (enc a).length : ℕ) := by
    have h := acceptProb_ofHistoryFun M
      (fun S oracle s => by simpa only [ProbOracleComp.runWith_map] using (hreal a S oracle s).1)
      (fun h q => (G (undelimit (List.ofFn y), (h, q))).take (ρ.eval (enc a).length))
    rw [← hT a] at h
    simpa only [hVeval, decide_eq_true_eq] using h
  have hpos (a : α) : (2 ^ T.eval (enc a).length : ℕ) ≠ 0 := by positivity
  refine ⟨N, T, V, ?_, fun a => ⟨fun ha => ?_, fun ha y => ?_⟩⟩
  · have hAcc := Interaction.computableInPolyTime_directRun_accept M hG ρ
    have _ : ComputableInPolyTime (fun z : α × List Bool => enc z.1) (encProd enc encBits)
        encBits := (ComputableInPolyTime.fst enc encBits).encoding_comp
    exact hAcc.comp
      (Interaction.encReplayInput_mk_polyTime (by polytime) (by polytime) (by polytime))
  · obtain ⟨w, hw, hρw, hacc⟩ := hcomplete a ha
    have hlen : (BitString.padWord (ℓ.eval (enc a).length) w).length = N.eval (enc a).length := by
      rw [BitString.length_padWord hw, hN]
    let y : Fin (N.eval (enc a).length) → Bool :=
      BitString.ofList _ (BitString.padWord (ℓ.eval (enc a).length) w)
    have hy : undelimit (List.ofFn y) = w := by
      rw [BitString.ofFn_ofList hlen]
      simp [BitString.padWord]
    refine ⟨y, ?_⟩
    have hfun : (fun h q => (G (undelimit (List.ofFn y), (h, q))).take (ρ.eval (enc a).length)) =
        fun h q => G (w, (h, q)) :=
      funext fun h => funext fun q => by rw [hy, List.take_of_length_le (hρw h q)]
    rw [← hfun, hcount a y,
      show (2 / 3 : ENNReal) = ((2 : ℕ) : ENNReal) / ((3 : ℕ) : ENNReal) by norm_num,
      ENNReal.natCast_div_le_natCast_div_iff (by norm_num) (hpos a)] at hacc
    exact hacc.trans_eq (Nat.mul_comm _ _)
  · have h := hsound a ha (Prover.ofHistoryFun fun h q =>
      (G (undelimit (List.ofFn y), (h, q))).take (ρ.eval (enc a).length))
    rw [hcount a y,
      show (1 / 3 : ENNReal) = ((1 : ℕ) : ENNReal) / ((3 : ℕ) : ENNReal) by norm_num,
      ENNReal.natCast_div_le_natCast_div_iff (hpos a) (by norm_num)] at h
    rw [boundedErrorAt_false_iff]
    exact (Nat.mul_comm _ _).trans_le (h.trans_eq (Nat.one_mul _))

end Cslib.Complexity
