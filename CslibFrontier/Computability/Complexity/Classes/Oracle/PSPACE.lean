/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure

/-!
# Polynomial space relative to an oracle language (`PSPACEWithOracle`)

`Cslib.Complexity.ComputableInPolySpaceWithOracle` and `Cslib.Complexity.PSPACEWithOracle`
relativize `Turing.MultiTapeTM.ComputableInPolySpace` and `Cslib.Complexity.PSPACE` on the canonical
deterministic multi-tape oracle machine (`Turing.MultiTapePTM.answerStep`), charging encoded output
length, every work tape, the pending oracle query buffer, and the answer tape against a polynomial
bound in `|input a|` ([Arora and Barak, Section 3.4][AroraBarak09]; unlike the uncharged write-only
oracle-tape model introduced for sublinear space by [Ladner and Lynch, Section 2][LadnerLynch1976],
bounding the query buffer by `poly(|input a|)` ensures `PSPACE^A = PSPACE` for `A ∈ PSPACE`):

1. **Two-sided unrelativized and `PSPACE`-oracle validation:**
   * Every unrelativized polynomial-space computation embeds into
     `ComputableInPolySpaceWithOracle A` via `Turing.MultiTapePTM.ofDeterministic`, giving
     `PSPACE enc ⊆ PSPACEWithOracle A enc` (`Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`).
   * Conversely, when `A ∈ PSPACE encBits`, every configuration along an oracle polynomial-space run
     satisfies `Turing.MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (S a) 0`, so its
     encoded configuration has polynomial length `≤ B a`. By the pigeonhole principle on
     `Cslib.BitString.shortWords`, halting occurs within `2 ^ (B a + 1)` instructions, which
     `Turing.MultiTapeTM.ComputableInPolySpace.iterate` simulates within unrelativized polynomial
     space (`Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
     `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`, `Cslib.Complexity.PSPACEWithOracle_empty`)
     [AroraBarak09, Section 3.4].
2. **Oracle polynomial time embeds in oracle polynomial space:**
   Normalizing an `IsOraclePPTOn` certificate via `Cslib.Probability.IsOraclePPTOn.oraclePhase`
   yields a halting polynomial-clock oracle machine whose `answerStep` trajectory stays within
   `FiniteConfig.SpaceBound` at every step, giving
   `Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle` and
   `Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`.

## Main definitions

* `Cslib.Complexity.ComputableInPolySpaceWithOracle`: polynomial-space oracle computability with
  polynomially bounded output, work tapes, query buffer, and answer tape.
* `Cslib.Complexity.PSPACEWithOracle`: deterministic polynomial space relative to an oracle
  language.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle`,
  `Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`: `PSPACE ⊆ PSPACE^A`.
* `Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
  `Cslib.Complexity.PSPACEWithOracle_subset_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_empty`: `PSPACE^A = PSPACE` for `A ∈ PSPACE`, and
  `PSPACE^∅ = PSPACE`.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle`,
  `Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`: `P^A ⊆ PSPACE^A`.

## References

* [R. E. Ladner, N. A. Lynch, *Relativization of Questions About Log Space Computability*, Section
  2][LadnerLynch1976]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Polynomial space relative to an oracle (`PSPACEWithOracle`) -/

/-- `f` is computable within polynomial space relative to the oracle language `A`: a single
deterministic finite-control oracle machine halts on every encoded input `input a` with output
`output (f a)` of polynomial length, while keeping every work tape, the oracle query buffer, and the
answer tape bounded by a polynomial in `|input a|` along the entire run
([Arora and Barak, Section 3.4][AroraBarak09], contrasting with
[Ladner and Lynch, Section 2][LadnerLynch1976]'s uncharged query-tape model for sublinear space). -/
@[expose]
def ComputableInPolySpaceWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State Unit) (S : α → ℕ),
    PolyBounded (fun a => (input a).length) S ∧
    ∀ a,
      (∃ T,
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state = none ∧
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
            output (f a)) ∧
      (output (f a)).length ≤ S a ∧
      ∀ t,
        (∀ tape,
          (((machine.answerStep (languageOracle A))^[t]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.workTapes
              tape).spaceUsed ≤ S a) ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).1.length ≤
            S a ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).2.spaceUsed ≤
            S a

/-- Deterministic polynomial space relative to an oracle language `A`, with respect to `enc`. -/
@[expose]
def PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

theorem mem_PSPACEWithOracle {A : Set (List Bool)} {L : Set α} :
    L ∈ PSPACEWithOracle A enc ↔
      ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
        ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- Helper equivalence for `ComputableInPolySpaceWithOracle` under pointwise function equality. -/
theorem ComputableInPolySpaceWithOracle.of_eq_fun {A : Set (List Bool)} {f g : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f input output) (hfg : ∀ a, f a = g a) :
    ComputableInPolySpaceWithOracle A g input output := by
  rwa [show g = f from funext fun a => (hfg a).symm]

/-- Precomposing with an input embedding preserves `ComputableInPolySpaceWithOracle` without
changing the underlying oracle machine. -/
theorem ComputableInPolySpaceWithOracle.comp_embedding {A : Set (List Bool)}
    {f : List Bool → β} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f encBits output) (enc : α ↪ List Bool) :
    ComputableInPolySpaceWithOracle A (fun a => f (enc a)) enc output := by
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  exact ⟨k, State, hfin, machine, fun a => S (enc a),
    PolyBounded.of_forall_le c d fun a => hS_le (enc a), fun a => hrun (enc a)⟩

/-! ### Shared `answerStep` and configuration-size lemmas -/

/-- Lifting a deterministic multi-tape machine via `ofDeterministic` preserves `Represents` along
iterated `answerStep` runs from any represented starting configuration, leaving oracle channels
unchanged. -/
theorem _root_.Turing.MultiTapePTM.answerStep_ofDeterministic_represents {k : ℕ}
    {State Operation : Type} [DecidableEq Operation]
    (tm : MultiTapeTM k Bool State) (ans : Operation × List Bool → List Bool)
    {x : List Bool} {finCfg : MultiTapeMachine.FiniteConfig k Bool State Operation}
    (hx : finCfg.tapes.input = x) {cfg : Cfg k Bool State x}
    (hrep : finCfg.tapes.Represents (hx.symm ▸ cfg)) (m : ℕ) :
    ∃ hin : (((MultiTapePTM.ofDeterministic (Oracle := Operation) tm).answerStep ans)^[m]
        finCfg).tapes.input = x,
      (((MultiTapePTM.ofDeterministic (Oracle := Operation) tm).answerStep ans)^[m]
        finCfg).tapes.Represents (hin.symm ▸ tm.runFrom cfg m) ∧
      (((MultiTapePTM.ofDeterministic (Oracle := Operation) tm).answerStep ans)^[m]
        finCfg).channels = finCfg.channels := by
  set step := (MultiTapePTM.ofDeterministic (Oracle := Operation) tm).answerStep ans
  induction m with
  | zero => exact ⟨hx, hrep, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    generalize step^[m] finCfg = c at ih ⊢
    rcases c with ⟨⟨inp, st, ip, wt, out⟩, ch⟩
    obtain ⟨rfl, hc_rep, hc_ch⟩ := ih
    cases st with
    | none =>
      rw [show step ⟨⟨inp, none, ip, wt, out⟩, ch⟩ = ⟨⟨inp, none, ip, wt, out⟩, ch⟩ by
        simp only [step, MultiTapePTM.answerStep]]
      exact ⟨rfl, by simpa only [MultiTapeTM.runFrom_succ,
        MultiTapeTM.step_of_halt hc_rep.state.symm] using hc_rep, hc_ch⟩
    | some q =>
      let c : MultiTapeMachine.FiniteConfig k Bool State Operation :=
        ⟨⟨inp, some q, ip, wt, out⟩, ch⟩
      rw [show step c = c.step
          (tm.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols)
          (fun _ => none) (fun _ => 0) by
        simp only [step, c, MultiTapePTM.answerStep, MultiTapePTM.ofDeterministic]]
      refine ⟨rfl, ?_, funext fun _ => by
        simp [c, MultiTapeMachine.FiniteConfig.step, hc_ch, Cslib.Turing.BiTape.step]⟩
      simp only [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hc_rep.state.symm,
        ← hc_rep.inputSymbol, ← hc_rep.workTapeSymbols]
      exact hc_rep.step _

/-- Once an oracle machine reaches a halted state (`none`), further `answerStep` iterations leave
the configuration unchanged. -/
theorem _root_.Turing.MultiTapePTM.iterate_answerStep_of_halted {k : ℕ}
    {State Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool State Operation) (ans : Operation × List Bool → List Bool)
    {cfg : MultiTapeMachine.FiniteConfig k Bool State Operation} {t m : ℕ}
    (h : ((machine.answerStep ans)^[t] cfg).tapes.state = none) (hle : t ≤ m) :
    (machine.answerStep ans)^[m] cfg = (machine.answerStep ans)^[t] cfg := by
  rw [show m = (m - t) + t by omega, Function.iterate_add_apply]
  exact Function.iterate_fixed (by simp only [MultiTapePTM.answerStep, h]) (m - t)

/-- Any halting `answerStep` run admits a minimal halting time `T₀` before which the control state
is never `none`, producing the same final output. -/
theorem _root_.Turing.MultiTapePTM.exists_minimal_halt_answerStep {k : ℕ}
    {State Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool State Operation) (ans : Operation × List Bool → List Bool)
    {cfg : MultiTapeMachine.FiniteConfig k Bool State Operation} {T : ℕ} {out : List Bool}
    (hhalt : ((machine.answerStep ans)^[T] cfg).tapes.state = none)
    (hout : ((machine.answerStep ans)^[T] cfg).tapes.output = out) :
    ∃ T₀,
      (∀ j < T₀, ((machine.answerStep ans)^[j] cfg).tapes.state ≠ none) ∧
      ((machine.answerStep ans)^[T₀] cfg).tapes.state = none ∧
      ((machine.answerStep ans)^[T₀] cfg).tapes.output = out := by
  classical
  have hex : ∃ n, ((machine.answerStep ans)^[n] cfg).tapes.state = none := ⟨T, hhalt⟩
  refine ⟨Nat.find hex, fun j hj => Nat.find_min hex hj, Nat.find_spec hex, ?_⟩
  rw [← hout,
    machine.iterate_answerStep_of_halted ans (Nat.find_spec hex) (Nat.find_min' hex hhalt)]

/-- Every reachable configuration of a space-bounded oracle machine has encoded length bounded by
a linear function of `|input a| + S a + 1`. -/
theorem length_encFiniteConfig_of_polySpaceWithOracle {α : Type} {k : ℕ} {State : Type}
    [Finite State] {input : α → List Bool}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (S : α → ℕ) (out : α → List Bool)
    (hrun : ∀ a,
      (∃ T,
        ((machine.answerStep ans)^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state = none ∧
        ((machine.answerStep ans)^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output = out a) ∧
      (out a).length ≤ S a ∧
      ∀ t,
        (∀ tape,
          (((machine.answerStep ans)^[t]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.workTapes
              tape).spaceUsed ≤ S a) ∧
        (((machine.answerStep ans)^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).1.length ≤
          S a ∧
        (((machine.answerStep ans)^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).2.spaceUsed ≤
          S a) :
    ∃ cf : ℕ, ∀ a m,
      (encFiniteConfig ((machine.answerStep ans)^[m]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a)))).length ≤
          cf * ((input a).length + S a + 1) := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Unit)
  refine ⟨cf, fun a m => ?_⟩
  let step := machine.answerStep ans
  let init := MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (input a)
  obtain ⟨⟨T, hT_halt, hT_out⟩, hout_le, hspace⟩ := hrun a
  have hmono_out : Monotone fun n => (step^[n] init).tapes.output.length :=
    monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']
      dsimp only [step, MultiTapePTM.answerStep]
      split <;> first | exact le_rfl | (split <;>
        first | exact le_rfl | simp [MultiTapeMachine.FiniteConfig.step, FiniteCfg.step])
  have hout_m : (step^[m] init).tapes.output.length ≤ S a := by
    rcases le_total m T with hle | hge
    · exact (hmono_out hle).trans (by simpa only [step, init, hT_out] using hout_le)
    · rw [machine.iterate_answerStep_of_halted ans hT_halt hge, hT_out]
      exact hout_le
  obtain ⟨hw_m, hq_m, ha_m⟩ := hspace m
  exact (hcf (input a).length (S a) 0 _ ⟨by rw [machine.input_iterate_answerStep],
    fun tape => (hw_m tape).trans (Nat.le_succ _), hout_m,
    fun ⟨⟩ => hq_m, fun ⟨⟩ => ha_m.trans (by omega)⟩).trans
      (Nat.mul_le_mul_left cf (by omega))

/-! ### Unrelativized lower bound and `PSPACE`-oracle upper bound -/

private theorem answerStep_ofDeterministic_init {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (A : Set (List Bool)) (x : List Bool) (n : ℕ) :
    let finCfg := ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
      (languageOracle A))^[n] (MultiTapeMachine.FiniteConfig.init tm.q₀ x)
    finCfg.tapes.state = (tm.runFrom (tm.initCfg x) n).state ∧
      finCfg.tapes.output = (tm.runFrom (tm.initCfg x) n).output ∧
      (∀ tape, (finCfg.tapes.workTapes tape).Represents
        ((tm.runFrom (tm.initCfg x) n).workTapes tape)
        ((tm.runFrom (tm.initCfg x) n).workTapePos tape)) ∧
      finCfg.channels = fun _ => ([], Cslib.Turing.BiTape.nil) := by
  have h := MultiTapePTM.answerStep_ofDeterministic_represents tm (languageOracle A) (x := x)
    (finCfg := MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) tm.q₀ x)
    rfl (FiniteCfg.represents_init tm.q₀ x) n
  generalize ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
    (languageOracle A))^[n] _ = finCfg at h ⊢
  rcases finCfg with ⟨⟨inp, st, ip, wt, out⟩, ch⟩
  obtain ⟨hin, hrep, hch⟩ := h
  dsimp only at hin
  subst hin
  exact ⟨hrep.state, hrep.output, hrep.workTapes, hch⟩

/-- Unrelativized polynomial-space functions are computable in polynomial space relative to every
oracle language `A`. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpace f input output) (A : Set (List Bool)) :
    ComputableInPolySpaceWithOracle A f input output := by
  obtain ⟨t, s, hs_poly, ⟨k, State, hfin, tm, htm⟩, hout_len⟩ := hf
  refine ⟨k, State, hfin, MultiTapePTM.ofDeterministic tm,
    fun a => 4 * s (input a).length + 1, by growth_poly, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, -, hspace⟩ := htm a
  obtain ⟨hst_u, hout_u, -, -⟩ := answerStep_ofDeterministic_init tm A (input a) u
  refine ⟨⟨u, hst_u.trans hhalt, hout_u.trans hout⟩,
    (hout_len a).trans (by dsimp only; omega), fun m => ?_⟩
  obtain ⟨-, -, hwork_m, hch_m⟩ := answerStep_ofDeterministic_init tm A (input a) m
  have hq0 : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).initial = tm.q₀ := rfl
  refine ⟨fun tape => ?_, by simp [hq0, hch_m],
    by simp [hq0, hch_m, Cslib.Turing.BiTape.spaceUsed, Cslib.Turing.BiTape.nil]⟩
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm (input a) m
  have hle := (Finset.single_le_sum (f := MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ tape)).trans (hspace p)
  obtain ⟨hhead, hcells⟩ := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath tape
    (fun _ => p.head_eq ▸ rfl) (p.head_eq ▸ rfl)
  rw [MultiTapeTM.computationPath_last_eq_runFrom p] at hhead hcells
  exact (hwork_m tape).spaceUsed_le (hhead.trans_le hle) fun z hz => (hcells z hz).trans_le hle

/-- Unrelativized `PSPACE` lies inside `PSPACE` relative to every oracle. -/
theorem PSPACE_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PSPACE enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpaceWithOracle A, hL⟩

private theorem iterate_answerStep_halted_of_enc_le {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (init : MultiTapeMachine.FiniteConfig k Bool State Unit) {T B : ℕ}
    (hT_halt : ((machine.answerStep ans)^[T] init).tapes.state = none)
    (hlen : ∀ m, (encFiniteConfig ((machine.answerStep ans)^[m] init)).length ≤ B) :
    (machine.answerStep ans)^[2 ^ (B + 1)] init = (machine.answerStep ans)^[T] init := by
  classical
  let step := machine.answerStep ans
  have hex : ∃ m, (step^[m] init).tapes.state = none := ⟨T, hT_halt⟩
  set T₀ := Nat.find hex
  have hT₀_halt : (step^[T₀] init).tapes.state = none := Nat.find_spec hex
  have hT₀_le_N : T₀ ≤ 2 ^ (B + 1) := Nat.le_of_not_lt fun hgt => by
    have hcard_lt :
        #(BitString.shortWords B) < #(Finset.univ : Finset (Fin (2 ^ (B + 1) + 1))) := by
      have := BitString.card_shortWords_lt B
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, -, j, -, hij, henc_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      fun idx _ => BitString.mem_shortWords.mpr (hlen idx.val)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm henc_eq.symm (by omega)
    exact Nat.find_min hex (by omega : (T₀ - j.val) + i.val < T₀) (by
      rw [Function.iterate_add_apply, encFiniteConfig.injective henc_eq,
        ← Function.iterate_add_apply, show (T₀ - j.val) + j.val = T₀ by omega]
      exact hT₀_halt)
  exact (machine.iterate_answerStep_of_halted ans hT₀_halt hT₀_le_N).trans
    (machine.iterate_answerStep_of_halted ans hT₀_halt (Nat.find_min' hex hT_halt)).symm

/-- **Polynomial space relative to an oracle in `PSPACE` is polynomial space.** Each instruction
of the finite-control oracle machine is simulated in polynomial space using the `PSPACE` decider
for `A`; since every reachable configuration has polynomial encoded length `≤ B a`, halting must
occur within `2 ^ (B a + 1)` steps by the pigeonhole principle on `BitString.shortWords`
[AroraBarak09, Section 3.4]. -/
theorem ComputableInPolySpaceWithOracle.computableInPolySpace {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hA : A ∈ PSPACE encBits) (hf : ComputableInPolySpaceWithOracle A f input output) :
    ComputableInPolySpace f input output := by
  classical
  obtain ⟨g, hg, hgA⟩ := hA
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  rw [show (languageOracle A : Unit × List Bool → List Bool) = fun q => [g q.2] from
    funext fun q => by simp [languageOracle_apply, hgA]] at hrun
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  set ans : Unit × List Bool → List Bool := fun q => [g q.2]
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_of_polySpaceWithOracle machine ans S
    (fun a => output (f a)) hrun
  let _ : Inhabited (MultiTapeMachine.FiniteConfig k Bool State Unit) :=
    ⟨MultiTapeMachine.FiniteConfig.init machine.initial []⟩
  set step := machine.answerStep ans
  set init : α → MultiTapeMachine.FiniteConfig k Bool State Unit :=
    fun a => MultiTapeMachine.FiniteConfig.init machine.initial (input a)
  set B_poly : α → ℕ := fun a => cf * ((input a).length + c * ((input a).length + 1) ^ d + 1)
  have hcfg_len (a : α) (m : ℕ) : (encFiniteConfig (step^[m] (init a))).length ≤ B_poly a :=
    (hcf a m).trans (Nat.mul_le_mul_left cf (by have := hS_le a; omega))
  have hB_unary : ComputableInPolyTime (fun a => B_poly a + 1) input encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C cf *
        (Polynomial.X + Polynomial.C c * (Polynomial.X + 1) ^ d + 1) + 1)).comp
      (ComputableInPolyTime.encoding_length input)).of_enc_eq fun a => by simp [B_poly]
  have hit := ComputableInPolySpace.iterate (ComputableInPolyTime.binary_two_pow.comp hB_unary)
    (.of_polyTime (ComputableInPolyTime.finiteConfig_init
      (ComputableInPolyTime.of_eq (f := input) (encOut := encBits) fun _ => rfl) machine.initial))
    ((ComputableInPolySpace.ite
      (.of_polyTime ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt))
      ((ComputableInPolySpace.of_polyTime machine.receiveBit_pt).comp
        (ComputableInPolySpace.id'.prod (hg.comp (.of_polyTime machine.pendingRequest_pt))))
      (.of_polyTime machine.localStep_pt)).congr fun cfg => (machine.answerStep_bit g cfg).symm)
    (B := B_poly) (by growth_poly) fun a m _ => hcfg_len a m
  obtain ⟨S_raw, hS_raw, hc_raw⟩ := ((ComputableInPolySpace.of_polyTime (by fun_prop :
    ComputableInPolyTime (fun cfg : MultiTapeMachine.FiniteConfig k Bool State Unit =>
      cfg.tapes.output) encFiniteConfig encBits)).comp hit).exists_inSpace
  exact ComputableInPolySpace.of_inSpace hS_raw (hc_raw.of_enc_eq fun a => by
    obtain ⟨⟨T, hT_halt, hT_out⟩, -, -⟩ := hrun a
    dsimp only [Function.comp_apply, encBits_apply]
    rw [iterate_answerStep_halted_of_enc_le machine ans _ hT_halt (hcfg_len a), hT_out])

/-- **`PSPACE` relative to an oracle in `PSPACE` lies within `PSPACE`.** -/
theorem PSPACEWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc ⊆ PSPACE enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpace hA, hL⟩

/-- **An oracle in `PSPACE` adds nothing to `PSPACE`: `PSPACE^A = PSPACE`**
[AroraBarak09, Section 3.4]. -/
theorem PSPACEWithOracle_eq_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc = PSPACE enc :=
  (PSPACEWithOracle_subset_PSPACE hA enc).antisymm (PSPACE_subset_PSPACEWithOracle A enc)

/-- **`PSPACE` relative to the empty oracle is `PSPACE`.** -/
@[simp]
theorem PSPACEWithOracle_empty (enc : α ↪ List Bool) :
    PSPACEWithOracle ∅ enc = PSPACE enc :=
  PSPACEWithOracle_eq_PSPACE (P_subset_PSPACE empty_mem_P) enc

/-! ### Oracle polynomial time embeds in oracle polynomial space -/

private theorem state_output_iterate_answerStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool) (t : ℕ)
    (finCfg : MultiTapeMachine.FiniteConfig k Bool State Unit)
    (cfg : MultiTapeMachine.Config k Bool State Unit finCfg.tapes.input)
    (hrep : finCfg.Represents cfg) :
    ((machine.answerStep ans)^[t] finCfg).tapes.state =
        (OracleComp.interpret (m := Id) ans (machine.runConfigFrom (pure false)
          (fun op word => OracleComp.query (op, word)) t cfg)).tapes.state ∧
      ((machine.answerStep ans)^[t] finCfg).tapes.output =
        (OracleComp.interpret (m := Id) ans (machine.runConfigFrom (pure false)
          (fun op word => OracleComp.query (op, word)) t cfg)).tapes.output := by
  induction t generalizing finCfg cfg with
  | zero => exact ⟨hrep.tapes.state, hrep.tapes.output⟩
  | succ t ih =>
    cases hfs : finCfg.tapes.state with
    | none =>
      rw [machine.iterate_answerStep_of_halted ans (t := 0) hfs (Nat.zero_le _)]
      simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
        hrep.tapes.state.symm.trans hfs, OracleComp.interpret_pure]
      exact ⟨hrep.tapes.state, hrep.tapes.output⟩
    | some q =>
      rw [Function.iterate_succ_apply]
      simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
        hrep.tapes.state.symm.trans hfs, map_pure, pure_bind, ← hrep.tapes.inputSymbol,
        ← hrep.tapes.workTapeSymbols, ← hrep.answerSymbols]
      cases htr : machine.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
          finCfg.answerSymbols false with
      | step action symbol move =>
        simp only [MultiTapePTM.answerStep, hfs, htr]
        exact ih (finCfg.step action symbol move) (cfg.step action symbol move) (hrep.step ..)
      | query op next =>
        simp only [MultiTapePTM.answerStep, hfs, htr, OracleComp.interpret_bind,
          OracleComp.interpret_query, ← hrep.queries op]
        exact ih (finCfg.receive op next (ans (op, (finCfg.channels op).1)))
          (cfg.receive op next _) (hrep.receive ..)

/-- Every function computable in polynomial time relative to an oracle `A` is computable in
polynomial space relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolyTimeWithOracle A f input output) :
    ComputableInPolySpaceWithOracle A f input output := by
  classical
  obtain ⟨prog, hcert, hprog⟩ := hf
  obtain ⟨_, k, State, hfin, machine, c, d, htidy⟩ := hcert.isOraclePPTOn.oraclePhase
  let T : α → ℕ := fun a => c * ((input a).length + 1) ^ d
  refine ⟨k, State, hfin, machine, fun a => T a + 2, by growth_poly, fun a => ?_⟩
  let init := MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (input a)
  obtain ⟨⟨w, hw, htap⟩, -⟩ := (htidy a []).mem_support
    (fun q s => PMF.pure (languageOracle A q, s)) ()
    (machine.initialConfig (input a))
    (Cfg.init_eq_wordsCfg machine.initial (input a)) (fun _ => rfl)
    (machine.mem_support_runConfigFrom_pure false (languageOracle A) () (T a) _)
  have hrun_eq : (OracleComp.interpret (m := StateT Unit PMF)
      (fun q s => PMF.pure (languageOracle A q, s)) (prog a)).run () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) (prog a), ()) := by
    simp_rw [← Probability.PMF.monad_pure_eq_pure]
    exact congrArg (fun x => StateT.run x ())
      (OracleComp.interpret_pure_eq_evalPure (m := StateT Unit PMF) (languageOracle A) (prog a))
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_interpret] at hw
  simp only [ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler,
    hrun_eq, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map_apply, Prod.mk.injEq] at hw
  obtain ⟨hst, hout_cfg⟩ := state_output_iterate_answerStep machine (languageOracle A) (T a)
    init (machine.initialConfig (input a)) (MultiTapeMachine.FiniteConfig.represents_init _ _)
  have hhalt : ((machine.answerStep (languageOracle A))^[T a] init).tapes.state = none :=
    hst.trans (htap ▸ rfl)
  have hout : ((machine.answerStep (languageOracle A))^[T a] init).tapes.output = output (f a) :=
    hout_cfg.trans ((congrArg Cfg.output htap).trans (by simp [wordsCfg, hw.1, hprog]))
  rw [show (languageOracle A : Unit × List Bool → List Bool) = fun q => [decide (q.2 ∈ A)] from
    funext (languageOracle_apply A)] at hhalt hout ⊢
  have hsbT := machine.spaceBound_iterate_answerStep (fun w => decide (w ∈ A)) (input a) (T a)
  refine ⟨⟨T a, hhalt, hout⟩, hout ▸ hsbT.output.trans (by dsimp only; omega), fun t => ?_⟩
  have hsb_t := (le_total t (T a)).elim
    (fun hle => (machine.spaceBound_iterate_answerStep (fun w => decide (w ∈ A)) (input a) t).mono
      le_rfl hle le_rfl)
    (fun hge => machine.iterate_answerStep_of_halted _ hhalt hge ▸ hsbT)
  exact ⟨fun tape => (hsb_t.work tape).trans (by dsimp only; omega),
    (hsb_t.query ()).trans (by dsimp only; omega), hsb_t.answer ()⟩

/-- **`P^A ⊆ PSPACE^A`** for every oracle `A` and instance encoding `enc`. -/
theorem PWithOracle_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpaceWithOracle, hL⟩

end Cslib.Complexity
