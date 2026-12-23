/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
public import CslibFrontier.Languages.Probabilistic.QueriesWith.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Polynomial time relative to an oracle language

An oracle language `A : Set (List Bool)` answers a word request `w` with the one-bit word
`[decide (w ∈ A)]` (`Cslib.Complexity.languageOracle`). A deterministic oracle algorithm is a
program `WordQueryComp Unit β`: a `PFunctor.FreeM` program whose calls are word requests and
whose later requests may depend on earlier replies. Run against `A`, it returns
`OracleComp.interpret (m := Id) (languageOracle A) program`.

`f` is computable in polynomial time relative to `A`
(`Cslib.Complexity.ComputableInPolyTimeWithOracle`) when one deterministic bit-string-output
program (`WordQueryComp Unit (List Bool)`) computes `output ∘ f` against `A` and is realized in
deterministic polynomial time (`Cslib.Complexity.IsOraclePolyTimeOn input encBits`) with one
channel: one finite-control deterministic oracle machine (`Turing.MultiTapeMachine ... Id`), under
one polynomial clock in the encoded input length, reproduces the program's complete tree of
requests and output words. Because the program outputs raw words and is only required to land in
`Set.range output` against `A` itself (not against counterfactual oracles),
`ComputableInPolyTimeWithOracle` depends on `output` solely through `output ∘ f`
(`ComputableInPolyTimeWithOracle.iff_encoded`, `ComputableInPolyTimeWithOracle.of_enc_eq`). This
matches the oracle Turing machine of [Arora and Barak, Section 3.4][AroraBarak09] on the common
machine (`Turing.MultiTapeMachine` with oracle channels): each request symbol is written onto the
query buffer at the cost of one instruction, submitting a request costs one instruction, and the
reply bit is the first cell of the answer tape, read by the answer head with no further
instruction. The oracle's own computation is not charged. Because the machine reproduces the
`OracleComp` tree itself, the clock directly bounds the number of requests, the length of every
request, and the length of the encoded output (`Cslib.Complexity.IsOraclePolyTimeOn.query_bounds`,
`Cslib.Complexity.IsOraclePolyTimeOn.length_le`). The bridge to probabilistic oracle
certificates (`Cslib.Probability.IsOraclePPTOn`) is proved in
`CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic`, keeping this core module
free of `PMF` and probabilistic machines.

The classes relativize `P` and `NP` by this one substitution: `PWithOracle A enc` and
`NPWithOracle A enc` are `Cslib.Complexity.P` and `Cslib.Complexity.NP` with
`ComputableInPolyTime` replaced by `ComputableInPolyTimeWithOracle A`: `NPWithOracle A enc` is
the class of projections of polynomially balanced witness sets in `PWithOracle A`. Verifiers with
an oracle and certificates of exactly polynomial length are the equivalent normal form
`Cslib.Complexity.mem_NPWithOracle` (in
`CslibFrontier.Computability.Complexity.Classes.Oracle.Closure`). When the oracle is a
promise problem or an encoded class of oracles (`PWithSharpPOracle`, `PWithPPOracle`,
`RPWithPromiseOracle`), `Cslib.Complexity.PolyTimeOracleProgram` asks for one deterministic
polynomial-time oracle program whose function against every admissible oracle language satisfies a
given specification.

For a deterministic program and an answer function, `OracleComp.queriesWith`
(`CslibFrontier/Languages/Probabilistic/QueriesWith/Basic.lean`) lists the requests made. Only their
answers matter (`OracleComp.interpret_id_congr`), which is the locality on which oracle
constructions rest.

## Main definitions

* `Cslib.Complexity.WordQueryComp`: deterministic programs making word requests.
* `Cslib.Complexity.languageOracle`: the replies of an oracle language.
* `Cslib.Complexity.IsOraclePolyTimeOn`: realization of a deterministic oracle program by a
  deterministic oracle machine under a strict polynomial clock.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle`: polynomial time relative to an oracle.
* `Cslib.Complexity.PolyTimeOracleProgram`: one polynomial-time oracle program satisfying a
  specification across every admissible oracle language.
* `Cslib.Complexity.PWithOracle`, `Cslib.Complexity.NPWithOracle`: `P` and `NP` relative to an
  oracle language.

## Main results

* `Cslib.Complexity.IsOraclePolyTimeOn.query_bounds`,
  `Cslib.Complexity.IsOraclePolyTimeOn.length_le`,
  `Cslib.Complexity.IsOraclePolyTimeOn.exists_reencoded`: polynomial bounds and re-encoding of
  realized programs.
* `Turing.MultiTapeTM.ComputableInPolyTime.isOraclePolyTimeOn`,
  `Turing.MultiTapeTM.ComputableInPolyTime.computableInPolyTimeWithOracle`: polynomial time
  is polynomial time relative to every oracle.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_program`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_enc_eq`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.iff_encoded`.
* `Cslib.Complexity.PolyTimeOracleProgram.of_program`,
  `Cslib.Complexity.PolyTimeOracleProgram.of_polyTime`,
  `Cslib.Complexity.PolyTimeOracleProgram.exists_computableInPolyTimeWithOracle`,
  `Cslib.Complexity.PolyTimeOracleProgram.of_computableInPolyTimeWithOracle`.
* `Cslib.Complexity.P_subset_PWithOracle`, `Cslib.Complexity.NP_subset_NPWithOracle`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib

namespace Complexity

open Turing.MultiTapeTM

variable {Operation α β : Type}

/-- Deterministic programs whose calls are word requests on the channels `Operation`, answered by
words. -/
abbrev WordQueryComp (Operation β : Type) :=
  OracleComp (fun _ : Operation × List Bool => List Bool) β

open Classical in
/-- The oracle language `A` answers a request `(op, w)` with the one-bit word
`[decide (w ∈ A)]`, on every channel `op`. -/
noncomputable def languageOracle (A : Set (List Bool)) (q : Operation × List Bool) : List Bool :=
  [decide (q.2 ∈ A)]

open Classical in
@[scoped grind =]
theorem languageOracle_apply (A : Set (List Bool)) (q : Operation × List Bool) :
    languageOracle A q = [decide (q.2 ∈ A)] := rfl

/-- Language oracles that agree on every word requested by `program` under one of them give the
same run. -/
theorem interpret_languageOracle_congr {A B : Set (List Bool)} (program : WordQueryComp Operation α)
    (h : ∀ q ∈ OracleComp.queriesWith (languageOracle A) program, q.2 ∈ B ↔ q.2 ∈ A) :
    OracleComp.interpret (m := Id) (languageOracle B) program =
        OracleComp.interpret (m := Id) (languageOracle A) program ∧
      OracleComp.queriesWith (languageOracle B) program =
        OracleComp.queriesWith (languageOracle A) program :=
  OracleComp.interpret_id_congr _ _ program fun q hq =>
    congrArg (· :: []) (decide_eq_decide.mpr (h q hq))

/-- One finite deterministic oracle machine (`Turing.MultiTapeMachine ... Id`) and polynomial clock
realize the deterministic word-query program `program` as an `OracleComp` tree. The oracle's own
computation is external; request construction and reply access are ordinary machine work. -/
@[fun_prop]
def IsOraclePolyTimeOn {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → WordQueryComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapeMachine k Bool Control Operation Id) (c d : ℕ),
    ∀ a, output <$> program a =
      machine.run pure (fun op word => OracleComp.query (op, word))
        (c * ((input a).length + 1) ^ d) (input a)

namespace IsOraclePolyTimeOn

variable [DecidableEq Operation] {input : α ↪ List Bool} {output : β ↪ List Bool}

/-- A fixed finite-control deterministic oracle machine and polynomial clock supply a certificate
directly. -/
theorem of_machine [Finite Operation] {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapeMachine k Bool Control Operation Id) (c d : ℕ) :
    IsOraclePolyTimeOn input encBits
      (fun a => machine.run pure (fun op word => OracleComp.query (op, word))
        (c * ((input a).length + 1) ^ d) (input a)) := by
  refine ⟨inferInstance, k, Control, inferInstance, machine, c, d, fun a => ?_⟩
  simp only [coe_encBits, id_map]

/-- Finiteness of the operation names is part of the certificate. -/
theorem finite_operations {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyTimeOn input output program) : Finite Operation := h.1

/-- A program returning its declared encoding has the same deterministic oracle-polynomial-time
certificates. -/
theorem iff_encoded {program : α → WordQueryComp Operation β} :
    IsOraclePolyTimeOn input output program ↔
      IsOraclePolyTimeOn input encBits (fun a => output <$> program a) := by
  simp only [IsOraclePolyTimeOn, coe_encBits, id_map]

/-- Every encoded output has polynomial length, under every stateless answer function. -/
theorem length_le {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyTimeOn input output program) :
    ∃ c d : ℕ, ∀ a (answer : Operation × List Bool → List Bool),
      (output (OracleComp.interpret (m := Id) answer (program a))).length ≤
        c * ((input a).length + 1) ^ d := by
  obtain ⟨_, k, Control, _, machine, c, d, hrun⟩ := h
  refine ⟨c, d, fun a answer => ?_⟩
  have h1 : output (OracleComp.interpret (m := Id) answer (program a)) =
      OracleComp.interpret (m := Id) answer
        (machine.run pure (fun op word => OracleComp.query (op, word))
          (c * ((input a).length + 1) ^ d) (input a)) := by
    rw [← hrun a, OracleComp.interpret_map]
    rfl
  rw [h1]
  have hb := Turing.MultiTapeMachine.length_output_interpret_runConfigFrom_le machine id answer
    (c * ((input a).length + 1) ^ d) (machine.initialConfig (input a))
  rw [Turing.MultiTapeMachine.run, Turing.MultiTapeMachine.runFrom, OracleComp.interpret_map]
  simp only [Turing.MultiTapeMachine.initialConfig, Turing.Cfg.init, List.length_nil,
    Nat.zero_add] at hb
  exact hb

/-- The clock polynomially bounds both the number and length of all oracle requests, under every
answer function. -/
theorem query_bounds {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyTimeOn input output program) :
    ∃ c d : ℕ, ∀ a (answer : Operation × List Bool → List Bool),
      (OracleComp.queriesWith answer (program a)).length ≤ c * ((input a).length + 1) ^ d ∧
      ∀ q ∈ OracleComp.queriesWith answer (program a),
        q.2.length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨_, k, Control, _, machine, c, d, hrun⟩ := h
  refine ⟨c, d, fun a answer => ?_⟩
  have hq : OracleComp.queriesWith answer (program a) =
      OracleComp.queriesWith answer (machine.runConfigFrom pure
        (fun op word => OracleComp.query (op, word))
        (c * ((input a).length + 1) ^ d) (machine.initialConfig (input a))) := by
    rw [← OracleComp.queriesWith_map answer output (program a), hrun a]
    simp only [Turing.MultiTapeMachine.run, Turing.MultiTapeMachine.runFrom,
      OracleComp.queriesWith_map]
  rw [hq]
  refine ⟨Turing.MultiTapeMachine.length_queriesWith_runConfigFrom_le machine id answer _ _,
    fun q hmem => ?_⟩
  simpa using Turing.MultiTapeMachine.length_le_of_mem_queriesWith_runConfigFrom machine id answer
    _ _ 0 (by simp [Turing.MultiTapeMachine.initialConfig]) q hmem

/-- Running a bit-string-output deterministic oracle machine on any other input encoding `input'`
produces a realized program agreeing with `program` on every shared encoded word. -/
theorem exists_reencoded {γ : Type} {program : α → WordQueryComp Operation (List Bool)}
    (h : IsOraclePolyTimeOn input encBits program) (input' : γ ↪ List Bool) :
    ∃ program' : γ → WordQueryComp Operation (List Bool),
      IsOraclePolyTimeOn input' encBits program' ∧
        ∀ a c, input' c = input a → program' c = program a := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := h
  let _ := hops; let _ := hfin
  refine ⟨fun x => machine.run pure (fun op word => OracleComp.query (op, word))
      (c * ((input' x).length + 1) ^ d) (input' x),
    of_machine machine c d, fun a x hx => ?_⟩
  dsimp only
  rw [hx]
  simpa only [coe_encBits, id_map] using (hrun a).symm

end IsOraclePolyTimeOn

/-- A deterministic polynomial-time computation makes no oracle requests, so it is
oracle-polynomial-time on any finite channel set. -/
@[fun_prop]
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.isOraclePolyTimeOn
    [DecidableEq Operation] [Finite Operation]
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInPolyTime f input output) :
    IsOraclePolyTimeOn (Operation := Operation) input output (fun a => pure (f a)) := by
  obtain ⟨t, s, ht, -, k, State, hfinite, machine, hmachine⟩ := h
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨inferInstance, k, State, hfinite, .ofDeterministic machine, c, d, fun a => ?_⟩
  simp only [map_pure, Turing.MultiTapeMachine.run_ofDeterministic,
    ((hmachine a).runFrom_of_le (hcd _)).2]

/-- `f` is computable in polynomial time relative to the oracle language `A`: a deterministic
bit-string-output word-query program outputs `output (f a)` against `A`, and one finite
deterministic oracle machine under one polynomial clock realizes the program, charging request
construction and reply access. Outputs under counterfactual oracles need not lie in
`Set.range output`, matching the oracle Turing machine of
[Arora and Barak, Section 3.4][AroraBarak09]. -/
@[fun_prop]
inductive ComputableInPolyTimeWithOracle (A : Set (List Bool)) (f : α → β) (input : α ↪ List Bool)
    (output : β ↪ List Bool) : Prop
  | intro (program : α → WordQueryComp Unit (List Bool))
      (spec : IsOraclePolyTimeOn input encBits program ∧
        ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = output (f a))

/-- Any `β`-valued deterministic oracle polynomial-time program computing `f` against `A`
witnesses `ComputableInPolyTimeWithOracle A f input output`. -/
theorem ComputableInPolyTimeWithOracle.of_program {A : Set (List Bool)} {f : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → WordQueryComp Unit β}
    (hcert : IsOraclePolyTimeOn input output program)
    (heq : ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a) :
    ComputableInPolyTimeWithOracle A f input output :=
  ⟨fun a => output <$> program a, IsOraclePolyTimeOn.iff_encoded.mp hcert, fun a => by
    rw [OracleComp.interpret_map, heq a]
    rfl⟩

/-- Reuse the same oracle polynomial-time program for any function with identical encoded
outputs. -/
theorem ComputableInPolyTimeWithOracle.of_enc_eq {γ : Type} {output' : γ ↪ List Bool}
    {A : Set (List Bool)} {f : α → β} {g : α → γ} {input : α ↪ List Bool}
    {output : β ↪ List Bool} (hf : ComputableInPolyTimeWithOracle A f input output)
    (h : ∀ a, output' (g a) = output (f a)) :
    ComputableInPolyTimeWithOracle A g input output' :=
  let ⟨program, hcert, heq⟩ := hf
  ⟨program, hcert, fun a => (heq a).trans (h a).symm⟩

/-- `ComputableInPolyTimeWithOracle` depends on the output encoding solely through `output ∘ f`. -/
theorem ComputableInPolyTimeWithOracle.iff_encoded {A : Set (List Bool)} {f : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool} :
    ComputableInPolyTimeWithOracle A f input output ↔
      ComputableInPolyTimeWithOracle A (fun a => output (f a)) input encBits :=
  ⟨fun ⟨p, hc, he⟩ => ⟨p, hc, he⟩, fun ⟨p, hc, he⟩ => ⟨p, hc, he⟩⟩

/-- A polynomial-time computation makes no request, so it is polynomial time relative to every
oracle. -/
@[fun_prop]
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.computableInPolyTimeWithOracle
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInPolyTime f input output) (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A f input output :=
  .of_program h.isOraclePolyTimeOn fun _ => rfl

/-- One deterministic polynomial-time bit-string-output oracle program whose output against every
oracle language satisfying `Admissible` encodes a function `g : α → β` satisfying `Spec`. The
program is fixed before the oracle language, so answers on words unconstrained by `Admissible` may
be arbitrary, and outputs against non-admissible oracles need not lie in `Set.range output`. -/
def PolyTimeOracleProgram (input : α ↪ List Bool) (output : β ↪ List Bool)
    (Admissible : Set (List Bool) → Prop) (Spec : (α → β) → Prop) : Prop :=
  ∃ program : α → WordQueryComp Unit (List Bool),
    IsOraclePolyTimeOn input encBits program ∧
      ∀ A : Set (List Bool), Admissible A →
        ∃ g : α → β,
          (∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = output (g a)) ∧
          Spec g

/-- Any `β`-valued deterministic oracle polynomial-time program satisfying `Spec` against every
admissible oracle witnesses `PolyTimeOracleProgram`. -/
theorem PolyTimeOracleProgram.of_program {input : α ↪ List Bool} {output : β ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    {program : α → WordQueryComp Unit β} (hcert : IsOraclePolyTimeOn input output program)
    (hSpec : ∀ A : Set (List Bool), Admissible A →
      Spec (fun a => OracleComp.interpret (m := Id) (languageOracle A) (program a))) :
    PolyTimeOracleProgram input output Admissible Spec :=
  ⟨fun a => output <$> program a, IsOraclePolyTimeOn.iff_encoded.mp hcert, fun A hA =>
    ⟨fun a => OracleComp.interpret (m := Id) (languageOracle A) (program a),
      fun _ => OracleComp.interpret_map .., hSpec A hA⟩⟩

/-- `ComputableInPolyTimeWithOracle` is `PolyTimeOracleProgram` for a single oracle language and a
single target function. -/
theorem computableInPolyTimeWithOracle_iff_polyTimeOracleProgram {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool} :
    ComputableInPolyTimeWithOracle A f input output ↔
      PolyTimeOracleProgram input output (· = A) (· = f) :=
  ⟨fun ⟨p, hc, he⟩ => ⟨p, hc, fun _ hA => ⟨f, hA ▸ he, rfl⟩⟩,
   fun ⟨p, hc, hs⟩ => ⟨p, hc, fun a =>
     let ⟨_, hg, hgf⟩ := hs A rfl
     hgf ▸ hg a⟩⟩

/-- A polynomial-time function makes no oracle request, so it satisfies `Spec` against every
admissible oracle language whenever `g` does. -/
theorem PolyTimeOracleProgram.of_polyTime {g : α → β} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    (hg : ComputableInPolyTime g input output) (hSpec : ∀ A, Admissible A → Spec g) :
    PolyTimeOracleProgram input output Admissible Spec :=
  .of_program hg.isOraclePolyTimeOn hSpec

/-- Evaluating a `PolyTimeOracleProgram` against any admissible oracle language `A` yields a
function computable in polynomial time relative to `A` satisfying `Spec`. -/
theorem PolyTimeOracleProgram.exists_computableInPolyTimeWithOracle
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    (h : PolyTimeOracleProgram input output Admissible Spec)
    {A : Set (List Bool)} (hA : Admissible A) :
    ∃ g : α → β, ComputableInPolyTimeWithOracle A g input output ∧ Spec g :=
  let ⟨program, hprogram, hSpec⟩ := h
  let ⟨g, hg, hSg⟩ := hSpec A hA
  ⟨g, ⟨program, hprogram, hg⟩, hSg⟩

/-- A function computable in polynomial time relative to a single oracle language `A` witnesses
`PolyTimeOracleProgram` whenever `A` is the unique admissible oracle language. -/
theorem PolyTimeOracleProgram.of_computableInPolyTimeWithOracle {A : Set (List Bool)}
    {g : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    (hg : ComputableInPolyTimeWithOracle A g input output)
    (hSpec : ∀ A', Admissible A' → A' = A ∧ Spec g) :
    PolyTimeOracleProgram input output Admissible Spec := by
  obtain ⟨program, hcert, hprogram⟩ := hg
  refine ⟨program, hcert, fun A' hA' => ?_⟩
  obtain ⟨rfl, h⟩ := hSpec A' hA'
  exact ⟨g, hprogram, h⟩

/-- The problems decidable in polynomial time relative to the oracle language `A`, with respect to
the encoding `enc` of instances: `Cslib.Complexity.P` with an oracle
[Arora and Barak, Section 3.4][AroraBarak09]. -/
def PWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolyTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

theorem mem_PWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ PWithOracle A enc ↔ ∃ f : α → Bool,
      ComputableInPolyTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- The projections of polynomially balanced witness sets in `P` relative to the oracle language
`A`: `Cslib.Complexity.NP` with an oracle [Arora and Barak, Section 3.4][AroraBarak09]. The
equivalent form by verifiers with an oracle is `Cslib.Complexity.mem_NPWithOracle`, in
`CslibFrontier.Computability.Complexity.Classes.Oracle.Closure`. -/
def NPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ W : Set (α × List Bool), PolyBalanced enc W ∧ W ∈ PWithOracle A (encProd enc encBits) ∧
    Prod.fst '' W = L}

theorem mem_NPWithOracle_iff_polyBalanced {A : Set (List Bool)} {enc : α ↪ List Bool}
    {L : Set α} :
    L ∈ NPWithOracle A enc ↔ ∃ W : Set (α × List Bool), PolyBalanced enc W ∧
      W ∈ PWithOracle A (encProd enc encBits) ∧ Prod.fst '' W = L :=
  Iff.rfl

/-- Every problem in `P` is in `P` relative to every oracle. -/
theorem P_subset_PWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    P enc ⊆ PWithOracle A enc := fun _ ⟨f, hf, h⟩ =>
  ⟨f, hf.computableInPolyTimeWithOracle A, h⟩

/-- Every problem in `NP` is in `NP` relative to every oracle. -/
theorem NP_subset_NPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NP enc ⊆ NPWithOracle A enc := fun _ ⟨W, hW, hWP, h⟩ =>
  ⟨W, hW, P_subset_PWithOracle A _ hWP, h⟩

/-- **Negative witness:** no polynomial-time oracle computation outputs a word of length
`2 ^ w.length`, against any oracle language `A`. -/
private example (A : Set (List Bool)) :
    ¬ ComputableInPolyTimeWithOracle A (fun w : List Bool => List.replicate (2 ^ w.length) true)
      encBits encBits := by
  rintro ⟨program, hcert, hprog⟩
  obtain ⟨c, d, hlen⟩ := hcert.length_le
  have hpoly : PolynomiallyBounded (fun n => c * (n + 1) ^ d) :=
    polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩
  obtain ⟨n, hlt⟩ := hpoly.eventually_lt_two_pow.exists
  have hbound : 2 ^ n ≤ c * (n + 1) ^ d := by
    simpa [hprog] using hlen (List.replicate n false) (languageOracle A)
  omega

/-- **Positive witness:** identity on bit strings is computable in polynomial time relative to any
oracle, and `ComputableInPolyTimeWithOracle.iff_encoded` transfers it to any encoding `enc`. -/
private example {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    ComputableInPolyTimeWithOracle A (fun a => enc a) enc encBits :=
  ComputableInPolyTimeWithOracle.iff_encoded.mp
    (ComputableInPolyTime.id'.computableInPolyTimeWithOracle A)

end Complexity

end Cslib
