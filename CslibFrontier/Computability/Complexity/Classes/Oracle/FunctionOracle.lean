/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial time with a function oracle

Library infrastructure generalizing `Cslib.Complexity.PWithOracle` and
`Cslib.Complexity.NPWithOracle` from one-bit language oracles to function oracles: oracle access
to a function `V : List Bool → List Bool`, answering a query `q` with the word `V q`, which may be
an arbitrary bit string.

When `V` is computable in polynomial time relative to an oracle language `A`, stateless open
substitution (`Cslib.Probability.IsOraclePPTOn.interpret_preprocess_open`) replaces each call to
`V` by the `A`-oracle program computing `V`, without needing a separate reply-length cap. Hence
`PWithFunctionOracle V enc ⊆ PWithOracle A enc` and
`NPWithFunctionOracle V enc ⊆ NPWithOracle A enc`.

## Main definitions

* `Cslib.Complexity.PWithFunctionOracle`: polynomial time with replies that are words.
* `Cslib.Complexity.NPWithFunctionOracle`: nondeterministic polynomial time with replies that are
  words.
* `Cslib.Complexity.canonicalFunctionOracle`: canonical word-returning oracle answering canonical
  inputs and returning `[]` on non-canonical words (colliding with `encγ (f b)` whenever
  `[] ∈ Set.range encγ`, e.g. `encNat 0 = []`).

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_functionOracle`: a function oracle
  computable in polynomial time relative to an oracle language can be replaced by that language.
* `Cslib.Complexity.PWithFunctionOracle_subset_PWithOracle`,
  `Cslib.Complexity.NPWithFunctionOracle_subset_NPWithOracle`: `P` and `NP` with a function oracle
  computable in polynomial time relative to `A` lie inside `P^A` and `NP^A`.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_agreeOnCanonical`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.canonicalFunctionOracle`: function oracles
  agreeing on canonical inputs with polynomial-time fallback compute in `FP^A`.
* `Cslib.Complexity.P_subset_PWithFunctionOracle`,
  `Cslib.Complexity.NP_subset_NPWithFunctionOracle`,
  `Cslib.Complexity.PWithOracle_subset_PWithFunctionOracle`,
  `Cslib.Complexity.NPWithOracle_subset_NPWithFunctionOracle`,
  `Cslib.Complexity.PWithFunctionOracle_eq_PWithOracle`,
  `Cslib.Complexity.NPWithFunctionOracle_eq_NPWithOracle`: simulation and exact coincidence between
  word-returning function oracles and language oracles.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

/-- **Replacing a function oracle by an oracle language.** Let the function `V` on words be
computable in polynomial time relative to the oracle language `A`. Then what a strict oracle-PPT
program computes with its requests answered by `V` is computable in polynomial time relative to
`A`: each request is answered by running the program for `V` against `A`. The replies of `V` may be
long words; `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_mem_PWithOracle` is the case of
one-bit replies for Boolean outputs. -/
theorem ComputableInPolyTimeWithOracle.of_functionOracle {α β : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    {program : α → WordQueryComp Unit β}
    (hprogram : IsOraclePPTOn input output
      fun a => OracleComp.interpret ProbOracleComp.query (program a)) :
    ComputableInPolyTimeWithOracle A
      (fun a => OracleComp.interpret (m := Id) (fun q => V q.2) (program a)) input output := by
  obtain ⟨inner, hinner, hinner_eq⟩ := hV
  refine .of_program (program := fun a => OracleComp.interpret (fun q => inner q.2) (program a))
    ?_ fun a => by simp only [OracleComp.interpret_interpret, hinner_eq, encBits_apply]
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall input encUnit) encBits
      fun p : α × (Unit × List Bool) =>
        OracleComp.interpret ProbOracleComp.query (inner p.2.2) :=
    hinner.isOraclePPTOn.preprocess
      ((ComputableInPolyTime.snd encUnit encBits).comp (.snd input _))
  refine IsOraclePPTOn.isOraclePolyTimeOn ?_
  simpa only [id, OracleComp.interpret_interpret, ProbOracleComp.interpret_query] using
    hprogram.interpret_preprocess_open (operationEncoding := encUnit)
      (handler := fun _ q => OracleComp.interpret ProbOracleComp.query (inner q.2))
      (prepare := id) .id' hhandler

/-- The problems decidable in polynomial time when each request is answered by the word that the
function `V` assigns to the requested word: `Cslib.Complexity.PWithOracle` with replies that are
words rather than single bits. -/
@[expose]
def PWithFunctionOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ program : α → WordQueryComp Unit Bool,
    IsOraclePPTOn enc encBool (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, a ∈ L ↔ OracleComp.interpret (m := Id) (fun q => V q.2) (program a) = true}

/-- A function oracle that is computable in polynomial time relative to the oracle language `A`
gives nothing beyond polynomial time relative to `A`. -/
theorem PWithFunctionOracle_subset_PWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : PWithFunctionOracle V enc ⊆ PWithOracle A enc := by
  rintro L ⟨program, hprogram, hL⟩
  exact ⟨_, .of_functionOracle hV hprogram, hL⟩

/-- The projections of polynomially balanced witness sets decidable in polynomial time when each
request is answered by the word that the function `V` assigns to the requested word:
`Cslib.Complexity.NPWithOracle` with replies that are words rather than single bits. -/
@[expose]
def NPWithFunctionOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ W : Set (α × List Bool), PolyBalanced enc W ∧
    W ∈ PWithFunctionOracle V (encProd enc encBits) ∧ Prod.fst '' W = L}

/-- A function oracle that is computable in polynomial time relative to the oracle language `A`
gives nothing beyond nondeterministic polynomial time relative to `A`. -/
theorem NPWithFunctionOracle_subset_NPWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : NPWithFunctionOracle V enc ⊆ NPWithOracle A enc :=
  fun _ ⟨W, hW, hWP, hL⟩ => ⟨W, hW, PWithFunctionOracle_subset_PWithOracle hV _ hWP, hL⟩

/-! ### Canonical word-returning function oracles and simulation of `P^O` -/

/-- Canonical word-returning oracle for `f : β → γ`: canonical encodings `encβ b` are answered
with `encγ (f b)`, and non-canonical words return `[]` (which collides with `encγ (f b)` whenever
`[] ∈ Set.range encγ`, e.g. `encNat 0 = []`). -/
def canonicalFunctionOracle {β γ : Type} {encβ : β ↪ List Bool}
    (decβ : Decoder encβ) (f : β → γ) (encγ : γ ↪ List Bool) (w : List Bool) : List Bool :=
  if encβ (decβ.decode w) = w then encγ (f (decβ.decode w)) else []

@[simp] theorem canonicalFunctionOracle_enc {β γ : Type} {encβ : β ↪ List Bool}
    (decβ : Decoder encβ) (f : β → γ) (encγ : γ ↪ List Bool) (b : β) :
    canonicalFunctionOracle decβ f encγ (encβ b) = encγ (f b) := by
  simp [canonicalFunctionOracle, decβ.decode_enc]

theorem canonicalFunctionOracle_nonCanonical {β γ : Type} {encβ : β ↪ List Bool}
    (decβ : Decoder encβ) (f : β → γ) (encγ : γ ↪ List Bool) {w : List Bool}
    (hw : ∀ b, encβ b ≠ w) : canonicalFunctionOracle decβ f encγ w = [] := by
  simp only [canonicalFunctionOracle]
  split_ifs with h
  · exact (hw _ h).elim
  · rfl

/-- Any word-returning oracle `V` that agrees with `f : β → γ` on canonical encodings `encβ b`
and with a polynomial-time fallback on non-canonical words is computable in polynomial time
relative to any oracle `A` that computes `f` in polynomial time. -/
theorem ComputableInPolyTimeWithOracle.of_agreeOnCanonical {β γ : Type} {A : Set (List Bool)}
    {encβ : β ↪ List Bool} (decβ : Decoder encβ) {f : β → γ} {encγ : γ ↪ List Bool}
    {V fallback : List Bool → List Bool}
    (hf : ComputableInPolyTimeWithOracle A f encβ encγ)
    (hfallback : ComputableInPolyTime fallback encBits encBits)
    (hcanon : ∀ b, V (encβ b) = encγ (f b))
    (hother : ∀ w, (∀ b, encβ b ≠ w) → V w = fallback w) :
    ComputableInPolyTimeWithOracle A V encBits encBits := by
  classical
  have hval : ComputableInPolyTimeWithOracle A (fun w => encγ (f (decβ.decode w)))
      encBits encBits :=
    (hf.preprocess decβ.computableInPolyTime).map
      (ComputableInPolyTime.of_eq (f := encγ) fun _ => rfl)
  have henc : ComputableInPolyTime (fun w => encβ (decβ.decode w)) encBits encBits :=
    decβ.computableInPolyTime.encoding_comp
  have hpost : ComputableInPolyTime
      (fun p : List Bool × List Bool => if decide (encβ (decβ.decode p.1) = p.1) then p.2 else
        fallback p.1) (encProd encBits encBits) encBits := by
    polytime
  have hEq : V = fun w =>
      if decide (encβ (decβ.decode w) = w) then encγ (f (decβ.decode w)) else fallback w := by
    funext w
    by_cases hw : encβ (decβ.decode w) = w
    · simp only [hw, decide_true, ↓reduceIte]
      simpa only [hw] using hcanon (decβ.decode w)
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hother w fun b hb => hw (by rw [← hb, decβ.decode_enc])
  exact hEq ▸ hval.map_with
    (g := fun w y => if decide (encβ (decβ.decode w) = w) then y else fallback w) hpost

/-- The canonical word-returning oracle for an `FP^A` function is computable in polynomial time
relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.canonicalFunctionOracle {β γ : Type}
    {A : Set (List Bool)} {encβ : β ↪ List Bool} (decβ : Decoder encβ) {f : β → γ}
    {encγ : γ ↪ List Bool} (hf : ComputableInPolyTimeWithOracle A f encβ encγ) :
    ComputableInPolyTimeWithOracle A (canonicalFunctionOracle decβ f encγ) encBits encBits :=
  hf.of_agreeOnCanonical decβ (ComputableInPolyTime.const [])
    (canonicalFunctionOracle_enc decβ f encγ)
    fun _ hw => canonicalFunctionOracle_nonCanonical decβ f encγ hw

/-- **`P ⊆ P^V`** for every word-returning function oracle `V`. -/
theorem P_subset_PWithFunctionOracle {α : Type} (V : List Bool → List Bool)
    (enc : α ↪ List Bool) : P enc ⊆ PWithFunctionOracle V enc := by
  rintro L ⟨f, hf, hL⟩
  exact ⟨fun a => pure (f a), hf.isOraclePolyTimeOn.isOraclePPTOn, hL⟩

/-- **`NP ⊆ NP^V`** for every word-returning function oracle `V`. -/
theorem NP_subset_NPWithFunctionOracle {α : Type} (V : List Bool → List Bool)
    (enc : α ↪ List Bool) : NP enc ⊆ NPWithFunctionOracle V enc :=
  fun _ ⟨W, hW, hWP, hL⟩ => ⟨W, hW, P_subset_PWithFunctionOracle V _ hWP, hL⟩

/-- If an oracle language `O` is decided in polynomial time using a word-returning function oracle
`V`, then `P^O ⊆ P^V`. -/
theorem PWithOracle_subset_PWithFunctionOracle {α : Type} {O : Set (List Bool)}
    {V : List Bool → List Bool} (hO : O ∈ PWithFunctionOracle V encBits) (enc : α ↪ List Bool) :
    PWithOracle O enc ⊆ PWithFunctionOracle V enc := by
  classical
  rintro L ⟨f, hf, hL⟩
  obtain ⟨inner, hinner, hinner_eq⟩ := hf.exists_bool_program
  obtain ⟨prog, hprog, hO_eq⟩ := hO
  refine ⟨fun a => OracleComp.interpret (fun q => encBool <$> prog q.2) (inner a), ?_, fun a => ?_⟩
  · have hprog_enc : IsOraclePPTOn encBits encBits
        (fun w => OracleComp.interpret ProbOracleComp.query (encBool <$> prog w)) := by
      simpa only [OracleComp.interpret_map] using IsOraclePPTOn.iff_encoded.1 hprog
    have hhandler : IsOraclePPTOn (encStatelessHandlerCall enc encUnit) encBits
        fun p : α × (Unit × List Bool) =>
          OracleComp.interpret ProbOracleComp.query (encBool <$> prog p.2.2) :=
      hprog_enc.preprocess (by polytime)
    simpa only [id, OracleComp.interpret_interpret, ProbOracleComp.interpret_query] using
      hinner.isOraclePPTOn.interpret_preprocess_open (operationEncoding := encUnit)
        (handler := fun _ q => OracleComp.interpret ProbOracleComp.query (encBool <$> prog q.2))
        (prepare := id) .id' hhandler
  · have hstep : (fun q : Unit × List Bool =>
        OracleComp.interpret (m := Id) (fun q' => V q'.2) (encBool <$> prog q.2)) =
        languageOracle O := funext fun q => by
      rw [OracleComp.interpret_map, languageOracle_apply]
      change encBool (OracleComp.interpret (m := Id) (fun q' => V q'.2) (prog q.2)) =
        [decide (q.2 ∈ O)]
      rw [encBool_apply]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hO_eq q.2).symm
    rw [OracleComp.interpret_interpret, hstep, hinner_eq a]
    exact hL a

/-- If an oracle language `O` is decided in polynomial time using a word-returning function oracle
`V`, then `NP^O ⊆ NP^V`. -/
theorem NPWithOracle_subset_NPWithFunctionOracle {α : Type} {O : Set (List Bool)}
    {V : List Bool → List Bool} (hO : O ∈ PWithFunctionOracle V encBits) (enc : α ↪ List Bool) :
    NPWithOracle O enc ⊆ NPWithFunctionOracle V enc :=
  fun _ ⟨W, hW, hWP, hL⟩ => ⟨W, hW, PWithOracle_subset_PWithFunctionOracle hO _ hWP, hL⟩

/-- If `V` is polynomial-time computable relative to `O` and decides `O` in polynomial time, then
`P^V = P^O`. -/
theorem PWithFunctionOracle_eq_PWithOracle {α : Type} {O : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle O V encBits encBits)
    (hO : O ∈ PWithFunctionOracle V encBits) (enc : α ↪ List Bool) :
    PWithFunctionOracle V enc = PWithOracle O enc :=
  Set.Subset.antisymm (PWithFunctionOracle_subset_PWithOracle hV enc)
    (PWithOracle_subset_PWithFunctionOracle hO enc)

/-- If `V` is polynomial-time computable relative to `O` and decides `O` in polynomial time, then
`NP^V = NP^O`. -/
theorem NPWithFunctionOracle_eq_NPWithOracle {α : Type} {O : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle O V encBits encBits)
    (hO : O ∈ PWithFunctionOracle V encBits) (enc : α ↪ List Bool) :
    NPWithFunctionOracle V enc = NPWithOracle O enc :=
  Set.Subset.antisymm (NPWithFunctionOracle_subset_NPWithOracle hV enc)
    (NPWithOracle_subset_NPWithFunctionOracle hO enc)

end Cslib.Complexity
