/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# Closure properties of the oracle classes

Polynomial time relative to an oracle composes with polynomial-time pre- and postprocessing
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.preprocess`,
`Cslib.Complexity.ComputableInPolyTimeWithOracle.map`), through the compositional rules of strict
oracle PPT. One request decides the oracle language itself
(`Cslib.Complexity.computableInPolyTimeWithOracle_mem`): the request is copied onto the query
buffer, and only the first bit of the reply is read (`Cslib.Complexity.queryBit`).

Hence `P` relative to `A` contains `A` and lies inside `NP` relative to `A`, and both classes are
closed under polynomial-time many-one reductions of the problem
(`Cslib.Complexity.PolyTimeReducible.mem_PWithOracle`,
`Cslib.Complexity.PolyTimeReducible.mem_NPWithOracle`). For `NP` the certificates are padded to a
polynomial of the instance length, and the verifier reads only the prefix of the length the
reduced instance requires.

Padding witnesses (`Cslib.Complexity.padWitnesses`) preserves membership in `P` relative to an
oracle (`Cslib.Complexity.padWitnesses_mem_PWithOracle`). Hence `NP` relative to an oracle, the
class of projections of polynomially balanced witness sets in `P` relative to it, is the class of
problems with verifiers computable in polynomial time relative to it and certificates of exactly
polynomial length (`Cslib.Complexity.mem_NPWithOracle`), as without an oracle
(`Cslib.Complexity.mem_NP`).

## Main results

* `Cslib.Complexity.IsOraclePolyTimeOn.preprocess`,
  `Cslib.Complexity.IsOraclePolyTimeOn.map_with`,
  `Cslib.Complexity.IsOraclePolyTimeOn.map`,
  `Cslib.Complexity.IsOraclePolyTimeOn.bind_with`,
  `Cslib.Complexity.IsOraclePolyTimeOn.prod_encBits`: deterministic oracle-program closure under
  polynomial-time pre- and postprocessing, sequential composition, and bit-string pairing.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.preprocess`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.map`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.map_with`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_program_of_leftInverse`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_bool_program`: pre- and postprocessing
  and typed-program recovery.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.prod`: retain two oracle results.
* `Cslib.Complexity.PolyTimeOracleProgram.exists_program_of_leftInverse`,
  `Cslib.Complexity.PolyTimeOracleProgram.map`,
  `Cslib.Complexity.PolyTimeOracleProgram.exists_bool_program`,
  `Cslib.Complexity.PolyTimeOracleProgram.of_query`: typed-program recovery, postprocessing, and
  one-request membership across admissible oracles.
* `Cslib.Complexity.computableInPolyTimeWithOracle_mem`, `Cslib.Complexity.mem_PWithOracle_self`:
  one request decides the oracle language.
* `Cslib.Complexity.PWithOracle_subset_NPWithOracle`.
* `Cslib.Complexity.PolyTimeReducible.mem_PWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_NPWithOracle`: closure under polynomial-time many-one
  reductions.
* `Cslib.Complexity.padWitnesses_mem_PWithOracle`,
  `Cslib.Complexity.mem_NPWithOracle`: `NP` relative to an oracle by verifiers with certificates of
  exactly polynomial length.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Probability _root_.Turing.MultiTapeTM

variable {α β γ : Type} {A : Set (List Bool)} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool}

namespace IsOraclePolyTimeOn

variable {Operation : Type} [DecidableEq Operation]

/-- Polynomial-time preprocessing of a deterministic oracle program's input. -/
@[fun_prop]
theorem preprocess {program : β → WordQueryComp Operation γ} {g : α → β}
    (hp : IsOraclePolyTimeOn middle output program)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g input middle) :
    IsOraclePolyTimeOn input output (fun a => program (g a)) :=
  (hp.isOraclePPTOn.preprocess hg).isOraclePolyTimeOn

/-- Polynomial-time postprocessing of a deterministic oracle program's result, retaining input. -/
@[fun_prop]
theorem map_with {program : α → WordQueryComp Operation β} {f : α → β → γ}
    (hp : IsOraclePolyTimeOn input middle program)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => f pair.1 pair.2)
      (encProd input middle) output) :
    IsOraclePolyTimeOn input output (fun a => f a <$> program a) :=
  IsOraclePPTOn.isOraclePolyTimeOn
    (by simpa only [OracleComp.interpret_map] using hp.isOraclePPTOn.map_with hf)

/-- Polynomial-time postprocessing of a deterministic oracle program's result. -/
@[fun_prop]
theorem map {program : α → WordQueryComp Operation β} {f : β → γ}
    (hp : IsOraclePolyTimeOn input middle program)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f middle output) :
    IsOraclePolyTimeOn input output (fun a => f <$> program a) :=
  IsOraclePPTOn.isOraclePolyTimeOn
    (by simpa only [OracleComp.interpret_map] using hp.isOraclePPTOn.map hf)

/-- Sequential composition of two deterministic oracle programs, retaining the input. -/
@[fun_prop]
theorem bind_with {first : α → WordQueryComp Operation β}
    {second : α × β → WordQueryComp Operation γ}
    (hfirst : IsOraclePolyTimeOn input middle first)
    (hsecond : IsOraclePolyTimeOn (encProd input middle) output second) :
    IsOraclePolyTimeOn input output (fun a => first a >>= fun b => second (a, b)) :=
  IsOraclePPTOn.isOraclePolyTimeOn
    (by simpa only [OracleComp.interpret_bind] using
      hfirst.isOraclePPTOn.bind_with hsecond.isOraclePPTOn)

/-- Sequencing two bit-string-output deterministic oracle polynomial-time programs and pairing
their encoded outputs stays deterministic oracle polynomial-time. -/
theorem prod_encBits {first second : α → WordQueryComp Operation (List Bool)}
    (hfirst : IsOraclePolyTimeOn input encBits first)
    (hsecond : IsOraclePolyTimeOn input encBits second) :
    IsOraclePolyTimeOn input encBits (fun a => do
      let bw ← first a
      (fun cw => encProd encBits encBits (bw, cw)) <$> second a) :=
  hfirst.bind_with
    ((hsecond.preprocess (.fst input encBits)).map_with
      (f := fun (pair : α × List Bool) cw => encProd encBits encBits (pair.2, cw))
      ((((ComputableInPolyTime.snd input encBits).comp (.fst _ _)).prod
        (.snd _ _)).encoding_comp))

end IsOraclePolyTimeOn

namespace ComputableInPolyTimeWithOracle

/-- Polynomial-time preprocessing of the argument. -/
theorem preprocess {f : β → γ} {g : α → β} (hf : ComputableInPolyTimeWithOracle A f middle output)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g input middle) :
    ComputableInPolyTimeWithOracle A (fun a => f (g a)) input output :=
  let ⟨program, hprogram, heq⟩ := hf
  ⟨fun a => program (g a), hprogram.preprocess hg, fun a => heq (g a)⟩

/-- Polynomial-time postprocessing of the result, which may also use the argument. -/
theorem map_with {f : α → β} {g : α → β → γ}
    (hf : ComputableInPolyTimeWithOracle A f input middle)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => g pair.1 pair.2)
      (encProd input middle) output) :
    ComputableInPolyTimeWithOracle A (fun a => g a (f a)) input output := by
  obtain ⟨program, hprogram, heq⟩ := hf
  obtain ⟨ext, hext, hext_eq⟩ := hg.exists_bits_extension
  refine ⟨fun a => (fun w => ext (encProd input encBits (a, w))) <$> program a,
    hprogram.map_with (hext.comp (.of_eq fun _ => rfl)), fun a => ?_⟩
  rw [OracleComp.interpret_map]
  change ext (encProd input encBits
    (a, OracleComp.interpret (m := Id) (languageOracle A) (program a))) = output (g a (f a))
  rw [heq a]
  exact hext_eq (a, f a)

/-- Polynomial-time postprocessing of the result. -/
theorem map {f : α → β} {g : β → γ} (hf : ComputableInPolyTimeWithOracle A f input middle)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g middle output) :
    ComputableInPolyTimeWithOracle A (fun a => g (f a)) input output := by
  obtain ⟨program, hprogram, heq⟩ := hf
  obtain ⟨ext, hext, hext_eq⟩ := hg.exists_bits_extension
  refine ⟨fun a => ext <$> program a, hprogram.map hext, fun a => ?_⟩
  rw [OracleComp.interpret_map]
  change ext (OracleComp.interpret (m := Id) (languageOracle A) (program a)) = output (g (f a))
  rw [heq a, hext_eq]

/-- Compute two results sequentially against the same oracle, retaining both outputs. -/
theorem prod {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTimeWithOracle A f input middle)
    (hg : ComputableInPolyTimeWithOracle A g input output) :
    ComputableInPolyTimeWithOracle A (fun a => (f a, g a)) input (encProd middle output) := by
  obtain ⟨first, hfirst, hfirst_eq⟩ := hf
  obtain ⟨second, hsecond, hsecond_eq⟩ := hg
  refine ⟨fun a => do
      let bw ← first a
      (fun cw => encProd encBits encBits (bw, cw)) <$> second a,
    hfirst.prod_encBits hsecond, fun a => by
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map, hfirst_eq a, hsecond_eq a]
      rfl⟩

/-- Recover a `β`-valued deterministic oracle polynomial-time program whenever `middle` admits a
polynomial-time total left inverse. -/
theorem exists_program_of_leftInverse {f : α → β}
    (hf : ComputableInPolyTimeWithOracle A f input middle) {dec : List Bool → β}
    (hdec : Turing.MultiTapeTM.ComputableInPolyTime dec encBits middle)
    (hinv : ∀ b, dec (middle b) = b) :
    ∃ program : α → WordQueryComp Unit β,
      IsOraclePolyTimeOn input middle program ∧
        ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a := by
  obtain ⟨program, hcert, heq⟩ := hf
  refine ⟨fun a => dec <$> program a, hcert.map hdec, fun a => ?_⟩
  rw [OracleComp.interpret_map]
  change dec (OracleComp.interpret (m := Id) (languageOracle A) (program a)) = f a
  rw [heq a, hinv]

/-- Recover a `Bool`-valued deterministic oracle polynomial-time program for a Boolean oracle
computation. -/
theorem exists_bool_program {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle A f input encBool) :
    ∃ program : α → WordQueryComp Unit Bool,
      IsOraclePolyTimeOn input encBool program ∧
        ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a :=
  hf.exists_program_of_leftInverse (dec := fun w => w.headD false) (by fun_prop)
    (fun b => by cases b <;> rfl)

end ComputableInPolyTimeWithOracle

/-- Recover a `β`-valued `PolyTimeOracleProgram` realization whenever `output` admits a
polynomial-time total left inverse. -/
theorem PolyTimeOracleProgram.exists_program_of_leftInverse {input : α ↪ List Bool}
    {output : β ↪ List Bool} {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    (h : PolyTimeOracleProgram input output Admissible Spec) {dec : List Bool → β}
    (hdec : Turing.MultiTapeTM.ComputableInPolyTime dec encBits output)
    (hinv : ∀ b, dec (output b) = b) :
    ∃ program : α → WordQueryComp Unit β,
      IsOraclePolyTimeOn input output program ∧
        ∀ A : Set (List Bool), Admissible A →
          Spec (fun a => OracleComp.interpret (m := Id) (languageOracle A) (program a)) := by
  obtain ⟨program, hcert, hspec⟩ := h
  refine ⟨fun a => dec <$> program a, hcert.map hdec, fun A hA => ?_⟩
  obtain ⟨g, hg, hSg⟩ := hspec A hA
  have heq : (fun a => OracleComp.interpret (m := Id) (languageOracle A) (dec <$> program a)) = g :=
    funext fun a => by
      rw [OracleComp.interpret_map]
      change dec (OracleComp.interpret (m := Id) (languageOracle A) (program a)) = g a
      rw [hg a, hinv]
  rwa [heq]

/-- Postcompose a `PolyTimeOracleProgram` with a polynomial-time map `g`. -/
theorem PolyTimeOracleProgram.map {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {Admissible : Set (List Bool) → Prop} {Spec : (α → β) → Prop}
    {Spec' : (α → γ) → Prop} (hf : PolyTimeOracleProgram input middle Admissible Spec)
    {g : β → γ} (hg : ComputableInPolyTime g middle output)
    (himp : ∀ f : α → β, Spec f → Spec' (fun a => g (f a))) :
    PolyTimeOracleProgram input output Admissible Spec' := by
  obtain ⟨prog, hcert, hspec⟩ := hf
  obtain ⟨g', hg', hg'eq⟩ := hg.exists_bits_extension
  refine ⟨fun a => g' <$> prog a, hcert.map hg', fun A hA => ?_⟩
  obtain ⟨f, hfA, hSf⟩ := hspec A hA
  refine ⟨fun a => g (f a), fun a => ?_, himp f hSf⟩
  rw [OracleComp.interpret_map]
  change g' (OracleComp.interpret (m := Id) (languageOracle A) (prog a)) = output (g (f a))
  rw [hfA a, hg'eq]

/-- Recover a `Bool`-valued `PolyTimeOracleProgram` realization for a Boolean output encoding. -/
theorem PolyTimeOracleProgram.exists_bool_program {input : α ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → Bool) → Prop}
    (h : PolyTimeOracleProgram input encBool Admissible Spec) :
    ∃ program : α → WordQueryComp Unit Bool,
      IsOraclePolyTimeOn input encBool program ∧
        ∀ A : Set (List Bool), Admissible A →
          Spec (fun a => OracleComp.interpret (m := Id) (languageOracle A) (program a)) :=
  h.exists_program_of_leftInverse (dec := fun w => w.headD false) (by fun_prop)
    (fun b => by cases b <;> rfl)

open Classical in
/-- One polynomial-time request `req a` to the oracle language decides whether `req a ∈ A` against
every admissible oracle language `A`. -/
theorem PolyTimeOracleProgram.of_query {req : α → List Bool} {input : α ↪ List Bool}
    {Admissible : Set (List Bool) → Prop} {Spec : (α → Bool) → Prop}
    (hreq : ComputableInPolyTime req input encBits)
    (hSpec : ∀ A : Set (List Bool), Admissible A → Spec (fun a => decide (req a ∈ A))) :
    PolyTimeOracleProgram input encBool Admissible Spec :=
  .of_program (isOraclePPTOn_queryBit hreq).isOraclePolyTimeOn fun A hA => by
    simpa only [interpret_queryBit] using hSpec A hA

open Classical in
/-- **One request decides the oracle language.** The word is copied onto the query buffer and
the first bit of the reply is read. -/
theorem computableInPolyTimeWithOracle_mem (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (fun w => decide (w ∈ A)) encBits encBool := by
  rw [computableInPolyTimeWithOracle_iff_polyTimeOracleProgram]
  exact PolyTimeOracleProgram.of_query (req := id) ComputableInPolyTime.id' fun _ hA => hA ▸ rfl

/-- **`P` relative to `A` contains `A`.** -/
theorem mem_PWithOracle_self (A : Set (List Bool)) : A ∈ PWithOracle A encBits := by
  classical
  exact ⟨_, computableInPolyTimeWithOracle_mem A, fun w => decide_eq_true_iff.symm⟩

/-- **`P` relative to an oracle is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_PWithOracle {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {L' : Set β} (h : PolyTimeReducible encA encB L L')
    (hL' : L' ∈ PWithOracle A encB) : L ∈ PWithOracle A encA :=
  let ⟨g, hg, hL⟩ := h
  let ⟨f, hf, hL'⟩ := hL'
  ⟨fun a => f (g a), hf.preprocess hg, fun a => (hL a).trans (hL' (g a))⟩

/-! ### Polynomially balanced witness sets -/

section PolyBalanced

variable {enc : α ↪ List Bool} {W : Set (α × List Bool)}

/-- Padding witnesses preserves membership in `P` relative to an oracle. -/
theorem padWitnesses_mem_PWithOracle (hW : W ∈ PWithOracle A (encProd enc encBits))
    (p : Polynomial ℕ) : padWitnesses enc p W ∈ PWithOracle A (encProd enc encBits) := by
  obtain ⟨f, hf, hfW⟩ := hW
  exact ⟨_, (hf.preprocess (g := fun x : α × List Bool => (x.1, unpadWitness x.2))
    (by fun_prop)).map_with (g := fun x b =>
      decide (x.2.length = p.eval (enc x.1).length + 1 ∧ true ∈ x.2) && b)
      (.bool_and' ((computableInPolyTime_isPadded enc p).comp (.fst _ _)) (.snd _ _)),
    mem_padWitnesses_iff_decide hfW⟩

/-- **`NP` relative to an oracle by verifiers**: `L ∈ NPWithOracle A enc` exactly when a verifier
computable in polynomial time relative to `A` verifies `L` with certificates of length exactly
`p (enc a).length` for a polynomial `p`; `Cslib.Complexity.mem_NP` relative to the oracle language
`A`. -/
theorem mem_NPWithOracle {L : Set α} :
    L ∈ NPWithOracle A enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
        ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := by
  constructor
  · rintro ⟨W, hW, hWP, rfl⟩
    obtain ⟨p, W', ⟨f, hf, hfW⟩, hlen, hW', -⟩ :=
      hW.exists_exact_length (padWitnesses_mem_PWithOracle hWP)
    exact ⟨p, f, hf, fun a => by simp only [← hW', mem_image_fst_iff_of_length_eq hlen, hfW]⟩
  · rintro ⟨p, V, hV, hL⟩
    let W : Set (α × List Bool) := {x | x.2.length = p.eval (enc x.1).length ∧ V x = true}
    have hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length := fun _ hx => hx.1
    refine ⟨W, polyBalanced_of_length_eq hlen,
      ⟨_, hV.map_with (g := fun x b => decide (x.2.length = p.eval (enc x.1).length) && b)
        (by fun_prop), fun x => by simp [W]⟩, Set.ext fun a => ?_⟩
    rw [mem_image_fst_iff_of_length_eq hlen, hL]
    simp [W]

end PolyBalanced

/-- **`P` relative to `A` lies inside `NP` relative to `A`**: a decider ignores the empty
certificate. -/
theorem PWithOracle_subset_NPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ NPWithOracle A enc := fun _ ⟨f, hf, h⟩ => mem_NPWithOracle.2
  ⟨0, fun aw => f aw.1, hf.preprocess (ComputableInPolyTime.fst enc encBits),
    fun a => by
    simp only [Polynomial.eval_zero, List.length_eq_zero_iff, exists_eq_left, h]⟩

/-- **`NP` relative to an oracle is closed under polynomial-time many-one reductions.** The
certificates are padded to a polynomial of the instance length; the verifier reads the prefix of
the length required by the reduced instance. -/
theorem PolyTimeReducible.mem_NPWithOracle {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {L' : Set β} (h : PolyTimeReducible encA encB L L')
    (hL' : L' ∈ NPWithOracle A encB) : L ∈ NPWithOracle A encA := by
  obtain ⟨g, hg, hL⟩ := h
  obtain ⟨p, V, hV, hL'⟩ := Cslib.Complexity.mem_NPWithOracle.1 hL'
  obtain ⟨q, hpq⟩ := hg.exists_polynomial_eval_length_le p
  refine Cslib.Complexity.mem_NPWithOracle.2
    ⟨q, fun aw => V (g aw.1, aw.2.take (p.eval (encB (g aw.1)).length)),
      hV.preprocess (f := V) (g := fun aw : α × List Bool =>
        (g aw.1, aw.2.take (p.eval (encB (g aw.1)).length))) (by fun_prop), fun a => ?_⟩
  rw [hL a, hL' (g a)]
  exact (List.exists_length_eq_take_iff (P := fun w => V (g a, w) = true) (hpq a)).symm

end Cslib.Complexity
