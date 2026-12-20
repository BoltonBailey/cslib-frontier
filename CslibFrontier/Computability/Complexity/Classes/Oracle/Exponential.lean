/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential.Basic
public import CslibFrontier.Computability.Probabilistic.Internal.Oracle.Exponential
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Tactic.PolyTime

/-!
# Exponential time relative to an oracle language

`E` relative to an oracle language `A` is decided by a deterministic oracle machine within time
`2 ^ O(n)`; its requests may therefore be exponentially long
[Williams, p. 2, footnote 5][Williams2010]. The certificate `Cslib.Probability.IsOracleExpTimeOn`
is `Cslib.Probability.IsOraclePPTOn` with the polynomial clock `c * (n + 1) ^ d` replaced by the
clock `c * 2 ^ (d * n)`: one finite-control machine reproduces the program's complete interaction
with every stateful oracle, charging the construction of each request and the reading of each
reply. As in `IsOraclePPTOn`, the run is cut off at the clock, which is a fixed function of the
input length.

`Cslib.Complexity.ComputableInExpTimeWithOracle` and `Cslib.Complexity.EWithOracle` relativize `E`
exactly as `Cslib.Complexity.ComputableInPolyTimeWithOracle` and `Cslib.Complexity.PWithOracle`
relativize `P`, and `Cslib.Complexity.ENP` is the union of `EWithOracle A` over the oracle
languages `A` in `NP`.

Both `E` and `P` relative to `A` lie inside `E` relative to `A`
(`Cslib.Complexity.E_subset_EWithOracle`, `Cslib.Complexity.PWithOracle_subset_EWithOracle`), so
`P ^ NP ⊆ E ^ NP` (`Cslib.Complexity.iUnion_PWithOracle_NP_subset_ENP`). The
*preprocessing rule* `Cslib.Complexity.preimage_mem_EWithOracle` composes a deterministic
preparation within time `O(2 ^ (d * n))` with a problem in `P` relative to `A` on the prepared
instances. Its typical use is padding: a polynomial-time algorithm with an oracle, run on an
exponentially padded instance, is an exponential-time algorithm with that oracle. The preparation
phase is a tidy normal form of the deterministic machine, and the oracle phase a clean realization
of the polynomial-time certificate (provided by the internal oracle compiler); the two
are sequenced by `Turing.MultiTapePTM.ComputesTidily.comp`, which charges the intermediate word.

In this way `NE ⊆ E ^ NP` (`Cslib.Complexity.NE_subset_ENP`): a problem in nondeterministic time
`2 ^ O(n)` is decided on exponentially padded instances by a problem in `NP`
(`Cslib.Complexity.exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME`), so an exponential-time
machine writes the padded instance and asks the `NP` oracle about it.

## Main definitions

* `Cslib.Probability.IsOracleExpTimeOn`: realization by one machine within a clock `2 ^ O(n)`.
* `Cslib.Probability.IsOraclePolyExpTimeOn`: realization by one machine within a clock
  `c * 2 ^ (d * n ^ e)`.
* `Cslib.Complexity.ComputableInExpTimeWithOracle`, `Cslib.Complexity.EWithOracle`: `E` relative to
  an oracle language.
* `Cslib.Complexity.ComputableInPolyExpTimeWithOracle`, `Cslib.Complexity.EXPWithOracle`: `EXP`
  relative to an oracle language.
* `Cslib.Complexity.IsExpVerifier`, `Cslib.Complexity.NEXPWithOracle`: `NEXP` relative to an oracle
  language.
* `Cslib.Complexity.ENP`: `E ^ NP`.

## Main results

* `Cslib.Probability.IsOraclePPTOn.isOracleExpTimeOn`: a polynomial clock is an exponential one.
* `Cslib.Probability.IsOracleExpTimeOn.isOraclePolyExpTimeOn`,
  `Cslib.Probability.IsOraclePolyExpTimeOn.exists_fin_run_pure_false`: linear-exponential oracle
  time embeds into `2 ^ poly(n)` oracle time, and deterministic certificates yield coin-fixed
  finite-control machine runs.
* `Cslib.Probability.IsOraclePPTOn.preprocess_exp`: exponential-time deterministic preparation,
  then a strict oracle PPT program.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInExpTimeWithOracle`,
  `Cslib.Complexity.ComputableInExpTimeWithOracle.computableInPolyExpTimeWithOracle`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.comp_computableInO`.
* `Cslib.Complexity.E_subset_EWithOracle`, `Cslib.Complexity.PWithOracle_subset_EWithOracle`,
  `Cslib.Complexity.preimage_mem_EWithOracle`.
* `Cslib.Complexity.E_subset_ENP`, `Cslib.Complexity.iUnion_PWithOracle_NP_subset_ENP`,
  `Cslib.Complexity.NP_subset_ENP`: `E`, `P ^ NP` and `NP` lie inside `E ^ NP`.
* `Cslib.Complexity.NE_subset_ENP`: `NE ⊆ E ^ NP`, by padding.
* `Cslib.Complexity.EWithOracle_subset_EXPWithOracle`, `Cslib.Complexity.EXP_subset_EXPWithOracle`,
  `Cslib.Complexity.EXPWithOracle_subset_NEXPWithOracle`,
  `Cslib.Complexity.NPWithOracle_subset_NEXPWithOracle`,
  `Cslib.Complexity.NEXP_subset_NEXPWithOracle`,
  `Cslib.Complexity.NEXPWithOracle_subset_of_mem_PWithOracle`: basic inclusions and oracle
  substitution for `EXP` and `NEXP` relative to an oracle language.

## References

* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
-/

@[expose] public section

namespace Cslib

namespace Complexity

open Probability Turing.MultiTapeTM

variable {α β γ : Type}

/-- `f` is computable in exponential time relative to the oracle language `A`: a deterministic
word-query program computes `f` against `A`, and one finite machine under one clock
`c * 2 ^ (d * n)` realizes the program against every stateful oracle, charging request
construction and reply access. This is `Cslib.Complexity.ComputableInPolyTimeWithOracle` with the
clock `2 ^ O(n)`. -/
def ComputableInExpTimeWithOracle (A : Set (List Bool)) (f : α → β) (input : α ↪ List Bool)
    (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOracleExpTimeOn input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- **Polynomial time relative to `A` is exponential time relative to `A`.** -/
theorem ComputableInPolyTimeWithOracle.computableInExpTimeWithOracle {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInPolyTimeWithOracle A f input output) :
    ComputableInExpTimeWithOracle A f input output :=
  let ⟨program, hcert, hf⟩ := h
  ⟨program, hcert.isOraclePPTOn.isOracleExpTimeOn, hf⟩

/-- **Exponential-time preparation, then polynomial time relative to `A`.** -/
theorem ComputableInPolyTimeWithOracle.comp_computableInO {A : Set (List Bool)} {g : β → γ}
    {prepare : α → β} {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {S : α → ℕ} {d : ℕ} (hg : ComputableInPolyTimeWithOracle A g middle output)
    (hprepare :
      ComputableInOWithOutput prepare input middle (fun a => 2 ^ (d * (input a).length)) S) :
    ComputableInExpTimeWithOracle A (g ∘ prepare) input output :=
  let ⟨program, hcert, hg⟩ := hg
  ⟨fun a => program (prepare a), hcert.isOraclePPTOn.preprocess_exp hprepare,
    fun a => hg (prepare a)⟩

/-- The problems decidable in time `2 ^ O(n)` relative to the oracle language `A`, with respect to
the encoding `enc` of instances: `Cslib.Complexity.E` with an oracle, defined like
`Cslib.Complexity.PWithOracle`. -/
def EWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInExpTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

theorem mem_EWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ EWithOracle A enc ↔ ∃ f : α → Bool,
      ComputableInExpTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- **`E ^ NP`**: the problems decidable in time `2 ^ O(n)` relative to some oracle language in
`NP` [Williams, p. 2, footnote 5][Williams2010]. The requests may have length `2 ^ O(n)`. -/
def ENP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, EWithOracle A enc

theorem mem_ENP {enc : α ↪ List Bool} {L : Set α} :
    L ∈ ENP enc ↔ ∃ A ∈ NP encBits, L ∈ EWithOracle A enc := by
  simp only [ENP, Set.mem_iUnion, exists_prop]

/-- `P` relative to `A` lies inside `E` relative to `A`. -/
theorem PWithOracle_subset_EWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ EWithOracle A enc := fun _ ⟨f, hf, h⟩ =>
  ⟨f, hf.computableInExpTimeWithOracle, h⟩

/-- **The preprocessing rule.** If `prepare` is computable within time `O(2 ^ (d * n))` and `M` is
in `P` relative to `A`, then the problem of whether the prepared instance is in `M` is in `E`
relative to `A`. -/
theorem preimage_mem_EWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool}
    {middle : β ↪ List Bool} {M : Set β} {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hM : M ∈ PWithOracle A middle)
    (hprepare : ComputableInOWithOutput prepare enc middle (fun a => 2 ^ (d * (enc a).length)) S) :
    prepare ⁻¹' M ∈ EWithOracle A enc :=
  let ⟨g, hg, hM⟩ := hM
  ⟨g ∘ prepare, hg.comp_computableInO hprepare, fun a => hM (prepare a)⟩

/-- **`E` lies inside `E` relative to every oracle**: a deterministic machine makes no request. -/
theorem E_subset_EWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    E enc ⊆ EWithOracle A enc := by
  intro L hL
  obtain ⟨k, c₁, c₂, hL⟩ := mem_E_iff.mp hL
  obtain ⟨f, hf, hfL⟩ := decidableInTimeAndSpace_iff.mp hL
  have hO : ComputableInOWithOutput f enc encBool (fun a => 2 ^ (k * (enc a).length))
      (fun a => 2 ^ (k * (enc a).length)) := by
    have hle (a : α) : c₁ * 2 ^ (k * (enc a).length) + c₂ ≤
        (c₁ + c₂ + 1) * (2 ^ (k * (enc a).length) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    refine ⟨c₁ + c₂ + 1, hf.mono hle hle, fun a => ?_⟩
    simp only [encBool_apply, List.length_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  have h := preimage_mem_EWithOracle (A := A) (M := {b : Bool | b = true})
    (prepare := f) (P_subset_PWithOracle A encBool ⟨id, ComputableInPolyTime.id', fun _ =>
      Iff.rfl⟩) hO
  have hL' : L = f ⁻¹' {b : Bool | b = true} := Set.ext fun a => hfL a
  rwa [hL']

/-- `E` lies inside `E ^ NP`. -/
theorem E_subset_ENP (enc : α ↪ List Bool) : E enc ⊆ ENP enc := fun _ hL =>
  mem_ENP.mpr ⟨∅, P_subset_NP empty_mem_P, E_subset_EWithOracle ∅ enc hL⟩

/-- **`P ^ NP ⊆ E ^ NP`**: `P` relative to a language in `NP` lies inside `E` relative to it. -/
theorem iUnion_PWithOracle_NP_subset_ENP (enc : α ↪ List Bool) :
    (⋃ A ∈ NP encBits, PWithOracle A enc) ⊆ ENP enc :=
  Set.biUnion_mono subset_rfl fun A _ => PWithOracle_subset_EWithOracle A enc

/-- `NP` lies inside `E ^ NP`: one request decides an `NP` language. -/
theorem NP_subset_ENP : NP encBits ⊆ ENP encBits := fun A hA =>
  iUnion_PWithOracle_NP_subset_ENP encBits (Set.mem_biUnion hA (mem_PWithOracle_self A))

/-- **`NE ⊆ E ^ NP`**, by the standard padding argument. A problem decidable by a nondeterministic
machine within time `O(2 ^ (k * n))` is decided on the padded instances
`delimit (enc a) ++ 1^{2 ^ ((k + 1) * n)}` by a problem `B ∈ NP`
(`Cslib.Complexity.exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME`). An exponential-time machine
writes the padded instance and asks `B` about it, with one request of length `2 ^ O(n)`
(`Cslib.Complexity.preimage_mem_EWithOracle`). -/
theorem NE_subset_ENP (enc : α ↪ List Bool) : NE enc ⊆ ENP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NE_iff.mp hA
  obtain ⟨B, hB, hAB⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME hk
  obtain ⟨d, S, hpad⟩ := exists_computableInO_delimit_append_two_pow (enc := enc)
    (f := fun n => (k + 1) * n) (by fun_prop) fun n => Nat.le_mul_of_pos_left n k.succ_pos
  have hA_eq : A = (fun a => delimit (enc a) ++
      List.replicate (2 ^ ((k + 1) * (enc a).length)) true) ⁻¹' B :=
    Set.ext fun a => (hAB a _ (List.length_replicate.trans_ge (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right _ k.le_succ)))).symm
  rw [hA_eq]
  exact mem_ENP.mpr ⟨B, hB, preimage_mem_EWithOracle (d := d * (k + 1)) (mem_PWithOracle_self B)
    (by simpa only [Nat.mul_assoc] using hpad)⟩

end Complexity

/-! ### `2 ^ poly(n)` exponential and nondeterministic oracle classes (`EXP^A`, `NEXP^A`) -/

namespace Probability

open Complexity _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- Realization of `program` by one finite-control machine within an exponential clock
`c * 2 ^ (d * (input a).length ^ e)`, generalizing `Cslib.Probability.IsOracleExpTimeOn` (`e = 1`)
from `2 ^ O(n)` to `2 ^ poly(n)`. -/
def IsOraclePolyExpTimeOn {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → FunctionOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Operation) (c d e : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (input a).length ^ e)) (input a)) s

/-- Linear-exponential oracle time (`2 ^ O(n)`) is a special case (`e = 1`) of `2 ^ poly(n)` oracle
time. -/
theorem IsOracleExpTimeOn.isOraclePolyExpTimeOn {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    (h : IsOracleExpTimeOn input output program) :
    IsOraclePolyExpTimeOn input output program := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := h
  exact ⟨hops, k, Control, hfin, machine, c, d, 1, fun a State oracle s => by
    simpa only [pow_one] using hrun a State oracle s⟩

/-- A deterministic program realized under `IsOraclePolyExpTimeOn` agrees on every answer function
with the coin-fixed run of a finite-control machine with state space `Fin st`. -/
theorem IsOraclePolyExpTimeOn.exists_fin_run_pure_false {Operation α β : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyExpTimeOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k st : ℕ) (machine : MultiTapePTM k Bool (Fin st) Operation) (c d e : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word))
            (c * 2 ^ (d * (input a).length ^ e)) (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨-, k, Control, hfin, machine, c, d, e, hcert⟩ := h
  obtain ⟨st, finMachine, hrun⟩ := IsOraclePPTOn.exists_fin_run_pure_false_of_clock machine hcert
  exact ⟨k, st, finMachine, c, d, e, hrun⟩

end Probability

namespace Complexity

open Probability _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type}

/-- `f` is computable in `2 ^ poly(n)` time relative to the oracle language `A`: a deterministic
word-query program computes `f` against `A`, realized by one finite-control machine under one clock
`c * 2 ^ (d * n ^ e)`. -/
def ComputableInPolyExpTimeWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOraclePolyExpTimeOn input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- `2 ^ O(n)` oracle time lies inside `2 ^ poly(n)` oracle time. -/
theorem ComputableInExpTimeWithOracle.computableInPolyExpTimeWithOracle {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInExpTimeWithOracle A f input output) :
    ComputableInPolyExpTimeWithOracle A f input output :=
  let ⟨program, hcert, hf⟩ := h
  ⟨program, hcert.isOraclePolyExpTimeOn, hf⟩

/-- **`EXP` relative to an oracle language `A`**: the problems decidable within time
`O(2 ^ (d * n ^ e))` relative to `A`, with respect to instance encoding `enc`. -/
def EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolyExpTimeWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

/-- `E` relative to `A` lies inside `EXP` relative to `A`. -/
theorem EWithOracle_subset_EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EWithOracle A enc ⊆ EXPWithOracle A enc := fun _ ⟨f, hf, h⟩ =>
  ⟨f, hf.computableInPolyExpTimeWithOracle, h⟩

/-- Unrelativized `EXP` lies inside `EXP` relative to every oracle `A`. -/
theorem EXP_subset_EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EXP enc ⊆ EXPWithOracle A enc := by
  intro L hL
  obtain ⟨e, he⟩ := mem_EXP_iff.mp hL
  obtain ⟨C, hcomp, -⟩ := computableInO_indicator_of_mem_DTIME he
  obtain ⟨hops, km, State, hfin, ptm, hptm⟩ :=
    (hcomp.computesOracleInTimeOn (Operation := Unit)).mono fun a =>
      show C * (2 ^ (enc a).length ^ e + 1) ≤ (2 * C) * 2 ^ (1 * (enc a).length ^ e) by
        have h1 : 1 ≤ 2 ^ (enc a).length ^ e := Nat.one_le_two_pow
        rw [one_mul]
        nlinarith
  exact ⟨indicator L, ⟨fun a => pure (indicator L a),
    ⟨hops, km, State, hfin, ptm, 2 * C, 1, e, fun a _ oracle s => by
      simpa only [OracleComp.interpret_pure] using (hptm a _ oracle s).1⟩,
    fun _ => rfl⟩, fun a => by simp [indicator]⟩

/-- `V` verifies `L` with exponential-length certificates of length `2 ^ (p.eval |enc a|)`. -/
def IsExpVerifier (enc : α ↪ List Bool) (p : Polynomial ℕ) (V : α × List Bool → Bool)
    (L : Set α) : Prop :=
  ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ p.eval (enc a).length ∧ V (a, w) = true

/-- **`NEXP` relative to an oracle language `A`**: the problems with verifiers computable in
polynomial time relative to `A` (which is exponential time in `|enc a|` when combined with an
exponentially long certificate) and certificates of length `2 ^ (p.eval |enc a|)`. -/
def NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧ IsExpVerifier enc p V L}

/-- **`EXP^A ⊆ NEXP^A`**: an `EXP^A` decider running within `c * 2 ^ (d * n ^ e)` steps is
simulated in polynomial time in `|(a, w)|` using any witness `w` of length `2 ^ (d * n ^ e + c)` as
unary fuel padding. -/
theorem EXPWithOracle_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EXPWithOracle A enc ⊆ NEXPWithOracle A enc := by
  classical
  rintro L ⟨f, ⟨program, hcert, hprog⟩, hfL⟩
  obtain ⟨km, st, machine, c, d, e, hrun⟩ := hcert.exists_fin_run_pure_false
  let p : Polynomial ℕ := Polynomial.C d * Polynomial.X ^ e + Polynomial.C c
  let pExp : Polynomial ℕ := Polynomial.C d * Polynomial.X ^ e
  let encIn := encProd enc encBits
  let fuelFn (aw : α × List Bool) : ℕ := min aw.2.length (c * 2 ^ (d * (enc aw.1).length ^ e))
  have hfuel : ComputableInPolyTime fuelFn encIn encUnary := by
    have hpow : ComputableInPolyTime
        (fun aw : α × List Bool => 2 ^ (d * (enc aw.1).length ^ e)) encIn encNat :=
      (ComputableInPolyTime.binary_two_pow.comp
        (by polytime : ComputableInPolyTime (fun aw : α × List Bool => pExp.eval (enc aw.1).length)
          encIn encUnary)).of_enc_eq fun aw => by simp [pExp]
    exact ComputableInPolyTime.binary_min_unary' (by polytime)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c) hpow)
  have hinput : ComputableInPolyTime (fun aw : α × List Bool => enc aw.1) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl).comp (.fst enc encBits)
  let V (aw : α × List Bool) : Bool :=
    ((machine.answerStep (languageOracle A))^[fuelFn aw]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc aw.1))).tapes.output.headD false
  refine ⟨p, V, computableInPolyTimeWithOracle_run_of_fuel (computableInPolyTimeWithOracle_mem A)
    machine hinput hfuel, fun a => ?_⟩
  have hfuel_eq (w : List Bool) (hw : w.length = 2 ^ p.eval (enc a).length) :
      fuelFn (a, w) = c * 2 ^ (d * (enc a).length ^ e) := by
    have hp_eval : p.eval (enc a).length = d * (enc a).length ^ e + c := by simp [p]
    dsimp only [fuelFn]
    rw [hw, hp_eval, add_comm, pow_add]
    exact min_eq_right (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hout_eq : ((machine.answerStep (languageOracle A))^[c * 2 ^ (d * (enc a).length ^ e)]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))).tapes.output.headD false =
      f a := by
    rw [← machine.interpret_run_pure_false, hrun a (languageOracle A), hprog a]
    simp
  rw [hfL a]
  exact ⟨fun hfa => ⟨List.replicate (2 ^ p.eval (enc a).length) false, List.length_replicate, by
    simpa only [V, hfuel_eq _ List.length_replicate, hout_eq] using hfa⟩,
    fun ⟨w, hw, hVw⟩ => by
      dsimp only [V] at hVw
      rwa [hfuel_eq w hw, hout_eq] at hVw⟩

/-- `NP` relative to `A` lies inside `NEXP` relative to `A`, padding polynomial-length certificates
to exponential length. -/
theorem NPWithOracle_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ NEXPWithOracle A enc := by
  intro L hL
  obtain ⟨p, V, hV, hVer⟩ := mem_NPWithOracle.1 hL
  let trim (aw : α × List Bool) : α × List Bool :=
    (aw.1, aw.2.take (p.eval (enc aw.1).length))
  have htrim : ComputableInPolyTime trim (encProd enc encBits) (encProd enc encBits) := by
    polytime
  refine ⟨p, V ∘ trim, hV.preprocess htrim, fun a => ?_⟩
  rw [hVer a]
  set m := p.eval (enc a).length
  have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  constructor
  · rintro ⟨u, hu, hVu⟩
    refine ⟨u ++ List.replicate (2 ^ m - m) false, by
      rw [List.length_append, List.length_replicate, hu, Nat.add_sub_cancel' hm_le], ?_⟩
    simp only [Function.comp_apply, trim]
    have hlen_eq : p.eval (enc a).length = u.length := hu.symm
    rw [hlen_eq, List.take_left]
    exact hVu
  · rintro ⟨w, hw, hVw⟩
    refine ⟨w.take m, by rw [List.length_take, hw, min_eq_left hm_le], hVw⟩

/-- Unrelativized `NEXP` lies inside `NEXP` relative to every oracle `A`. -/
theorem NEXP_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NEXP enc ⊆ NEXPWithOracle A enc := by
  intro L hL
  obtain ⟨e, c₁, c₂, km, State, hfin, ntm, hdec⟩ := mem_NEXP_iff.mp hL
  set M := Nat.card (Turing.Action km Bool State)
  set C := M * (c₁ + c₂) + 1
  let p : Polynomial ℕ := Polynomial.X ^ e + Polynomial.C C
  refine ⟨p, ntm.checkChoices enc,
    (ntm.computableInPolyTime_checkChoices).computableInPolyTimeWithOracle A,
    fun a => hdec.mem_iff_exists_checkChoices ?_⟩
  have h1 : 0 < 2 ^ (enc a).length ^ e := pow_pos two_pos _
  have h2 : M * (c₁ + c₂) ≤ 2 ^ C :=
    (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  calc M * (c₁ * 2 ^ (enc a).length ^ e + c₂)
      ≤ M * (c₁ * 2 ^ (enc a).length ^ e + c₂ * 2 ^ (enc a).length ^ e) :=
        Nat.mul_le_mul_left M (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1) _)
    _ = M * (c₁ + c₂) * 2 ^ (enc a).length ^ e := by ring
    _ ≤ 2 ^ C * 2 ^ (enc a).length ^ e := Nat.mul_le_mul_right _ h2
    _ = 2 ^ p.eval (enc a).length := by simp [p, pow_add, mul_comm]

/-- Oracle substitution for `NEXPWithOracle`: if `O₁ ∈ PWithOracle O₂ encBits`, then
`NEXPWithOracle O₁ enc ⊆ NEXPWithOracle O₂ enc`. -/
theorem NEXPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    NEXPWithOracle O₁ enc ⊆ NEXPWithOracle O₂ enc := fun _ ⟨p, V, hV, hVer⟩ =>
  ⟨p, V, hV.of_mem_PWithOracle hO₁, hVer⟩

end Complexity

end Cslib
