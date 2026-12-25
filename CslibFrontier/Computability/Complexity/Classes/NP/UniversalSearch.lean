/-
Copyright (c) 2026 Clément Trecourt, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clément Trecourt, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomially optimal universal search

This module formalizes a **polynomially optimal** universal search procedure for polynomial-time
verifiable search problems, inspired by Levin's universal search ([Levin1973]) and optimal search
algorithms for NP ([Goldreich2008]). It does **not** prove Levin's linear or quasilinear-in-`T`
optimality bound (see the modeling and slowdown notes below).

Given an instance encoding `enc : α ↪ List Bool` and a verifier `V : α × List Bool → Bool`,
stage `K` (`Cslib.Complexity.dovetailStage`) runs the machines with indices `i < K` in the
enumeration `Cslib.Complexity.Ladner.word` for `K` steps each on `enc a` via
`Turing.MultiTapeTM.Universal.runWord`, and returns the first halted output `w` accepted by `V`.
When `V` is polynomial-time, `dovetailStage` is polynomial-time with `K` in unary
(`Cslib.Complexity.computableInPolyTime_dovetailStage`).

Packaging the linear unbounded stage loop `K = 0, 1, 2, ...` through
`Turing.MultiTapeTM.exists_unboundedSearch` yields one fixed binary multi-tape Turing machine
(`Cslib.Complexity.exists_native_polyOptimalSearch`, instantiated for NP relations as
`Cslib.Complexity.NPRelation.exists_native_polyOptimalSearch` and for `SAT` as
`Cslib.Complexity.SAT.exists_native_polyOptimalSearch`).

## Modeling conventions and deviations from sources

* **Halting domain vs. total SAT decision:** Universal search halts with a verified witness on
  yes-instances and **diverges** (`¬ tm.Halts (enc a)`) on no-instances. It is not a total SAT
  decider; whether a fixed total SAT decider runs in polynomial time iff `P = NP` is not claimed
  here.
* **Why the optimality bound is polynomial (not linear or quasilinear in `T`):** Our fixed native
  machine achieves polynomial optimality: there is a universal exponent `D` (depending only on
  `enc` and `V`, not on any competing solver) such that for every finite-state binary multi-tape
  machine `M`, there is a constant `C_M` (exponential in the description length of `M`) for which
  `tm` solves every instance solved by `M` in `T` steps within time and space
  `C_M * (T + |enc a| + 1) ^ D`. Three independent design choices cause polynomial rather than
  linear or quasilinear-in-`T` optimality:
  1. **Polynomial universal-simulation overhead:** `Turing.MultiTapeTM.Universal.universal`
     simulates a described machine for `t` steps in time polynomial in `|d| + |x| + t`, rather than
     using a Hennie-Stearns `O(t log t)` multi-tape universal simulator or a unit-cost RAM.
  2. **Uniform `K x K` dovetailing and linear stage progression:** `dovetailStage` runs every
     machine `i < K` for `K` steps each (uniform `K x K` schedule, rather than Levin's
     exponentially weighted `2 ^ (j - i)` / `2 ^ (-|M|)` time allocation), and
     `exists_unboundedSearch` increments `K = 0, 1, 2, ...` linearly rather than using doubling
     stages; both independently introduce polynomial overhead in `T`.
  3. **Shared verifier-dependent exponent `D`:** packaging `dovetailStage` through `polytime` and
     `exists_unboundedSearch` places `T` and `|enc a|` under the same verifier-dependent exponent
     `D` in `C_M * (T + |enc a| + 1) ^ D`, rather than separating linear/quasilinear dependence on
     `T` from an additive verifier polynomial in `|enc a|`.
  For `SAT`, polynomial optimality still suffices to prove that one fixed native machine halts in
  polynomial time on satisfiable formulas if and only if `P = NP` for every encoding.

## Main definitions

* `Cslib.Complexity.dovetailStage`: uniform `K x K` dovetailing stage `K` for an encoded verifier.
* `Cslib.Complexity.SAT.dovetailStage`: uniform `K x K` dovetailing stage `K` for `SAT`.

## Main results

* `Cslib.Complexity.verifier_of_dovetailStage_eq_some`,
  `Cslib.Complexity.length_le_of_dovetailStage_eq_some`,
  `Cslib.Complexity.isSome_dovetailStage_iff`,
  `Cslib.Complexity.isSome_dovetailStage_mono`,
  `Cslib.Complexity.exists_dovetailStage_eq_some_iff`: soundness, output-length bound,
  monotonicity, and completeness of `dovetailStage`.
* `Cslib.Complexity.exists_index_le_two_pow_dovetailStage_isSome`,
  `Cslib.Complexity.exists_index_dovetailStage_isSome`: stage optimality against any finite-state
  multi-tape machine (the former with the explicit `2 ^ (2 * |eDesc d| + 2)` description-index
  bound).
* `Cslib.Complexity.computableInPolyTime_dovetailStage`: `dovetailStage` is polynomial-time with
  `K` in unary.
* `Cslib.Complexity.exists_native_polyOptimalSearch`,
  `Cslib.Complexity.NPRelation.exists_native_polyOptimalSearch`: fixed native polynomially optimal
  universal search machine with soundness, exact halting domain (divergence on no-instances),
  stage-bounded runtime, and polynomial optimality `C_M * (T + |enc a| + 1) ^ D` against every
  solver.
* `Cslib.Complexity.SAT.exists_poly_dovetailStage_iff`: stage-level `SAT` characterization
  (polynomial stage bound on satisfiable formulas iff `P = NP`).
* `Cslib.Complexity.SAT.exists_native_polyOptimalSearch`: one fixed native `MultiTapeTM` for `SAT`
  that halts with a verified assignment iff `φ ∈ SAT`, diverges on unsatisfiable formulas, is
  polynomially optimal against every witness-finding machine, and halts in polynomial time on
  satisfiable formulas iff `P = NP`.

## References

* [L. A. Levin, *Universal Sequential Search Problems*][Levin1973] (English translation,
  *Problems of Information Transmission* 9(3), pp. 265-266, 1973; cited at paper level as
  background for universal search, without claiming linear/quasilinear optimality here).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008] (Section 2.4,
  optimal search algorithms for NP; cited at book/section level as background, without claiming
  linear/quasilinear optimality here).
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime

section General

variable {α : Type}

/-- Run the `i`-th enumerated machine on `enc a` for `t` steps and return its output word if it
halts and passes the verifier `V`. -/
private def dovetailTry (enc : α ↪ List Bool) (V : α × List Bool → Bool) (a : α) (i t : ℕ) :
    Option (List Bool) :=
  (runWord (decodeDesc (undelimit (Ladner.word i))) (enc a) t).elim none fun w =>
    if V (a, w) then some w else none

private theorem dovetailTry_eq_some_iff {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {a : α} {i t : ℕ} {w : List Bool} :
    dovetailTry enc V a i t = some w ↔
      runWord (decodeDesc (undelimit (Ladner.word i))) (enc a) t = some w ∧ V (a, w) = true := by
  unfold dovetailTry
  cases runWord (decodeDesc (undelimit (Ladner.word i))) (enc a) t <;> simp
  grind

/-- **Uniform `K x K` dovetailing stage `K`** for a verifier `V` on instances encoded by `enc`:
checks the machines with indices `i < K` (in the enumeration `Cslib.Complexity.Ladner.word`),
each run for `K` steps on `enc a` via `Turing.MultiTapeTM.Universal.runWord`, and returns the
first halted output accepted by `V`. Unlike Levin's exponentially weighted `2 ^ (j - i)` schedule,
this uniform stage allocates `K` steps to every `i < K`. -/
@[expose] def dovetailStage (enc : α ↪ List Bool) (V : α × List Bool → Bool) (a : α) (K : ℕ) :
    Option (List Bool) :=
  let tryOne (i : ℕ) : Option (List Bool) :=
    (runWord (decodeDesc (undelimit (Ladner.word i))) (enc a) K).elim none fun w =>
      if V (a, w) then some w else none
  ((List.range K).find? fun i => (tryOne i).isSome).elim none tryOne

private theorem dovetailStage_eq_find (enc : α ↪ List Bool) (V : α × List Bool → Bool) (a : α)
    (K : ℕ) :
    dovetailStage enc V a K =
      ((List.range K).find? fun i => (dovetailTry enc V a i K).isSome).elim none fun i =>
        dovetailTry enc V a i K := rfl

/-- Stage `0` runs no machines and always returns `none`. -/
@[simp]
theorem dovetailStage_zero (enc : α ↪ List Bool) (V : α × List Bool → Bool) (a : α) :
    dovetailStage enc V a 0 = none := rfl

private theorem dovetailTry_of_dovetailStage_eq_some {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} {a : α} {K : ℕ} {w : List Bool}
    (h : dovetailStage enc V a K = some w) :
    ∃ i, dovetailTry enc V a i K = some w := by
  rw [dovetailStage_eq_find] at h
  cases hf : (List.range K).find? (fun i => (dovetailTry enc V a i K).isSome) with
  | none => simp [hf] at h
  | some i => exact ⟨i, by simpa only [hf, Option.elim_some] using h⟩

/-- **Soundness of `dovetailStage`:** every certificate returned by stage `K` is accepted by `V`. -/
theorem verifier_of_dovetailStage_eq_some {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {a : α} {K : ℕ} {w : List Bool} (h : dovetailStage enc V a K = some w) :
    V (a, w) = true :=
  let ⟨_, hi⟩ := dovetailTry_of_dovetailStage_eq_some h
  (dovetailTry_eq_some_iff.mp hi).2

/-- Any certificate returned by stage `K` has length at most `K` (a machine emits at most one bit
per simulated step). -/
theorem length_le_of_dovetailStage_eq_some {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {a : α} {K : ℕ} {w : List Bool} (h : dovetailStage enc V a K = some w) :
    w.length ≤ K :=
  let ⟨_, hi⟩ := dovetailTry_of_dovetailStage_eq_some h
  length_le_of_runWord_eq_some (dovetailTry_eq_some_iff.mp hi).1

/-- Stage `K` succeeds iff some machine with index `i < K` halts within `K` steps on `enc a` with
a certificate accepted by `V`. -/
theorem isSome_dovetailStage_iff {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {a : α} {K : ℕ} :
    (dovetailStage enc V a K).isSome ↔
      ∃ i < K, ∃ w, runWord (decodeDesc (undelimit (Ladner.word i))) (enc a) K = some w ∧
        V (a, w) = true := by
  rw [dovetailStage_eq_find]
  cases hf : (List.range K).find? (fun i => (dovetailTry enc V a i K).isSome) with
  | none =>
    simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro i hi w hrun hv
    simpa [dovetailTry_eq_some_iff.mpr ⟨hrun, hv⟩] using
      List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
  | some i =>
    have hspec := List.find?_some hf
    simp only [Option.elim_some, hspec, true_iff]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hspec
    exact ⟨i, List.mem_range.mp (List.mem_of_find?_eq_some hf), w, dovetailTry_eq_some_iff.mp hw⟩

/-- Monotonicity of `dovetailStage` in the stage index: once some stage succeeds, every later stage
also succeeds. -/
theorem isSome_dovetailStage_mono {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {a : α} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (h : (dovetailStage enc V a K₁).isSome) :
    (dovetailStage enc V a K₂).isSome := by
  obtain ⟨i, hi, w, hrun, hv⟩ := isSome_dovetailStage_iff.mp h
  exact isSome_dovetailStage_iff.mpr ⟨i, lt_of_lt_of_le hi hK, w, runWord_mono hK hrun, hv⟩

/-- Explicit exponential upper bound on the enumeration index of a finite-state machine's
description: `i₀ + 2 ≤ 2 ^ (2 * (eDesc (desc eS eBit M)).length + 2)`, and whenever `M` halts
within `T` steps on `enc a` with a `V`-accepted output, stage `K` succeeds for every
`K ≥ max (i₀ + 1) T`. -/
theorem exists_index_le_two_pow_dovetailStage_isSome {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (M : MultiTapeTM k Bool State) :
    ∃ i₀ : ℕ, i₀ + 2 ≤ 2 ^ (2 * (eDesc (desc eS eBit M)).length + 2) ∧
      ∀ (a : α) (T K : ℕ),
        (M.runFrom (M.initCfg (enc a)) T).Halted →
        V (a, (M.runFrom (M.initCfg (enc a)) T).output) = true →
        max (i₀ + 1) T ≤ K →
        (dovetailStage enc V a K).isSome = true := by
  let d : Desc := desc eS eBit M
  let i₀ : ℕ := Ladner.index (delimit (eDesc d))
  refine ⟨i₀, ?_, fun a T K hhalt hv hK => ?_⟩
  · simpa only [i₀, length_delimit] using Ladner.index_add_two_le (delimit (eDesc d))
  · refine isSome_dovetailStage_iff.mpr ⟨i₀, by omega, _, ?_, hv⟩
    simpa only [i₀, Ladner.word_index, undelimit_delimit, decodeDesc_eDesc] using
      runWord_desc_of_halted eS M hhalt (by omega)

/-- **Stage optimality against every finite-state machine.** For every finite-state binary
`MultiTapeTM` `M`, there is a fixed description index `i₀` (depending only on `M`) such that
whenever `M` halts within `T` steps on `enc a` with a `V`-accepted output, stage `K` succeeds for
every `K ≥ max (i₀ + 1) T`. -/
theorem exists_index_dovetailStage_isSome {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    {k : ℕ} {State : Type} [Finite State] (M : MultiTapeTM k Bool State) :
    ∃ i₀ : ℕ, ∀ (a : α) (T K : ℕ),
      (M.runFrom (M.initCfg (enc a)) T).Halted →
      V (a, (M.runFrom (M.initCfg (enc a)) T).output) = true →
      max (i₀ + 1) T ≤ K →
      (dovetailStage enc V a K).isSome = true := by
  have := Fintype.ofFinite State
  exact (exists_index_le_two_pow_dovetailStage_isSome (enc := enc) (V := V)
    ((Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding) M).imp fun _ => And.right

/-- **Soundness and completeness of `dovetailStage`:** some stage returns a certificate on `a` if
and only if `a` has a `V`-accepted witness. -/
theorem exists_dovetailStage_eq_some_iff {enc : α ↪ List Bool} {V : α × List Bool → Bool} {a : α} :
    (∃ K w, dovetailStage enc V a K = some w) ↔ ∃ w, V (a, w) = true := by
  refine ⟨fun ⟨K, w, hw⟩ => ⟨w, verifier_of_dovetailStage_eq_some hw⟩, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨t, s, -, -, k, State, hfin, tm, htm⟩ :=
    ComputableInPolyTime.const (encIn := enc) (encOut := encBits) w
  obtain ⟨i₀, hi₀⟩ := exists_index_dovetailStage_isSome (enc := enc) (V := V) tm
  have hrun := (htm a).runFrom_of_le le_rfl
  exact ⟨_, Option.isSome_iff_exists.mp
    (hi₀ a _ (max (i₀ + 1) (t (enc a).length)) hrun.1 (hrun.2.symm ▸ hw) le_rfl)⟩

/-- **Uniform dovetailing stage `K` is polynomial-time** with `K` written in unary. -/
@[fun_prop]
theorem computableInPolyTime_dovetailStage {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ComputableInPolyTime (fun p : α × ℕ => dovetailStage enc V p.1 p.2)
      (encProd enc encUnary) (encSilentOption encBits) := by
  polytime [dovetailStage]

/-! ### Native polynomially optimal universal search machine -/

/-- **Polynomially optimal native universal search machine for any polynomial-time verifier**
(inspired by [Levin1973] and [Goldreich2008], Section 2.4). This theorem proves **polynomial**
optimality `C_M * (T + (enc a).length + 1) ^ D` and does **not** prove Levin's linear or
quasilinear-in-`T` optimality bound (due to polynomial universal-simulation overhead in
`Universal.universal`, the uniform `K x K` schedule of `dovetailStage` combined with the linear
stage loop `K = 0, 1, 2, ...` of `exists_unboundedSearch`, and the shared verifier-dependent
exponent `D` coupling `T` with `|enc a|`).

For any polynomial-time verifier `V` on instances encoded by `enc`, there exists one fixed
finite-state binary `MultiTapeTM` `tm` and fixed universal constants `C, D` (depending only on
`enc` and `V`) such that:
1. **Soundness:** whenever `tm` halts on `enc a` with output `w`, `V (a, w) = true`.
2. **Exact halting domain:** `tm` halts on `enc a` iff `∃ w, V (a, w) = true` (in particular, `tm`
   diverges on every no-instance).
3. **Stage-bounded running time:** whenever stage `K` succeeds on `a`, `tm` halts on `enc a` with
   a `V`-accepted witness within time and space `C * (K + (enc a).length + 1) ^ D`.
4. **Polynomial optimality against every solver:** for every finite-state binary `MultiTapeTM` `M`,
   there is a constant `C_M` (depending only on `M`, `enc`, and `V`) such that whenever `M` halts
   within `T` steps on `enc a` with a `V`-accepted output, `tm` halts with a `V`-accepted output
   within time and space `C_M * (T + (enc a).length + 1) ^ D`. -/
theorem exists_native_polyOptimalSearch {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (C D : ℕ),
      (∀ a w, tm.Computes (enc a) w → V (a, w) = true) ∧
      (∀ a, tm.Halts (enc a) ↔ ∃ w, V (a, w) = true) ∧
      (∀ a K, (dovetailStage enc V a K).isSome →
        ∃ w, V (a, w) = true ∧
          tm.ComputesInTimeAndSpace (enc a) w
            (C * (K + (enc a).length + 1) ^ D)
            (C * (K + (enc a).length + 1) ^ D)) ∧
      (∀ {k' : ℕ} {State' : Type} [Finite State'] (M : MultiTapeTM k' Bool State'),
        ∃ C_M : ℕ, ∀ (a : α) (T : ℕ),
          (M.runFrom (M.initCfg (enc a)) T).Halted →
          V (a, (M.runFrom (M.initCfg (enc a)) T).output) = true →
          ∃ w, V (a, w) = true ∧
            tm.ComputesInTimeAndSpace (enc a) w
              (C_M * (T + (enc a).length + 1) ^ D)
              (C_M * (T + (enc a).length + 1) ^ D)) := by
  classical
  obtain ⟨k, State, hfin, tm, C, D, hfirst, hhalts₀⟩ :=
    exists_unboundedSearch (computableInPolyTime_dovetailStage hV)
  have hstage : ∀ a K, (dovetailStage enc V a K).isSome →
      ∃ w, V (a, w) = true ∧
        tm.ComputesInTimeAndSpace (enc a) w
          (C * (K + (enc a).length + 1) ^ D)
          (C * (K + (enc a).length + 1) ^ D) := by
    intro a K hK
    obtain ⟨m₀, hm₀K, hm₀, hmin⟩ :=
      Nat.exists_least_le (P := fun m => (dovetailStage enc V a m).isSome) hK
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hm₀
    have hrun := hfirst a m₀ w (fun m hm => Option.not_isSome_iff_eq_none.mp (hmin m hm)) hw
    have hle : C * (m₀ + (enc a).length + 1) ^ D ≤ C * (K + (enc a).length + 1) ^ D := by gcongr
    exact ⟨w, verifier_of_dovetailStage_eq_some hw, hrun.1, hrun.2.1.mono hle, hrun.2.2.mono hle⟩
  have hhalts (a) : tm.Halts (enc a) ↔ ∃ w, V (a, w) = true := by
    simp only [hhalts₀, ← exists_dovetailStage_eq_some_iff (enc := enc), Option.isSome_iff_exists]
  have hsound : ∀ a w, tm.Computes (enc a) w → V (a, w) = true := by
    intro a w hw
    obtain ⟨K, _, hK⟩ := exists_dovetailStage_eq_some_iff.mpr ((hhalts a).mp hw.halts)
    obtain ⟨w', hv', hrun⟩ := hstage a K (by rw [hK]; rfl)
    exact hw.unique hrun.1 ▸ hv'
  refine ⟨k, State, hfin, tm, C, D, hsound, hhalts, hstage, ?_⟩
  intro k' State' hfin' M
  obtain ⟨i₀, hi₀⟩ := exists_index_dovetailStage_isSome (enc := enc) (V := V) M
  refine ⟨C * (i₀ + 2) ^ D, fun a T hhaltM hvM => ?_⟩
  obtain ⟨w, hv, hcomp, htime, hspace⟩ :=
    hstage a (max (i₀ + 1) T) (hi₀ a T (max (i₀ + 1) T) hhaltM hvM le_rfl)
  have hbound : max (i₀ + 1) T + (enc a).length + 1 ≤
      (i₀ + 1 + 1) * (T + (enc a).length + 1) := by
    have := Nat.le_mul_of_pos_right (i₀ + 1) (show 0 < T + (enc a).length + 1 by omega)
    rw [add_one_mul]
    omega
  have hmul : C * (max (i₀ + 1) T + (enc a).length + 1) ^ D ≤
      C * (i₀ + 2) ^ D * (T + (enc a).length + 1) ^ D :=
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound D)).trans_eq (by rw [mul_pow]; ring)
  exact ⟨w, hv, hcomp, htime.mono hmul, hspace.mono hmul⟩

end General

/-! ### NP relations -/

namespace NPRelation

/-- **Polynomially optimal universal search for any NP relation** (inspired by [Levin1973] and
[Goldreich2008], Section 2.4). This theorem proves **polynomial** optimality
`C_M * (T + (enc a).length + 1) ^ D` and does **not** prove Levin's linear or quasilinear-in-`T`
optimality bound (owing to polynomial universal simulation in `Universal.universal`, the uniform
`K x K` schedule of `dovetailStage` with linear `K = 0, 1, 2, ...` progression, and the shared
verifier-dependent exponent `D`, as detailed in the module header). -/
theorem exists_native_polyOptimalSearch {α : Type} {enc : α ↪ List Bool} (R : NPRelation enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (D : ℕ),
      (∀ a w, tm.Computes (enc a) w → R.IsWitness a w) ∧
      (∀ a, tm.Halts (enc a) ↔ a ∈ R.language) ∧
      (∀ {k' : ℕ} {State' : Type} [Finite State'] (M : MultiTapeTM k' Bool State'),
        ∃ C_M : ℕ, ∀ (a : α) (T : ℕ),
          (M.runFrom (M.initCfg (enc a)) T).Halted →
          R.IsWitness a (M.runFrom (M.initCfg (enc a)) T).output →
          ∃ w, R.IsWitness a w ∧
            tm.ComputesInTimeAndSpace (enc a) w
              (C_M * (T + (enc a).length + 1) ^ D)
              (C_M * (T + (enc a).length + 1) ^ D)) := by
  let V : α × List Bool → Bool := fun p =>
    decide (p.2.length = R.certLength.eval (enc p.1).length) && R.verifier p
  have hV_iff (a : α) (w : List Bool) : V (a, w) = true ↔ R.IsWitness a w := by
    simp [V, NPRelation.isWitness_iff]
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) encBool :=
    bool_and' (decide_eq' (by polytime) ((unary_eval R.certLength).comp (by polytime)))
      R.computableInPolyTime_verifier
  obtain ⟨k, State, hfin, tm, _, D, hsound, hhalts, _, hopt⟩ :=
    Complexity.exists_native_polyOptimalSearch hV_poly
  exact ⟨k, State, hfin, tm, D,
    fun a w hw => (hV_iff a w).mp (hsound a w hw),
    fun a => (hhalts a).trans (exists_congr fun w => hV_iff a w),
    fun {k' State'} _ M => (hopt M).imp fun C_M hM a T hhalt hW =>
      (hM a T hhalt ((hV_iff a _).mpr hW)).imp fun w ⟨hv, hrun⟩ => ⟨(hV_iff a w).mp hv, hrun⟩⟩

end NPRelation

/-! ### Polynomially optimal universal search for SAT -/

namespace SAT

open Cslib.Logic.PL

/-- **Uniform `K x K` dovetailing stage `K` for `SAT`**: runs the machines with indices `i < K`
for `K` steps each on `encCNF φ` and returns the first halted output accepted by `SAT.verifier`. -/
abbrev dovetailStage (φ : CNF ℕ) (K : ℕ) : Option (List Bool) :=
  Complexity.dovetailStage encCNF verifier φ K

private lemma exists_verifier_iff_mem {φ : CNF ℕ} :
    (∃ w, verifier (φ, w) = true) ↔ φ ∈ SAT :=
  ⟨fun ⟨w, hw⟩ => ⟨assignment φ w, hw⟩,
    fun hφ => let ⟨w, _, hw⟩ := (isVerifier φ).mp hφ; ⟨w, hw⟩⟩

/-- **Completeness and soundness of `SAT.dovetailStage`:** some stage succeeds on `φ` iff
`φ ∈ SAT`. -/
theorem exists_dovetailStage_eq_some_iff {φ : CNF ℕ} :
    (∃ K w, dovetailStage φ K = some w) ↔ φ ∈ SAT :=
  Complexity.exists_dovetailStage_eq_some_iff.trans exists_verifier_iff_mem

/-- **Stage-level `P = NP` characterization for `SAT`:** there is a polynomial `p` such that every
satisfiable formula `φ` is solved by stage `p (encCNF φ).length` if and only if `P = NP` for every
encoding. -/
theorem exists_poly_dovetailStage_iff :
    (∃ p : Polynomial ℕ, ∀ φ ∈ SAT, (dovetailStage φ (p.eval (encCNF φ).length)).isSome) ↔
      ∀ {β : Type} (e : β ↪ List Bool), P e = NP e := by
  rw [← SAT_mem_P_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine mem_P.mpr ⟨fun φ => (dovetailStage φ (p.eval (encCNF φ).length)).isSome,
      by polytime, fun φ => ?_⟩
    · refine ⟨hp φ, fun hs => ?_⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨assignment φ w, verifier_of_dovetailStage_eq_some hw⟩
  · intro hSAT
    obtain ⟨g, ⟨t, s, ht, -, k, State, hfin, tm, htm⟩, hg⟩ := exists_search hSAT
    obtain ⟨c, e, hle⟩ := polynomiallyBounded_iff_le.mp ht
    obtain ⟨i₀, hi₀⟩ := exists_index_dovetailStage_isSome (enc := encCNF) (V := verifier) tm
    refine ⟨Polynomial.C (i₀ + 1) + Polynomial.C c * (Polynomial.X + 1) ^ e, fun φ hφ => ?_⟩
    have hrun := (htm φ).runFrom_of_le le_rfl
    refine hi₀ φ (t (encCNF φ).length) _ hrun.1 (hrun.2.symm ▸ (hg φ).mpr hφ) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have ht' := hle (encCNF φ).length
    omega

/-- **Polynomially optimal native universal search machine for `SAT`** (inspired by [Levin1973]
and [Goldreich2008], Section 2.4). This theorem proves **polynomial** optimality
`C_M * (T + |encCNF φ| + 1) ^ D` and does **not** prove Levin's linear or quasilinear-in-`T`
optimality bound (owing to polynomial universal simulation in `Universal.universal`, the uniform
`K x K` schedule of `dovetailStage` with linear `K = 0, 1, 2, ...` progression, and the shared
verifier-dependent exponent `D`, as detailed in the module header).

There exists **one fixed** finite-state binary `MultiTapeTM` `tm` (independent of `P = NP` and of
any assumed `SAT` algorithm) and a universal exponent `D` such that:
1. **Soundness:** every output `w` it halts with on `encCNF φ` satisfies `SAT.verifier (φ, w)`.
2. **Exact halting domain:** `tm` halts on `encCNF φ` iff `φ ∈ SAT` (in particular, it diverges on
   every unsatisfiable formula).
3. **Polynomial optimality:** for every finite-state binary `MultiTapeTM` `M`, there is a constant
   `C_M` (depending only on `M`) such that whenever `M` finds a `SAT.verifier`-accepted assignment
   for `φ` within `T` steps, `tm` finds one within time and space `C_M * (T + |encCNF φ| + 1) ^ D`.
4. **Polynomial time on satisfiable formulas iff `P = NP`:** `tm` halts within polynomially many
   steps on all satisfiable formulas if and only if `P = NP` for every encoding. -/
theorem exists_native_polyOptimalSearch :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (D : ℕ),
      (∀ φ w, tm.Computes (encCNF φ) w → verifier (φ, w) = true) ∧
      (∀ φ, tm.Halts (encCNF φ) ↔ φ ∈ SAT) ∧
      (∀ {k' : ℕ} {State' : Type} [Finite State'] (M : MultiTapeTM k' Bool State'),
        ∃ C_M : ℕ, ∀ (φ : CNF ℕ) (T : ℕ),
          (M.runFrom (M.initCfg (encCNF φ)) T).Halted →
          verifier (φ, (M.runFrom (M.initCfg (encCNF φ)) T).output) = true →
          ∃ w, verifier (φ, w) = true ∧
            tm.ComputesInTimeAndSpace (encCNF φ) w
              (C_M * (T + (encCNF φ).length + 1) ^ D)
              (C_M * (T + (encCNF φ).length + 1) ^ D)) ∧
      ((∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
          ∀ φ ∈ SAT, (tm.runFrom (tm.initCfg (encCNF φ)) (t (encCNF φ).length)).Halted) ↔
        ∀ {β : Type} (e : β ↪ List Bool), P e = NP e) := by
  obtain ⟨k, State, hfin, tm, _, D, hsound, hhalts, _, hopt⟩ :=
    Complexity.exists_native_polyOptimalSearch computableInPolyTime_verifier
  have hhalts_sat : ∀ φ, tm.Halts (encCNF φ) ↔ φ ∈ SAT := fun φ =>
    (hhalts φ).trans exists_verifier_iff_mem
  refine ⟨k, State, hfin, tm, D, hsound, hhalts_sat, hopt, ?_⟩
  rw [← SAT_mem_P_iff]
  constructor
  · rintro ⟨t, ht, hbound⟩
    obtain ⟨c, e, hle⟩ := polynomiallyBounded_iff_le.mp ht
    have := Fintype.ofFinite State
    let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
    let d_tm : Desc := desc eS eBit tm
    let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ e
    let dec : CNF ℕ → Bool := fun φ => (runWord d_tm (encCNF φ) (p.eval (encCNF φ).length)).isSome
    refine mem_P.mpr ⟨dec, by polytime, fun φ => ?_⟩
    have hp_ge : t (encCNF φ).length ≤ p.eval (encCNF φ).length := by
      simpa [p] using hle (encCNF φ).length
    constructor
    · intro hφ
      simp [dec, d_tm, runWord_desc_of_halted eS tm (hbound φ hφ) hp_ge]
    · intro htrue
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp htrue
      rw [runWord_desc] at hw
      split_ifs at hw with hh
      exact (hhalts_sat φ).mp ⟨_, hh⟩
  · intro hSAT
    obtain ⟨g, ⟨t, s, ht, -, k', State', hfin', M, hM⟩, hg⟩ := exists_search hSAT
    obtain ⟨C_M, hoptM⟩ := hopt M
    refine ⟨fun n => C_M * (t n + n + 1) ^ D, by fun_prop, fun φ hφ => ?_⟩
    have hrunM := (hM φ).runFrom_of_le le_rfl
    obtain ⟨w, -, hrun⟩ := hoptM φ (t (encCNF φ).length) hrunM.1 (hrunM.2.symm ▸ (hg φ).mpr hφ)
    exact (hrun.runFrom_of_le le_rfl).1

end SAT

end Cslib.Complexity
