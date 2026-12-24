/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalVerifier
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Tactic.EncLen

/-!
# A machine that runs a described machine for `2 ^ |y|` steps

[Fortnow2026, Sections 5.2 and 5.3] take the tableau over a universal machine: the machine
described by `d` is run on `delimit y ++ v`, and the clock is a power of two given by the length of
`y`, so that the prefix of the tableau, and so the circuit that decodes it, has only `|y|` bits for
a clock of `2 ^ |y|` steps. `Cslib.Complexity.TwoQueries.exists_qMachine` is the machine for this
question (`Cslib.Complexity.Diagonal.lazyAccepts` with the clock
`Cslib.Complexity.TwoQueries.qClock`), for which the output is `[true]` after any number of steps
beyond the time bound.

## Main definitions

* `Cslib.Complexity.TwoQueries.qClock`: the clock `2 ^ |y|`.

## Main results

* `Cslib.Complexity.TwoQueries.exists_qMachine`: a deterministic machine that outputs `[true]`
  after the time bound exactly when the described machine accepts within its clock.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
  Cslib.Complexity.Diagonal Cslib.Circuits.Boolean.Tableau

/-- The clock of the question: `2 ^ |y|` steps for the input `delimit y ++ v`. -/
def qClock (y _v : List Bool) : ℕ := 2 ^ y.length

/-- **A machine for the question** whether the machine described by `d` accepts `delimit y ++ v`
within `2 ^ |y|` steps. The time is a polynomial in the lengths of `d`, `y` and `v` times
`4 ^ |y|`, and after any number of steps at least that, the output of the machine is `[true]`
exactly when the described machine accepts. -/
theorem exists_qMachine :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (D C : ℕ),
      ∀ (d y v : List Bool) (T : ℕ),
        C * (((d.length + 1) ^ D + y.length + v.length + 1) ^ 4 * (2 ^ y.length) ^ 2 + 1) ≤ T →
          (lazyAccepts qClock d y v = true ↔
            OutView.ofList (tm.runFrom (tm.initCfg (delimit d ++ (delimit y ++ v))) T).output =
              OutView.one true) := by
  have hclock := timeConstructible_two_pow.computableInO.comp
    ((ComputableInOWithOutput.snd encBits (encProd encBits encBits)).fst')
  obtain ⟨D, h⟩ := exists_computableInO_lazyAccepts qClock 1 hclock
    (fun y v => by
      have h1 : (encNat (qClock y v)).length = y.length + 1 := by
        simp only [qClock, encNat_apply]
        exact (Nat.size_eq_bits_len _).trans Nat.size_pow
      omega)
    (fun y v => Nat.one_le_two_pow)
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := h
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  refine ⟨k, State, inferInstance, inferInstance, tm, D, c, fun d y v T hT => ?_⟩
  have hrun := (htm (d, y, v)).runFrom_of_le (J := T) hT
  change lazyAccepts qClock d y v = true ↔ _
  have hout := hrun.2
  simp only [encProd_apply, encBits_apply] at hout
  rw [hout, OutView.ofList_eq_one_iff]
  simp [encBool_apply]

/-- **The question is the run of the described machine**: the machine described by `eDesc (desc ..)`
accepts `delimit y ++ v` within the clock exactly when the machine has halted with the output
`[true]` after that many steps. -/
theorem lazyAccepts_desc_iff {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) (β : List Bool → List Bool → ℕ) (y v : List Bool) :
    lazyAccepts β (eDesc (desc eS eBit tm)) y v = true ↔
      (tm.runFrom (tm.initCfg (delimit y ++ v)) (β y v)).Halted ∧
        (tm.runFrom (tm.initCfg (delimit y ++ v)) (β y v)).output = [true] := by
  rw [lazyAccepts, decodeDesc_eDesc, universal_desc]
  simp only [verdict, Cfg.Halted, Bool.not_not, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none]
  refine and_congr_right fun _ => ?_
  rw [show ([eBit true] : List ℕ) = [true].map eBit from rfl]
  exact (List.map_injective_iff.mpr eBit.injective).eq_iff

/-- **The tableau of the question** [Fortnow2026, Section 5.3]. For the prefix
`delimit d ++ (delimit y ++ vpre)`, a number `n` of inputs and a number `T` of steps beyond the time
of the machine, the tableau formula on labels is satisfiable exactly when some tail `π` of the
input makes the described machine accept within the clock `2 ^ |y|`. -/
theorem exists_qTableau :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (D C : ℕ),
      ∀ (d y vpre : List Bool) (n T : ℕ),
        (delimit d ++ (delimit y ++ vpre)).length ≤ n → n < 2 * T →
        C * (((d.length + 1) ^ D + y.length +
          (n - (delimit d).length - (delimit y).length) + 1) ^ 4 * (2 ^ y.length) ^ 2 + 1) ≤ T →
          ((succinctCNF tm (delimit d ++ (delimit y ++ vpre)) n T).Satisfiable ↔
            ∃ π : List Bool, vpre.length + π.length = n - (delimit d).length - (delimit y).length ∧
              lazyAccepts qClock d y (vpre ++ π) = true) := by
  obtain ⟨k, State, hF, hD, tm, D, C, hspec⟩ := exists_qMachine
  refine ⟨k, State, hF, hD, tm, D, C, fun d y vpre n T hx hn hT => ?_⟩
  rw [satisfiable_succinctCNF_iff tm hn hx]
  simp only [List.length_append, length_delimit] at hx hT ⊢
  have hass (π : List Bool) :
      delimit d ++ (delimit y ++ (vpre ++ π)) = delimit d ++ (delimit y ++ vpre) ++ π := by
    simp only [List.append_assoc]
  constructor
  · rintro ⟨y', hlen, ⟨π, rfl⟩, hout⟩
    simp only [List.length_append, length_delimit] at hlen
    have hm : vpre.length + π.length = n - (2 * d.length + 1) - (2 * y.length + 1) := by omega
    refine ⟨π, hm, (hspec d y (vpre ++ π) T ?_).mpr ?_⟩
    · rw [List.length_append, hm]
      exact hT
    · rw [hass]
      exact hout
  · rintro ⟨π, hlen, hacc⟩
    have hT' : C * (((d.length + 1) ^ D + y.length + (vpre ++ π).length + 1) ^ 4 *
        (2 ^ y.length) ^ 2 + 1) ≤ T := by
      rw [List.length_append, hlen]
      exact hT
    refine ⟨delimit d ++ (delimit y ++ vpre) ++ π, ?_, List.prefix_append _ _, ?_⟩
    · enc_len [length_delimit]
    · rw [← hass]
      exact (hspec d y (vpre ++ π) T hT').mp hacc

end Cslib.Complexity.TwoQueries
