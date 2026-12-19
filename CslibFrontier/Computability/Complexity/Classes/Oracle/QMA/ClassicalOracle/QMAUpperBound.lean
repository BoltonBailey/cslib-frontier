/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.OracleTask
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Uniform `QMA^A` Verifier for Spectral Forrelation (Theorem 5.10)

This module constructs an explicit polynomial-time uniform unitary-oracle quantum verifier family
that decides `spectralForrelationLanguage A` relative to the classical language oracle
`languageUnitaryOracle A` whenever `IsSpectralForrelationOracle A`, proving Theorem 5.10
(`thm:spectral_forrelation_qma_containment`) of [Bostanci, Haferkamp, Nirkhe, and
Zhandry][BostanciHaferkampNirkheZhandry2026].

## Architecture

1. **Single-copy 2-query Spectral Forrelation test:** on `2 * n + 4` qubits (output wire `0`,
   witness wires `n, …, 2 * n - 1`, selector `2 * n`, query-framing delimiter `2 * n + 1`, and
   oracle answer qubits `2 * n + 2` and `2 * n + 3`), sets the delimiter, queries `S_n` into
   `2 * n + 2`, applies `H^{⊗ n}` via `hadamardCodes n n`, flips the selector, queries `U_n` into
   `2 * n + 3`, and computes `ansS ∧ ansU` into wire `0`. On any `n`-qubit quantum witness `ψ`, its
   exact acceptance probability is `‖Π_{U_n} H^{⊗ n} Π_{S_n} ψ‖^2`.
2. **Constant-copy parallel threshold amplification (`K = 6000`, threshold `T = 3479`):** for
   `n ≥ 1`, checks `x = 1^n` via `GateCode.checkAllTrueCodes`, moves `6000` witness blocks into
   disjoint copy registers via `QMAAmplify.moveInCodes`/`moveOutCodes`, runs `6000` parallel shifted
   copies of the single-copy test, counts accepting copies above threshold `3479` (`≥ 3480`) via
   `Counter.codes`, ANDs the threshold flag with `x.all id`, and swaps into output wire `0`.
   * **Completeness (`≥ 2 / 3`):** on `ψ^{⊗ 6000}` for a unit witness `ψ` with
     `‖Π_U H^{⊗ n} Π_S ψ‖^2 ≥ 59 / 100`, an exponential-moment bound at `t = 26 / 25` bounds the
     failure probability by `(49 / 50)^60 ≤ 1 / 3`.
   * **Soundness (`≤ 1 / 3`):** on non-unary inputs acceptance is `0`; on `1^n` with
     `IsAtMostForrelated (57 / 100)`, `sum_pow_card_filter_mul_norm_tensorPowerApply_le` at
     `t = 26 / 25` bounds acceptance of any unit witness by `(49 / 50)^60 ≤ 1 / 3`.

## Main results

* `Cslib.Complexity.spectralForrelationLanguage_mem_QMAWithUnitaryOracle`:
  `IsSpectralForrelationOracle A →`
  `spectralForrelationLanguage A ∈ QMAWithUnitaryOracle (languageUnitaryOracle A) encBits`
  ([BostanciHaferkampNirkheZhandry2026], Theorem 5.10).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 5.4
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Matrix Cslib.BitString Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators

/-! ### Wire-shifting for `UnitaryOracleCircuit` -/

section ShiftOracleCircuit

/-- Shift every wire index in a `UnitaryOracleQueryCode` by `o`. -/
private def shiftQueryCode (o : ℕ) (q : UnitaryOracleQueryCode) : UnitaryOracleQueryCode :=
  ⟨q.inv, q.ctrl.map (· + o), q.wires.map (· + o)⟩

/-- Shift every wire index in a `UnitaryOracleGateCode` by `o`. -/
private def shiftOracleGateCode (o : ℕ) : UnitaryOracleGateCode → UnitaryOracleGateCode
  | .gate ⟨inv, g⟩ => .gate ⟨inv, g.shift o⟩
  | .query q => .query (shiftQueryCode o q)

private theorem wellFormed_shiftQueryCode {m N o : ℕ} (hfit : o + m ≤ N)
    {q : UnitaryOracleQueryCode} (hq : q.WellFormed m) :
    (shiftQueryCode o q).WellFormed N := by
  refine ⟨?_, ?_, ?_⟩
  · exact hq.1.map fun _ _ h => by omega
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have := hq.2.1 u hu
    omega
  · intro c hc
    cases hctrl : q.ctrl with
    | none => simp [shiftQueryCode, hctrl] at hc
    | some c₀ =>
      simp only [shiftQueryCode, hctrl, Option.map_some, Option.some.injEq] at hc
      subst hc
      obtain ⟨hc₀, hnot⟩ := hq.2.2 c₀ hctrl
      refine ⟨by omega, fun hmem => ?_⟩
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
      have : u = c₀ := by omega
      exact hnot (this ▸ hu)

private theorem wellFormed_shiftOracleGateCode {m N o : ℕ} (hfit : o + m ≤ N)
    {g : UnitaryOracleGateCode} (hg : g.WellFormed m)
    (hnoPhase : ∀ c, g = .gate c → c.isPhase = false) :
    (shiftOracleGateCode o g).WellFormed N := by
  cases g with
  | gate c =>
    rcases c with ⟨isP, gc⟩
    have hp : isP = false := hnoPhase ⟨isP, gc⟩ rfl
    subst hp
    exact GateCode.WellFormed.shift hfit hg
  | query q => exact wellFormed_shiftQueryCode hfit hg

private theorem toCircuit_map_shiftOracleGateCode {m N o : ℕ} (hfit : o + m ≤ N) (U : UnitaryOracle)
    (codes : UnitaryOracleCircuit)
    (hwf : ∀ g ∈ codes, g.WellFormed m)
    (hnoPhase : ∀ g ∈ codes, ∀ c, g = .gate c → c.isPhase = false)
    (hnoCtrl : ∀ g ∈ codes, ∀ q, g = .query q → q.ctrl = none) :
    UnitaryOracleCircuit.toCircuit N U (codes.map (shiftOracleGateCode o)) =
      Circuit.mapWires (blockEmb o hfit) (UnitaryOracleCircuit.toCircuit m U codes) := by
  induction codes with
  | nil => rfl
  | cons g gs ih =>
    have hg := hwf g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed m := fun g' h => hwf g' (List.mem_cons_of_mem _ h)
    have hgsP : ∀ g' ∈ gs, ∀ c, g' = .gate c → c.isPhase = false :=
      fun g' h => hnoPhase g' (List.mem_cons_of_mem _ h)
    have hgsC : ∀ g' ∈ gs, ∀ q, g' = .query q → q.ctrl = none :=
      fun g' h => hnoCtrl g' (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, UnitaryOracleCircuit.toCircuit, List.filterMap_cons]
    cases g with
    | gate c =>
      rcases c with ⟨isP, gc⟩
      have hp : isP = false := hnoPhase _ (List.mem_cons_self ..) _ rfl
      subst hp
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hg)
      have hsh := GateCode.toPlacedGate?_shift hfit hg
      rw [hpg, Option.map_some] at hsh
      simp only [shiftOracleGateCode, UnitaryOracleGateCode.toPlacedGate?,
        PhaseGateCode.toPlacedGate?, hpg, hsh, Circuit.mapWires, List.map_cons]
      exact congrArg (List.cons _) (ih hgs hgsP hgsC)
    | query q =>
      have hq : q.WellFormed m := hg
      have hqN : (shiftQueryCode o q).WellFormed N := wellFormed_shiftQueryCode hfit hq
      have hctrl : q.ctrl = none := hnoCtrl _ (List.mem_cons_self ..) q rfl
      simp only [shiftOracleGateCode, UnitaryOracleGateCode.toPlacedGate?, hq, hqN, ↓reduceDIte,
        Circuit.mapWires, List.map_cons]
      refine congrArg₂ List.cons ?_ (ih hgs hgsP hgsC)
      rcases q with ⟨inv, ctrl, wires⟩
      dsimp only at hctrl
      subst hctrl
      simp only [shiftQueryCode, Option.map_none, UnitaryOracleQueryCode.toPlacedGate,
        PlacedGate.mapWires]
      have hpg : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (e₁ : Fin k₁ ↪ Fin N) (e₂ : Fin k₂ ↪ Fin N),
          (∀ i : Fin k₁, e₁ i = e₂ (i.cast hk)) →
          PlacedGate.mk k₁ (cond inv (U k₁)⁻¹ (U k₁)) e₁ =
            PlacedGate.mk k₂ (cond inv (U k₂)⁻¹ (U k₂)) e₂ := by
        rintro k _ rfl e₁ e₂ he
        congr 1
        ext i
        exact congrArg Fin.val (he i)
      exact hpg (List.length_map _) _ _ fun i => by
        ext
        simp [UnitaryOracleQueryCode.targetEmb, blockEmb, Nat.add_comm]

end ShiftOracleCircuit

/-! ### Single-copy 2-query Spectral Forrelation circuit -/

section SingleCopy

/-- Width of a single Spectral Forrelation verifier copy on `n`-qubit witnesses: wire `0` is the
output, `n, …, 2 * n - 1` hold the witness, `2 * n` is the `S`/`U` selector, `2 * n + 1` is the
delimiter bit, `2 * n + 2` receives `S_n(x)`, and `2 * n + 3` receives `U_n(y)`. -/
private abbrev copyWidth (n : ℕ) : ℕ := 2 * n + 4

/-- Query wire list for the `S_n` oracle call inside one copy. -/
private def queryWiresS (n : ℕ) : List ℕ :=
  (2 * n) :: ((List.range n).map (· + n)) ++ [2 * n + 1, 2 * n + 2]

/-- Query wire list for the `U_n` oracle call inside one copy. -/
private def queryWiresU (n : ℕ) : List ℕ :=
  (2 * n) :: ((List.range n).map (· + n)) ++ [2 * n + 1, 2 * n + 3]

/-- Single-copy 2-query Spectral Forrelation circuit on `copyWidth n = 2 * n + 4` qubits. -/
private def singleForrelationCircuit (n : ℕ) : UnitaryOracleCircuit :=
  [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + 1, []⟩⟩,
    UnitaryOracleGateCode.query ⟨false, none, queryWiresS n⟩] ++
  ((hadamardCodes n n).map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
  [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n, []⟩⟩,
    UnitaryOracleGateCode.query ⟨false, none, queryWiresU n⟩,
    UnitaryOracleGateCode.gate ⟨false, ⟨false, 0, [2 * n + 2, 2 * n + 3]⟩⟩]

/-- Direct shifted copy of `singleForrelationCircuit n` at offset `o`, matching
`(singleForrelationCircuit n).map (shiftOracleGateCode o)` while remaining directly
`fun_prop`-friendly. -/
private def shiftedSingleForrelationCircuit (o n : ℕ) : UnitaryOracleCircuit :=
  [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + 1 + o, []⟩⟩,
    UnitaryOracleGateCode.query ⟨false, none, (queryWiresS n).map (· + o)⟩] ++
  ((hadamardCodes (n + o) n).map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
  [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + o, []⟩⟩,
    UnitaryOracleGateCode.query ⟨false, none, (queryWiresU n).map (· + o)⟩,
    UnitaryOracleGateCode.gate ⟨false, ⟨false, 0 + o, [2 * n + 2 + o, 2 * n + 3 + o]⟩⟩]

private theorem shiftedSingleForrelationCircuit_eq_map (o n : ℕ) :
    shiftedSingleForrelationCircuit o n =
      (singleForrelationCircuit n).map (shiftOracleGateCode o) := by
  unfold shiftedSingleForrelationCircuit singleForrelationCircuit
  simp only [List.map_append, List.map_cons, List.map_nil, shiftOracleGateCode, shiftQueryCode,
    Option.map_none, GateCode.shift, GateCode.relabel, List.map_map]
  congr 2
  unfold hadamardCodes
  simp only [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, shiftOracleGateCode, GateCode.shift, GateCode.relabel,
    List.map_nil]
  congr 3
  omega

/-- Well-formedness of the `S_n` and `U_n` query wire lists inside a single copy of width
`copyWidth n`. -/
private theorem wellFormed_queryWires (n resp : ℕ) (hresp : resp = 2 * n + 2 ∨ resp = 2 * n + 3) :
    (UnitaryOracleQueryCode.mk false none
      ((2 * n) :: ((List.range n).map (· + n)) ++ [2 * n + 1, resp])).WellFormed (copyWidth n) := by
  dsimp only [copyWidth]
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp h1
        rw [List.mem_range] at hi
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        omega
    · rw [List.nodup_append]
      refine ⟨List.nodup_range.map (fun _ _ h => by omega), by simp; omega, ?_⟩
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · rcases List.mem_append.mp hw with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        rw [List.mem_range] at hi
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        omega

private theorem wellFormed_singleForrelationCircuit (n : ℕ) :
    ∀ g ∈ singleForrelationCircuit n, g.WellFormed (copyWidth n) := by
  intro g hg
  unfold singleForrelationCircuit at hg
  rcases List.mem_append.mp hg with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
      rcases h1a with rfl | rfl
      · refine ⟨by simp, by simp, fun q hq => ?_⟩
        simp only [List.mem_singleton] at hq
        dsimp only [copyWidth]; omega
      · exact wellFormed_queryWires n (2 * n + 2) (Or.inl rfl)
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h1b
      exact wellFormed_hadamardCodes (by dsimp only [copyWidth]; omega) gc hgc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl
    · refine ⟨by simp, by simp, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      dsimp only [copyWidth]; omega
    · exact wellFormed_queryWires n (2 * n + 3) (Or.inr rfl)
    · refine ⟨by simp, by simp, fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      dsimp only [copyWidth]; omega

private theorem singleForrelationCircuit_noPhase (n : ℕ) :
    ∀ g ∈ singleForrelationCircuit n, ∀ c, g = .gate c → c.isPhase = false := by
  intro g hg c hgc
  unfold singleForrelationCircuit at hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl) <;> cases hgc <;> rfl

private theorem singleForrelationCircuit_noCtrl (n : ℕ) :
    ∀ g ∈ singleForrelationCircuit n, ∀ q, g = .query q → q.ctrl = none := by
  intro g hg q hgq
  unfold singleForrelationCircuit at hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl) <;> cases hgq <;> rfl

/-- Exact action of one `languageUnitaryOracle A` query on wires `queryWiresS n` or `queryWiresU n`
when the delimiter wire `2 * n + 1` is `true`. -/
private theorem eval_singleQuery_ket (A : Set (List Bool)) (n resp : ℕ)
    (hresp : resp = 2 * n + 2 ∨ resp = 2 * n + 3)
    (z : Fin (copyWidth n) → Bool)
    (hdelim : z ⟨2 * n + 1, by dsimp only [copyWidth]; omega⟩ = true) :
    let q : UnitaryOracleQueryCode :=
      ⟨false, none, (2 * n) :: ((List.range n).map (· + n)) ++ [2 * n + 1, resp]⟩
    let hwf : q.WellFormed (copyWidth n) := wellFormed_queryWires n resp hresp
    let x : BitString n := z ∘ blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n)
    let ans : Bool :=
      if z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ then oracleU A n x else oracleS A n x
    (q.toPlacedGate (languageUnitaryOracle A) hwf).eval (ket z) =
      ket (Function.update z ⟨resp, by dsimp only [copyWidth]; omega⟩
        (z ⟨resp, by dsimp only [copyWidth]; omega⟩ ^^ ans)) := by
  intro q hwf x ans
  have hcw : copyWidth n = 2 * n + 4 := rfl
  dsimp only [q]
  simp only [UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, languageUnitaryOracle_apply]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  set emb := q.targetEmb hwf
  have hlen : q.wires.length = n + 3 := by
    simp [q, List.length_append, List.length_map, List.length_range]
  have hval (i : Fin q.wires.length) :
      (emb i).val =
        if i.val = 0 then 2 * n
        else if i.val ≤ n then (i.val - 1) + n
        else if i.val = n + 1 then 2 * n + 1
        else resp := by
    change q.wires[i.val] = _
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [q, hi0]
    · rw [ite_eq_right (by omega : i.val ≠ 0)]
      have hget : q.wires[i.val] =
          (((List.range n).map (· + n)) ++ [2 * n + 1, resp])[i.val - 1]'(by
            simp [List.length_append, List.length_map, List.length_range]; omega) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0)
        simp [q, hk]
      rw [hget]
      by_cases hle : i.val ≤ n
      · rw [ite_eq_left hle, List.getElem_append_left (by simp; omega)]
        simp
      · rw [ite_eq_right hle, List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        by_cases heq : i.val = n + 1
        · rw [ite_eq_left heq]
          have h0 : ∀ (m : ℕ) (hm : m < 2), m = 0 → [2 * n + 1, resp][m] = 2 * n + 1 := by
            rintro _ _ rfl; rfl
          exact h0 _ _ (by omega)
        · rw [ite_eq_right heq]
          have h1 : ∀ (m : ℕ) (hm : m < 2), m = 1 → [2 * n + 1, resp][m] = resp := by
            rintro _ _ rfl; rfl
          exact h1 _ _ (by omega)
  have hperm : ∀ (k : ℕ) (hk : k = n + 3) (e : Fin k ↪ Fin (copyWidth n))
      (he : ∀ i : Fin k, (e i).val =
        if i.val = 0 then 2 * n
        else if i.val ≤ n then (i.val - 1) + n
        else if i.val = n + 1 then 2 * n + 1
        else resp),
      (splitEquiv e).symm (languageUnitaryPerm A k (z ∘ e), (splitEquiv e z).2) =
        Function.update z ⟨resp, by dsimp only [copyWidth]; omega⟩
          (z ⟨resp, by dsimp only [copyWidth]; omega⟩ ^^ ans) := by
    intro k hk e he
    subst hk
    have hlast : e (Fin.last (n + 2)) = ⟨resp, by dsimp only [copyWidth]; omega⟩ :=
      Fin.ext (by rw [he]; simp [Fin.val_last])
    have hlist : List.ofFn (Fin.init (z ∘ e)) =
        (z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ :: List.ofFn x) ++
          true :: List.replicate 0 false := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [List.getElem_ofFn]
      simp only [Fin.init, Function.comp_apply, List.replicate_zero, List.cons_append]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp only [List.getElem_cons_zero]
        exact congrArg z (Fin.ext (by rw [he]; simp))
      · by_cases hle : i ≤ n
        · have h1 : (z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ :: (List.ofFn x ++ [true]))[i] =
              (List.ofFn x ++ [true])[i - 1]'(by simp; omega) := by
            cases i with | zero => omega | succ k => rfl
          rw [h1, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          simp only [x, Function.comp_apply]
          exact congrArg z (Fin.ext (by
            rw [he]; simp only [Fin.val_castSucc, blockEmb_apply_val, Nat.ne_of_gt hipos,
              ↓reduceIte, hle]))
        · have hi_eq : i = n + 1 := by simp at hi1; omega
          subst hi_eq
          have h1 : (z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ ::
              (List.ofFn x ++ [true]))[n + 1] = true := by
            change (List.ofFn x ++ [true])[n]'(by simp) = true
            rw [List.getElem_append_right (by simp)]; simp
          rw [h1, ← hdelim]
          exact congrArg z (Fin.ext (by rw [he]; simp))
    have hbit : languageOracleBit A (Fin.init (z ∘ e)) = ans := by
      have hdec := decodeQueryWord_append_true_replicate
        (z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ :: List.ofFn x) 0
      rw [← hlist] at hdec
      rw [languageOracleBit_eq_of_decodeQueryWord hdec]
      dsimp only [ans]
      cases z ⟨2 * n, by dsimp only [copyWidth]; omega⟩ <;> simp [oracleS, oracleU]
    have hp : languageUnitaryPerm A (n + 3) (z ∘ e) =
        Function.update (z ∘ e) (Fin.last (n + 2))
          (z ⟨resp, by dsimp only [copyWidth]; omega⟩ ^^ ans) := by
      simp only [languageUnitaryPerm, Equiv.coe_fn_mk, hbit, Function.comp_apply, hlast]
    rw [hp, splitEquiv_symm_update, hlast]
  exact hperm _ hlen emb hval

/-- Output computational basis state of a single copy after processing witness string `x` (yielding
`bS = S_n x`) and Hadamard-transformed string `y` (yielding `bU = U_n y`). -/
private def singleOutBasis (n : ℕ) (bS bU : Bool) (y : BitString n) : Fin (copyWidth n) → Bool :=
  fun i =>
    if i.val = 0 then bS && bU
    else if h : n ≤ i.val ∧ i.val < 2 * n then y ⟨i.val - n, by omega⟩
    else if i.val = 2 * n then true
    else if i.val = 2 * n + 1 then true
    else if i.val = 2 * n + 2 then bS
    else if i.val = 2 * n + 3 then bU
    else false

private theorem singleOutBasis_injective (n : ℕ) (bS bU : Bool) :
    Function.Injective (singleOutBasis n bS bU) := by
  intro y₁ y₂ h
  funext i
  have hi := congrFun h ⟨n + i.val, by dsimp only [copyWidth]; omega⟩
  have h1 : n + i.val ≠ 0 := by omega
  have h2 : n ≤ n + i.val ∧ n + i.val < 2 * n := ⟨by omega, by omega⟩
  simp only [singleOutBasis, h1, ↓reduceIte, h2] at hi
  simpa [Nat.add_sub_cancel_left] using hi

/-- Helper: applying a single `NOT` gate on wire `t` flips coordinate `t`. -/
private theorem eval_notGate_ket {W : ℕ} (U : UnitaryOracle) (t : ℕ) (ht : t < W)
    (z : Fin W → Bool) :
    (UnitaryOracleCircuit.toCircuit W U
        [UnitaryOracleGateCode.gate ⟨false, ⟨false, t, []⟩⟩]).eval (ket z) =
      ket (Function.update z ⟨t, ht⟩ (!z ⟨t, ht⟩)) := by
  have hcl : GateCode.IsClassical W [⟨false, t, []⟩] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, fun q hq => by simp at hq; omega⟩
  have hmap : [UnitaryOracleGateCode.gate ⟨false, ⟨false, t, []⟩⟩] =
      ([⟨false, t, []⟩].map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) := rfl
  rw [hmap, UnitaryOracleCircuit.toCircuit_map_gateCode, Circuit.eval_ofCodes_ket hcl]
  congr 1
  funext i
  rw [← readBit_of_lt (GateCode.classicalRun [⟨false, t, []⟩] z) i.isLt,
    GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
  simp only [List.all_nil, Bool.and_true]
  by_cases hi : i = ⟨t, ht⟩
  · subst hi; simp [ht, readBit_of_lt z ht]
  · have hne : (i : ℕ) ≠ t := Fin.val_ne_of_ne hi
    simp [Function.update_of_ne hi, hne, readBit_of_lt z i.isLt]

/-- Second half of `singleForrelationCircuit n`: flipping `sel`, querying `U_n`, and computing
`out := ansS && ansU`. -/
private theorem eval_singleForrelation_suffix (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (bS : Bool) (y : BitString n) :
    let emb : Fin n ↪ Fin (copyWidth n) := blockEmb n (by dsimp only [copyWidth]; omega)
    let z0 : Fin (copyWidth n) → Bool :=
      Function.update
        (Function.update (glue emb y (fun _ => false))
          ⟨2 * n + 1, by dsimp only [copyWidth]; omega⟩ true)
        ⟨2 * n + 2, by dsimp only [copyWidth]; omega⟩ bS
    (UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
        [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n, []⟩⟩,
          UnitaryOracleGateCode.query ⟨false, none, queryWiresU n⟩,
          UnitaryOracleGateCode.gate ⟨false, ⟨false, 0, [2 * n + 2, 2 * n + 3]⟩⟩]).eval (ket z0) =
      ket (singleOutBasis n bS (oracleU A n y) y) := by
  intro emb z0
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hsplit :
      [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n, []⟩⟩,
        UnitaryOracleGateCode.query ⟨false, none, queryWiresU n⟩,
        UnitaryOracleGateCode.gate ⟨false, ⟨false, 0, [2 * n + 2, 2 * n + 3]⟩⟩] =
      [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n, []⟩⟩] ++
        [UnitaryOracleGateCode.query ⟨false, none, queryWiresU n⟩] ++
        ([⟨false, 0, [2 * n + 2, 2 * n + 3]⟩].map
          fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) := rfl
  have htof_cl : GateCode.IsClassical (copyWidth n) [⟨false, 0, [2 * n + 2, 2 * n + 3]⟩] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega⟩
  rw [hsplit, UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append,
    eval_notGate_ket (languageUnitaryOracle A) (2 * n) (by omega)]
  have hz0_sel : z0 ⟨2 * n, by omega⟩ = false := by
    simp only [z0, Function.update_apply, Fin.ext_iff, emb, glue_blockEmb_apply]
    split_ifs <;> first | rfl | omega
  rw [hz0_sel, Bool.not_false]
  set z3 := Function.update z0 ⟨2 * n, by omega⟩ true
  have hwfU : (UnitaryOracleQueryCode.mk false none (queryWiresU n)).WellFormed (copyWidth n) :=
    wellFormed_queryWires n (2 * n + 3) (Or.inr rfl)
  have hz3_delim : z3 ⟨2 * n + 1, by omega⟩ = true := by
    simp only [z3, z0, Function.update_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  have hz3_sel : z3 ⟨2 * n, by omega⟩ = true := by
    simp only [z3, Function.update_self]
  have hqU := eval_singleQuery_ket A n (2 * n + 3) (Or.inr rfl) z3 hz3_delim
  have hz3_y : z3 ∘ blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n) = y := by
    funext i
    have hi : i.val < n := i.isLt
    have h1 : emb i ≠ ⟨2 * n, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    have h2 : emb i ≠ ⟨2 * n + 2, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    have h3 : emb i ≠ ⟨2 * n + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    change z3 (emb i) = y i
    dsimp only [z3, z0]
    update_simp
    exact glue_apply_emb emb y (fun _ => false) i
  have hz3_ansU : z3 ⟨2 * n + 3, by omega⟩ = false := by
    simp only [z3, z0, Function.update_apply, Fin.ext_iff, emb, glue_blockEmb_apply]
    split_ifs <;> first | rfl | omega
  have hqU' : (UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
      [UnitaryOracleGateCode.query ⟨false, none, queryWiresU n⟩]).eval (ket z3) =
      ket (Function.update z3 ⟨2 * n + 3, by omega⟩ (oracleU A n y)) := by
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, hwfU, ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
    dsimp only [queryWiresU]
    simpa only [hz3_y, hz3_sel, ↓reduceIte, hz3_ansU, Bool.false_xor] using hqU
  rw [hqU', UnitaryOracleCircuit.toCircuit_map_gateCode, Circuit.eval_ofCodes_ket htof_cl]
  congr 1
  set z4 := Function.update z3 ⟨2 * n + 3, by omega⟩ (oracleU A n y)
  funext i
  rw [← readBit_of_lt (GateCode.classicalRun [⟨false, 0, [2 * n + 2, 2 * n + 3]⟩] z4) i.isLt,
    GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
  simp only [List.all_cons, List.all_nil, Bool.and_true, singleOutBasis]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have hz4_0 : z4 ⟨0, by omega⟩ = false := by
      dsimp only [z4, z3, z0]
      update_simp
      exact glue_of_not emb y (fun _ => false) fun j hj => by
        have := congrArg Fin.val hj; simp [emb, blockEmb_apply_val] at this; omega
    have hz4_S : z4 ⟨2 * n + 2, by omega⟩ = bS := by
      simp only [z4, z3, z0, Function.update_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    have hz4_U : z4 ⟨2 * n + 3, by omega⟩ = oracleU A n y := Function.update_self ..
    simp only [↓reduceIte, show 0 < copyWidth n by omega, true_and, decide_true, Bool.true_and,
      readBit_of_lt z4 (by omega : 0 < copyWidth n),
      readBit_of_lt z4 (by omega : 2 * n + 2 < copyWidth n),
      readBit_of_lt z4 (by omega : 2 * n + 3 < copyWidth n), hz4_0, hz4_S, hz4_U, Bool.false_xor]
  · simp only [hi0, ↓reduceIte, false_and, decide_false, Bool.false_and, Bool.xor_false,
      readBit_of_lt z4 i.isLt, z4, z3, z0, Function.update_apply, Fin.ext_iff, emb,
      glue_blockEmb_apply]
    split_ifs <;> first | rfl | omega

/-- First stage of `singleForrelationCircuit n`: sets the query delimiter wire `2 * n + 1` and
queries `S_n(x)` into wire `2 * n + 2`. -/
private theorem eval_singleForrelation_prefix (A : Set (List Bool)) (n : ℕ) (x : BitString n) :
    let emb : Fin n ↪ Fin (copyWidth n) := blockEmb n (by dsimp only [copyWidth]; omega)
    let z0 : Fin (copyWidth n) → Bool := glue emb x (fun _ => false)
    (UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
        [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + 1, []⟩⟩,
          UnitaryOracleGateCode.query ⟨false, none, queryWiresS n⟩]).eval (ket z0) =
      ket (Function.update
        (Function.update z0 ⟨2 * n + 1, by dsimp only [copyWidth]; omega⟩ true)
        ⟨2 * n + 2, by dsimp only [copyWidth]; omega⟩ (oracleS A n x)) := by
  intro emb z0
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hpref :
      [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + 1, []⟩⟩,
        UnitaryOracleGateCode.query ⟨false, none, queryWiresS n⟩] =
      [UnitaryOracleGateCode.gate ⟨false, ⟨false, 2 * n + 1, []⟩⟩] ++
        [UnitaryOracleGateCode.query ⟨false, none, queryWiresS n⟩] := rfl
  rw [hpref, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    eval_notGate_ket (languageUnitaryOracle A) (2 * n + 1) (by omega)]
  have hz0_delim : z0 ⟨2 * n + 1, by omega⟩ = false :=
    glue_of_not emb x (fun _ => false) fun j hj => by
      have := congrArg Fin.val hj; simp [emb, blockEmb_apply_val] at this; omega
  rw [hz0_delim, Bool.not_false]
  set z1 := Function.update z0 ⟨2 * n + 1, by omega⟩ true
  have hwfS : (UnitaryOracleQueryCode.mk false none (queryWiresS n)).WellFormed (copyWidth n) :=
    wellFormed_queryWires n (2 * n + 2) (Or.inl rfl)
  have hqS := eval_singleQuery_ket A n (2 * n + 2) (Or.inl rfl) z1 (by simp [z1])
  have hz1_x : z1 ∘ blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n) = x := by
    funext i
    have hi : i.val < n := i.isLt
    have h1 : emb i ≠ ⟨2 * n + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    change z1 (emb i) = x i
    simp only [z1, z0, Function.update_of_ne h1, glue_apply_emb]
  have hz1_sel : z1 ⟨2 * n, by omega⟩ = false := by
    have h1 : (⟨2 * n, by omega⟩ : Fin (copyWidth n)) ≠ ⟨2 * n + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [show z1 ⟨2 * n, by omega⟩ = z0 ⟨2 * n, by omega⟩ from Function.update_of_ne h1 _ _]
    exact glue_of_not emb x (fun _ => false) fun j hj => by
      have := congrArg Fin.val hj; simp [emb, blockEmb_apply_val] at this; omega
  have hz1_ans : z1 ⟨2 * n + 2, by omega⟩ = false := by
    have h1 : (⟨2 * n + 2, by omega⟩ : Fin (copyWidth n)) ≠ ⟨2 * n + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [show z1 ⟨2 * n + 2, by omega⟩ = z0 ⟨2 * n + 2, by omega⟩ from Function.update_of_ne h1 _ _]
    exact glue_of_not emb x (fun _ => false) fun j hj => by
      have := congrArg Fin.val hj; simp [emb, blockEmb_apply_val] at this; omega
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    UnitaryOracleGateCode.toPlacedGate?, hwfS, ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
  dsimp only [queryWiresS]
  simpa only [hz1_x, hz1_sel, hz1_ans, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] using hqS

/-- Exact statevector of `singleForrelationCircuit n` on a computational-basis witness `|x⟩`
for `n ≥ 1`. -/
private theorem eval_singleForrelationCircuit_ket (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (x : BitString n) :
    (UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
        (singleForrelationCircuit n)).eval
      (ket (glue (blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n))
        x (fun _ => false))) =
      ∑ y : BitString n, hadamardN n x y •
        ket (singleOutBasis n (oracleS A n x) (oracleU A n y) y) := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  set emb : Fin n ↪ Fin (copyWidth n) := blockEmb n (by omega)
  set z0 : Fin (copyWidth n) → Bool := glue emb x (fun _ => false)
  unfold singleForrelationCircuit
  rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append, eval_singleForrelation_prefix A n x,
    UnitaryOracleCircuit.toCircuit_map_gateCode, eval_hadamardCodes_ket_signVal (by omega)]
  set z1 := Function.update z0 ⟨2 * n + 1, by omega⟩ true
  set z2 := Function.update z1 ⟨2 * n + 2, by omega⟩ (oracleS A n x)
  have hz2_x : z2 ∘ emb = x := by
    funext i
    have hi : i.val < n := i.isLt
    have h1 : emb i ≠ ⟨2 * n + 2, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    have h2 : emb i ≠ ⟨2 * n + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
    change z2 (emb i) = x i
    simp only [z2, z1, z0, Function.update_of_ne h1, Function.update_of_ne h2, glue_apply_emb]
  have hsq : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hHcoeff (y : BitString n) :
      ((signVal ((z2 ∘ emb) ⬝ᵥ y) : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
        hadamardN n x y := by
    rw [hz2_x, hadamardN_apply, hsq n]
    push_cast
    ring
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, hHcoeff y]
  refine congrArg (hadamardN n x y • ·) ?_
  have hglue_eq : glue emb y z2 =
      Function.update (Function.update (glue emb y (fun _ => false)) ⟨2 * n + 1, by omega⟩ true)
        ⟨2 * n + 2, by omega⟩ (oracleS A n x) := by
    funext i
    by_cases hmem : ∃ j : Fin n, emb j = i
    · obtain ⟨j, rfl⟩ := hmem
      have hj : j.val < n := j.isLt
      have h1 : emb j ≠ ⟨2 * n + 2, by omega⟩ :=
        Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
      have h2 : emb j ≠ ⟨2 * n + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by simp [emb, blockEmb_apply_val]; omega)
      simp only [Function.update_of_ne h1, Function.update_of_ne h2, glue_apply_emb]
    · push Not at hmem
      rw [glue_of_not emb y z2 hmem]
      by_cases h2 : i = ⟨2 * n + 2, by omega⟩
      · subst h2; simp [z2]
      · by_cases h1 : i = ⟨2 * n + 1, by omega⟩
        · subst h1; simp [z2, z1, h2]
        · simp only [z2, z1, z0, Function.update_of_ne h2, Function.update_of_ne h1,
            glue_of_not emb _ (fun _ => false) hmem]
  rw [hglue_eq]
  exact eval_singleForrelation_suffix A hn (oracleS A n x) y

/-- Single-copy output amplitude matrix `A u x = ⟨u | C_1 | 0, x, 0⟩`. -/
private noncomputable def singleAmp (A : Set (List Bool)) (n : ℕ)
    (u : Fin (copyWidth n) → Bool) (x : BitString n) : ℂ :=
  ((UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
      (singleForrelationCircuit n)).eval
    (ket (glue (blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n))
      x (fun _ => false)))).ofLp u

private theorem singleAmp_mul_sum_eq (A : Set (List Bool)) (n : ℕ) (φ : BitString n → ℂ)
    (u : Fin (copyWidth n) → Bool) :
    ∑ x : BitString n, singleAmp A n u x * φ x =
      ((UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
          (singleForrelationCircuit n)).eval
        (embedState (blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n))
          (fun _ => false) (WithLp.toLp 2 φ : Qubits n))).ofLp u := by
  rw [embedState_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, mul_comm]
  rfl

private theorem singleAmp_isometry (A : Set (List Bool)) (n : ℕ) (φ : BitString n → ℂ) :
    ∑ u : Fin (copyWidth n) → Bool, ‖∑ x : BitString n, singleAmp A n u x * φ x‖ ^ 2 =
      ∑ x : BitString n, ‖φ x‖ ^ 2 := by
  simp_rw [singleAmp_mul_sum_eq]
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
    EuclideanSpace.norm_sq_eq]

private theorem singleAmp_sum_expand (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (φ : BitString n → ℂ) (u : Fin (copyWidth n) → Bool) :
    ∑ x : BitString n, singleAmp A n u x * φ x =
      ∑ y : BitString n, ∑ x : BitString n,
        if u = singleOutBasis n (oracleS A n x) (oracleU A n y) y then
          hadamardN n x y * φ x
        else 0 := by
  have hterm (x : BitString n) :
      singleAmp A n u x * φ x =
        ∑ y : BitString n,
          if u = singleOutBasis n (oracleS A n x) (oracleU A n y) y then
            hadamardN n x y * φ x
          else 0 := by
    rw [singleAmp, eval_singleForrelationCircuit_ket A hn, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  exact Finset.sum_comm

private theorem singleAmp_sum_singleOutBasis (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (φ : BitString n → ℂ) (y₀ : BitString n) :
    ∑ x : BitString n, singleAmp A n (singleOutBasis n true true y₀) x * φ x =
      ((forrelationOp (oracleS A n) (oracleU A n)).toEuclideanLin (WithLp.toLp 2 φ)).ofLp y₀ := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  rw [singleAmp_sum_expand A hn φ, Finset.sum_eq_single y₀]
  · simp only [forrelationOp, indicatorProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec,
      dotProduct, diagonal_mul, mul_diagonal]
    by_cases hUy : oracleU A n y₀ = true
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [ite_eq_left hUy, one_mul]
      by_cases hSx : oracleS A n x = true
      · rw [ite_eq_left hSx, mul_one, ite_eq_left (by rw [hSx, hUy]),
          show hadamardN n x y₀ = hadamardN n y₀ x by simp [hadamardN_apply, dotProduct_comm]]
      · have hSxF : oracleS A n x = false := Bool.eq_false_iff.mpr hSx
        have hne : singleOutBasis n true true y₀ ≠
            singleOutBasis n (oracleS A n x) (oracleU A n y₀) y₀ := fun heq => by
          have h0 := congrFun heq ⟨0, by omega⟩
          simp [singleOutBasis, hSxF] at h0
        rw [ite_eq_right hne, ite_eq_right hSx, mul_zero, zero_mul]
    · have hUyF : oracleU A n y₀ = false := Bool.eq_false_iff.mpr hUy
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : singleOutBasis n true true y₀ ≠
          singleOutBasis n (oracleS A n x) (oracleU A n y₀) y₀ := fun heq => by
        have h0 := congrFun heq ⟨0, by omega⟩
        simp [singleOutBasis, hUyF] at h0
      rw [ite_eq_right hne, ite_eq_right hUy, zero_mul, zero_mul, zero_mul]
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : singleOutBasis n true true y₀ ≠
        singleOutBasis n (oracleS A n x) (oracleU A n y) y := fun heq => by
      apply hy
      funext i
      have hi := congrFun heq ⟨n + i.val, by omega⟩
      have h1 : n + i.val ≠ 0 := by omega
      have h2 : n ≤ n + i.val ∧ n + i.val < 2 * n := ⟨by omega, by omega⟩
      simp only [singleOutBasis, h1, ↓reduceIte, h2] at hi
      simpa [Nat.add_sub_cancel_left] using hi.symm
    rw [ite_eq_right hne]
  · simp

private theorem singleAmp_sum_accepting_of_not_range (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (φ : BitString n → ℂ) (u : Fin (copyWidth n) → Bool) (hu : u ∈ accepting (copyWidth n))
    (hno : ∀ y : BitString n, u ≠ singleOutBasis n true true y) :
    ∑ x : BitString n, singleAmp A n u x * φ x = 0 := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hu0 : u ⟨0, by omega⟩ = true := (mem_accepting _).mp hu
  rw [singleAmp_sum_expand A hn φ]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
  have hne : u ≠ singleOutBasis n (oracleS A n x) (oracleU A n y) y := fun heq => by
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [hu0] at h0
    simp only [singleOutBasis, ↓reduceIte] at h0
    have hboth := Bool.and_eq_true_iff.mp h0.symm
    rw [hboth.1, hboth.2] at heq
    exact hno y heq
  rw [ite_eq_right hne]

/-- Exact single-copy acceptance probability on an arbitrary witness `φ` for `n ≥ 1`:
`∑_{u ∈ accepting} |∑_x singleAmp A n u x * φ x|^2 = ‖Π_U H^{⊗ n} Π_S φ‖^2`. -/
private theorem singleForrelation_acceptProb_eq (A : Set (List Bool)) {n : ℕ} (hn : 1 ≤ n)
    (φ : BitString n → ℂ) :
    ∑ u ∈ accepting (copyWidth n), ‖∑ x : BitString n, singleAmp A n u x * φ x‖ ^ 2 =
      ‖(forrelationOp (oracleS A n) (oracleU A n)).toEuclideanLin (WithLp.toLp 2 φ)‖ ^ 2 := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  rw [EuclideanSpace.norm_sq_eq]
  have himg : Finset.image (singleOutBasis n true true) univ ⊆ accepting (copyWidth n) := by
    intro u hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_accepting (by omega)]
    simp [singleOutBasis]
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun y₁ _ y₂ _ h => singleOutBasis_injective n true true h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [singleAmp_sum_singleOutBasis A hn φ y]
  · intro u hu hnot
    have hno : ∀ y : BitString n, u ≠ singleOutBasis n true true y := fun y hy =>
      hnot (hy ▸ Finset.mem_image_of_mem _ (mem_univ y))
    rw [singleAmp_sum_accepting_of_not_range A hn φ u hu hno, norm_zero, zero_pow two_ne_zero]

end SingleCopy

/-! ### Constant-copy parallel threshold amplification (`K` copies, threshold `T`) -/

section AmplifiedVerifier

/-- Number of parallel Spectral Forrelation copies in `spectralForrelationVerifier`
(`6000 = 100 * 60`). -/
private def ampCopies : ℕ := 6000

/-- Counter threshold for `spectralForrelationVerifier` (`3479`; acceptance requires strictly more
than `3479`, i.e., `≥ 3480` accepting copies out of `6000`). -/
private def ampThreshold : ℕ := 3479

/-- Block width `W(K, n)` holding input `0..n-1`, witness `n..n + K * n - 1`, unary check ancillas
`n + K * n .. 2 * n + K * n`, and final output ancilla `2 * n + K * n + 1`. -/
private abbrev ampBlockWidth (K n : ℕ) : ℕ := 2 * n + K * n + 4

/-- Total register width of the `(K, T)`-amplified Spectral Forrelation verifier for `n ≥ 1`. -/
private abbrev ampTotalWidth (K T n : ℕ) : ℕ :=
  Amplify.width (ampBlockWidth K n) K T

/-- Wire holding `x.all id` computed by `GateCode.checkAllTrueCodes (n + K * n) n`. -/
private abbrev unaryFlagWire (K n : ℕ) : ℕ := 2 * n + K * n

/-- Scratch wire receiving `x.all id && (T < count)` before swapping into wire `0`. -/
private abbrev finalOutWire (K n : ℕ) : ℕ := 2 * n + K * n + 1

/-- Parallel copies of `singleForrelationCircuit n` on blocks `1, …, K`. -/
private def parallelCopiesCodes (K n : ℕ) : UnitaryOracleCircuit :=
  (List.range K).flatMap fun j =>
    shiftedSingleForrelationCircuit ((j + 1) * ampBlockWidth K n) n

/-- Post-processing classical gates: threshold counter, AND with `unaryFlagWire K n`, and swap into
qubit `0`. -/
private def ampPostGateCodes (K T n : ℕ) : List GateCode :=
  Counter.codes (Amplify.base (ampBlockWidth K n) K) (T + 1)
      (fun s => (s + 1) * ampBlockWidth K n) K ++
    [⟨false, finalOutWire K n,
      [unaryFlagWire K n, Amplify.answer (ampBlockWidth K n) K T]⟩] ++
    GateCode.swapWireCodes 0 (finalOutWire K n)

/-- Full instruction list of the `(K, T)`-amplified Spectral Forrelation verifier for `n ≥ 1`. -/
private def ampVerifierInstructions (K T n : ℕ) : UnitaryOracleCircuit :=
  ((GateCode.checkAllTrueCodes (n + K * n) n ++
    QMAAmplify.moveInCodes n n (ampBlockWidth K n) K ++
    QMAAmplify.moveOutCodes n n (ampBlockWidth K n) K).map
      fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
  parallelCopiesCodes K n ++
  (ampPostGateCodes K T n).map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩

/-- Verifier description for the `(K, T)`-amplified Spectral Forrelation verifier at length `ℓ`. -/
private def ampVerifierDesc (K T ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then { width := 1, witnessLength := 0, instructions := [] }
  else
    { width := ampTotalWidth K T ℓ
      witnessLength := K * ℓ
      instructions := ampVerifierInstructions K T ℓ }

/-- Single-copy width fits inside the amplified block width for all `K, n`. -/
private theorem copyWidth_le_ampBlockWidth (K n : ℕ) : copyWidth n ≤ ampBlockWidth K n := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  omega

/-- The amplified block width fits inside the total amplified register width. -/
private theorem ampBlockWidth_le_ampTotalWidth (K T n : ℕ) :
    ampBlockWidth K n ≤ ampTotalWidth K T n :=
  Amplify.le_base.trans
    (Amplify.base_lt_width (w := ampBlockWidth K n) (k := K) (t := T)).le

/-- Classicality of the post-processing circuit `ampPostGateCodes K T n`. -/
private theorem isClassical_ampPostGateCodes (K T n : ℕ) :
    GateCode.IsClassical (ampTotalWidth K T n) (ampPostGateCodes K T n) := by
  unfold ampPostGateCodes
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  have huf : unaryFlagWire K n = 2 * n + K * n := rfl
  have hfo : finalOutWire K n = 2 * n + K * n + 1 := rfl
  have hWpos : 0 < ampBlockWidth K n := by omega
  have hsrc : ∀ s < K, (s + 1) * ampBlockWidth K n < Amplify.base (ampBlockWidth K n) K :=
    fun s hs => by
      have h1 := Amplify.block_lt (w := ampBlockWidth K n) (k := K) hs hWpos; omega
  have hcnt := Counter.isClassical_codes (N := ampTotalWidth K T n) hsrc le_rfl
  have hans_lt : Amplify.answer (ampBlockWidth K n) K T < ampTotalWidth K T n :=
    Amplify.answer_lt_width
  have hans_ge : Amplify.base (ampBlockWidth K n) K ≤ Amplify.answer (ampBlockWidth K n) K T :=
    Amplify.base_le_answer
  have hbase_ge : ampBlockWidth K n ≤ Amplify.base (ampBlockWidth K n) K := Amplify.le_base
  have hfin_lt_base : finalOutWire K n < Amplify.base (ampBlockWidth K n) K :=
    lt_of_lt_of_le (by omega) hbase_ge
  have hflag_lt_base : unaryFlagWire K n < Amplify.base (ampBlockWidth K n) K :=
    lt_of_lt_of_le (by omega) hbase_ge
  have hfin_lt : finalOutWire K n < ampTotalWidth K T n :=
    lt_of_lt_of_le (by omega) (ampBlockWidth_le_ampTotalWidth K T n)
  have hflag_lt : unaryFlagWire K n < ampTotalWidth K T n :=
    lt_of_lt_of_le (by omega) (ampBlockWidth_le_ampTotalWidth K T n)
  have huf_ne_fo : unaryFlagWire K n ≠ finalOutWire K n := by omega
  intro g hg
  rcases List.mem_append.mp hg with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact hcnt g h1a
    · simp only [List.mem_singleton] at h1b
      subst h1b
      refine ⟨rfl, by simp, ?_, fun q hq => ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> omega
  · exact GateCode.isClassical_swapWireCodes (by omega) (by omega) hfin_lt g h2

/-- Well-formedness of `ampVerifierDesc K T ℓ` at every input length `ℓ`. -/
private theorem ampVerifierDesc_wellFormed (K T ℓ : ℕ) :
    (ampVerifierDesc K T ℓ).WellFormed ℓ := by
  unfold ampVerifierDesc
  split_ifs with h0
  · subst h0
    exact ⟨by dsimp; omega, by dsimp; omega, fun _ h => by cases h⟩
  · have hbw : ampBlockWidth K ℓ = 2 * ℓ + K * ℓ + 4 := rfl
    have htw : ampTotalWidth K T ℓ = Amplify.width (ampBlockWidth K ℓ) K T := rfl
    have hWle := ampBlockWidth_le_ampTotalWidth K T ℓ
    refine ⟨by dsimp; omega, by dsimp; omega, fun g hg => ?_⟩
    dsimp only at hg
    unfold ampVerifierInstructions at hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h1a
        have hmove := QMAAmplify.isClassical_moveCodes_at (n := ℓ) (p := ℓ) (W := ampBlockWidth K ℓ)
          (K := K) (T := T) (by omega)
        rcases List.mem_append.mp hgc with h1a1 | h1a2
        · rcases List.mem_append.mp h1a1 with hchk | hmi
          · exact (GateCode.isClassical_checkAllTrueCodes (by omega)
              (lt_of_lt_of_le (by omega) hWle) gc hchk).2
          · exact (hmove gc (List.mem_append_left _ hmi)).2
        · exact (hmove gc (List.mem_append_right _ h1a2)).2
      · obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp h1b
        rw [shiftedSingleForrelationCircuit_eq_map] at hgj
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hgj
        have hblk := Amplify.block_le_width (w := ampBlockWidth K ℓ) (k := K) (t := T)
          (List.mem_range.mp hj)
        have hfit : (j + 1) * ampBlockWidth K ℓ + copyWidth ℓ ≤ ampTotalWidth K T ℓ := by
          have := copyWidth_le_ampBlockWidth K ℓ; omega
        exact wellFormed_shiftOracleGateCode hfit
          (wellFormed_singleForrelationCircuit ℓ g₀ hg₀)
          (singleForrelationCircuit_noPhase ℓ g₀ hg₀)
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h2
      exact (isClassical_ampPostGateCodes K T ℓ gc hgc).2

/-- Polynomial-time computability of the verifier description `ampVerifierDesc K T`. -/
private theorem computableInPolyTime_ampVerifierDesc (K T : ℕ) :
    ComputableInPolyTime (ampVerifierDesc K T) encUnary encUnitaryOracleCircuitDescription := by
  open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
  have hbw : ComputableInPolyTime (fun n => ampBlockWidth K n) encUnary encUnary := by fun_prop
  have htw : ComputableInPolyTime (fun n => ampTotalWidth K T n) encUnary encUnary := by
    unfold ampTotalWidth Amplify.width Amplify.base
    fun_prop
  have hchk : ComputableInPolyTime (fun n => GateCode.checkAllTrueCodes (n + K * n) n)
      encUnary (encList encGateCode) := by
    unfold GateCode.checkAllTrueCodes
    fun_prop
  have hmi : ComputableInPolyTime
      (fun n => QMAAmplify.moveInCodes n n (ampBlockWidth K n) K)
      encUnary (encList encGateCode) := by
    unfold QMAAmplify.moveInCodes
    fun_prop
  have hmo : ComputableInPolyTime
      (fun n => QMAAmplify.moveOutCodes n n (ampBlockWidth K n) K)
      encUnary (encList encGateCode) := by
    unfold QMAAmplify.moveOutCodes
    fun_prop
  have hshSingle : ComputableInPolyTime
      (fun p : ℕ × ℕ => shiftedSingleForrelationCircuit p.1 p.2)
      (encProd encUnary encUnary) (encList encUnitaryOracleGateCode) := by
    have hqS : ComputableInPolyTime queryWiresS encUnary (encList encUnary) := by
      unfold queryWiresS
      fun_prop
    have hqU : ComputableInPolyTime queryWiresU encUnary (encList encUnary) := by
      unfold queryWiresU
      fun_prop
    have hhad : ComputableInPolyTime (fun p : ℕ × ℕ => hadamardCodes (p.2 + p.1) p.2)
        (encProd encUnary encUnary) (encList encGateCode) :=
      computableInPolyTime_hadamardCodes (by fun_prop) (by fun_prop)
    unfold shiftedSingleForrelationCircuit
    fun_prop
  have hpar : ComputableInPolyTime (parallelCopiesCodes K) encUnary
      (encList encUnitaryOracleGateCode) := by
    unfold parallelCopiesCodes
    fun_prop
  have hcnt := Amplify.computableInPolyTime_counter (enc := encUnary)
    (w := fun n => ampBlockWidth K n) (k := fun _ => K) (t := fun _ => T)
    hbw (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime (ampPostGateCodes K T) encUnary (encList encGateCode) := by
    unfold ampPostGateCodes Amplify.answer Counter.level Amplify.base GateCode.swapWireCodes
    fun_prop
  have hpre : ComputableInPolyTime
      (fun n => (GateCode.checkAllTrueCodes (n + K * n) n ++
        QMAAmplify.moveInCodes n n (ampBlockWidth K n) K ++
        QMAAmplify.moveOutCodes n n (ampBlockWidth K n) K).map
          fun g => UnitaryOracleGateCode.gate ⟨false, g⟩)
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hpostU : ComputableInPolyTime
      (fun n => (ampPostGateCodes K T n).map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩)
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hinst : ComputableInPolyTime (ampVerifierInstructions K T) encUnary
      (encList encUnitaryOracleGateCode) := by
    unfold ampVerifierInstructions
    fun_prop
  have hlt1 : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ < 1)) encUnary encBool := by fun_prop
  have hcond : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
    hlt1.of_enc_eq fun ℓ => congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
  unfold ampVerifierDesc
  exact ComputableInPolyTime.ite_decide hcond (.const _) (by fun_prop)

/-- Polynomial-time uniform `(K, T)`-amplified Spectral Forrelation verifier family. -/
private def ampVerifier (K T : ℕ) : UniformUnitaryOracleVerifierFamily where
  description := ampVerifierDesc K T
  computableInPolyTime_description := computableInPolyTime_ampVerifierDesc K T
  wellFormed := ampVerifierDesc_wellFormed K T

/-- **Polynomial-time uniform `QMA^{U_A}` verifier family** for `spectralForrelationLanguage A`
([BostanciHaferkampNirkheZhandry2026], Theorem 2.5). -/
private abbrev spectralForrelationVerifier : UniformUnitaryOracleVerifierFamily :=
  ampVerifier ampCopies ampThreshold

/-- At input length `0`, `ampVerifier K T` emits the trivial 1-qubit empty circuit. -/
private theorem ampVerifier_description_zero (K T : ℕ) :
    (ampVerifier K T).description 0 =
      { width := 1, witnessLength := 0, instructions := [] } := by
  change ampVerifierDesc K T 0 = _
  simp [ampVerifierDesc]

/-- At positive input lengths `n ≥ 1`, `ampVerifier K T` requests `K * n` witness qubits. -/
private theorem ampVerifier_witnessLength (K T : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((ampVerifier K T).description n).witnessLength = K * n := by
  change (ampVerifierDesc K T n).witnessLength = K * n
  unfold ampVerifierDesc
  rw [ite_eq_right (by omega)]

/-- Exact evaluation of `ampPostGateCodes K T n` on qubit `0` whenever wires `≥ base` and
`finalOutWire K n` are `false`. -/
private theorem readBit_zero_ampPostGateCodes {K T n : ℕ}
    (Y : Fin (ampTotalWidth K T n) → Bool)
    (hhigh : ∀ p, Amplify.base (ampBlockWidth K n) K ≤ p → readBit Y p = false)
    (hfin : readBit Y (finalOutWire K n) = false) :
    readBit (GateCode.classicalRun (ampPostGateCodes K T n) Y) 0 =
      (readBit Y (unaryFlagWire K n) &&
        decide (T < Counter.count Y (fun s => (s + 1) * ampBlockWidth K n) K)) := by
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  have huf : unaryFlagWire K n = 2 * n + K * n := rfl
  have hfo : finalOutWire K n = 2 * n + K * n + 1 := rfl
  have hWpos : 0 < ampBlockWidth K n := by omega
  have hsrc : ∀ s < K, (s + 1) * ampBlockWidth K n < Amplify.base (ampBlockWidth K n) K :=
    fun s hs => by
      have := Amplify.block_lt (w := ampBlockWidth K n) (k := K) hs hWpos; omega
  obtain ⟨hcnt_low, hcnt_lev⟩ :=
    Counter.readBit_classicalRun_codes (N := ampTotalWidth K T n) hsrc le_rfl Y hhigh
  unfold ampPostGateCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
  set Y1 := GateCode.classicalRun
    (Counter.codes (Amplify.base (ampBlockWidth K n) K) (T + 1)
      (fun s => (s + 1) * ampBlockWidth K n) K) Y
  have hflag_lt_base : unaryFlagWire K n < Amplify.base (ampBlockWidth K n) K :=
    lt_of_lt_of_le (by omega) Amplify.le_base
  have hfin_lt_base : finalOutWire K n < Amplify.base (ampBlockWidth K n) K :=
    lt_of_lt_of_le (by omega) Amplify.le_base
  have hfin_lt_N : finalOutWire K n < ampTotalWidth K T n :=
    lt_of_lt_of_le hfin_lt_base
      (Amplify.base_lt_width (w := ampBlockWidth K n) (k := K) (t := T)).le
  set Y2 := GateCode.classicalRun
    [⟨false, finalOutWire K n,
      [unaryFlagWire K n, Amplify.answer (ampBlockWidth K n) K T]⟩] Y1
  have hY2_fin : readBit Y2 (finalOutWire K n) =
      (readBit Y (unaryFlagWire K n) &&
        decide (T < Counter.count Y (fun s => (s + 1) * ampBlockWidth K n) K)) := by
    dsimp only [Y2]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hfin_lt_N, and_self, decide_true,
      Bool.true_and, Y1]
    rw [hcnt_low _ hfin_lt_base, hfin, Bool.false_xor, hcnt_low _ hflag_lt_base,
      Amplify.answer, hcnt_lev T (Nat.lt_succ_self T)]
  have hswap := GateCode.readBit_classicalRun_swapWireCodes
    (by omega : (0 : ℕ) ≠ finalOutWire K n) (by omega) hfin_lt_N Y2
  exact hswap.trans hY2_fin

/-- Compilation of `parallelCopiesCodes K n` into `flatMap (Circuit.mapWires · C1)`. -/
private theorem toCircuit_parallelCopiesCodes (A : Set (List Bool)) (K T n : ℕ) :
    UnitaryOracleCircuit.toCircuit (ampTotalWidth K T n) (languageUnitaryOracle A)
        (parallelCopiesCodes K n) =
      ((List.finRange K).map (Amplify.block (w := ampBlockWidth K n) (k := K) (t := T)
          (copyWidth_le_ampBlockWidth K n))).flatMap
        (Circuit.mapWires · (UnitaryOracleCircuit.toCircuit (copyWidth n)
          (languageUnitaryOracle A) (singleForrelationCircuit n))) := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  have htw : ampTotalWidth K T n = Amplify.width (ampBlockWidth K n) K T := rfl
  set C1 := UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
    (singleForrelationCircuit n)
  unfold parallelCopiesCodes
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_map]
  have hto : ∀ l : List (Fin K),
      UnitaryOracleCircuit.toCircuit (ampTotalWidth K T n) (languageUnitaryOracle A)
        (l.flatMap fun j => shiftedSingleForrelationCircuit ((j.val + 1) * ampBlockWidth K n) n) =
      l.flatMap fun j =>
        Circuit.mapWires (Amplify.block (w := ampBlockWidth K n) (k := K) (t := T)
          (copyWidth_le_ampBlockWidth K n) j) C1 := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons, List.flatMap_cons, UnitaryOracleCircuit.toCircuit_append, ih,
        shiftedSingleForrelationCircuit_eq_map]
      congr 1
      have hfit : (j.val + 1) * ampBlockWidth K n + copyWidth n ≤ ampTotalWidth K T n := by
        have := Amplify.block_le_width (w := ampBlockWidth K n) (k := K) (t := T) j.isLt
        have := copyWidth_le_ampBlockWidth K n; omega
      exact toCircuit_map_shiftOracleGateCode hfit (languageUnitaryOracle A)
        (singleForrelationCircuit n) (wellFormed_singleForrelationCircuit n)
        (singleForrelationCircuit_noPhase n) (singleForrelationCircuit_noCtrl n)
  exact hto (List.finRange K)

/-- Evaluating `parallelCopiesCodes K n` on `embedState (QMAAmplify.slotsEmbAt K T _ _) X1 Ψ`
produces the tensor-power amplitudes `tensorPowerApply (singleAmp A n)`. -/
private theorem eval_parallelCopiesCodes_apply (A : Set (List Bool)) {K T n : ℕ}
    (X1 : Fin (ampTotalWidth K T n) → Bool)
    (hX1_hi : ∀ q, ampBlockWidth K n ≤ q → readBit X1 q = false)
    (Ψ : Qubits (K * n)) (Y : Fin (ampTotalWidth K T n) → Bool) :
    let hcopyW := copyWidth_le_ampBlockWidth K n
    let slotsEmb : Fin (K * n) ↪ Fin (ampTotalWidth K T n) :=
      QMAAmplify.slotsEmbAt K T (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n) hcopyW
    ((UnitaryOracleCircuit.toCircuit (ampTotalWidth K T n) (languageUnitaryOracle A)
        (parallelCopiesCodes K n)).eval (embedState slotsEmb X1 Ψ)).ofLp Y =
      if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
        tensorPowerApply (singleAmp A n) (Ψ.ofLp ∘ BitString.blocksEquiv.symm)
          (fun j => Y ∘ Amplify.block (t := T) hcopyW j)
      else 0 := by
  intro hcopyW slotsEmb
  set C1 := UnitaryOracleCircuit.toCircuit (copyWidth n) (languageUnitaryOracle A)
    (singleForrelationCircuit n)
  rw [toCircuit_parallelCopiesCodes A K T n, embedState_eq_sum, map_sum, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hterm (Z : Fin (K * n) → Bool) :
      ((Circuit.eval (((List.finRange K).map
          (Amplify.block (w := ampBlockWidth K n) (k := K) (t := T)
            (copyWidth_le_ampBlockWidth K n))).flatMap
          (Circuit.mapWires · C1)))
        (ket (glue slotsEmb Z X1))).ofLp Y =
        if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
          ∏ j : Fin K, singleAmp A n
            (Y ∘ Amplify.block (t := T) hcopyW j) (BitString.blocksEquiv Z j)
        else 0 := by
    rw [Circuit.eval_ket_apply,
      Circuit.matrix_flatMap_mapWires C1 _ (Amplify.pairwise_block hcopyW)]
    have hcond :
        (∀ p, (∀ e ∈ (List.finRange K).map (Amplify.block (t := T) hcopyW),
            ∀ i, e i ≠ p) → Y p = glue slotsEmb Z X1 p) ↔
          AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, AgreeOff, Prod.forall, Amplify.block_apply]
      refine forall_congr' fun p => forall_congr' fun hp => ?_
      have hnot : ∀ q : Fin (K * n), slotsEmb q ≠ p := by
        intro q hq
        obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective q
        exact hp j (blockEmb n (by dsimp only [copyWidth]; omega : n + n ≤ copyWidth n) i) (by
          simpa [slotsEmb, QMAAmplify.slotsEmbAt, QMAAmplify.slotEmbAt, Amplify.blocks] using hq)
      rw [glue_of_not slotsEmb Z X1 hnot]
    rw [if_congr hcond rfl rfl, List.map_map, ← Fin.prod_univ_def]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun j _ => ?_) rfl
    dsimp only [Function.comp_apply]
    have hzero_blk : X1 ∘ Amplify.block (t := T) hcopyW j = fun _ => false := by
      funext i
      rw [Function.comp_apply, ← readBit_of_lt X1 (Amplify.block (t := T) hcopyW j i).isLt]
      apply hX1_hi
      have hge := Nat.le_mul_of_pos_left (ampBlockWidth K n) (by omega : 0 < j.val + 1)
      simp only [Amplify.block_apply, Amplify.blocks_apply_val]; omega
    rw [QMAAmplify.glue_slotsEmbAt_comp_block _ hcopyW Z X1 j, hzero_blk, ← Circuit.eval_ket_apply]
    rfl
  dsimp only [C1] at hterm
  simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hterm]
  by_cases hY : AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1
  · rw [ite_eq_left hY]
    simp only [hY, ↓reduceIte, tensorPowerApply]
    refine Fintype.sum_equiv BitString.blocksEquiv _ _ fun Z => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · rw [ite_eq_right hY]
    simp [hY]

/-- Post-processing acceptance characterization on states agreeing off copy blocks with `X1`. -/
private theorem ampPost_accepting_iff {K T n : ℕ} (x : List Bool)
    (X1 Y : Fin (ampTotalWidth K T n) → Bool)
    (hX1_flag : readBit X1 (unaryFlagWire K n) = x.all id)
    (hX1_high : ∀ q, unaryFlagWire K n < q → readBit X1 q = false)
    (hY : AgreeOff (Amplify.blocks (ampBlockWidth K n) K T
      (copyWidth_le_ampBlockWidth K n)) Y X1) :
    (GateCode.classicalRun (ampPostGateCodes K T n) Y ∈ accepting (ampTotalWidth K T n)) ↔
      (x.all id = true ∧
        T < (univ.filter fun j : Fin K =>
          (Y ∘ Amplify.block (t := T) (copyWidth_le_ampBlockWidth K n) j) ∈
            accepting (copyWidth n)).card) := by
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  have htw : ampTotalWidth K T n = Amplify.width (ampBlockWidth K n) K T := rfl
  have huf : unaryFlagWire K n = 2 * n + K * n := rfl
  have hfo : finalOutWire K n = 2 * n + K * n + 1 := rfl
  have hWleN := ampBlockWidth_le_ampTotalWidth K T n
  have hcopyW := copyWidth_le_ampBlockWidth K n
  have hNpos : 0 < ampTotalWidth K T n := lt_of_lt_of_le (by omega) hWleN
  have hY_off (p : ℕ) (hp : p < ampTotalWidth K T n)
      (hnot : ∀ j : Fin K, ∀ i : Fin (copyWidth n),
        (Amplify.blocks (ampBlockWidth K n) K T hcopyW (j, i) : ℕ) ≠ p) :
      readBit Y p = readBit X1 p := by
    rw [readBit_of_lt Y hp, readBit_of_lt X1 hp]
    exact hY ⟨p, hp⟩ fun q hq => hnot q.1 q.2 (congrArg Fin.val hq)
  have hY_high (p : ℕ) (hp : Amplify.base (ampBlockWidth K n) K ≤ p) : readBit Y p = false := by
    by_cases hpN : p < ampTotalWidth K T n
    · rw [hY_off p hpN fun j i => by
        have := Amplify.block_lt (w := ampBlockWidth K n) (k := K) j.isLt
          (lt_of_lt_of_le i.isLt hcopyW)
        simp only [Amplify.blocks_apply_val]; omega]
      exact hX1_high p (by have := Amplify.le_base (w := ampBlockWidth K n) (k := K); omega)
    · exact readBit_of_le Y (not_lt.mp hpN)
  have hY_fin : readBit Y (finalOutWire K n) = false := by
    rw [hY_off (finalOutWire K n) (lt_of_lt_of_le (by omega) hWleN) fun j i => by
      have : ampBlockWidth K n ≤ (j.val + 1) * ampBlockWidth K n :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      simp only [Amplify.blocks_apply_val]; omega]
    exact hX1_high (finalOutWire K n) (by omega)
  have hY_flag : readBit Y (unaryFlagWire K n) = x.all id := by
    rw [hY_off (unaryFlagWire K n) (lt_of_lt_of_le (by omega) hWleN) fun j i => by
      have : ampBlockWidth K n ≤ (j.val + 1) * ampBlockWidth K n :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      simp only [Amplify.blocks_apply_val]; omega]
    exact hX1_flag
  have hcnt_eq : Counter.count Y (fun s => (s + 1) * ampBlockWidth K n) K =
      (univ.filter fun j : Fin K =>
        (Y ∘ Amplify.block (t := T) hcopyW j) ∈ accepting (copyWidth n)).card := by
    unfold Counter.count
    refine Finset.card_bij (fun s hs => ⟨s, Finset.mem_range.mp (mem_filter.mp hs).1⟩) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_univ, true_and, mem_accepting (by omega : 0 < copyWidth n),
        Function.comp_apply]
      have hs' := (mem_filter.mp hs).2
      have hlt : (s + 1) * ampBlockWidth K n < ampTotalWidth K T n := by
        have := Amplify.block_le_width (w := ampBlockWidth K n) (k := K) (t := T)
          (Finset.mem_range.mp (mem_filter.mp hs).1); omega
      rw [readBit_of_lt Y hlt] at hs'
      have h0 : Amplify.block (t := T) hcopyW ⟨s, Finset.mem_range.mp (mem_filter.mp hs).1⟩
          ⟨0, by omega⟩ = ⟨(s + 1) * ampBlockWidth K n, hlt⟩ :=
        Fin.ext (by simp [Amplify.block_apply, Amplify.blocks_apply_val])
      rwa [h0]
    · intro s₁ _ s₂ _ h; exact congrArg Fin.val h
    · intro j hj
      refine ⟨j.val, mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, ?_⟩, Fin.ext rfl⟩
      have hacc := (mem_accepting (by omega : 0 < copyWidth n)).mp (mem_filter.mp hj).2
      have hlt : (j.val + 1) * ampBlockWidth K n < ampTotalWidth K T n := by
        have := Amplify.block_le_width (w := ampBlockWidth K n) (k := K) (t := T) j.isLt; omega
      rw [readBit_of_lt Y hlt]
      have h0 : Amplify.block (t := T) hcopyW j ⟨0, by omega⟩ =
          ⟨(j.val + 1) * ampBlockWidth K n, hlt⟩ :=
        Fin.ext (by simp [Amplify.block_apply, Amplify.blocks_apply_val])
      rwa [Function.comp_apply, h0] at hacc
  rw [mem_accepting hNpos, ← readBit_of_lt (GateCode.classicalRun (ampPostGateCodes K T n) Y) hNpos,
    readBit_zero_ampPostGateCodes Y hY_high hY_fin, hY_flag, hcnt_eq, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Summing a function of the `K` copy-block restrictions over all `Y` agreeing with `X1` off
the `K` copy blocks equals summing over all tuples `u : Fin K → Fin (copyWidth n) → Bool`. -/
private theorem sum_agreeOff_blocks {K T n : ℕ}
    (X1 : Fin (ampTotalWidth K T n) → Bool)
    (f : (Fin K → Fin (copyWidth n) → Bool) → ℝ) :
    let hcopyW := copyWidth_le_ampBlockWidth K n
    ∑ Y : Fin (ampTotalWidth K T n) → Bool,
      (if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
        f (fun j => Y ∘ Amplify.block (t := T) hcopyW j) else 0) =
      ∑ u : Fin K → Fin (copyWidth n) → Bool, f u := by
  intro hcopyW
  let e := Amplify.blocks (ampBlockWidth K n) K T hcopyW
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun Y _ j => Y ∘ Amplify.block (t := T) hcopyW j)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro Y₁ hY₁ Y₂ hY₂ heq
    funext p
    by_cases hp : ∃ q : Fin K × Fin (copyWidth n), e q = p
    · obtain ⟨⟨j, i⟩, rfl⟩ := hp; exact congrFun (congrFun heq j) i
    · push Not at hp
      exact ((mem_filter.mp hY₁).2 p hp).trans ((mem_filter.mp hY₂).2 p hp).symm
  · intro u _
    refine ⟨glue e (fun q => u q.1 q.2) X1, mem_filter.mpr ⟨mem_univ _, agreeOff_glue e _ X1⟩, ?_⟩
    funext j i; exact glue_apply_emb e (fun q => u q.1 q.2) X1 (j, i)

/-- Exact acceptance probability of `ampVerifier K T` on any input `x` of length `n ≥ 1`:
`0` when `x.all id = false`, and the `K`-copy threshold tensor-power weight when
`x.all id = true`. -/
private theorem ampVerifier_acceptProb_pos (K T : ℕ) (A : Set (List Bool)) (x : List Bool)
    (hx : 1 ≤ x.length)
    (w : Qubits ((ampVerifier K T).description x.length).witnessLength) :
    let n := x.length
    let Ψ : Qubits (K * n) :=
      WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast (ampVerifier_witnessLength K T hx))
    (ampVerifier K T).acceptProb (languageUnitaryOracle A) x w =
      if x.all id then
        ∑ u : Fin K → Fin (copyWidth n) → Bool with
          T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card,
          ‖tensorPowerApply (singleAmp A n) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2
      else 0 := by
  intro n Ψ
  have hcw : copyWidth n = 2 * n + 4 := rfl
  have hbw : ampBlockWidth K n = 2 * n + K * n + 4 := rfl
  have huf : unaryFlagWire K n = 2 * n + K * n := rfl
  have hD : (ampVerifier K T).description n =
      { width := ampTotalWidth K T n, witnessLength := K * n,
        instructions := ampVerifierInstructions K T n } := by
    change ampVerifierDesc K T n = _; unfold ampVerifierDesc; rw [ite_eq_right (by omega)]
  rw [(ampVerifier K T).acceptProb_eq_of_description_eq
    (languageUnitaryOracle A) x (ampVerifierInstructions K T n) hD w]
  have hWleN := ampBlockWidth_le_ampTotalWidth K T n
  have hcopyW := copyWidth_le_ampBlockWidth K n
  have hWwit : n + K * n ≤ ampBlockWidth K n := by omega
  set witEmb : Fin (K * n) ↪ Fin (ampTotalWidth K T n) :=
    blockEmb n (QMAAmplify.witBlock_le_at (K := K) (T := T) hWwit)
  set slotsEmb : Fin (K * n) ↪ Fin (ampTotalWidth K T n) :=
    QMAAmplify.slotsEmbAt K T (by omega : n + n ≤ copyWidth n) hcopyW
  set X1 := GateCode.classicalRun (GateCode.checkAllTrueCodes (n + K * n) n)
    (inputState (ampTotalWidth K T n) x)
  obtain ⟨hX1_flag, hX1_low, hX1_high⟩ := GateCode.classicalRun_checkAllTrueCodes
    (W := ampTotalWidth K T n) (offset := n + K * n) (n := n) (by omega)
    (lt_of_lt_of_le (by omega) hWleN) x rfl
  have hflag_eq : n + K * n + n = unaryFlagWire K n := by omega
  rw [hflag_eq] at hX1_flag hX1_high
  have hX1_zero : ∀ c, (n ≤ c ∧ c < n + K * n) ∨ ampBlockWidth K n ≤ c → readBit X1 c = false := by
    intro c hc
    rcases hc with ⟨hc1, hlt⟩ | hge
    · rw [hX1_low c hlt, readBit_inputState_of_le hc1]
    · exact hX1_high c (by omega)
  have hprep :
      (Circuit.ofCodes (ampTotalWidth K T n) (GateCode.checkAllTrueCodes (n + K * n) n ++
          QMAAmplify.moveInCodes n n (ampBlockWidth K n) K ++
          QMAAmplify.moveOutCodes n n (ampBlockWidth K n) K)).eval
        (embedState witEmb (inputState (ampTotalWidth K T n) x) Ψ) =
        embedState slotsEmb X1 Ψ := by
    rw [List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
      eval_checkAllTrueCodes_embedState (by omega) (lt_of_lt_of_le (by omega) hWleN) witEmb
        (fun i => by simp only [witEmb, blockEmb_apply_val]; omega)
        (fun i => by simp only [witEmb, blockEmb_apply_val]; have := i.isLt; omega)]
    exact Circuit.eval_ofCodes_embedState (QMAAmplify.isClassical_moveCodes_at hWwit) _ _ _ _
      (QMAAmplify.classicalRun_moveCodes_at (by omega) hcopyW hWwit X1 hX1_zero) Ψ
  unfold ampVerifierInstructions
  rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append, UnitaryOracleCircuit.toCircuit_map_gateCode,
    UnitaryOracleCircuit.toCircuit_map_gateCode, hprep,
    Circuit.measureProb_eval_ofCodes (isClassical_ampPostGateCodes K T n)]
  set Tfun : (Fin K → Fin (copyWidth n) → Bool) → ℂ :=
    tensorPowerApply (singleAmp A n) (Ψ.ofLp ∘ BitString.blocksEquiv.symm)
  have hamp (Y : Fin (ampTotalWidth K T n) → Bool) :
      ‖((UnitaryOracleCircuit.toCircuit (ampTotalWidth K T n) (languageUnitaryOracle A)
          (parallelCopiesCodes K n)).eval (embedState slotsEmb X1 Ψ)).ofLp Y‖ ^ 2 =
        if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
          ‖Tfun (fun j => Y ∘ Amplify.block (t := T) hcopyW j)‖ ^ 2 else 0 := by
    rw [eval_parallelCopiesCodes_apply A X1 (fun q hq => hX1_high q (by omega)) Ψ Y]
    split_ifs <;> simp [Tfun]
  simp_rw [hamp, Finset.sum_filter]
  have hsum_eq :
      ∑ Y : Fin (ampTotalWidth K T n) → Bool,
        (if GateCode.classicalRun (ampPostGateCodes K T n) Y ∈ accepting (ampTotalWidth K T n) then
          if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
            ‖Tfun (fun j => Y ∘ Amplify.block (t := T) hcopyW j)‖ ^ 2 else 0
        else 0) =
      ∑ Y : Fin (ampTotalWidth K T n) → Bool,
        if AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1 then
          if x.all id = true ∧
              T < (univ.filter fun j : Fin K =>
                (Y ∘ Amplify.block (t := T) hcopyW j) ∈ accepting (copyWidth n)).card then
            ‖Tfun (fun j => Y ∘ Amplify.block (t := T) hcopyW j)‖ ^ 2 else 0
        else 0 := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : AgreeOff (Amplify.blocks (ampBlockWidth K n) K T hcopyW) Y X1
    · rw [ite_eq_left hY, ite_eq_left hY,
        if_congr (ampPost_accepting_iff x X1 Y hX1_flag hX1_high hY) rfl rfl]
    · simp [hY]
  rw [hsum_eq]
  cases hall : x.all id
  · simp
  · simp only [true_and, ↓reduceIte]
    rw [sum_agreeOff_blocks X1 (fun u =>
      if T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card then ‖Tfun u‖ ^ 2 else 0),
      ← Finset.sum_filter]

/-! ### Exponential-moment soundness and completeness bounds -/

private theorem chernoff_const_of_step {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 49 / 50) :
    a ^ 60 ≤ 1 / 3 :=
  (pow_le_pow_left₀ ha0 ha 60).trans (by norm_num)

/-- Soundness on `1^n` when `(oracleS A n, oracleU A n)` is at most `57/100`-Forrelated:
every (possibly entangled) unit witness is accepted with probability `≤ 1 / 3`. -/
private theorem ampVerifier_soundness {K T : ℕ} (hK : K = 6000) (hT : T = 3479)
    (A : Set (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (hno : IsAtMostForrelated (57 / 100) (oracleS A x.length) (oracleU A x.length))
    (w : Qubits ((ampVerifier K T).description x.length).witnessLength) (hw : ‖w‖ = 1) :
    (ampVerifier K T).acceptProb (languageUnitaryOracle A) x w ≤ 1 / 3 := by
  rw [ampVerifier_acceptProb_pos K T A x hx w]
  split_ifs with hall
  · let n := x.length
    have hwlen : ((ampVerifier K T).description n).witnessLength = K * n :=
      ampVerifier_witnessLength K T hx
    let Ψ : Qubits (K * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
    let Φ : (Fin K → BitString n) → ℂ := Ψ.ofLp ∘ BitString.blocksEquiv.symm
    have hA : ∀ φ : BitString n → ℂ,
        ∑ u ∈ accepting (copyWidth n), ‖∑ y : BitString n, singleAmp A n u y * φ y‖ ^ 2 ≤
          (57 / 100 : ℝ) * ∑ y : BitString n, ‖φ y‖ ^ 2 := by
      intro φ
      rw [singleForrelation_acceptProb_eq A hx]
      let v : EuclideanSpace ℂ (BitString n) := WithLp.toLp 2 φ
      by_cases hv : v = 0
      · have hφ0 : φ = 0 := funext fun y => by simpa [v] using congrArg (fun a => a.ofLp y) hv
        simp [hφ0]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖(‖v‖⁻¹ : ℂ) • v‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hbound := hno ((‖v‖⁻¹ : ℂ) • v) hunit
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hnorm_pos, mul_pow, inv_pow] at hbound
        have hsq : ∑ y : BitString n, ‖φ y‖ ^ 2 = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
        rw [hsq]
        have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm_pos
        have hmul := mul_le_mul_of_nonneg_right hbound hv2.le
        rw [inv_mul_eq_div, div_mul_cancel₀ _ hv2.ne'] at hmul
        simpa only [mul_comm] using hmul
    have hnormΦ : ∑ u : Fin K → Fin (copyWidth n) → Bool,
        ‖tensorPowerApply (singleAmp A n) Φ u‖ ^ 2 = 1 := by
      rw [sum_norm_tensorPowerApply (singleAmp A n) (singleAmp_isometry A n) Φ]
      have h1 : ∑ z : Fin K → BitString n, ‖Φ z‖ ^ 2 = ‖Ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv BitString.blocksEquiv.symm _ _ fun _ => rfl
      have h2 : ‖Ψ‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv
          (Equiv.arrowCongr (Fin.castOrderIso hwlen).toEquiv.symm (Equiv.refl Bool))
          _ _ fun _ => rfl
      rw [h1, h2, hw, one_pow]
    have hmom := sum_pow_card_filter_mul_norm_tensorPowerApply_le (singleAmp A n)
      (accepting (copyWidth n)) (57 / 100) hA (singleAmp_isometry A n) (by norm_num) Φ
      (t := 26 / 25) (by norm_num)
    rw [hnormΦ, mul_one] at hmom
    set μ := fun u : Fin K → Fin (copyWidth n) → Bool =>
      ‖tensorPowerApply (singleAmp A n) Φ u‖ ^ 2
    have hlow : (26 / 25 : ℝ) ^ (T + 1) *
        ∑ u with T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card, μ u ≤
        ∑ u, (26 / 25 : ℝ) ^ (univ.filter fun j => u j ∈ accepting (copyWidth n)).card * μ u := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun u hu => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hu).2) (sq_nonneg _)
    have hdiv :
        ∑ u with T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card, μ u ≤
        ((1 + ((26 / 25 : ℝ) - 1) * (57 / 100)) ^ 100 / (26 / 25 : ℝ) ^ 58) ^ 60 := by
      have hpos : (0 : ℝ) < (26 / 25 : ℝ) ^ (T + 1) := by positivity
      rw [div_pow, ← pow_mul, ← pow_mul, show 100 * 60 = K by omega,
        show 58 * 60 = T + 1 by omega, le_div_iff₀ hpos, mul_comm]
      exact hlow.trans hmom
    exact hdiv.trans (chernoff_const_of_step (by positivity) (by norm_num))
  · norm_num

/-- Product-distribution Chernoff tail: for `K = 6000` independent trials with failure probability
`≤ 41/100`, the probability of at least `2520` failures is at most `1 / 3`. -/
private theorem prod_fail_tail_le {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ} (hK : K = 6000)
    (acc : Finset α) (p : α → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hp_fail : ∑ a ∈ univ \ acc, p a ≤ 41 / 100) :
    ∑ u : Fin K → α with 2520 ≤ (univ.filter fun j => u j ∉ acc).card,
      ∏ j : Fin K, p (u j) ≤ 1 / 3 := by
  have hmom :
      ∑ u : Fin K → α,
        (26 / 25 : ℝ) ^ (univ.filter fun j => u j ∉ acc).card * ∏ j : Fin K, p (u j) ≤
        (1 + ((26 / 25 : ℝ) - 1) * (41 / 100)) ^ K := by
    have hexp :
        ∑ u : Fin K → α,
          (26 / 25 : ℝ) ^ (univ.filter fun j => u j ∉ acc).card * ∏ j : Fin K, p (u j) =
          (∑ a : α, (if a ∉ acc then (26 / 25 : ℝ) else 1) * p a) ^ K := by
      have hpow :
          (∑ a : α, (if a ∉ acc then (26 / 25 : ℝ) else 1) * p a) ^ K =
            ∏ _j : Fin K, ∑ a : α, (if a ∉ acc then (26 / 25 : ℝ) else 1) * p a := by
        simp
      rw [hpow, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    rw [hexp]
    have hbase : ∑ a : α, (if a ∉ acc then (26 / 25 : ℝ) else 1) * p a ≤
        1 + ((26 / 25 : ℝ) - 1) * (41 / 100) := by
      have hrew (a : α) :
          (if a ∉ acc then (26 / 25 : ℝ) else 1) * p a =
            p a + (if a ∉ acc then ((26 / 25 : ℝ) - 1) * p a else 0) := by
        split_ifs <;> ring
      simp_rw [hrew, Finset.sum_add_distrib, hp_sum, ← Finset.sum_filter, ← Finset.mul_sum]
      have hfilt : (univ.filter fun a : α => a ∉ acc) = univ \ acc := by ext a; simp
      rw [hfilt]
      linarith
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun a _ => mul_nonneg (by split_ifs <;> norm_num) (hp_nn a))
      hbase K
  have hlow : (26 / 25 : ℝ) ^ 2520 *
      ∑ u : Fin K → α with 2520 ≤ (univ.filter fun j => u j ∉ acc).card,
        ∏ j : Fin K, p (u j) ≤
      ∑ u : Fin K → α,
        (26 / 25 : ℝ) ^ (univ.filter fun j => u j ∉ acc).card * ∏ j : Fin K, p (u j) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u hu => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hp_nn _))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hu).2)
      (Finset.prod_nonneg fun _ _ => hp_nn _)
  have hdiv :
      ∑ u : Fin K → α with 2520 ≤ (univ.filter fun j => u j ∉ acc).card,
        ∏ j : Fin K, p (u j) ≤
      ((1 + ((26 / 25 : ℝ) - 1) * (41 / 100)) ^ 100 / (26 / 25 : ℝ) ^ 42) ^ 60 := by
    have hpos : (0 : ℝ) < (26 / 25 : ℝ) ^ 2520 := by positivity
    rw [div_pow, ← pow_mul, ← pow_mul, show 100 * 60 = K by omega,
      show 42 * 60 = 2520 by omega, le_div_iff₀ hpos, mul_comm]
    exact hlow.trans hmom
  exact hdiv.trans (chernoff_const_of_step (by positivity) (by norm_num))

/-- Completeness on `1^n` when `(oracleS A n, oracleU A n)` is at least `59/100`-Forrelated:
the `K`-fold product witness `ψ^{⊗ K}` is accepted with probability `≥ 2 / 3`. -/
private theorem ampVerifier_completeness {K T : ℕ} (hK : K = 6000) (hT : T = 3479)
    (A : Set (List Bool)) (x : List Bool) (hx : 1 ≤ x.length) (hall : x.all id = true)
    (hyes : IsAtLeastForrelated (59 / 100) (oracleS A x.length) (oracleU A x.length)) :
    ∃ w : Qubits ((ampVerifier K T).description x.length).witnessLength,
      ‖w‖ = 1 ∧ 2 / 3 ≤ (ampVerifier K T).acceptProb (languageUnitaryOracle A) x w := by
  let n := x.length
  obtain ⟨ψ, hψ, hge⟩ := hyes
  have hwlen : ((ampVerifier K T).description n).witnessLength = K * n :=
    ampVerifier_witnessLength K T hx
  let Φ : (Fin K → BitString n) → ℂ := fun z => ∏ j : Fin K, ψ.ofLp (z j)
  let Ψ : Qubits (K * n) := WithLp.toLp 2 (Φ ∘ BitString.blocksEquiv)
  let w : Qubits ((ampVerifier K T).description n).witnessLength :=
    WithLp.toLp 2 fun z => Ψ.ofLp (z ∘ Fin.cast hwlen.symm)
  have hnorm_w : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ z, ‖w.ofLp z‖ ^ 2 = ∑ z : Fin K → BitString n, ‖Φ z‖ ^ 2 :=
        Fintype.sum_equiv
          ((Equiv.arrowCongr (Fin.castOrderIso hwlen).toEquiv (Equiv.refl Bool)).trans
            BitString.blocksEquiv)
          _ _ fun _ => rfl
      rw [h1]
      have hprod : ∑ z : Fin K → BitString n, ‖Φ z‖ ^ 2 =
          ∏ _j : Fin K, ∑ y : BitString n, ‖ψ.ofLp y‖ ^ 2 := by
        simp only [Φ, norm_prod, ← Finset.prod_pow]
        exact (Fintype.prod_sum fun (_ : Fin K) (y : BitString n) => ‖ψ.ofLp y‖ ^ 2).symm
      rw [hprod]
      simp [← EuclideanSpace.norm_sq_eq, hψ]
    nlinarith [norm_nonneg w]
  refine ⟨w, hnorm_w, ?_⟩
  rw [ampVerifier_acceptProb_pos K T A x hx w, ite_eq_left hall]
  set p : (Fin (copyWidth n) → Bool) → ℝ :=
    fun a => ‖∑ y : BitString n, singleAmp A n a y * ψ.ofLp y‖ ^ 2
  have htp (u : Fin K → Fin (copyWidth n) → Bool) :
      ‖tensorPowerApply (singleAmp A n) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2 =
        ∏ j : Fin K, p (u j) := by
    have hcomp : Ψ.ofLp ∘ BitString.blocksEquiv.symm = Φ := by funext z; simp [Ψ]
    rw [hcomp, tensorPowerApply]
    have hprod : ∑ z : Fin K → BitString n,
        Φ z * ∏ j : Fin K, singleAmp A n (u j) (z j) =
        ∏ j : Fin K, ∑ y : BitString n, singleAmp A n (u j) y * ψ.ofLp y := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Φ, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => mul_comm _ _
    rw [hprod, norm_prod, ← Finset.prod_pow]
  have hΨ_eq :
      (fun z => w.ofLp (z ∘ Fin.cast (ampVerifier_witnessLength K T hx))) = Ψ.ofLp := by
    funext z
    have hcomp : (z ∘ Fin.cast (ampVerifier_witnessLength K T hx)) ∘ Fin.cast hwlen.symm = z := by
      funext i; simp
    simp only [w, hcomp]
  dsimp only
  rw [hΨ_eq]
  rw [show (∑ u : Fin K → Fin (copyWidth n) → Bool with
      T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card,
      ‖tensorPowerApply (singleAmp A n) (Ψ.ofLp ∘ BitString.blocksEquiv.symm) u‖ ^ 2) =
      ∑ u : Fin K → Fin (copyWidth n) → Bool with
        T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card,
        ∏ j : Fin K, p (u j) from Finset.sum_congr rfl fun u _ => htp u]
  have hp_sum : ∑ a : Fin (copyWidth n) → Bool, p a = 1 := by
    have h := singleAmp_isometry A n ψ.ofLp
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow] at h
    exact h
  have hp_fail : ∑ a ∈ univ \ accepting (copyWidth n), p a ≤ 41 / 100 := by
    have hacc : 59 / 100 ≤ ∑ a ∈ accepting (copyWidth n), p a :=
      hge.trans_eq (singleForrelation_acceptProb_eq A hx ψ.ofLp).symm
    have hpart := Finset.sum_add_sum_compl (accepting (copyWidth n)) p
    rw [hp_sum, Finset.compl_eq_univ_sdiff] at hpart
    linarith
  have htot : ∑ u : Fin K → Fin (copyWidth n) → Bool, ∏ j : Fin K, p (u j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin K) a => p a)]
    simp [hp_sum]
  have hpart := Finset.sum_filter_add_sum_filter_not univ
    (fun u : Fin K → Fin (copyWidth n) → Bool =>
      T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card)
    (fun u => ∏ j : Fin K, p (u j))
  rw [htot] at hpart
  have hsub :
      ∑ u : Fin K → Fin (copyWidth n) → Bool with
          ¬(T < (univ.filter fun j => u j ∈ accepting (copyWidth n)).card),
        ∏ j : Fin K, p (u j) ≤
      ∑ u : Fin K → Fin (copyWidth n) → Bool with
          2520 ≤ (univ.filter fun j => u j ∉ accepting (copyWidth n)).card,
        ∏ j : Fin K, p (u j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    have hcard_tot := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin K))) (p := fun j => u j ∈ accepting (copyWidth n))
    rw [Finset.card_univ, Fintype.card_fin] at hcard_tot
    omega
  have hfail := prod_fail_tail_le hK (accepting (copyWidth n)) p (fun _ => sq_nonneg _)
    hp_sum hp_fail
  linarith

end AmplifiedVerifier

end Cslib.Complexity.ClassicalOracleQMA

namespace Cslib.Complexity

open Cslib.Complexity.ClassicalOracleQMA Cslib.Quantum Turing.MultiTapeTM

/-- **Theorem 5.10 (`thm:spectral_forrelation_qma_containment` / `QMA^A` Upper Bound for Spectral
Forrelation)**: for every classical oracle `A : Set (List Bool)` satisfying
`IsSpectralForrelationOracle A`, the unary Spectral Forrelation language
`spectralForrelationLanguage A` lies in `QMAWithUnitaryOracle (languageUnitaryOracle A) encBits`
([BostanciHaferkampNirkheZhandry2026], Section 5.4). -/
theorem spectralForrelationLanguage_mem_QMAWithUnitaryOracle {A : Set (List Bool)}
    (hA : IsSpectralForrelationOracle A) :
    spectralForrelationLanguage A ∈ QMAWithUnitaryOracle (languageUnitaryOracle A) encBits := by
  refine ⟨spectralForrelationVerifier, fun x => ⟨fun hx => ?_, fun hx w hw => ?_⟩⟩
  · simp only [encBits_apply]
    obtain ⟨hlen, hall, hforr⟩ := hx
    have hall_bool : x.all id = true := List.all_eq_true.mpr fun b hb => hall b hb
    exact ampVerifier_completeness (K := ampCopies) (T := ampThreshold) rfl rfl A x hlen
      hall_bool hforr
  · simp only [encBits_apply]
    by_cases hlen : 1 ≤ x.length
    · by_cases hall : x.all id = true
      · have hnot_yes :
            ¬IsAtLeastForrelated (59 / 100) (oracleS A x.length) (oracleU A x.length) :=
          fun hy => hx ⟨hlen, fun b hb => List.all_eq_true.mp hall b hb, hy⟩
        have hno : IsAtMostForrelated (57 / 100) (oracleS A x.length) (oracleU A x.length) :=
          (hA x.length hlen).resolve_left hnot_yes
        exact ampVerifier_soundness (K := ampCopies) (T := ampThreshold) rfl rfl A x hlen hno w hw
      · rw [ampVerifier_acceptProb_pos ampCopies ampThreshold A x hlen w, ite_eq_right hall]
        norm_num
    · have hnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [(ampVerifier ampCopies ampThreshold).acceptProb_nil_of_description_eq
        (languageUnitaryOracle A) (ampVerifier_description_zero ampCopies ampThreshold) w]
      norm_num

/-- Non-vacuity check: the empty classical oracle `∅` satisfies `IsSpectralForrelationOracle ∅`,
so `spectralForrelationLanguage ∅ ∈ QMAWithUnitaryOracle (languageUnitaryOracle ∅) encBits`. -/
private example :
    spectralForrelationLanguage ∅ ∈ QMAWithUnitaryOracle (languageUnitaryOracle ∅) encBits :=
  spectralForrelationLanguage_mem_QMAWithUnitaryOracle fun n _ =>
    Or.inr (by
      have hS : oracleS ∅ n = fun _ => false := by
        funext x; simp [oracleS]
      rw [hS]
      exact isAtMostForrelated_false (by norm_num) _)

end Cslib.Complexity
