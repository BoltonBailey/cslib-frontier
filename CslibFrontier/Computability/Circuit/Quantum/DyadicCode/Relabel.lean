/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel

import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Relabelling dyadic-gate-code wires

`Cslib.Quantum.DyadicGateCode.relabel` applies a total map `ρ : ℕ → ℕ` of wire labels to the target
and control wires of a `DyadicGateCode`, mirroring `PhaseGateCode.relabel`
(`CslibFrontier/Computability/Circuit/Quantum/PhaseCode/Relabel.lean`). When `ρ` agrees on `Fin m`
with a register embedding `e : Fin m ↪ Fin N`, decoding a well-formed relabelled code list maps the
decoded circuit along `e` (`Cslib.Quantum.Circuit.ofDyadicCodes_map_relabel`), enabling
non-contiguous and wire-reversed register layouts.

## Main definitions

* `Cslib.Quantum.DyadicGateCode.relabel`: relabel every wire named by a dyadic gate code.

## Main results

* `Cslib.Quantum.DyadicGateCode.WellFormed.mono`: widening a register preserves well-formedness.
* `Cslib.Quantum.DyadicGateCode.toPlacedGate?_relabel`: decoding one well-formed relabelled code
  maps its placed gate along the embedding.
* `Cslib.Quantum.DyadicGateCode.WellFormed.relabel`: relabelling along a register embedding
  preserves well-formedness.
* `Cslib.Quantum.Circuit.ofDyadicCodes_map_relabel`: decoding a well-formed relabelled code list
  maps the decoded circuit along the embedding.
* `Cslib.Quantum.DyadicGateCode.computableInPolyTime_relabel`: relabelling by a polynomial-time
  unary wire map runs in polynomial time.
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM

namespace DyadicGateCode

/-- Relabel every target and control wire index of a `DyadicGateCode` by `ρ`. -/
@[expose] def relabel (ρ : ℕ → ℕ) : DyadicGateCode → DyadicGateCode
  | .base c => .base (c.relabel ρ)
  | .rotZ t num logDen => .rotZ (ρ t) num logDen
  | .rotY t num logDen => .rotY (ρ t) num logDen
  | .ctrlPhase c t num logDen => .ctrlPhase (ρ c) (ρ t) num logDen

@[simp] theorem relabel_id (g : DyadicGateCode) : g.relabel id = g := by
  cases g <;> simp [relabel]

/-- A well-formed dyadic gate code on `m` qubits remains well formed on any register of width
`N ≥ m`. -/
theorem WellFormed.mono {m N : ℕ} (h : m ≤ N) {g : DyadicGateCode} (hg : g.WellFormed m) :
    g.WellFormed N :=
  shift_zero g ▸ hg.shift (offset := 0) ((Nat.zero_add m).trans_le h)

/-- Decoding a well-formed relabelled `DyadicGateCode` maps its placed gate along the register
embedding `e` with which `ρ` agrees on `Fin m`. -/
theorem toPlacedGate?_relabel {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : DyadicGateCode} (hg : g.WellFormed m) :
    toPlacedGate? N (g.relabel ρ) = (toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  cases g with
  | base c => exact PhaseGateCode.toPlacedGate?_relabel e ρ hρ hg
  | rotZ t num logDen | rotY t num logDen =>
    have ht : t < m := hg
    have hpt : ρ t = (e ⟨t, ht⟩ : ℕ) := hρ ⟨t, ht⟩
    have ht' : ρ t < N := hpt ▸ (e ⟨t, ht⟩).isLt
    simp only [relabel, toPlacedGate?, ht, ht', ↓reduceDIte, Option.map_some, Option.some.injEq,
      PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => Fin.ext hpt
  | ctrlPhase c t num logDen =>
    obtain ⟨hc, ht, hne⟩ := hg
    have hpc : ρ c = (e ⟨c, hc⟩ : ℕ) := hρ ⟨c, hc⟩
    have hpt : ρ t = (e ⟨t, ht⟩ : ℕ) := hρ ⟨t, ht⟩
    have hne' : ρ c ≠ ρ t := fun h => hne <|
      congrArg Fin.val (e.injective (Fin.ext (hpc.symm.trans (h.trans hpt))))
    have h' : ρ c < N ∧ ρ t < N ∧ ρ c ≠ ρ t :=
      ⟨hpc ▸ (e ⟨c, hc⟩).isLt, hpt ▸ (e ⟨t, ht⟩).isLt, hne'⟩
    simp only [relabel, toPlacedGate?, dite_eq_left (⟨hc, ht, hne⟩ : c < m ∧ t < m ∧ c ≠ t),
      dite_eq_left h', Option.map_some, Option.some.injEq, PlacedGate.mapWires, PlacedGate.mk.injEq,
      heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => by
      fin_cases i <;> exact Fin.ext (by first | exact hpc | exact hpt)

/-- Remapping a well-formed dyadic gate code by `ρ` agreeing with an embedding `Fin m ↪ Fin N`
stays well formed on `N` qubits. -/
theorem WellFormed.relabel {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : DyadicGateCode} (hg : g.WellFormed m) :
    (g.relabel ρ).WellFormed N := by
  rw [← isSome_toPlacedGate?_iff, toPlacedGate?_relabel e ρ hρ hg, Option.isSome_map]
  exact isSome_toPlacedGate?_iff.mpr hg

private theorem computableInPolyTime_relabel_base {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : γ × PhaseGateCode => base (p.2.relabel (ρ p.1)))
      (encProd enc encPhaseGateCode) encDyadicGateCode := by
  have hctrls : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.gate.controls.map (ρ p.1))
      (encProd enc encPhaseGateCode) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) (hρ.comp
      (show ComputableInPolyTime (fun p : (γ × PhaseGateCode) × ℕ => (p.1.1, p.2))
        (encProd (encProd enc encPhaseGateCode) encUnary) (encProd enc encUnary) by polytime))
  have htgt := hρ.comp (show ComputableInPolyTime (fun p : γ × PhaseGateCode =>
    (p.1, p.2.gate.target)) (encProd enc encPhaseGateCode) (encProd enc encUnary) by polytime)
  have hrel : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.relabel (ρ p.1))
      (encProd enc encPhaseGateCode) encPhaseGateCode := by
    change ComputableInPolyTime (fun p : γ × PhaseGateCode =>
      (⟨p.2.isPhase, ⟨p.2.gate.isHadamard, ρ p.1 p.2.gate.target,
        p.2.gate.controls.map (ρ p.1)⟩⟩ : PhaseGateCode)) _ _
    fun_prop
  fun_prop

private theorem computableInPolyTime_relabel_rot {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary)
    (rot : ℕ → ℤ → ℕ → DyadicGateCode)
    (hrot : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => rot p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encIntBin encUnary)) encDyadicGateCode) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × ℤ × ℕ) => rot (ρ p.1 p.2.1) p.2.2.1 p.2.2.2)
      (encProd enc (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
  have htgt := hρ.comp (show ComputableInPolyTime (fun p : γ × (ℕ × ℤ × ℕ) => (p.1, p.2.1))
    (encProd enc (encProd encUnary (encProd encIntBin encUnary))) (encProd enc encUnary) by
      polytime)
  have hargs : ComputableInPolyTime
      (fun p : γ × (ℕ × ℤ × ℕ) => (ρ p.1 p.2.1, p.2.2.1, p.2.2.2))
      (encProd enc (encProd encUnary (encProd encIntBin encUnary)))
      (encProd encUnary (encProd encIntBin encUnary)) := by
    fun_prop
  exact hrot.comp hargs

private theorem computableInPolyTime_relabel_pair {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInPolyTime (fun p : γ × DyadicGateCode => p.2.relabel (ρ p.1))
      (encProd enc encDyadicGateCode) encDyadicGateCode := by
  have hctrl : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ × ℤ × ℕ) =>
        ctrlPhase (ρ p.1 p.2.1) (ρ p.1 p.2.2.1) p.2.2.2.1 p.2.2.2.2)
      (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      encDyadicGateCode := by
    have hc := hρ.comp (show ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℤ × ℕ) => (p.1, p.2.1))
      (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      (encProd enc encUnary) by polytime)
    have ht := hρ.comp (show ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℤ × ℕ) => (p.1, p.2.2.1))
      (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      (encProd enc encUnary) by polytime)
    fun_prop
  refine (encDyadicGateCode_elim_polyTime (computableInPolyTime_relabel_base hρ)
    (computableInPolyTime_relabel_rot hρ rotZ (by fun_prop))
    (computableInPolyTime_relabel_rot hρ rotY (by fun_prop)) hctrl).of_enc_eq fun ⟨_, g⟩ =>
      congrArg encDyadicGateCode (by cases g <;> rfl)

/-- Relabelling a computed `DyadicGateCode` by a computed unary wire map runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_relabel {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ} {g : γ → DyadicGateCode}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary)
    (hg : ComputableInPolyTime g enc encDyadicGateCode) :
    ComputableInPolyTime (fun x => (g x).relabel (ρ x)) enc encDyadicGateCode :=
  (computableInPolyTime_relabel_pair hρ).comp (ComputableInPolyTime.id'.prod hg)

end DyadicGateCode

/-- Decoding a well-formed relabelled `DyadicGateCode` list maps the decoded circuit along `e`. -/
theorem Circuit.ofDyadicCodes_map_relabel {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    Circuit.ofDyadicCodes N (gs.map (DyadicGateCode.relabel ρ)) =
      (Circuit.ofDyadicCodes m gs).mapWires e := by
  simp only [Circuit.ofDyadicCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr rfl fun g hg => DyadicGateCode.toPlacedGate?_relabel e ρ hρ (hgs g hg)

end Cslib.Quantum
