/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle.Basic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle.Internal.Simulation
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Native NL oracle closure: `NL^{NL} = NL`

This module proves the Ruzzo–Simon–Tompa oracle closure theorem `NL^O = NL` for every `O ∈ NL`
(`Cslib.Complexity.NLWithOracle_eq_NL`), its `coNL` and empty-oracle specializations, and the
class-level identity `NL^{NL} = NL` (`Cslib.Complexity.NLWithNLOracle_eq_NL`).

Re-exports the native Ruzzo–Simon–Tompa oracle machine definitions and lower bounds (`NL ⊆ NL^O`,
`O ∈ NL^O`, `Oᶜ ∈ NL^O`) from `LogSpace.Oracle.Basic`.

## Main results

* `Cslib.Complexity.NLWithOracle_subset_NL`, `Cslib.Complexity.NLWithOracle_eq_NL`:
  `NL^O = NL` for every `O ∈ NL encBits`.
* `Cslib.Complexity.NLWithOracle_eq_NL_of_mem_coNL`: `NL^O = NL` for every `O ∈ coNL encBits`.
* `Cslib.Complexity.NLWithOracle_empty`: `NL^∅ = NL`.
* `Cslib.Complexity.NLWithNLOracle_eq_NL`: `NL^{NL} = NL`.

## References

* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
* [R. E. Ladner, N. A. Lynch, *Relativization of Questions About Log Space
  Computability*][LadnerLynch1976]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeNTM.ConfigurationGraph
open NLOracleInternal

/-- **`NL^O ⊆ NL` for every `O ∈ NL`**: each Ruzzo–Simon–Tompa oracle computation collapses via
deterministic logspace simulation of query-writing phases, `O ∈ NL`, `Oᶜ ∈ NL` (by
Immerman–Szelepcsényi), and `reflTransGen_mem_NL`. -/
theorem NLWithOracle_subset_NL {α : Type} {O : Set (List Bool)} (hO : O ∈ NL encBits)
    (enc : α ↪ List Bool) : NLWithOracle O enc ⊆ NL enc := by
  rintro A ⟨k, State, hfin, M, c, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  have ht : ComputableInLogSpace (fun a => oracleV k State c (enc a)) enc encUnary :=
    computableInLogSpace_oracleV (k := k) (State := State) (enc := enc) c
  have hN : ComputableInLogSpace (fun a => oracleV k State c (enc a) + 1) enc encUnary :=
    ComputableInLogSpace.unaryAdd ht (ComputableInLogSpace.const 1)
  have hs : ComputableInLogSpace
      (fun a => oracleID (oracleRadix State c (enc a))
        (FiniteCfg.init (k := k) M.initial (enc a)) none) enc encUnary := by
    have hR := computableInLogSpace_oracleRadix (State := State) (enc := enc) c
    have hpack : ComputableInLogSpace
        (fun a => Cslib.Radix.pack (oracleRadix State c (enc a))
          (registers (FiniteCfg.init (k := k) M.initial (enc a)))) enc encUnary :=
      computableInLogSpace_pack hR fun r => by
        cases r <;> (simp only [registers, FiniteCfg.init]; exact ComputableInLogSpace.const _)
    simpa [oracleID, vertexID, symbolCode] using
      ComputableInLogSpace.unaryMul (ComputableInLogSpace.const 3) hpack
  have hreach := reflTransGen_mem_NL hN hs ht (macroEdge_mem_NL (enc := enc) M hO c)
  have hset : A = {a |
      let s := oracleID (oracleRadix State c (enc a))
        (FiniteCfg.init (k := k) M.initial (enc a)) none
      let N := oracleV k State c (enc a) + 1
      s < N ∧ oracleV k State c (enc a) < N ∧
      Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ MacroEdge M O c (enc a) u v)
        s (oracleV k State c (enc a))} := by
    ext a
    obtain ⟨hsp, htm, hdet, hiff⟩ := hdec a
    exact hiff.trans (oracleAccepts_iff_macroReachable hsp htm hdet)
  rw [hset]
  exact hreach

/-- **Every `NL` oracle adds nothing to `NL`: `NL^O = NL`** for `O ∈ NL encBits`. -/
theorem NLWithOracle_eq_NL {α : Type} {O : Set (List Bool)} (hO : O ∈ NL encBits)
    (enc : α ↪ List Bool) : NLWithOracle O enc = NL enc :=
  (NLWithOracle_subset_NL hO enc).antisymm (NL_subset_NLWithOracle O enc)

/-- **Every `coNL` oracle adds nothing to `NL`: `NL^O = NL`** for `O ∈ coNL encBits`, combining
`NLWithOracle_eq_NL` with Immerman–Szelepcsényi (`NL = coNL`). -/
theorem NLWithOracle_eq_NL_of_mem_coNL {α : Type} {O : Set (List Bool)} (hO : O ∈ coNL encBits)
    (enc : α ↪ List Bool) : NLWithOracle O enc = NL enc :=
  NLWithOracle_eq_NL (NL_eq_coNL ▸ hO) enc

/-- **`NL` relative to the empty oracle is `NL`.** -/
@[simp] theorem NLWithOracle_empty {α : Type} (enc : α ↪ List Bool) :
    NLWithOracle ∅ enc = NL enc :=
  NLWithOracle_eq_NL (L_subset_NL ⟨fun _ => false, ComputableInLogSpace.const false, by simp⟩) enc

/-- **Native `NL` oracle closure: `NL^{NL} = NL`.** -/
theorem NLWithNLOracle_eq_NL {α : Type} (enc : α ↪ List Bool) :
    NLWithNLOracle enc = NL enc := by
  refine Set.Subset.antisymm ?_ (NL_subset_NLWithNLOracle enc)
  intro A hA
  simp only [NLWithNLOracle, Set.mem_iUnion] at hA
  obtain ⟨O, hO, hAO⟩ := hA
  exact NLWithOracle_subset_NL hO enc hAO

end Cslib.Complexity
