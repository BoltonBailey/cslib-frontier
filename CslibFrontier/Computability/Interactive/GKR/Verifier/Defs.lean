/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Interactive.GKR.WordRounds
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Tactic.SuppCases

/-!
# Core definitions and support invariants for word GKR verifiers

Defines the GKR verifier input instance (`Instance`, `encInstance`), soundness budgets
(`layerCost`, `minModulus`), the delegated word verifier (`verifierWithLineCheck`), and shared
internal layer-descent state and support/encoding lemmas under `Cslib.Interactive.GKR.Verifier`.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState)
open Polynomial (evalCoeffListMod)

/-! ### Public instances and soundness budgets -/

/-- Input instance for verifying `C index` over `ZMod modulus`: the circuit index, binary
field modulus `p`, input values `input`, and claimed output values `claimedOutput`. -/
structure Instance (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Field modulus `p` (encoded in binary `encNat`). -/
  modulus : ℕ
  /-- Input gate values ordered by big-endian bit label (`vals[binaryValue a]`), padded with `0`. -/
  input : List ℕ
  /-- Claimed output gate values ordered by big-endian bit label, padded with `0`. -/
  claimedOutput : List ℕ

/-- Tuple encoding of `Instance I` keeping `modulus`, `input`, and `claimedOutput` in binary. -/
enc_structure encInstance (I : Type) (encI : I ↪ List Bool) : Instance I where
  index : encI, modulus : encNat, input : encNatList, claimedOutput : encNatList

/-- Bit length of an instance with the input table removed. It includes the framed family
index, binary field modulus and claimed output supplied to the interactive loop. -/
@[expose]
def Instance.controlLength {I : Type} (encI : I ↪ List Bool) (a : Instance I) : ℕ :=
  2 * ((encI a.index).length + (encNat a.modulus).length) + (encNatList a.claimedOutput).length + 3

/-- The represented output table equals the circuit evaluation on the represented input table. -/
@[expose]
def Instance.CorrectOutputFor {I : Type} (circuit : I → LayeredCircuit)
    (inst : Instance I) : Prop :=
  let C := circuit inst.index
  tableFn inst.modulus (C.width C.depth) inst.claimedOutput =
    C.output (tableFn inst.modulus (C.width 0) inst.input)

/-- The Boolean input and the one-hot target output of the padded arithmetic circuit. -/
@[expose]
def Instance.ofBooleanWord (p : ℕ) (word : List Bool) : Instance ℕ :=
  ⟨word.length, p, word.map Bool.toNat, [1]⟩

/-- Total soundness numerator `1 + width depth + ∑ i < depth, 5 * width i` (including `1` for
fair-coin modular sampling approximation error `≤ 1 / p`). -/
@[expose]
def layerCost (C : LayeredCircuit) : ℕ :=
  1 + C.width C.depth + ((List.range C.depth).map fun i => 5 * C.width i).sum

/-- The modulus threshold `3 * layerCost C` bounds the term `layerCost / modulus` by `1 / 3`.
Delegated line checks contribute up to a further `1 / 100` in
`acceptProb_verifierWithLineCheck_sound`. -/
@[expose]
def minModulus (C : LayeredCircuit) : ℕ :=
  3 * layerCost C

/-! ### Internal layer state and shared cross-module verifier helpers -/

namespace Verifier

/-- Unfolding equation for `minModulus` available to `grind`. -/
@[scoped grind =]
theorem minModulus_def (C : LayeredCircuit) : minModulus C = 3 * layerCost C := rfl

/-- Total scalar challenges drawn across the GKR protocol on `C`. -/
@[expose]
def challengeCount (C : LayeredCircuit) : ℕ :=
  C.width C.depth + ((List.range C.depth).map fun i => 2 * C.width i + 1).sum

/-- Modular table evaluation agrees with `v % p` iff the MLE agrees in `ZMod p`. -/
theorem evalTableMLEMod_eq_mod_iff (p k : ℕ) [NeZero p] (xs r : List ℕ) (v : ℕ) :
    evalTableMLEMod p k xs r = v % p ↔
      eval (vecOfList p k r) (multilinearExtension (tableFn p k xs)) = (v : ZMod p) := by
  rw [← natCast_evalTableMLEMod]
  refine ⟨fun h => by rw [h, ZMod.natCast_mod], fun h => ?_⟩
  have hlt := evalTableMLEMod_lt (Nat.pos_of_ne_zero (NeZero.ne p)) k xs r
  exact (Nat.mod_eq_of_lt hlt).symm.trans ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)

/-- State tracked across the layer-by-layer GKR descent (`depth` down to `0`). -/
structure LayerState where
  /-- Number of layers still to descend. -/
  remaining : ℕ
  /-- Claimed evaluation point at layer `remaining`. -/
  point : List ℕ
  /-- Claimed value `W̃_{remaining}(point) mod p`. -/
  value : ℕ
  /-- Accumulated check bit across completed rounds. -/
  ok : Bool

/-- Read the line polynomial, draw the line challenge, and invoke the delegated checker `check`. -/
@[expose]
noncomputable def lineStepExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) (sc : WordState) : FunctionOracleComp Unit LayerState := do
  let i := st.remaining - 1
  let kIn := (C inst.index).width i
  let y := sc.challenges.take kIn
  let w := (sc.challenges.drop kIn).take kIn
  let raw ← List.take (polyLimit inst.modulus kIn) <$> ProbOracleComp.query ((), [])
  let t ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat t)
  let rs := decodeResidues inst.modulus kIn raw
  (fun lineOk => ⟨i, lineMod inst.modulus kIn y w t,
      evalCoeffListMod inst.modulus t rs, sc.ok && lineOk⟩) <$>
    check ⟨inst.index, i, inst.modulus, st.point, y, w, sc.claim,
      evalCoeffListMod inst.modulus 0 rs, evalCoeffListMod inst.modulus 1 rs⟩

/-- Run sumcheck and its line step to descend one layer. -/
@[expose]
noncomputable def layerExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) : FunctionOracleComp Unit LayerState := do
  let sc ← OracleComp.iterate (2 * (C inst.index).width (st.remaining - 1))
    (sumcheckStep inst.modulus coinWidth) ⟨[], st.value, st.ok⟩
  lineStepExecWith C check inst coinWidth st sc

/-- Sample the output challenge vector and evaluate the claimed output table's MLE. -/
@[expose]
noncomputable def outputPrefix (C : LayeredCircuit) (p cw : ℕ)
    (claimedOutput : List ℕ) : FunctionOracleComp Unit LayerState := do
  let r ← ProbOracleComp.sample (OracleComp.replicate (C.width C.depth) (sampleModNat cw p))
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNatList r)
  pure ⟨C.depth, r, evalTableMLEMod p (C.width C.depth) claimedOutput r, true⟩

end Verifier

open Cslib.Interactive.GKR.Verifier

/-- The GKR sumcheck and line reductions use `check` for each wiring-dependent endpoint
equation. For log-space-uniform wiring and an oracle-PPT `check`,
`exists_time_verifierWithLineCheck` gives a machine implementing this specification. -/
noncomputable def verifierWithLineCheck {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit Bool :=
  let C := circuit inst.index
  let cw := coinBits inst.modulus (challengeCount C)
  if decide (minModulus C ≤ inst.modulus) then do
    let init ← outputPrefix C inst.modulus cw inst.claimedOutput
    (fun final => final.ok && decide (evalTableMLEMod inst.modulus (C.width 0) inst.input
      final.point = final.value % inst.modulus)) <$>
      OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init
  else
    pure false

/-- `verifierWithLineCheck` rejects immediately whenever `inst.modulus` is below
`minModulus (circuit inst.index)`. -/
theorem verifierWithLineCheck_of_lt_minModulus {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    {inst : Instance I} (hlt : inst.modulus < minModulus (circuit inst.index)) :
    verifierWithLineCheck circuit check inst = pure false := by
  simp [verifierWithLineCheck, not_le.mpr hlt]

namespace Verifier

/-- Unfolding `verifierWithLineCheck` when `inst.modulus` meets `minModulus`. -/
theorem verifierWithLineCheck_of_le_minModulus {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    {inst : Instance I} (hmin : minModulus (circuit inst.index) ≤ inst.modulus) :
    let C := circuit inst.index
    let cw := coinBits inst.modulus (challengeCount C)
    verifierWithLineCheck circuit check inst = (do
      let init ← outputPrefix C inst.modulus cw inst.claimedOutput
      (fun final => final.ok && decide (evalTableMLEMod inst.modulus (C.width 0) inst.input
        final.point = final.value % inst.modulus)) <$>
        OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init) := by
  simp only [verifierWithLineCheck, decide_eq_true hmin, ↓reduceIte]

/-- Support invariants for a single `layerExecWith` step: decremented `remaining`, point length,
and bit-length bounds on point entries and value. -/
theorem layerExecWith_support_bounds {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (a : Instance I) (cw : ℕ)
    (st next : LayerState) (h : next ∈ OracleComp.support (layerExecWith C check a cw st)) :
    next.remaining = st.remaining - 1 ∧
      next.point.length = (C a.index).width next.remaining ∧
      (∀ v ∈ next.point, (encNat v).length ≤ (encNat a.modulus).length) ∧
      (encNat next.value).length ≤ (encNat a.modulus).length + 1 := by
  dsimp only [layerExecWith, lineStepExecWith] at h
  supp_cases h with ⟨sc, -, raw, -, t, -, _, -, _, -, rfl⟩
  refine ⟨rfl, length_lineMod .., fun v hv => ?_, evalCoeffListMod_size_le⟩
  rcases Nat.eq_zero_or_pos a.modulus with hzero | hpos
  · simp only [lineMod, hzero, ↓reduceIte, List.mem_replicate] at hv
    exact hv.2 ▸ Nat.zero_le _
  · exact length_encNat_mono (mem_lineMod_lt hpos _ _ _ v hv).le

/-- Every state in the support of `outputPrefix` starts at `remaining = C.depth`. -/
theorem remaining_of_mem_outputPrefix (C : LayeredCircuit) (p cw : ℕ) (vals : List ℕ)
    (init : LayerState) (hinit : init ∈ OracleComp.support (outputPrefix C p cw vals)) :
    init.remaining = C.depth := by
  dsimp only [outputPrefix] at hinit
  supp_cases hinit with ⟨_, -, _, -, rfl⟩
  rfl

end Verifier

end Cslib.Interactive.GKR
