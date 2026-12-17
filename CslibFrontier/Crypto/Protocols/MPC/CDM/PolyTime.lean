/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.CDM
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.MPC.CDM.Multiplicative
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Joint Privacy and Uniform Strict-PPT Simulation for CDM Multiplication

This module closes two open gaps from `CslibFrontier.Crypto.Protocols.MPC.CDM` (#5829, #5293):

1. **Joint view-and-output privacy (`idealJoint` vs `realJoint`) for `CDM.mulProtocol`:**
   `mulFunctionality P ρ` reshares the sum of local products `∑ s, localProduct P ρ s u_s v_s`
   under a fresh uniform `LinearKey P` (agreeing with a uniform sharing of `a * b` whenever
   `IsMultiplicative P ρ`, via `eval_mulFunctionality_linearShare`). For any coalition `I` rejected
   by `P` with an honest party (`I ≠ Finset.univ`, automatic whenever `P.Accepts Finset.univ` and
   in particular whenever `IsMultiplicative P ρ`), the deterministic-pivot simulator `mulSim P ρ I`
   reproduces `(mulProtocol P ρ).realJoint noOracleWorld I uv` identically
   (`idealJoint_mulFunctionality_eq_realJoint`), yielding threshold `PerfectSemiHonestPrivateLe`
   (`perfectSemiHonestPrivateLe_mulProtocol`) and concrete `0`-error
   `Game.IndistinguishableWithin` (`mulProtocol_joint_indistinguishableWithin`).
   Conversely, joint `idealJoint = realJoint` is provably impossible for any accepted coalition
   `P.Accepts I` with at least two honest parties (`2 ≤ Iᶜ.card`) when individual honest local
   products can vary while fixing their total sum
   (`not_exists_sim_idealJoint_mulFunctionality_of_accepts`).

2. **Uniform strict-PPT simulation over encoded prime fields `ZMod q`:**
   Because `mulSim` performs only modular matrix-vector products, dot products, vector sums, and
   uniform field-element draws (no runtime Gaussian elimination), its word-level algorithm
   `cdmMulSimWords` is certified `IsPPTOn` uniformly across security parameter `n`, binary field
   modulus `q`, party count `m`, corruption indicator `corrupt`, span-program dimensions
   `(tailDim, rowDim)`, matrices `(matrices, recomb)`, and coalition `(inputs, outputs)`
   (`isPPTOn_cdmMulSimWords`).

3. **Asymptotic and concrete `ProtocolFamily` security for `cdmMulFamily m`:**
   For fixed party count `m` and static coalition `I` (matching `ProtocolFamily m` in
   `CslibFrontier.Crypto.Protocols.MPC.Asymptotic`), `cdmMulSimApprox m I` draws `m * tailDim`
   modular residues via `ProbComp.sampleModNat (n + m * tailDim + q.size) q`, giving a
   `SimulatorFamily.IsPPT` family (`isPPT_cdmMulSimApprox`) within statistical distance `1 / 2 ^ n`
   of `mulSim` (`closeTo_cdmMulSimApprox`), hence unconditional `SemiHonestWithin`
   (`cdmMulFamily_semiHonestWithin`) and `SemiHonestSecure` (`cdmMulFamily_semiHonestSecure`)
   whenever `setup` supports `¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0)`. When every supported
   modulus is `2` (`ZMod 2`), `sampleModNat w 2` is exact for `1 ≤ w`, giving `0`-error PPT
   simulation (`cdmMulFamily_semiHonestWithin_zmod2`).

## Scope

* No `CslibFrontierResults/` claim or primary-source locator is asserted here (#5829).
* `cdmMulSimWords` is uniform in `(n, q, m, corrupt, tailDim, rowDim, matrices, recomb, inputs,
  outputs)`; `cdmMulFamily m` / `cdmMulEncoding m` / `cdmMulSimApprox m I` follow `ProtocolFamily m`
  by fixing `m` and static coalition `I` at the type level while keeping all other parameters
  uniform on the tape.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDM.mulFunctionality`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmPivot`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulSim`: ideal multiplication functionality and exact joint
  simulator for `mulProtocol`.
* `Cslib.Crypto.Protocols.MPC.CDM.CDMWordSimInput`,
  `Cslib.Crypto.Protocols.MPC.CDM.CDMPartyViewWords`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulSimWords`: uniform word-level simulator and encodings.
* `Cslib.Crypto.Protocols.MPC.CDM.CDMDesc`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulFamily`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulEncoding`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulSimApprox`: typed protocol family, machine encoding, and
  strict-PPT approximate simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.CDM.idealJoint_mulFunctionality_eq_realJoint`,
  `Cslib.Crypto.Protocols.MPC.CDM.idealJoint_mulFunctionality_eq_realJoint_of_isMultiplicative`,
  `Cslib.Crypto.Protocols.MPC.CDM.perfectSemiHonestPrivateLe_mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol_joint_indistinguishableWithin`: exact joint privacy
  and threshold/concrete security for `mulProtocol`.
* `Cslib.Crypto.Protocols.MPC.CDM.not_exists_sim_idealJoint_mulFunctionality_of_accepts`:
  joint-simulation impossibility for accepted coalitions with varying honest local products.
* `Cslib.Crypto.Protocols.MPC.CDM.isPPTOn_cdmMulSimWords`: uniform strict-PPT certificate for the
  word-level simulator.
* `Cslib.Crypto.Protocols.MPC.CDM.isPPT_cdmMulSimApprox`,
  `Cslib.Crypto.Protocols.MPC.CDM.closeTo_cdmMulSimApprox`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulFamily_semiHonestWithin`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulFamily_semiHonestWithin_zmod2`,
  `Cslib.Crypto.Protocols.MPC.CDM.cdmMulFamily_semiHonestSecure`: `SimulatorFamily.IsPPT`,
  statistical distance `1 / 2 ^ n` (exact `0` for `ZMod 2`), and `SemiHonestSecure`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CDM

open Cslib Cslib.Circuits Cslib.Probability Cslib.ProbComp
open Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.MPC
open Turing.MultiTapeTM
open scoped NNReal ENNReal Matrix

/-! ### Part 1: Joint view-and-output privacy for `mulProtocol` -/

section JointAlgebra

variable {F : Type} [Field F] {m : ℕ}

/-- Deterministic honest pivot party outside `I`, returning `none` only when `I = Finset.univ`. -/
@[expose] noncomputable def cdmPivot (m : ℕ) (I : Finset (Fin m)) : Option (Fin m) :=
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  (List.finRange m).find? fun j => !decide (j ∈ I)

private theorem cdmPivot_spec {m : ℕ} (I : Finset (Fin m)) {j₀ : Fin m}
    (hj₀ : cdmPivot m I = some j₀) : j₀ ∉ I := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have h := (List.find?_eq_some_iff_append.mp hj₀).1
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h

private theorem cdmPivot_ne_none {m : ℕ} (I : Finset (Fin m)) (hne : I ≠ Finset.univ) :
    ∃ j₀ : Fin m, cdmPivot m I = some j₀ ∧ j₀ ∉ I := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have hex : ∃ j ∈ List.finRange m, (!decide (j ∈ I)) = true := by
    by_contra! h
    apply hne
    refine Finset.eq_univ_of_forall fun j => ?_
    by_contra hjI
    exact h j (List.mem_finRange j) (by simp only [hjI, decide_false, Bool.not_false])
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  exact ⟨j₀, hj₀, cdmPivot_spec I hj₀⟩

private noncomputable def cdmSumSplitEquiv {m : ℕ} (K : Type) [AddCommGroup K] (j₀ : Fin m) :
    (Fin m → K) ≃ K × ((s : {s : Fin m // s ≠ j₀}) → K) where
  toFun κ := (∑ s, κ s, fun s => κ s.val)
  invFun p s :=
    if hs : s = j₀ then p.1 - ∑ s' : {s' : Fin m // s' ≠ j₀}, p.2 s' else p.2 ⟨s, hs⟩
  left_inv κ := by
    ext s
    by_cases hs : s = j₀
    · subst hs
      dsimp only
      simp only [↓reduceDIte]
      have hsum : ∑ s' : {s' : Fin m // s' ≠ s}, κ s'.val =
          ∑ s' ∈ Finset.univ.erase s, κ s' := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase s)]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun t => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]) _ _ fun _ => rfl
      rw [hsum, ← Finset.add_sum_erase Finset.univ κ (Finset.mem_univ s), add_sub_cancel_right]
    · simp only [hs, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨kTot, rest⟩
    refine Prod.ext ?_ (funext fun ⟨s, hs⟩ => by simp only [hs, ↓reduceDIte])
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceDIte]
    have hrest : ∑ s' ∈ Finset.univ.erase j₀,
        (if hs : s' = j₀ then kTot - ∑ t, rest t else rest ⟨s', hs⟩) =
        ∑ t : {t : Fin m // t ≠ j₀}, rest t := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun t => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]) _ rest fun x => ?_
      have hne : x.val ≠ j₀ := (Finset.mem_erase.mp x.property).1
      simp only [Equiv.subtypeEquivRight_apply, hne, ↓reduceDIte]
    rw [hrest, sub_add_cancel]

private noncomputable def cdmNonPivotInbox (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) (j₀ : Fin m)
    (uv : (i : Fin m) → MulInput P i) (rest : {s : Fin m // s ≠ j₀} → LinearKey P)
    (s i : Fin m) : LinearShare P i :=
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  if hs0 : s = j₀ then 0
  else if s ∈ I then subShare P ρ s (uv s) (rest ⟨s, hs0⟩) i
  else linearShare P (rest ⟨s, hs0⟩) 0 i

private noncomputable def cdmPivotJoint (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) {j₀ : Fin m} (hj₀ : j₀ ∉ I)
    (uv : (i : Fin m) → MulInput P i) (kTot : LinearKey P)
    (rest : {s : Fin m // s ≠ j₀} → LinearKey P) :
    ((i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) ×
    ((i : Fin m) → LinearShare P i) :=
  let L := ∑ s', localProduct P ρ s' (uv s').fst (uv s').snd
  (fun i =>
    mulViewOf P i.val (uv i.val) (rest ⟨i.val, fun h => hj₀ (h ▸ i.property)⟩) fun s =>
      if s = j₀ then
        linearShare P kTot L i.val -
          ∑ s' ∈ Finset.univ.erase j₀, cdmNonPivotInbox P ρ I j₀ uv rest s' i.val
      else cdmNonPivotInbox P ρ I j₀ uv rest s i.val,
   fun j => linearShare P kTot L j)

private def mulInboxOfReceived (P : MonotoneSpanProgram F (Fin m)) (i : Fin m)
    (recv : (allToAllSchedule m (spec := noOracleSpec) (SubShares P)).Received i) :
    Fin m → LinearShare P i :=
  fun s => sumReceivedMsgs (spec := noOracleSpec) (allPairs m) i recv s i

private theorem mulInboxOfReceived_mulViewOf (P : MonotoneSpanProgram F (Fin m)) (i : Fin m)
    (uv_i : MulInput P i) (κ_i : LinearKey P) (inbox_i : Fin m → LinearShare P i) :
    mulInboxOfReceived P i (mulViewOf P i uv_i κ_i inbox_i).received = inbox_i := by
  ext s
  simp only [mulInboxOfReceived, mulViewOf, sumReceivedMsgs_receivedScheduleOfInbox,
    Pi.single_eq_same]

private theorem cdmPivotJoint_eq_of_split (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) {j₀ : Fin m} (hj₀ : j₀ ∉ I)
    (uv : (i : Fin m) → MulInput P i) (kTot a : LinearKey P)
    (rest : {s : Fin m // s ≠ j₀} → LinearKey P) :
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    let κ := (Equiv.piSplitAt j₀ (fun _ : Fin m => LinearKey P)).symm (a, rest)
    let np (s : Fin m) (i : I) :=
      if _ : s ∈ I then subShare P ρ s (uv s) (κ s) i.val else linearShare P (κ s) 0 i.val
    ((fun i : I =>
        mulViewOf P i.val (uv i.val) (κ i.val) fun s =>
          if s = j₀ then
            linearShare P kTot (∑ s', localProduct P ρ s' (uv s').fst (uv s').snd) i.val -
              ∑ s' ∈ Finset.univ.erase j₀, np s' i
          else np s i),
      fun j => linearShare P kTot (∑ s', localProduct P ρ s' (uv s').fst (uv s').snd) j) =
      cdmPivotJoint P ρ I hj₀ uv kTot rest := by
  intro κ np
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
  have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
  have hi_eq : κ i = rest ⟨i, hne⟩ := by
    simp only [κ, Equiv.piSplitAt_symm_apply, hne, ↓reduceDIte]
  have hnp : ∀ s' (hs' : s' ≠ j₀),
      np s' ⟨i, hi⟩ = cdmNonPivotInbox P ρ I j₀ uv rest s' i := by
    intro s' hs'
    have hs'_eq : κ s' = rest ⟨s', hs'⟩ := by
      simp only [κ, Equiv.piSplitAt_symm_apply, hs', ↓reduceDIte]
    by_cases hs'I : s' ∈ I <;>
      simp only [np, cdmNonPivotInbox, hs', ↓reduceDIte, hs'I, ↓reduceIte, hs'_eq]
  rw [cdmPivotJoint]
  dsimp only
  rw [hi_eq]
  refine congrArg (mulViewOf P i (uv i) (rest ⟨i, hne⟩)) (funext fun s => ?_)
  by_cases hs0 : s = j₀
  · simp only [hs0, ↓reduceIte]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun s' hs' =>
      hnp s' (Finset.mem_erase.mp hs').1)
  · simp only [hs0, ↓reduceIte, hnp s hs0]

end JointAlgebra

section JointPrivacy

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

/-- Ideal multiplication-gate functionality for `P` and `ρ`: given share pairs `uv`, samples a
fresh uniform key `k : LinearKey P` and delivers each party `i`'s `P`-share of the total local
product `∑ s, localProduct P ρ s (uv s).fst (uv s).snd`. -/
@[expose] noncomputable def mulFunctionality (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) : Functionality m (MulInput P) (fun i => LinearShare P i) :=
  fun uv => do
    let k ← ProbComp.uniform (LinearKey P)
    return fun i =>
      linearShare P k (∑ s, localProduct P ρ s (uv s).fst (uv s).snd) i

/-- When `IsMultiplicative P ρ` and `uv` shares `a` and `b`, `mulFunctionality P ρ uv` outputs a
uniform `P`-sharing of `a * b`. -/
theorem eval_mulFunctionality_linearShare (P : MonotoneSpanProgram F (Fin m))
    {ρ : ProductRecombination P} (hρ : IsMultiplicative P ρ) (k₁ k₂ : LinearKey P) (a b : F) :
    ProbComp.eval (mulFunctionality P ρ
        fun i => (linearShare P k₁ a i, linearShare P k₂ b i)) =
      (PMF.uniformOfFintype (LinearKey P)).map fun k i => linearShare P k (a * b) i := by
  simp only [mulFunctionality, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    hρ.sum_localProduct_linearShare]

/-- Exact joint coalition simulator for `mulProtocol P ρ`: from `uvI` and `yI`, picks the first
honest party `j₀` outside `I` via `cdmPivot m I`, samples keys `κ` for all parties, lets `I` send
real sub-shares and honest non-pivots send shares of `0`, and sets `j₀`'s sub-share to party `i`
as `yI i` minus the sum of all other sub-shares addressed to `i`. -/
@[expose] noncomputable def mulSim (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) (uvI : (i : I) → MulInput P i)
    (yI : (i : I) → LinearShare P i) :
    ProbComp ((i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) :=
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  match cdmPivot m I with
  | some j₀ => do
    let κ ← ProbComp.uniform (Fin m → LinearKey P)
    let nonPivotInbox (s : Fin m) (i : I) : LinearShare P i.val :=
      if hs : s ∈ I then subShare P ρ s (uvI ⟨s, hs⟩) (κ s) i.val
      else linearShare P (κ s) 0 i.val
    return fun i =>
      mulViewOf P i.val (uvI i) (κ i.val) fun s =>
        if s = j₀ then yI i - ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' i
        else nonPivotInbox s i
  | none => pure fun i => mulViewOf P i.val (uvI i) 0 0

private theorem idealJoint_mulSim_pivot (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) {j₀ : Fin m}
    (hpiv : cdmPivot m I = some j₀) (hj₀ : j₀ ∉ I) (uv : (i : Fin m) → MulInput P i) :
    ProbComp.eval (idealJoint (mulFunctionality P ρ) I (mulSim P ρ I) uv) =
      (PMF.uniformOfFintype (LinearKey P)).bind fun kTot =>
        (PMF.uniformOfFintype ({s : Fin m // s ≠ j₀} → LinearKey P)).map
          (cdmPivotJoint P ρ I hj₀ uv kTot) := by
  simp only [eval_idealJoint, mulFunctionality, mulSim, hpiv, bind_pure_comp,
    ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map, Finset.restrict]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (LinearKey P))) (funext fun kTot => ?_)
  rw [← (PMF.uniformOfFintype (LinearKey P)).bind_const
    ((PMF.uniformOfFintype _).map (cdmPivotJoint P ρ I hj₀ uv kTot))]
  relabel_uniform ← (Equiv.piSplitAt j₀ (fun _ : Fin m => LinearKey P)).symm with p
  exact cdmPivotJoint_eq_of_split P ρ I hj₀ uv kTot p.1 p.2

private theorem realJoint_mulProtocol_pivot (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    {j₀ : Fin m} (hj₀ : j₀ ∉ I) (uv : (i : Fin m) → MulInput P i) :
    (mulProtocol P ρ).realJoint noOracleWorld I uv =
      (PMF.uniformOfFintype (LinearKey P)).bind fun kTot =>
        (PMF.uniformOfFintype ({s : Fin m // s ≠ j₀} → LinearKey P)).map
          (cdmPivotJoint P ρ I hj₀ uv kTot) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hI
  rw [Protocol.realJoint, evalWith_mulProtocol, PMF.map_comp]
  let δ : {s : Fin m // s ≠ j₀} → LinearKey P := fun s =>
    if s.val ∈ I then 0 else localProduct P ρ s.val (uv s.val).fst (uv s.val).snd • Fin.tail x
  let e := cdmSumSplitEquiv (LinearKey P) j₀
  let shift : LinearKey P × ({s : Fin m // s ≠ j₀} → LinearKey P) ≃
      LinearKey P × ({s : Fin m // s ≠ j₀} → LinearKey P) :=
    ⟨fun p => (p.1, p.2 - δ), fun p => (p.1, p.2 + δ),
      fun _ => Prod.ext rfl (sub_add_cancel _ _), fun _ => Prod.ext rfl (add_sub_cancel_right _ _)⟩
  relabel_uniform ← (e.trans shift).symm with p
  rcases p with ⟨kTot, rest⟩
  have hshift : shift.symm (kTot, rest) = (kTot, rest + δ) := rfl
  simp only [Equiv.symm_trans_apply, hshift, cdmPivotJoint, Prod.map_apply, id_eq]
  have hsumK : ∑ s : Fin m, (e.symm (kTot, rest + δ)) s = kTot :=
    congrArg Prod.fst (e.apply_symm_apply (kTot, rest + δ))
  have hY : (fun j => ∑ s : Fin m, subShare P ρ s (uv s) ((e.symm (kTot, rest + δ)) s) j) =
      fun j => linearShare P kTot (∑ s', localProduct P ρ s' (uv s').fst (uv s').snd) j :=
    funext fun j => (sum_linearShare P Finset.univ _ _ j).trans (by rw [hsumK])
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) hY
  dsimp only [Finset.restrict]
  have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
  have hκi : (e.symm (kTot, rest + δ)) i = rest ⟨i, hne⟩ := by
    simp only [e, cdmSumSplitEquiv, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte, Pi.add_apply, δ,
      hi, ↓reduceIte, add_zero]
  have hz0 : linearShare P (Fin.tail x) 1 i = 0 := by
    rw [linearShare, ← hx0, Fin.cons_self_tail, hx i hi]
  have hrest_eq : ∀ s' (hs' : s' ≠ j₀),
      subShare P ρ s' (uv s') ((e.symm (kTot, rest + δ)) s') i =
        cdmNonPivotInbox P ρ I j₀ uv rest s' i := by
    intro s' hs'
    rw [show (e.symm (kTot, rest + δ)) s' = (rest + δ) ⟨s', hs'⟩ by
      simp only [e, cdmSumSplitEquiv, Equiv.coe_fn_symm_mk, hs', ↓reduceDIte]]
    by_cases hs'I : s' ∈ I
    · simp only [cdmNonPivotInbox, hs', ↓reduceDIte, hs'I, ↓reduceIte, Pi.add_apply, δ, add_zero]
    · simp only [cdmNonPivotInbox, hs', ↓reduceDIte, hs'I, ↓reduceIte, subShare, Pi.add_apply, δ]
      let c := localProduct P ρ s' (uv s').fst (uv s').snd
      have hsm := linearShare_smul P c (Fin.tail x) 1 i
      rw [mul_one, hz0, smul_zero] at hsm
      have hadd := linearShare_add P (rest ⟨s', hs'⟩) (c • Fin.tail x) 0 c i
      rwa [zero_add, hsm, add_zero] at hadd
  rw [hκi]
  refine congrArg (mulViewOf P i (uv i) (rest ⟨i, hne⟩)) (funext fun s => ?_)
  by_cases hs0 : s = j₀
  · subst hs0
    simp only [↓reduceIte]
    have hsum_i := sum_linearShare P Finset.univ (e.symm (kTot, rest + δ))
      (fun s' => localProduct P ρ s' (uv s').fst (uv s').snd) i
    rw [hsumK, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)] at hsum_i
    rw [Finset.sum_congr rfl fun s' hs' => (hrest_eq s' (Finset.mem_erase.mp hs').1).symm,
      ← hsum_i]
    exact (add_sub_cancel_right _ _).symm
  · simp only [hs0, ↓reduceIte]
    exact hrest_eq s hs0

/-- **Exact joint view-and-output privacy of `CDM.mulProtocol`**: for every coalition `I` rejected
by `P` that omits at least one party (`I ≠ Finset.univ`), `idealJoint` with `mulFunctionality P ρ`
and `mulSim P ρ I` reproduces `(mulProtocol P ρ).realJoint noOracleWorld I uv` identically. -/
theorem idealJoint_mulFunctionality_eq_realJoint (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (hne : I ≠ Finset.univ) (uv : (i : Fin m) → MulInput P i) :
    ProbComp.eval (idealJoint (mulFunctionality P ρ) I (mulSim P ρ I) uv) =
      (mulProtocol P ρ).realJoint noOracleWorld I uv := by
  obtain ⟨j₀, hpiv, hj₀⟩ := cdmPivot_ne_none I hne
  exact (idealJoint_mulSim_pivot P ρ I hpiv hj₀ uv).trans
    (realJoint_mulProtocol_pivot P ρ hI hj₀ uv).symm

/-- For every multiplicative span program `IsMultiplicative P ρ`, `P.Accepts Finset.univ` holds
automatically via `accepts_univ_of_isQ2`, so every rejected coalition `¬ P.Accepts I` satisfies
`idealJoint = realJoint` without an explicit `I ≠ Finset.univ` assumption. -/
theorem idealJoint_mulFunctionality_eq_realJoint_of_isMultiplicative
    (P : MonotoneSpanProgram F (Fin m)) {ρ : ProductRecombination P}
    (hρ : IsMultiplicative P ρ) {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (uv : (i : Fin m) → MulInput P i) :
    ProbComp.eval (idealJoint (mulFunctionality P ρ) I (mulSim P ρ I) uv) =
      (mulProtocol P ρ).realJoint noOracleWorld I uv :=
  idealJoint_mulFunctionality_eq_realJoint P ρ hI
    (fun h => hI (h ▸ accepts_univ_of_isQ2 hρ.isQ2)) uv

/-- When `m = 0`, `idealJoint` and `realJoint` agree vacuously because both view tuples and output
tuples live in empty products over `Fin 0`. -/
theorem idealJoint_mulFunctionality_eq_realJoint_zero (P : MonotoneSpanProgram F (Fin 0))
    (ρ : ProductRecombination P) (I : Finset (Fin 0)) (uv : (i : Fin 0) → MulInput P i) :
    ProbComp.eval (idealJoint (mulFunctionality P ρ) I (mulSim P ρ I) uv) =
      (mulProtocol P ρ).realJoint noOracleWorld I uv := by
  have : Subsingleton (((i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule 0 (spec := noOracleSpec) (SubShares P)) i) ×
      ((i : Fin 0) → LinearShare P i)) :=
    ⟨fun a b => Prod.ext (funext fun i => i.val.elim0) (funext fun j => j.elim0)⟩
  exact Cslib.Probability.PMF.eq_of_subsingleton _ _

/-- **Threshold joint view-and-output privacy (`PerfectSemiHonestPrivateLe`) for `mulProtocol`**:
whenever every coalition of size `≤ t` is rejected by `P` and either `t < m` or `m = 0`,
`mulProtocol P ρ` privately realizes `mulFunctionality P ρ` up to threshold `t`. -/
theorem perfectSemiHonestPrivateLe_mulProtocol (t : ℕ) (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (ht : ∀ I : Finset (Fin m), I.card ≤ t → ¬ P.Accepts I)
    (hm : t < m ∨ m = 0) :
    PerfectSemiHonestPrivateLe t (mulProtocol P ρ) noOracleWorld
      (mulFunctionality P ρ) (mulSim P ρ) := by
  intro I hI uv
  rcases hm with hlt | rfl
  · exact idealJoint_mulFunctionality_eq_realJoint P ρ (ht I hI)
      (fun h => (hI.trans_lt hlt).ne (by rw [h, Finset.card_univ, Fintype.card_fin])) uv
  · exact idealJoint_mulFunctionality_eq_realJoint_zero P ρ I uv

/-- Concrete `0`-error `Game.IndistinguishableWithin` lift of joint view-and-output privacy for
`mulProtocol`, for any distinguisher predicate `Within` and parameter family `(P, ρ, I, uv)` whose
coalitions are rejected and omit at least one party. -/
theorem mulProtocol_joint_indistinguishableWithin {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] {m : ℕ}
    (P : ∀ κ, MonotoneSpanProgram (F κ) (Fin m))
    (ρ : ∀ κ, ProductRecombination (P κ)) (I : ℕ → Finset (Fin m))
    (hI : ∀ κ, ¬ (P κ).Accepts (I κ)) (hne : ∀ κ, I κ ≠ Finset.univ)
    (uv : ∀ κ, (i : Fin m) → MulInput (P κ) i)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (MulInput (P κ)) (fun _ => LinearKey (P κ))
        (allToAllSchedule m (spec := noOracleSpec) (SubShares (P κ))) i) ×
        ((i : Fin m) → LinearShare (P κ) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (mulFunctionality (P κ) (ρ κ)) (I κ)
          (mulSim (P κ) (ρ κ) (I κ)) (uv κ) >>= D κ))
      (fun D κ =>
        ((mulProtocol (P κ) (ρ κ)).realJoint noOracleWorld (I κ) (uv κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind,
      idealJoint_mulFunctionality_eq_realJoint (P κ) (ρ κ) (hI κ) (hne κ) (uv κ)]
    exact (Game.advantage_self _).le

/-- **Authorized-coalition joint-simulation impossibility**: when `P.Accepts I` and two inputs
`uv₀, uv₁` agree on `I` and yield the same total sum of local products (so `mulFunctionality` has
the exact same distribution on `uv₀` and `uv₁`, making `idealJoint` identical for *every*
simulator `S`), yet differ at some party `s₀`'s local product (requiring `2 ≤ Iᶜ.card`), no
simulator `S` can match `(mulProtocol P ρ).realJoint noOracleWorld I` on both `uv₀` and `uv₁`,
because `I` reconstructs party `s₀`'s sub-shares from its received messages. -/
theorem not_exists_sim_idealJoint_mulFunctionality_of_accepts
    (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)
    {I : Finset (Fin m)} (hI : P.Accepts I)
    (uv₀ uv₁ : (i : Fin m) → MulInput P i) (hagree : I.restrict uv₀ = I.restrict uv₁)
    (hsum : ∑ s, localProduct P ρ s (uv₀ s).fst (uv₀ s).snd =
      ∑ s, localProduct P ρ s (uv₁ s).fst (uv₁ s).snd)
    {s₀ : Fin m} (hs₀ : localProduct P ρ s₀ (uv₀ s₀).fst (uv₀ s₀).snd ≠
      localProduct P ρ s₀ (uv₁ s₀).fst (uv₁ s₀).snd) :
    ¬ ∃ S : CoalitionSimulator (allToAllSchedule m (spec := noOracleSpec) (SubShares P))
        (MulInput P) (fun _ => LinearKey P) (fun i => LinearShare P i) I,
      ∀ uv, ProbComp.eval (idealJoint (mulFunctionality P ρ) I S uv) =
        (mulProtocol P ρ).realJoint noOracleWorld I uv := by
  rintro ⟨S, hS⟩
  have hideal : ProbComp.eval (idealJoint (mulFunctionality P ρ) I S uv₀) =
      ProbComp.eval (idealJoint (mulFunctionality P ρ) I S uv₁) := by
    simp only [eval_idealJoint, mulFunctionality, hsum, hagree]
  let test : (((i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) ×
      ((i : Fin m) → LinearShare P i)) → F :=
    fun r => linearReconstruct P I fun i => mulInboxOfReceived P i.val (r.1 i).received s₀
  have hreal (uv : (i : Fin m) → MulInput P i) :
      ((mulProtocol P ρ).realJoint noOracleWorld I uv).map test =
        PMF.pure (localProduct P ρ s₀ (uv s₀).fst (uv s₀).snd) := by
    rw [Protocol.realJoint, evalWith_mulProtocol, PMF.map_comp, PMF.map_comp]
    refine (PMF.map_congr_on_support _ _ (fun _ => _) fun κ _ => ?_).trans
      (PMF.map_const _ _)
    simp only [test, Function.comp_def, Prod.map_apply, Finset.restrict,
      mulInboxOfReceived_mulViewOf, subShare]
    exact linearReconstruct_linearShare P (κ s₀) _ hI
  have h01 := congrArg (PMF.map test) ((hS uv₀).symm.trans (hideal.trans (hS uv₁)))
  rw [hreal uv₀, hreal uv₁] at h01
  have hsupp := congrArg _root_.PMF.support h01
  rw [_root_.PMF.support_pure, _root_.PMF.support_pure, Set.singleton_eq_singleton_iff] at hsupp
  exact hs₀ hsupp

end JointPrivacy

/-! ### Part 2: Uniform word-level modular arithmetic and strict-PPT simulator -/

section WordSimulator

/-- Binary-entry residue vector encoding (`encList encNat`). -/
abbrev encModVec : List ℕ ↪ List Bool := encList encNat

/-- Binary-entry residue matrix encoding (`encList encModVec`). -/
abbrev encModMatrix : List (List ℕ) ↪ List Bool := encList encModVec

/-- Family of party-indexed residue matrices encoded as a framed list. -/
abbrev encModMatrices : List (List (List ℕ)) ↪ List Bool := encList encModMatrix

/-- Paired input shares `(uᵢ, vᵢ)` encoded as a framed pair of modular vectors. -/
abbrev encModSharePair : (List ℕ × List ℕ) ↪ List Bool := encProd encModVec encModVec

/-- Party-indexed list of share pairs. -/
abbrev encModSharePairs : List (List ℕ × List ℕ) ↪ List Bool := encList encModSharePair

/-- List of unary natural numbers (`encList encUnary`). -/
abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- List of raw bit strings (`encList encBits`). -/
abbrev encBitsList : List (List Bool) ↪ List Bool := encList encBits

/-- Canonical residue list `List.ofFn fun j => (v j).val` for a `ZMod q` vector. -/
@[expose] def ofFnZModVec {n q : ℕ} (v : Fin n → ZMod q) : List ℕ :=
  List.ofFn fun j => (v j).val

/-- Canonical residue matrix `List.ofFn fun r c => (M r c).val` for a `ZMod q` matrix. -/
@[expose] def ofFnZModMatrix {r c q : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod q)) :
    List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (M i j).val

theorem ofFnZModVec_injective {n q : ℕ} [NeZero q] :
    Function.Injective (@ofFnZModVec n q) := by
  intro u v huv
  funext j
  have hj := congrArg (fun l : List ℕ => l.getD j.val 0) huv
  simp only [ofFnZModVec, List.getD_ofFn] at hj
  exact ZMod.val_injective q hj

/-- Word representation of `CDMDesc m`, encoding `modulus` in binary and `(tailDim, rowDim)` in
unary alongside binary-entry span-program and recombination matrices. -/
structure CDMDescWords where
  /-- Field modulus (binary). -/
  modulus : ℕ
  /-- Randomness dimension (unary). -/
  tailDim : ℕ
  /-- Per-party row counts (unary list). -/
  rowDim : List ℕ
  /-- Span-program matrices per party. -/
  matrices : List (List (List ℕ))
  /-- Product recombination matrices per party. -/
  recomb : List (List (List ℕ))
  deriving DecidableEq

/-- Framed multi-tape encoding of `CDMDescWords`. -/
enc_structure encCDMDescWords : CDMDescWords where
  modulus : encNat,
  tailDim : encUnary,
  rowDim : encUnaryList,
  matrices : encModMatrices,
  recomb : encModMatrices

/-- Modular dot product `∑ a_i * b_i % max q 1` on natural-number lists (safe for `q = 0` and
equal to `% q` whenever `[NeZero q]`). -/
@[expose] def dotProductMod (q : ℕ) (u v : List ℕ) : ℕ :=
  (u.zip v).foldl (fun acc p => (acc + p.1 * p.2) % max q 1) 0

/-- Modular matrix-vector product `(M *ᵥ x) mod max q 1` on natural-number lists. -/
@[expose] def matVecMod (q : ℕ) (M : List (List ℕ)) (x : List ℕ) : List ℕ :=
  M.map fun row => dotProductMod q row x

/-- Modular local product `u ⬝ᵥ (R *ᵥ v) mod max q 1`. -/
@[expose] def localProdMod (q : ℕ) (R : List (List ℕ)) (u v : List ℕ) : ℕ :=
  dotProductMod q u (matVecMod q R v)

/-- Modular linear share `M *ᵥ (secret % max q 1 :: k)` on natural-number lists. -/
@[expose] def linearShareMod (q : ℕ) (M : List (List ℕ)) (k : List ℕ) (secret : ℕ) : List ℕ :=
  matVecMod q M (secret % max q 1 :: k)

/-- Entrywise modular addition padded to length `len` (`(u[k] + v[k]) % max q 1`). -/
@[expose] def vecAddModPad (q len : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range len).map fun k => (u.getD k 0 + v.getD k 0) % max q 1

/-- Entrywise modular subtraction padded to length `len`. -/
@[expose] def vecSubModPad (q len : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range len).map fun k =>
    (u.getD k 0 % max q 1 + max q 1 - v.getD k 0 % max q 1) % max q 1

/-- Modular sum of a list of length-`len` residue vectors. -/
@[expose] def sumVecsMod (q len : ℕ) (vs : List (List ℕ)) : List ℕ :=
  vs.foldl (vecAddModPad q len) (List.replicate len 0)

/-- Extract sender `s`'s length-`td` key vector from a flat coin list `coinsFlat`, reducing entries
modulo `max q 1`. -/
@[expose] def cdmKeyAt (q td : ℕ) (coinsFlat : List ℕ) (s : ℕ) : List ℕ :=
  (List.range td).map fun k => coinsFlat.getD (s * td + k) 0 % max q 1

/-- First non-corrupted party index `< corrupt.length`, or `none` if every party is corrupted. -/
@[expose] def cdmPivotWord (corrupt : List Bool) : Option ℕ :=
  (corrupt.zipIdx.find? fun p => !p.1).map Prod.snd

/-- Row-major matrix representation of `Pi.single i subshare : (j : Fin rowDim.length) → ...`,
putting `subshare` at slot `i` and zero vectors `List.replicate (rowDim.getD j 0) 0` elsewhere. -/
@[expose] def singlePartyMsgWords (rowDim : List ℕ) (i : ℕ) (subshare : List ℕ) :
    List (List ℕ) :=
  (List.range rowDim.length).map fun j =>
    if j = i then subshare else List.replicate (rowDim.getD j 0) 0

/-- Uniform word-level simulator input covering security parameter `secParam`, prime modulus
`modulus`, span-program dimensions `(tailDim, rowDim)`, matrices `(matrices, recomb)`,
per-party corruption mask `corrupt`, inputs, and outputs. -/
structure CDMWordSimInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Prime field modulus (encoded in binary). -/
  modulus : ℕ
  /-- Span-program randomness dimension `tailDim` (encoded in unary). -/
  tailDim : ℕ
  /-- Span-program row counts per party (encoded as unary naturals). -/
  rowDim : List ℕ
  /-- Span-program matrices `(P.matrix j)` for each party `j`. -/
  matrices : List (List (List ℕ))
  /-- Product recombination matrices `(ρ j)` for each party `j`. -/
  recomb : List (List (List ℕ))
  /-- Coalition indicator bit per party (`true` for corrupted). -/
  corrupt : List Bool
  /-- Party input share pairs (zero/empty at uncorrupted entries). -/
  inputs : List (List ℕ × List ℕ)
  /-- Party output share vectors (empty at uncorrupted entries). -/
  outputs : List (List ℕ)
  deriving DecidableEq

/-- Framed multi-tape encoding of `CDMWordSimInput`. -/
enc_structure encCDMWordSimInput : CDMWordSimInput where
  secParam : encUnary,
  modulus : encNat,
  tailDim : encUnary,
  rowDim : encUnaryList,
  matrices : encModMatrices,
  recomb : encModMatrices,
  corrupt : encBits,
  inputs : encModSharePairs,
  outputs : encModMatrix

/-- Word representation of a party's `mulProtocol` view. -/
structure CDMPartyViewWords where
  /-- Pair of input share vectors. -/
  input : List ℕ × List ℕ
  /-- Random key vector (`LinearKey`). -/
  coins : List ℕ
  /-- Encoded `SubShares P` words received from each sender in index order. -/
  received : List (List Bool)
  deriving DecidableEq

/-- Framed multi-tape encoding of `CDMPartyViewWords`. -/
enc_structure encCDMPartyViewWords : CDMPartyViewWords where
  input : encModSharePair,
  coins : encModVec,
  received : encBitsList

/-- Simulated sub-share addressed to party `i` from non-pivot sender `s`. -/
@[expose] def cdmNonPivotSubshare (inp : CDMWordSimInput) (coinsFlat : List ℕ)
    (i s : ℕ) : List ℕ :=
  let k_s := cdmKeyAt inp.modulus inp.tailDim coinsFlat s
  if inp.corrupt.getD s false then
    let uv_s := inp.inputs.getD s ([], [])
    let lp_s := localProdMod inp.modulus (inp.recomb.getD s []) uv_s.1 uv_s.2
    linearShareMod inp.modulus (inp.matrices.getD i []) k_s lp_s
  else
    linearShareMod inp.modulus (inp.matrices.getD i []) k_s 0

/-- Simulated inbox vector of sub-shares received by party `i` when `j₀` is the honest pivot. -/
@[expose] def cdmPivotInbox (inp : CDMWordSimInput) (coinsFlat : List ℕ)
    (i j₀ : ℕ) : List (List ℕ) :=
  let m := inp.rowDim.length
  let len_i := inp.rowDim.getD i 0
  let nonPivotSum := sumVecsMod inp.modulus len_i
    (((List.range m).filter (· != j₀)).map (cdmNonPivotSubshare inp coinsFlat i))
  let pivotSubshare := vecSubModPad inp.modulus len_i (inp.outputs.getD i []) nonPivotSum
  (List.range m).map fun s =>
    if s = j₀ then pivotSubshare else cdmNonPivotSubshare inp coinsFlat i s

/-- Deterministic post-processing of `coinsFlat` producing party `i`'s simulated `CDMPartyViewWords`
uniformly from `inp : CDMWordSimInput`. -/
@[expose] def cdmMulSimPartyViewWords (inp : CDMWordSimInput) (coinsFlat : List ℕ) (i : ℕ) :
    CDMPartyViewWords :=
  let len_i := inp.rowDim.getD i 0
  let uv_i := inp.inputs.getD i ([], [])
  match cdmPivotWord inp.corrupt with
  | some j₀ =>
      { input := uv_i
        coins := cdmKeyAt inp.modulus inp.tailDim coinsFlat i
        received := (cdmPivotInbox inp coinsFlat i j₀).map fun sub =>
          encModMatrix (singlePartyMsgWords inp.rowDim i sub) }
  | none =>
      { input := uv_i
        coins := List.replicate inp.tailDim 0
        received := List.replicate inp.rowDim.length
          (encModMatrix (singlePartyMsgWords inp.rowDim i (List.replicate len_i 0))) }

/-- Genuinely uniform probabilistic word-level simulator for CDM multiplication: samples
`rowDim.length * tailDim` approximate modular residues and computes the simulated view list across
all `rowDim.length` parties. -/
@[expose] noncomputable def cdmMulSimWords (inp : CDMWordSimInput) :
    ProbComp (List CDMPartyViewWords) := do
  let m := inp.rowDim.length
  let coinsFlat ← OracleComp.replicate (m * inp.tailDim)
    (ProbComp.sampleModNat (inp.secParam + m * inp.tailDim + inp.modulus.size) inp.modulus)
  return (List.range m).map (cdmMulSimPartyViewWords inp coinsFlat)

section PolyTimeCerts

open ComputableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_dotProductMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hu : ComputableInPolyTime u enc encModVec)
    (hv : ComputableInPolyTime v enc encModVec) :
    ComputableInPolyTime (fun a => dotProductMod (q a) (u a) (v a)) enc encNat := by
  have hmax : ComputableInPolyTime (fun a => max (q a) 1) enc encNat := binary_max' hq (.const 1)
  refine foldlWith_nat_le (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
    (par := fun a => max (q a) 1) (list := fun a => (u a).zip (v a)) (init := fun _ => 0)
    (bound := fun a => max (q a) 1) (step := fun m acc p => (acc + p.1 * p.2) % m)
    hmax (by realize_ppt) (by realize_ppt) hmax (by realize_ppt)
    (fun _ => Nat.zero_le _) (fun a _ _ _ _ => ?_)
  exact (Nat.mod_lt _ (by omega : 0 < max (q a) 1)).le

@[local fun_prop]
private theorem computableInPolyTime_matVecMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {M : α → List (List ℕ)} {x : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hM : ComputableInPolyTime M enc encModMatrix)
    (hx : ComputableInPolyTime x enc encModVec) :
    ComputableInPolyTime (fun a => matVecMod (q a) (M a) (x a)) enc encModVec := by
  realize_ppt [matVecMod]

@[local fun_prop]
private theorem computableInPolyTime_localProdMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {R : α → List (List ℕ)} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hR : ComputableInPolyTime R enc encModMatrix)
    (hu : ComputableInPolyTime u enc encModVec) (hv : ComputableInPolyTime v enc encModVec) :
    ComputableInPolyTime (fun a => localProdMod (q a) (R a) (u a) (v a)) enc encNat := by
  realize_ppt [localProdMod]

@[local fun_prop]
private theorem computableInPolyTime_linearShareMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {M : α → List (List ℕ)} {k : α → List ℕ} {secret : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hM : ComputableInPolyTime M enc encModMatrix)
    (hk : ComputableInPolyTime k enc encModVec) (hs : ComputableInPolyTime secret enc encNat) :
    ComputableInPolyTime (fun a => linearShareMod (q a) (M a) (k a) (secret a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun a => max (q a) 1) enc encNat := binary_max' hq (.const 1)
  realize_ppt [linearShareMod]

@[local fun_prop]
private theorem computableInPolyTime_vecAddModPad {α : Type} {enc : α ↪ List Bool}
    {q len : α → ℕ} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hlen : ComputableInPolyTime len enc encUnary)
    (hu : ComputableInPolyTime u enc encModVec) (hv : ComputableInPolyTime v enc encModVec) :
    ComputableInPolyTime (fun a => vecAddModPad (q a) (len a) (u a) (v a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun p : α × ℕ => max (q p.1) 1) (encProd enc encUnary) encNat :=
    binary_max' (hq.comp (.fst enc encUnary)) (.const 1)
  exact listTabulate hlen (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_vecSubModPad {α : Type} {enc : α ↪ List Bool}
    {q len : α → ℕ} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hlen : ComputableInPolyTime len enc encUnary)
    (hu : ComputableInPolyTime u enc encModVec) (hv : ComputableInPolyTime v enc encModVec) :
    ComputableInPolyTime (fun a => vecSubModPad (q a) (len a) (u a) (v a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun p : α × ℕ => max (q p.1) 1) (encProd enc encUnary) encNat :=
    binary_max' (hq.comp (.fst enc encUnary)) (.const 1)
  exact listTabulate hlen (by realize_ppt)

private theorem vecAddModPad_length (q len : ℕ) (u v : List ℕ) :
    (vecAddModPad q len u v).length = len := by
  simp only [vecAddModPad, List.length_map, List.length_range]

private theorem vecAddModPad_mem_lt (q len : ℕ) (u v : List ℕ) {a : ℕ}
    (ha : a ∈ vecAddModPad q len u v) : a < max q 1 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ (by omega)

@[local fun_prop]
private theorem computableInPolyTime_sumVecsMod {α : Type} {enc : α ↪ List Bool}
    {q len : α → ℕ} {vs : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat) (hlen : ComputableInPolyTime len enc encUnary)
    (hvs : ComputableInPolyTime vs enc encModMatrix) :
    ComputableInPolyTime (fun a => sumVecsMod (q a) (len a) (vs a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun a => max (q a) 1) enc encNat := binary_max' hq (.const 1)
  let step : ℕ × ℕ → List ℕ → List ℕ → List ℕ := fun ql acc x => vecAddModPad ql.1 ql.2 acc x
  have hstep : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => step p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encNat encUnary) encModVec) encModVec) encModVec := by
    dsimp only [step]
    realize_ppt
  let bound (a : α) : ℕ := len a * (2 * (encNat (max (q a) 1)).length + 1)
  have hboundPoly : PolyBounded (fun a => (enc a).length) bound := by growth_poly
  refine (foldlWith_inv (step := step) (hq.prod hlen) hvs
    (ComputableInPolyTime.replicate hlen (.const 0)) hstep
    (fun a acc => acc.length = len a ∧ ∀ y ∈ acc, y < max (q a) 1)
    (fun a => ⟨List.length_replicate, fun y hy => by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
      omega⟩)
    (fun a _ _ _ _ => ⟨vecAddModPad_length _ _ _ _, fun y hy => vecAddModPad_mem_lt _ _ _ _ hy⟩)
    hboundPoly fun a acc ⟨hlen_acc, hy_acc⟩ =>
      length_encList_le_mul encNat hlen_acc.le fun y hy =>
        length_encNat_mono (hy_acc y hy).le).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_cdmKeyAt {α : Type} {enc : α ↪ List Bool}
    {q td s : α → ℕ} {coins : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (htd : ComputableInPolyTime td enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encModVec) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => cdmKeyAt (q a) (td a) (coins a) (s a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun p : α × ℕ => max (q p.1) 1) (encProd enc encUnary) encNat :=
    binary_max' (hq.comp (.fst enc encUnary)) (.const 1)
  exact listTabulate htd (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_cdmPivotWord {α : Type} {enc : α ↪ List Bool}
    {corrupt : α → List Bool} (hc : ComputableInPolyTime corrupt enc encBits) :
    ComputableInPolyTime (fun a => cdmPivotWord (corrupt a)) enc (encSilentOption encUnary) := by
  realize_ppt [cdmPivotWord]

@[local fun_prop]
private theorem computableInPolyTime_singlePartyMsgWords {α : Type} {enc : α ↪ List Bool}
    {rd : α → List ℕ} {i : α → ℕ} {sub : α → List ℕ}
    (hrd : ComputableInPolyTime rd enc encUnaryList) (hi : ComputableInPolyTime i enc encUnary)
    (hsub : ComputableInPolyTime sub enc encModVec) :
    ComputableInPolyTime (fun a => singlePartyMsgWords (rd a) (i a) (sub a)) enc encModMatrix := by
  have hrep : ComputableInPolyTime
      (fun p : α × ℕ => List.replicate ((rd p.1).getD p.2 0) 0)
      (encProd enc encUnary) encModVec :=
    ComputableInPolyTime.replicate (by realize_ppt) (.const 0)
  have hlen : ComputableInPolyTime (fun a => (rd a).length) enc encUnary :=
    (length_list encUnary).comp hrd
  exact listTabulate hlen (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_cdmNonPivotSubshare {α : Type} {enc : α ↪ List Bool}
    {inp : α → CDMWordSimInput} {coins : α → List ℕ} {i s : α → ℕ}
    (hinp : ComputableInPolyTime inp enc encCDMWordSimInput)
    (hcoins : ComputableInPolyTime coins enc encModVec)
    (hi : ComputableInPolyTime i enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => cdmNonPivotSubshare (inp a) (coins a) (i a) (s a))
      enc encModVec := by
  realize_ppt [cdmNonPivotSubshare]

@[local fun_prop]
private theorem computableInPolyTime_cdmPivotInbox {α : Type} {enc : α ↪ List Bool}
    {inp : α → CDMWordSimInput} {coins : α → List ℕ} {i j₀ : α → ℕ}
    (hinp : ComputableInPolyTime inp enc encCDMWordSimInput)
    (hcoins : ComputableInPolyTime coins enc encModVec)
    (hi : ComputableInPolyTime i enc encUnary) (hj₀ : ComputableInPolyTime j₀ enc encUnary) :
    ComputableInPolyTime (fun a => cdmPivotInbox (inp a) (coins a) (i a) (j₀ a))
      enc encModMatrix := by
  have hrng : ComputableInPolyTime
      (fun a => (List.range (inp a).rowDim.length).filter (· != j₀ a)) enc encUnaryList := by
    have hm : ComputableInPolyTime (fun a => (inp a).rowDim.length) enc encUnary := by realize_ppt
    exact filterWithInput (range.comp hm) (by realize_ppt)
  have hmap : ComputableInPolyTime
      (fun a => ((List.range (inp a).rowDim.length).filter (· != j₀ a)).map
        (cdmNonPivotSubshare (inp a) (coins a) (i a)))
      enc encModMatrix :=
    mapWithInput hrng (by realize_ppt)
  have hm : ComputableInPolyTime (fun a => (inp a).rowDim.length) enc encUnary := by realize_ppt
  have hsum : ComputableInPolyTime
      (fun a => sumVecsMod (inp a).modulus ((inp a).rowDim.getD (i a) 0)
        (((List.range (inp a).rowDim.length).filter (· != j₀ a)).map
          (cdmNonPivotSubshare (inp a) (coins a) (i a))))
      enc encModVec := by
    realize_ppt
  have hpiv : ComputableInPolyTime
      (fun a => vecSubModPad (inp a).modulus ((inp a).rowDim.getD (i a) 0)
        ((inp a).outputs.getD (i a) [])
        (sumVecsMod (inp a).modulus ((inp a).rowDim.getD (i a) 0)
          (((List.range (inp a).rowDim.length).filter (· != j₀ a)).map
            (cdmNonPivotSubshare (inp a) (coins a) (i a)))))
      enc encModVec := by
    realize_ppt
  exact listTabulate hm (by realize_ppt)

/-- Computing party `i`'s simulated `CDMPartyViewWords` from `(inp, coinsFlat, i)` is uniformly
polynomial-time across all parameters. -/
@[fun_prop]
theorem computableInPolyTime_cdmMulSimPartyViewWords {α : Type} {enc : α ↪ List Bool}
    {inp : α → CDMWordSimInput} {coins : α → List ℕ} {i : α → ℕ}
    (hinp : ComputableInPolyTime inp enc encCDMWordSimInput)
    (hcoins : ComputableInPolyTime coins enc encModVec)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => cdmMulSimPartyViewWords (inp a) (coins a) (i a))
      enc encCDMPartyViewWords := by
  have hpiv : ComputableInPolyTime (fun a => cdmPivotWord (inp a).corrupt)
      enc (encSilentOption encUnary) := by
    realize_ppt
  let body : α → ℕ → CDMPartyViewWords := fun a j₀ =>
    CDMPartyViewWords.mk ((inp a).inputs.getD (i a) ([], []))
      (cdmKeyAt (inp a).modulus (inp a).tailDim (coins a) (i a))
      ((cdmPivotInbox (inp a) (coins a) (i a) j₀).map fun sub =>
        encModMatrix (singlePartyMsgWords (inp a).rowDim (i a) sub))
  have hsome : ComputableInPolyTime (fun p : α × ℕ => body p.1 p.2)
      (encProd enc encUnary) encCDMPartyViewWords := by
    have hinbox : ComputableInPolyTime
        (fun p : α × ℕ => cdmPivotInbox (inp p.1) (coins p.1) (i p.1) p.2)
        (encProd enc encUnary) encModMatrix := by
      realize_ppt
    have hrecv : ComputableInPolyTime
        (fun p : α × ℕ =>
          (cdmPivotInbox (inp p.1) (coins p.1) (i p.1) p.2).map fun sub =>
            encModMatrix (singlePartyMsgWords (inp p.1).rowDim (i p.1) sub))
        (encProd enc encUnary) encBitsList :=
      mapWithInput hinbox
        ((computableInPolyTime_singlePartyMsgWords (by realize_ppt) (by realize_ppt)
          (.snd (encProd enc encUnary) encModVec)).of_enc_eq fun _ => rfl)
    dsimp only [body]
    realize_ppt
  have hnone : ComputableInPolyTime
      (fun a =>
        CDMPartyViewWords.mk ((inp a).inputs.getD (i a) ([], []))
          (List.replicate (inp a).tailDim 0)
          (List.replicate (inp a).rowDim.length
            (encModMatrix (singlePartyMsgWords (inp a).rowDim (i a)
              (List.replicate ((inp a).rowDim.getD (i a) 0) 0)))))
      enc encCDMPartyViewWords := by
    have hzLen : ComputableInPolyTime (fun a => List.replicate ((inp a).rowDim.getD (i a) 0) 0)
        enc encModVec :=
      ComputableInPolyTime.replicate (by realize_ppt) (.const 0)
    have hmsg : ComputableInPolyTime
        (fun a => encModMatrix (singlePartyMsgWords (inp a).rowDim (i a)
          (List.replicate ((inp a).rowDim.getD (i a) 0) 0)))
        enc encBits :=
      (computableInPolyTime_singlePartyMsgWords (by realize_ppt) hi hzLen).of_enc_eq fun _ => rfl
    have hzeros := ComputableInPolyTime.replicate
      (by realize_ppt : ComputableInPolyTime (fun a => (inp a).rowDim.length) enc encUnary) hmsg
    have hzTd : ComputableInPolyTime (fun a => List.replicate (inp a).tailDim 0) enc encModVec :=
      ComputableInPolyTime.replicate (by realize_ppt) (.const 0)
    realize_ppt
  have helim : ComputableInPolyTime
      (fun a => (cdmPivotWord (inp a).corrupt).elim
        (CDMPartyViewWords.mk ((inp a).inputs.getD (i a) ([], []))
          (List.replicate (inp a).tailDim 0)
          (List.replicate (inp a).rowDim.length
            (encModMatrix (singlePartyMsgWords (inp a).rowDim (i a)
              (List.replicate ((inp a).rowDim.getD (i a) 0) 0)))))
        (body a))
      enc encCDMPartyViewWords :=
    optionElimWithInput (body := body) hpiv hnone hsome
  refine helim.of_enc_eq fun a => ?_
  unfold cdmMulSimPartyViewWords
  cases cdmPivotWord (inp a).corrupt <;> rfl

/-- **Uniform strict-PPT certificate for `cdmMulSimWords`**: a single Turing machine runs in
polynomial time across all `(secParam, modulus, tailDim, rowDim, matrices, recomb, corrupt, inputs,
outputs)`. -/
theorem isPPTOn_cdmMulSimWords :
    IsPPTOn encCDMWordSimInput (encList encCDMPartyViewWords) cdmMulSimWords := by
  have hcount : ComputableInPolyTime
      (fun inp : CDMWordSimInput => inp.rowDim.length * inp.tailDim)
      encCDMWordSimInput encUnary := by
    realize_ppt
  have hq : ComputableInPolyTime (fun inp : CDMWordSimInput => inp.modulus)
      encCDMWordSimInput encNat := by
    realize_ppt
  have hqsize : ComputableInPolyTime (fun inp : CDMWordSimInput => inp.modulus.size)
      encCDMWordSimInput encUnary :=
    ComputableInPolyTime.binary_size.comp hq
  have hwidth : ComputableInPolyTime
      (fun inp : CDMWordSimInput =>
        inp.secParam + inp.rowDim.length * inp.tailDim + inp.modulus.size)
      encCDMWordSimInput encUnary := by
    realize_ppt
  have hsample :
      IsPPTOn encCDMWordSimInput encModVec (fun inp =>
        OracleComp.replicate (inp.rowDim.length * inp.tailDim)
          (ProbComp.sampleModNat
            (inp.secParam + inp.rowDim.length * inp.tailDim + inp.modulus.size) inp.modulus)) :=
    (isPPTOn_sampleModNat hwidth hq).replicate hcount
  have htail : ComputableInPolyTime
      (fun p : CDMWordSimInput × List ℕ =>
        (List.range p.1.rowDim.length).map (cdmMulSimPartyViewWords p.1 p.2))
      (encProd encCDMWordSimInput encModVec) (encList encCDMPartyViewWords) := by
    have hm1 : ComputableInPolyTime (fun p : CDMWordSimInput × List ℕ => p.1.rowDim.length)
        (encProd encCDMWordSimInput encModVec) encUnary := by
      realize_ppt
    exact listTabulate hm1 (by realize_ppt)
  have hcomp := hsample.map_with
    (f := fun inp coinsFlat =>
      (List.range inp.rowDim.length).map (cdmMulSimPartyViewWords inp coinsFlat)) htail
  refine hcomp.congr fun inp => ?_
  simp only [cdmMulSimWords, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
  rfl

end PolyTimeCerts

end WordSimulator

/-! ### Part 3: Typed `cdmMulFamily`, PPT certification, closeness, and `SemiHonestSecure` -/

section AsymptoticFamily

/-- Public parameters of an `m`-party CDM multiplication instance over a prime field
`ZMod modulus`. -/
structure CDMDesc (m : ℕ) where
  /-- Prime modulus of the field `ZMod modulus`. -/
  modulus : ℕ
  /-- Primality proof giving `[Field (ZMod modulus)]` and `[NeZero modulus]`. -/
  modulus_prime : modulus.Prime
  /-- Monotone span program over `ZMod modulus`. -/
  msp : MonotoneSpanProgram (ZMod modulus) (Fin m)
  /-- Product recombination matrices per party. -/
  recomb : ProductRecombination msp

instance {m : ℕ} (d : CDMDesc m) : Fact d.modulus.Prime := ⟨d.modulus_prime⟩

instance {m : ℕ} (d : CDMDesc m) : NeZero d.modulus := ⟨d.modulus_prime.ne_zero⟩

/-- Canonical word-level description of `CDMDesc m`, encoding `modulus` in binary and
`(tailDim, rowDim)` in unary alongside binary-entry span-program and recombination matrices. -/
@[expose] def cdmDescToWords {m : ℕ} (d : CDMDesc m) : CDMDescWords where
  modulus := d.modulus
  tailDim := d.msp.tailDim
  rowDim := List.ofFn d.msp.rowDim
  matrices := List.ofFn fun i : Fin m => ofFnZModMatrix (d.msp.matrix i)
  recomb := List.ofFn fun i : Fin m => ofFnZModMatrix (d.recomb i)

/-- Injectivity of `cdmDescToWords`. -/
theorem cdmDescToWords_injective (m : ℕ) :
    Function.Injective (@cdmDescToWords m) := by
  rintro ⟨q₁, hq₁, P₁, ρ₁⟩ ⟨q₂, hq₂, P₂, ρ₂⟩ h
  have hmod : q₁ = q₂ := congrArg CDMDescWords.modulus h
  subst hmod
  have : NeZero q₁ := ⟨hq₁.ne_zero⟩
  have htd : P₁.tailDim = P₂.tailDim := congrArg CDMDescWords.tailDim h
  have hrd : P₁.rowDim = P₂.rowDim := by
    funext i
    have hi := congrArg (fun w => w.rowDim.getD i.val 0) h
    simpa only [cdmDescToWords, List.getD_ofFn] using hi
  rcases P₁ with ⟨td₁, rd₁, M₁⟩
  rcases P₂ with ⟨td₂, rd₂, M₂⟩
  dsimp only at htd hrd
  subst htd
  subst hrd
  have hM : M₁ = M₂ := by
    funext i r c
    have hirc := congrArg
      (fun w => ((w.matrices.getD i.val []).getD r.val []).getD c.val 0) h
    simp only [cdmDescToWords, ofFnZModMatrix, List.getD_ofFn] at hirc
    exact ZMod.val_injective q₁ hirc
  subst hM
  have hρ : ρ₁ = ρ₂ := by
    funext i r c
    have hirc := congrArg
      (fun w => ((w.recomb.getD i.val []).getD r.val []).getD c.val 0) h
    simp only [cdmDescToWords, ofFnZModMatrix, List.getD_ofFn] at hirc
    exact ZMod.val_injective q₁ hirc
  subst hρ
  rfl

/-- Multi-tape encoding of `CDMDesc m` via `cdmDescToWords` and `encCDMDescWords`. -/
@[expose] noncomputable def encCDMDesc (m : ℕ) : CDMDesc m ↪ List Bool :=
  ⟨fun d => encCDMDescWords (cdmDescToWords d),
    encCDMDescWords.injective.comp (cdmDescToWords_injective m)⟩

/-- Encoding of `SubShares P` as canonical residue matrices
`List.ofFn fun j => ofFnZModVec (sub j)`. -/
@[expose] noncomputable def subSharesEnc {m q : ℕ} [NeZero q]
    (P : MonotoneSpanProgram (ZMod q) (Fin m)) : SubShares P ↪ List Bool where
  toFun sub := encModMatrix (List.ofFn fun j => ofFnZModVec (sub j))
  inj' a b h := by
    have hmat := encModMatrix.injective h
    funext j k
    have hjk := congrArg (fun rows : List (List ℕ) => (rows.getD j.val []).getD k.val 0) hmat
    simp only [ofFnZModVec, List.getD_ofFn] at hjk
    exact ZMod.val_injective q hjk

/-- Point-to-point message encodings along `msgSchedule (SubShares P) L`. -/
@[expose] noncomputable def cdmMsgEncodings {m q : ℕ} [NeZero q]
    (P : MonotoneSpanProgram (ZMod q) (Fin m)) :
    (L : List (Fin m × Fin m)) →
      (msgSchedule (spec := noOracleSpec) (SubShares P) L).MessageEncodings
  | [] => ()
  | _ :: rest => (subSharesEnc P, cdmMsgEncodings P rest)

/-- Canonical `CDMPartyViewWords` representation of a party's `mulProtocol` view. -/
@[expose] noncomputable def cdmViewRep {m : ℕ} (d : CDMDesc m) (i : Fin m)
    (v : PartyView (MulInput d.msp) (fun _ => LinearKey d.msp)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares d.msp)) i) : CDMPartyViewWords where
  input := (ofFnZModVec v.input.1, ofFnZModVec v.input.2)
  coins := ofFnZModVec v.coins
  received := Schedule.receivedWords (allToAllSchedule m (SubShares d.msp))
    (cdmMsgEncodings d.msp (allPairs m)) v.received

theorem cdmViewRep_injective {m : ℕ} (d : CDMDesc m) (i : Fin m) :
    Function.Injective (cdmViewRep d i) := by
  intro v₁ v₂ h
  injection h with hin hcoins hrecv
  exact PartyView.ext
    (Prod.ext (ofFnZModVec_injective (congrArg Prod.fst hin))
      (ofFnZModVec_injective (congrArg Prod.snd hin)))
    (ofFnZModVec_injective hcoins)
    (Schedule.receivedWords_injective _ _ hrecv)

/-- `ProtocolFamily` wrapping `CDM.mulProtocol` over `CDMDesc m` in the plain model (reducible so
`(cdmMulFamily m).Desc` resolves directly to `CDMDesc m` during typeclass synthesis). -/
noncomputable abbrev cdmMulFamily (m : ℕ) : ProtocolFamily m where
  Desc := CDMDesc m
  spec _ _ := noOracleSpec
  sc _ d := allToAllSchedule m (spec := noOracleSpec) (SubShares d.msp)
  In _ d := MulInput d.msp
  Coins _ d _ := LinearKey d.msp
  Out _ d i := LinearShare d.msp i
  protocol _ d := mulProtocol d.msp d.recomb

/-- Machine encoding for `cdmMulFamily m` using canonical `ZMod modulus` residue vectors. -/
@[expose] noncomputable def cdmMulEncoding (m : ℕ) : (cdmMulFamily m).Encoding where
  desc := encCDMDesc m
  input :=
    { Rep := fun _ => List ℕ × List ℕ
      enc := fun _ => encModSharePair
      rep := fun _ _ _ =>
        ⟨fun uv => (ofFnZModVec uv.1, ofFnZModVec uv.2),
          fun _ _ h => Prod.ext (ofFnZModVec_injective (congrArg Prod.fst h))
            (ofFnZModVec_injective (congrArg Prod.snd h))⟩ }
  output :=
    { Rep := fun _ => List ℕ
      enc := fun _ => encModVec
      rep := fun _ _ _ => ⟨ofFnZModVec, ofFnZModVec_injective⟩ }
  view :=
    { Rep := fun _ => CDMPartyViewWords
      enc := fun _ => encCDMPartyViewWords
      rep := fun _ d i => ⟨cdmViewRep d i, cdmViewRep_injective d i⟩ }

/-- Uniform strict-PPT approximate simulator family for `cdmMulFamily m`: draws `m * tailDim`
residues via `ProbComp.sampleModNat (n + m * tailDim + q.size) q` and runs the same deterministic
pivot reconstruction as `mulSim`. -/
@[expose] noncomputable def cdmMulSimApprox (m : ℕ) (I : Finset (Fin m)) :
    SimulatorFamily (cdmMulFamily m) I := fun n d uvI yI =>
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  match cdmPivot m I with
  | some j₀ => do
    let coinsFlat ← OracleComp.replicate (m * d.msp.tailDim)
      (ProbComp.sampleModNat (n + m * d.msp.tailDim + d.modulus.size) d.modulus)
    let κ (s : Fin m) : LinearKey d.msp := fun k =>
      ((coinsFlat.getD (s.val * d.msp.tailDim + k.val) 0 : ℕ) : ZMod d.modulus)
    let nonPivotInbox (s : Fin m) (i : I) : LinearShare d.msp i.val :=
      if hs : s ∈ I then subShare d.msp d.recomb s (uvI ⟨s, hs⟩) (κ s) i.val
      else linearShare d.msp (κ s) 0 i.val
    return fun i =>
      mulViewOf d.msp i.val (uvI i) (κ i.val) fun s =>
        if s = j₀ then yI i - ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' i
        else nonPivotInbox s i
  | none => pure fun i => mulViewOf d.msp i.val (uvI i) 0 0

/-! #### Algebraic word-to-ZMod bridge lemmas -/

section Bridge

private theorem dotProductMod_lt {q : ℕ} [NeZero q] (u v : List ℕ) :
    dotProductMod q u v < q := by
  unfold dotProductMod
  have aux : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc < q →
      l.foldl (fun acc p => (acc + p.1 * p.2) % max q 1) acc < q := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih =>
      intro acc _
      refine ih _ ?_
      rw [Nat.max_eq_left (NeZero.one_le (n := q))]
      exact Nat.mod_lt _ (NeZero.pos q)
  exact aux _ 0 (NeZero.pos q)

private theorem dotProductMod_ofFn {q n : ℕ} [NeZero q] (a b : Fin n → ZMod q) :
    dotProductMod q (ofFnZModVec a) (ofFnZModVec b) = (a ⬝ᵥ b).val := by
  have aux (l : List (ℕ × ℕ)) (init : ℕ) :
      ((l.foldl (fun acc p => (acc + p.1 * p.2) % max q 1) init : ℕ) : ZMod q) =
        (init : ZMod q) + (l.map fun p => (p.1 : ZMod q) * p.2).sum := by
    induction l generalizing init with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons p l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons,
        Nat.max_eq_left (NeZero.one_le (n := q)), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        add_assoc]
  have hcast : ((dotProductMod q (ofFnZModVec a) (ofFnZModVec b) : ℕ) : ZMod q) = a ⬝ᵥ b := by
    rw [dotProductMod, aux, Nat.cast_zero, zero_add]
    have hzip : (ofFnZModVec a).zip (ofFnZModVec b) =
        List.ofFn fun i : Fin n => ((a i).val, (b i).val) := by
      refine List.ext_getElem (by simp only [ofFnZModVec, List.length_zip, List.length_ofFn,
        min_self]) fun i hi _ => ?_
      simp only [List.length_zip, ofFnZModVec, List.length_ofFn, min_self] at hi
      simp only [List.getElem_zip, ofFnZModVec, List.getElem_ofFn]
    rw [hzip, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (dotProductMod_lt (ofFnZModVec a) (ofFnZModVec b))] at hv

private theorem matVecMod_ofFn {q r c : ℕ} [NeZero q] (M : Matrix (Fin r) (Fin c) (ZMod q))
    (x : Fin c → ZMod q) :
    matVecMod q (ofFnZModMatrix M) (ofFnZModVec x) = ofFnZModVec (M *ᵥ x) := by
  refine List.ext_getElem (by simp only [matVecMod, ofFnZModMatrix, ofFnZModVec, List.length_map,
    List.length_ofFn]) fun i hi _ => ?_
  simp only [matVecMod, ofFnZModMatrix, ofFnZModVec, List.length_map, List.length_ofFn] at hi
  simp only [matVecMod, ofFnZModMatrix, ofFnZModVec, List.getElem_map, List.getElem_ofFn]
  exact dotProductMod_ofFn (M ⟨i, hi⟩) x

private theorem localProdMod_ofFn {m q : ℕ} [Fact q.Prime] [NeZero q]
    (P : MonotoneSpanProgram (ZMod q) (Fin m)) (ρ : ProductRecombination P) (s : Fin m)
    (u v : LinearShare P s) :
    localProdMod q (ofFnZModMatrix (ρ s)) (ofFnZModVec u) (ofFnZModVec v) =
      (localProduct P ρ s u v).val := by
  rw [localProdMod, matVecMod_ofFn, dotProductMod_ofFn, localProduct]

private theorem linearShareMod_ofFn {m q : ℕ} [Fact q.Prime] [NeZero q]
    (P : MonotoneSpanProgram (ZMod q) (Fin m)) (i : Fin m) (k : LinearKey P) (c : ZMod q) :
    linearShareMod q (ofFnZModMatrix (P.matrix i)) (ofFnZModVec k) c.val =
      ofFnZModVec (linearShare P k c i) := by
  have hcons : c.val % max q 1 :: ofFnZModVec k = ofFnZModVec (Fin.cons c k) := by
    rw [Nat.max_eq_left (NeZero.one_le (n := q)), Nat.mod_eq_of_lt (ZMod.val_lt c)]
    refine List.ext_getElem (by simp only [ofFnZModVec, List.length_cons, List.length_ofFn])
      fun j hj _ => ?_
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, ofFnZModVec, List.getElem_ofFn]
      change c.val = (@Fin.cons P.tailDim (fun _ => ZMod q) c k 0).val
      simp only [Fin.cons_zero]
    | succ j' =>
      simp only [List.length_cons, ofFnZModVec, List.length_ofFn, Nat.succ_lt_succ_iff] at hj
      simp only [List.getElem_cons_succ, ofFnZModVec, List.getElem_ofFn]
      change (k ⟨j', hj⟩).val =
        (@Fin.cons P.tailDim (fun _ => ZMod q) c k (Fin.succ ⟨j', hj⟩)).val
      simp only [Fin.cons_succ]
  rw [linearShareMod, hcons, matVecMod_ofFn, linearShare]

private theorem vecAddModPad_ofFn {q len : ℕ} [NeZero q] (u v : Fin len → ZMod q) :
    vecAddModPad q len (ofFnZModVec u) (ofFnZModVec v) = ofFnZModVec (u + v) := by
  refine List.ext_getElem (by simp only [vecAddModPad, ofFnZModVec, List.length_map,
    List.length_range, List.length_ofFn]) fun k hk _ => ?_
  simp only [vecAddModPad, List.length_map, List.length_range] at hk
  simp only [vecAddModPad, ofFnZModVec, List.getElem_map, List.getElem_range,
    List.getD_ofFn_of_lt _ hk, List.getElem_ofFn, Nat.max_eq_left (NeZero.one_le (n := q)),
    Pi.add_apply, ZMod.val_add]

private theorem vecSubModPad_ofFn {q len : ℕ} [NeZero q] (u v : Fin len → ZMod q) :
    vecSubModPad q len (ofFnZModVec u) (ofFnZModVec v) = ofFnZModVec (u - v) := by
  refine List.ext_getElem (by simp only [vecSubModPad, ofFnZModVec, List.length_map,
    List.length_range, List.length_ofFn]) fun k hk _ => ?_
  simp only [vecSubModPad, List.length_map, List.length_range] at hk
  simp only [vecSubModPad, ofFnZModVec, List.getElem_map, List.getElem_range,
    List.getD_ofFn_of_lt _ hk, List.getElem_ofFn, Nat.max_eq_left (NeZero.one_le (n := q)),
    Pi.sub_apply]
  have hu : (u ⟨k, hk⟩).val % q = (u ⟨k, hk⟩).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
  have hv : (v ⟨k, hk⟩).val % q = (v ⟨k, hk⟩).val := Nat.mod_eq_of_lt (ZMod.val_lt _)
  have hcast := ZMod.natCast_add_sub_mod_eq_sub q (u ⟨k, hk⟩).val (v ⟨k, hk⟩).val
  rw [hv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
  rw [hu, hv]
  have hlt := Nat.mod_lt ((u ⟨k, hk⟩).val + q - (v ⟨k, hk⟩).val) (NeZero.pos q)
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hval

private theorem replicate_zero_eq_ofFnZModVec (q len : ℕ) :
    List.replicate len 0 = ofFnZModVec (0 : Fin len → ZMod q) := by
  refine List.ext_getElem (by simp only [List.length_replicate, ofFnZModVec, List.length_ofFn])
    fun k hk _ => ?_
  simp only [List.length_replicate] at hk
  simp only [List.getElem_replicate, ofFnZModVec, List.getElem_ofFn, Pi.zero_apply, ZMod.val_zero]

private theorem sumVecsMod_map_ofFn {ι : Type*} {q len : ℕ} [NeZero q]
    (l : List ι) (f : ι → Fin len → ZMod q) :
    sumVecsMod q len (l.map fun s => ofFnZModVec (f s)) =
      ofFnZModVec (l.map f).sum := by
  have aux : ∀ (l' : List ι) (acc : Fin len → ZMod q),
      l'.foldl (fun a s => vecAddModPad q len a (ofFnZModVec (f s))) (ofFnZModVec acc) =
        ofFnZModVec (acc + (l'.map f).sum) := by
    intro l'
    induction l' with
    | nil =>
      exact fun _ => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons s l' ih =>
      intro acc
      rw [List.foldl_cons, vecAddModPad_ofFn, ih, List.map_cons, List.sum_cons, add_assoc]
  simpa only [sumVecsMod, List.foldl_map, replicate_zero_eq_ofFnZModVec q len, zero_add] using
    aux l 0

private theorem filterMap_allPairs_eq {m : ℕ} {β : Type} (i : Fin m) (f : Fin m → β) :
    ((allPairs m).filterMap fun p => if i = p.2 then some (f p.1) else none) = List.ofFn f := by
  have hrow : ∀ (s : Fin m) (L₂ : List (Fin m)), L₂.Nodup → i ∈ L₂ →
      (L₂.filterMap fun r => if i = r then some (f s) else none) = [f s] := by
    intro s L₂ hn hmem
    induction L₂ with
    | nil => cases hmem
    | cons r L₂ ih =>
      obtain ⟨hr_nmem, hn'⟩ := List.nodup_cons.mp hn
      by_cases hr : i = r
      · subst hr
        have hnil : (L₂.filterMap fun r' => if i = r' then some (f s) else none) = [] :=
          List.filterMap_eq_nil_iff.mpr fun r' hr' => by
            simp only [show i ≠ r' from fun h => hr_nmem (h ▸ hr'), ↓reduceIte]
        simp only [List.filterMap_cons, ↓reduceIte, hnil]
      · simp only [List.filterMap_cons, hr, ↓reduceIte,
          ih hn' ((List.mem_cons.mp hmem).resolve_left hr)]
  have hflat : ∀ L₁ : List (Fin m),
      ((L₁.flatMap fun s => (List.finRange m).map fun r => (s, r)).filterMap
        fun p => if i = p.2 then some (f p.1) else none) = L₁.map f := by
    intro L₁
    induction L₁ with
    | nil => rfl
    | cons s L₁ ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.filterMap_map]
      have h1 : ((List.finRange m).filterMap fun r => if i = r then some (f s) else none) =
          [f s] :=
        hrow s (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)
      simpa only [Function.comp_def, List.singleton_append, List.map_cons] using
        congrArg (· ++ L₁.map f) h1
  rw [allPairs, hflat, List.ofFn_eq_map]

private theorem receivedWords_mulViewOf {m : ℕ} (d : CDMDesc m) (i : Fin m)
    (uv_i : MulInput d.msp i) (κ_i : LinearKey d.msp) (inbox_i : Fin m → LinearShare d.msp i) :
    Schedule.receivedWords (allToAllSchedule m (SubShares d.msp))
        (cdmMsgEncodings d.msp (allPairs m))
        (mulViewOf d.msp i uv_i κ_i inbox_i).received =
      (List.range m).map fun s =>
        encModMatrix (singlePartyMsgWords (List.ofFn d.msp.rowDim) i.val
          (if hs : s < m then ofFnZModVec (inbox_i ⟨s, hs⟩) else [])) := by
  have hL : ∀ (m_fn : Fin m → SubShares d.msp) (L : List (Fin m × Fin m)),
      Schedule.receivedWords (msgSchedule (spec := noOracleSpec) (SubShares d.msp) L)
          (cdmMsgEncodings d.msp L) (receivedScheduleOfInbox i m_fn L) =
        L.filterMap fun p => if i = p.2 then some (subSharesEnc d.msp (m_fn p.1)) else none := by
    intro m_fn L
    induction L with
    | nil => rfl
    | cons p L ih =>
      change (if h : i = p.2 then
          subSharesEnc d.msp (receivedMsgOfInbox (spec := noOracleSpec) p i m_fn h) ::
            Schedule.receivedWords (msgSchedule (SubShares d.msp) L) (cdmMsgEncodings d.msp L)
              (receivedScheduleOfInbox i m_fn L)
        else Schedule.receivedWords (msgSchedule (SubShares d.msp) L) (cdmMsgEncodings d.msp L)
          (receivedScheduleOfInbox i m_fn L)) = _
      by_cases hi : i = p.2
      · rw [dite_eq_left hi, List.filterMap_cons, ite_eq_left hi, ih]
        rfl
      · rw [dite_eq_right hi, List.filterMap_cons, ite_eq_right hi, ih]
  change Schedule.receivedWords (msgSchedule (SubShares d.msp) (allPairs m))
    (cdmMsgEncodings d.msp (allPairs m))
    (receivedScheduleOfInbox i (fun s => Pi.single i (inbox_i s)) (allPairs m)) = _
  rw [hL, filterMap_allPairs_eq i (fun s => subSharesEnc d.msp (Pi.single i (inbox_i s)))]
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
    fun s hs _ => ?_
  simp only [List.length_ofFn] at hs
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, subSharesEnc,
    hs, ↓reduceDIte]
  refine congrArg encModMatrix (List.ext_getElem (by simp only [List.length_ofFn,
    singlePartyMsgWords, List.length_map, List.length_range]) fun j hj _ => ?_)
  simp only [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, singlePartyMsgWords, List.getElem_map, List.getElem_range,
    List.length_ofFn]
  by_cases hji : j = i.val
  · have hEq : (⟨j, hj⟩ : Fin m) = i := Fin.ext hji
    subst hEq
    simp only [↓reduceIte, Pi.single_eq_same]
  · have hNe : (⟨j, hj⟩ : Fin m) ≠ i := fun h => hji (congrArg Fin.val h)
    simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hNe]
    rw [List.getD_ofFn_of_lt _ hj]
    exact (replicate_zero_eq_ofFnZModVec d.modulus _).symm

private noncomputable def simInputToCDMWords {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) : CDMWordSimInput :=
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  let dw := cdmDescToWords x.desc
  { secParam := x.secParam
    modulus := dw.modulus
    tailDim := dw.tailDim
    rowDim := dw.rowDim
    matrices := dw.matrices
    recomb := dw.recomb
    corrupt := List.ofFn fun j : Fin m => decide (j ∈ I)
    inputs := List.ofFn fun j : Fin m =>
      if hj : j ∈ I then (ofFnZModVec (x.inputs ⟨j, hj⟩).1, ofFnZModVec (x.inputs ⟨j, hj⟩).2)
      else ([], [])
    outputs := List.ofFn fun j : Fin m =>
      if hj : j ∈ I then ofFnZModVec (x.outputs ⟨j, hj⟩) else [] }

private theorem simInputToCDMWords_polyTime {m : ℕ} {I : Finset (Fin m)} :
    ComputableInPolyTime (simInputToCDMWords (m := m) (I := I))
      (encSimInput (cdmMulEncoding m)) encCDMWordSimInput := by
  let eI := encSimInput (I := I) (cdmMulEncoding m)
  have hx : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => x) eI eI := .id'
  have hsec := encSimInput_secParam_polyTime (cdmMulEncoding m) hx
  have hd : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => cdmDescToWords x.desc)
      eI encCDMDescWords :=
    (encSimInput_desc_polyTime (cdmMulEncoding m) hx).of_enc_eq fun _ => rfl
  have hcor : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I =>
      (simInputToCDMWords x).corrupt) eI encBits :=
    .const _
  have hin : ComputableInPolyTime (fun x => (simInputToCDMWords x).inputs) eI encModSharePairs := by
    let : DecidablePred (· ∈ I) := Classical.decPred _
    refine .ofFn fun j => ?_
    by_cases hj : j ∈ I
    · have hraw := PartyEncoding.encCoalition_apply_polyTime (cdmMulEncoding m).input
        (encSimInput_inputs_polyTime (cdmMulEncoding m) hx) ⟨j, hj⟩
      change ComputableInPolyTime (fun a => (ofFnZModVec (a.inputs ⟨j, hj⟩).1,
        ofFnZModVec (a.inputs ⟨j, hj⟩).2)) eI encModSharePair at hraw
      exact hraw.of_enc_eq fun _ => by simp only [hj, ↓reduceDIte]
    · simpa only [hj, ↓reduceDIte] using ComputableInPolyTime.const ([], [])
  have hout : ComputableInPolyTime (fun x => (simInputToCDMWords x).outputs) eI encModMatrix := by
    let : DecidablePred (· ∈ I) := Classical.decPred _
    refine .ofFn fun j => ?_
    by_cases hj : j ∈ I
    · have hraw := PartyEncoding.encCoalition_apply_polyTime (cdmMulEncoding m).output
        (encSimInput_outputs_polyTime (cdmMulEncoding m) hx) ⟨j, hj⟩
      change ComputableInPolyTime (fun a => ofFnZModVec (a.outputs ⟨j, hj⟩)) eI encModVec at hraw
      exact hraw.of_enc_eq fun _ => by simp only [hj, ↓reduceDIte]
    · simpa only [hj, ↓reduceDIte] using ComputableInPolyTime.const []
  exact (encCDMWordSimInput_mk_polyTime hsec (encCDMDescWords_modulus_polyTime hd)
    (encCDMDescWords_tailDim_polyTime hd) (encCDMDescWords_rowDim_polyTime hd)
    (encCDMDescWords_matrices_polyTime hd) (encCDMDescWords_recomb_polyTime hd)
    hcor hin hout).of_enc_eq fun _ => rfl

private theorem cdmPivotWord_simInput {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) :
    cdmPivotWord (simInputToCDMWords x).corrupt = (cdmPivot m I).map Fin.val := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have hc : (simInputToCDMWords x).corrupt.zipIdx =
      (List.finRange m).map fun j => (decide (j ∈ I), j.val) := by
    refine List.ext_getElem (by simp only [simInputToCDMWords, List.length_zipIdx, List.length_ofFn,
      List.length_map, List.length_finRange]) fun k hk _ => ?_
    simp only [simInputToCDMWords, List.length_zipIdx, List.length_ofFn] at hk
    simp only [simInputToCDMWords, List.getElem_zipIdx, List.getElem_ofFn, List.getElem_map,
      List.getElem_finRange, Nat.zero_add, Fin.cast_mk]
  have hfind : ∀ L : List (Fin m),
      ((L.map fun j => (decide (j ∈ I), j.val)).find? fun p => !p.1).map Prod.snd =
        (L.find? fun j => !decide (j ∈ I)).map Fin.val := by
    intro L
    induction L with
    | nil => rfl
    | cons j L ih =>
      by_cases hj : j ∈ I
      · simpa only [List.map_cons, List.find?_cons, hj, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] using ih
      · simp only [List.map_cons, List.find?_cons, hj, decide_false, Bool.not_false,
          Option.map_some]
  rw [cdmPivotWord, hc, hfind, cdmPivot]

private theorem cdmKeyAt_eq_ofFn {m : ℕ} (d : CDMDesc m) (coinsFlat : List ℕ) (s : Fin m) :
    cdmKeyAt d.modulus d.msp.tailDim coinsFlat s.val =
      ofFnZModVec fun k : Fin d.msp.tailDim =>
        ((coinsFlat.getD (s.val * d.msp.tailDim + k.val) 0 : ℕ) : ZMod d.modulus) := by
  refine List.ext_getElem (by simp only [cdmKeyAt, ofFnZModVec, List.length_map, List.length_range,
    List.length_ofFn]) fun k hk _ => ?_
  simp only [cdmKeyAt, List.length_map, List.length_range] at hk
  simp only [cdmKeyAt, ofFnZModVec, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Nat.max_eq_left (NeZero.one_le (n := d.modulus)), ZMod.val_natCast]

private theorem cdmNonPivotSubshare_simInput {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) (coinsFlat : List ℕ) (i : I) (s : Fin m) :
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    let κ : Fin m → LinearKey x.desc.msp := fun s k =>
      ((coinsFlat.getD (s.val * x.desc.msp.tailDim + k.val) 0 : ℕ) : ZMod x.desc.modulus)
    cdmNonPivotSubshare (simInputToCDMWords x) coinsFlat i.val.val s.val =
      ofFnZModVec (if hs : s ∈ I then subShare x.desc.msp x.desc.recomb s (x.inputs ⟨s, hs⟩)
          (κ s) i.val
        else linearShare x.desc.msp (κ s) 0 i.val) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  dsimp only [cdmNonPivotSubshare]
  simp only [simInputToCDMWords, cdmDescToWords]
  rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, List.getD_ofFn, cdmKeyAt_eq_ofFn]
  by_cases hs : s ∈ I
  · simp only [hs, decide_true, ↓reduceIte, ↓reduceDIte]
    rw [localProdMod_ofFn, linearShareMod_ofFn, subShare]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rw [← ZMod.val_zero (n := x.desc.modulus), linearShareMod_ofFn]

private theorem cdmPivotInbox_simInput {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) (coinsFlat : List ℕ) (i : I) (j₀ : Fin m) :
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    let κ : Fin m → LinearKey x.desc.msp := fun s k =>
      ((coinsFlat.getD (s.val * x.desc.msp.tailDim + k.val) 0 : ℕ) : ZMod x.desc.modulus)
    let nonPivotInbox (s : Fin m) (j : I) : LinearShare x.desc.msp j.val :=
      if hs : s ∈ I then subShare x.desc.msp x.desc.recomb s (x.inputs ⟨s, hs⟩) (κ s) j.val
      else linearShare x.desc.msp (κ s) 0 j.val
    cdmPivotInbox (simInputToCDMWords x) coinsFlat i.val.val j₀.val =
      (List.range m).map fun s =>
        if hs : s < m then
          ofFnZModVec (if (⟨s, hs⟩ : Fin m) = j₀ then
              x.outputs i - ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' i
            else nonPivotInbox ⟨s, hs⟩ i)
        else [] := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  dsimp only [cdmPivotInbox]
  set κ : Fin m → LinearKey x.desc.msp := fun s k =>
    ((coinsFlat.getD (s.val * x.desc.msp.tailDim + k.val) 0 : ℕ) : ZMod x.desc.modulus)
  set nonPivotInbox : Fin m → LinearShare x.desc.msp i.val := fun s =>
    if hs : s ∈ I then subShare x.desc.msp x.desc.recomb s (x.inputs ⟨s, hs⟩) (κ s) i.val
    else linearShare x.desc.msp (κ s) 0 i.val
  have hmapNP : ((List.range m).filter (· != j₀.val)).map
      (cdmNonPivotSubshare (simInputToCDMWords x) coinsFlat i.val.val) =
      ((List.finRange m).filter (· != j₀)).map fun s => ofFnZModVec (nonPivotInbox s) := by
    rw [← List.map_coe_finRange_eq_range (n := m), List.filter_map, List.map_map]
    rw [show List.filter ((· != j₀.val) ∘ fun x : Fin m => (x : ℕ)) (List.finRange m) =
        (List.finRange m).filter (· != j₀) from List.filter_congr fun _ _ => rfl]
    exact List.map_congr_left fun s _ => cdmNonPivotSubshare_simInput x coinsFlat i s
  have hfinset : (((List.finRange m).filter (· != j₀)).map nonPivotInbox).sum =
      ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' := by
    rw [← List.sum_toFinset nonPivotInbox ((List.nodup_finRange m).filter _)]
    exact Finset.sum_congr (by
      ext s
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne,
        ne_eq, Finset.mem_erase, Finset.mem_univ, and_true]) fun _ _ => rfl
  have hlen_m : (simInputToCDMWords x).rowDim.length = m := by
    simp only [simInputToCDMWords, cdmDescToWords, List.length_ofFn]
  have hlen_i : (simInputToCDMWords x).rowDim.getD i.val.val 0 = x.desc.msp.rowDim i.val := by
    simp only [simInputToCDMWords, cdmDescToWords, List.getD_ofFn]
  have hmod : (simInputToCDMWords x).modulus = x.desc.modulus := rfl
  have hout : (simInputToCDMWords x).outputs.getD i.val.val [] = ofFnZModVec (x.outputs i) := by
    simp only [simInputToCDMWords, List.getD_ofFn, i.property, ↓reduceDIte]
  rw [hlen_m, hlen_i, hmod, hout, hmapNP, sumVecsMod_map_ofFn, hfinset, vecSubModPad_ofFn]
  refine List.map_congr_left fun s hs => ?_
  have hsm : s < m := List.mem_range.mp hs
  rw [dite_eq_left hsm]
  by_cases hs0 : s = j₀.val
  · rw [ite_eq_left hs0, ite_eq_left (Fin.ext hs0)]
  · rw [ite_eq_right hs0, ite_eq_right (fun h => hs0 (congrArg Fin.val h))]
    exact cdmNonPivotSubshare_simInput x coinsFlat i ⟨s, hsm⟩

private theorem cdmMulSimPartyViewWords_eq_cdmViewRep {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) (coinsFlat : List ℕ) (i : I) :
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    let κ : Fin m → LinearKey x.desc.msp := fun s k =>
      ((coinsFlat.getD (s.val * x.desc.msp.tailDim + k.val) 0 : ℕ) : ZMod x.desc.modulus)
    let nonPivotInbox (s : Fin m) (j : I) : LinearShare x.desc.msp j.val :=
      if hs : s ∈ I then subShare x.desc.msp x.desc.recomb s (x.inputs ⟨s, hs⟩) (κ s) j.val
      else linearShare x.desc.msp (κ s) 0 j.val
    cdmMulSimPartyViewWords (simInputToCDMWords x) coinsFlat i.val =
      cdmViewRep x.desc i.val
        (match cdmPivot m I with
        | some j₀ =>
            mulViewOf x.desc.msp i.val (x.inputs i) (κ i.val) fun s =>
              if s = j₀ then x.outputs i - ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' i
              else nonPivotInbox s i
        | none => mulViewOf x.desc.msp i.val (x.inputs i) 0 0) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  dsimp only
  unfold cdmMulSimPartyViewWords
  rw [cdmPivotWord_simInput x]
  cases hpiv : cdmPivot m I with
  | none =>
    rw [cdmViewRep, receivedWords_mulViewOf]
    simp only [Option.map_none, simInputToCDMWords, cdmDescToWords, List.getD_ofFn, i.property,
      ↓reduceDIte, List.length_ofFn, mulViewOf]
    congr 1
    · exact replicate_zero_eq_ofFnZModVec _ _
    · refine List.ext_getElem (by simp only [List.length_replicate, List.length_map,
        List.length_range]) fun s hs _ => ?_
      simp only [List.length_replicate] at hs
      simp only [List.getElem_replicate, List.getElem_map, List.getElem_range, hs, ↓reduceDIte]
      exact congrArg encModMatrix (congrArg (singlePartyMsgWords _ i.val.val)
        (replicate_zero_eq_ofFnZModVec _ _))
  | some j₀ =>
    rw [cdmViewRep, receivedWords_mulViewOf]
    simp only [Option.map_some]
    congr 1
    · simp only [simInputToCDMWords, List.getD_ofFn, i.property, ↓reduceDIte, mulViewOf]
    · simp only [simInputToCDMWords, cdmDescToWords, cdmKeyAt_eq_ofFn, mulViewOf]
    · rw [cdmPivotInbox_simInput x coinsFlat i j₀]
      simp only [List.map_map, simInputToCDMWords, cdmDescToWords]
      rfl

end Bridge

/-! #### Efficiency certificate, closeness, and `SemiHonestSecure` for `cdmMulFamily` -/

section Security

private theorem mulViewOf_nonPivot_dec_eq {m : ℕ} (d : CDMDesc m) (I : Finset (Fin m))
    (dec₁ dec₂ : DecidablePred (· ∈ I)) (j₀ : Fin m) (uvI : (i : I) → MulInput d.msp i)
    (yI : (i : I) → LinearShare d.msp i) (κ : Fin m → LinearKey d.msp) (i : I) :
    mulViewOf d.msp i.val (uvI i) (κ i.val) (fun s =>
      if s = j₀ then
        yI i - ∑ s' ∈ Finset.univ.erase j₀,
          @dite _ (s' ∈ I) (dec₁ s')
            (fun hs => subShare d.msp d.recomb s' (uvI ⟨s', hs⟩) (κ s') i.val)
            (fun _ => linearShare d.msp (κ s') 0 i.val)
      else
        @dite _ (s ∈ I) (dec₁ s)
          (fun hs => subShare d.msp d.recomb s (uvI ⟨s, hs⟩) (κ s) i.val)
          (fun _ => linearShare d.msp (κ s) 0 i.val)) =
      mulViewOf d.msp i.val (uvI i) (κ i.val) (fun s =>
        if s = j₀ then
          yI i - ∑ s' ∈ Finset.univ.erase j₀,
            @dite _ (s' ∈ I) (dec₂ s')
              (fun hs => subShare d.msp d.recomb s' (uvI ⟨s', hs⟩) (κ s') i.val)
              (fun _ => linearShare d.msp (κ s') 0 i.val)
        else
          @dite _ (s ∈ I) (dec₂ s)
            (fun hs => subShare d.msp d.recomb s (uvI ⟨s, hs⟩) (κ s) i.val)
            (fun _ => linearShare d.msp (κ s) 0 i.val)) := by
  refine congrArg (mulViewOf d.msp i.val (uvI i) (κ i.val)) (funext fun s => ?_)
  by_cases hs0 : s = j₀
  · simp only [ite_eq_left hs0]
    refine congrArg (yI i - ·) (Finset.sum_congr rfl fun s' _ => ?_)
    by_cases hs'I : s' ∈ I
    · simp only [dite_eq_left hs'I]
    · simp only [dite_eq_right hs'I]
  · simp only [ite_eq_right hs0]
    by_cases hsI : s ∈ I
    · simp only [dite_eq_left hsI]
    · simp only [dite_eq_right hsI]

/-- `cdmMulSimApprox m I` is a uniform strict-PPT simulator family for `cdmMulEncoding m`. -/
theorem isPPT_cdmMulSimApprox (m : ℕ) (I : Finset (Fin m)) :
    (cdmMulSimApprox m I).IsPPT (cdmMulEncoding m) := by
  let eI := encSimInput (I := I) (cdmMulEncoding m)
  have hx : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => x) eI eI := .id'
  have hinp := simInputToCDMWords_polyTime (m := m) (I := I)
  have hq : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => x.desc.modulus)
      eI encNat :=
    (encCDMWordSimInput_modulus_polyTime hinp).of_enc_eq fun _ => rfl
  have hsec := encSimInput_secParam_polyTime (cdmMulEncoding m) hx
  have hqsize := ComputableInPolyTime.binary_size.comp hq
  have hwidth : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I =>
      x.secParam + (simInputToCDMWords x).rowDim.length * (simInputToCDMWords x).tailDim +
        x.desc.modulus.size) eI encUnary := by
    realize_ppt
  have hword := (isPPTOn_sampleModNat hwidth hq).replicate
    (by realize_ppt : ComputableInPolyTime
      (fun x : SimInput (cdmMulFamily m) I =>
        (simInputToCDMWords x).rowDim.length * (simInputToCDMWords x).tailDim) eI encUnary)
  have htail : ComputableInPolyTime
      (fun p : SimInput (cdmMulFamily m) I × List ℕ =>
        fun i : I => cdmMulSimPartyViewWords (simInputToCDMWords p.1) p.2 i.val)
      (encProd eI encModVec) (encDPi fun i : I => (cdmMulEncoding m).view.enc i) :=
    ComputableInPolyTime.dpi fun i => (computableInPolyTime_cdmMulSimPartyViewWords
      (hinp.comp (.fst eI encModVec)) (.snd eI encModVec)
      (.const (encIn := encProd eI encModVec) i.val.val)).of_enc_eq fun _ => rfl
  refine (hword.map_with (f := fun x coinsFlat =>
    fun i : I => cdmMulSimPartyViewWords (simInputToCDMWords x) coinsFlat i.val)
    htail).congr fun x => ?_
  change _ = ProbComp.eval ((fun v (i : I) => cdmViewRep x.desc i.val (v i)) <$>
    cdmMulSimApprox m I x.secParam x.desc x.inputs x.outputs)
  have hm_eq : (simInputToCDMWords x).rowDim.length = m := by
    simp only [simInputToCDMWords, cdmDescToWords, List.length_ofFn]
  rw [ProbComp.eval_map, ProbComp.eval_map, hm_eq]
  dsimp only [cdmMulSimApprox]
  cases hpiv : cdmPivot m I with
  | none =>
    dsimp only
    rw [ProbComp.eval_pure]
    have hconst : (fun coinsFlat (i : I) =>
        cdmMulSimPartyViewWords (simInputToCDMWords x) coinsFlat i.val) =
        fun _ (i : I) => cdmViewRep x.desc i.val
          (mulViewOf x.desc.msp i.val (x.inputs i) 0 0) :=
      funext fun coinsFlat => funext fun i => by
        simpa only [hpiv] using cdmMulSimPartyViewWords_eq_cdmViewRep x coinsFlat i
    rw [hconst]
    refine (PMF.map_const _ _).trans ?_
    change _root_.PMF.pure _ = (_root_.PMF.pure _).bind (_root_.PMF.pure ∘ _)
    rw [PMF.pure_bind]
    rfl
  | some j₀ =>
    dsimp only
    simp only [bind_pure_comp, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun coinsFlat => funext fun i => ?_)
    have hrep := cdmMulSimPartyViewWords_eq_cdmViewRep x coinsFlat i
    simp only [hpiv] at hrep
    exact hrep.trans (congrArg (cdmViewRep x.desc i.val)
      (mulViewOf_nonPivot_dec_eq x.desc I (Finset.decidableMem · I) (Classical.decPred _)
        j₀ x.inputs x.outputs
        (fun s k => ((coinsFlat.getD (s.val * x.desc.msp.tailDim + k.val) 0 : ℕ) :
          ZMod x.desc.modulus)) i))

private def prodKeyEquiv (m td q : ℕ) :
    (Fin (m * td) → ZMod q) ≃ (Fin m → Fin td → ZMod q) where
  toFun v s k := v (finProdFinEquiv (s, k))
  invFun κ idx := κ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv v := funext fun idx => congrArg v (finProdFinEquiv.apply_symm_apply idx)
  right_inv κ := funext fun s => funext fun k => by simp only [Equiv.symm_apply_apply]

private theorem mulSim_eq_map_idealCoins {m : ℕ} (d : CDMDesc m) (I : Finset (Fin m))
    {j₀ : Fin m} (hpiv : cdmPivot m I = some j₀) (uvI : (i : I) → MulInput d.msp i)
    (yI : (i : I) → LinearShare d.msp i) :
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    let post : List ℕ → (i : I) → PartyView (MulInput d.msp) (fun _ => LinearKey d.msp)
        (allToAllSchedule m (spec := noOracleSpec) (SubShares d.msp)) i :=
      fun coinsFlat =>
        let κ (s : Fin m) : LinearKey d.msp := fun k =>
          ((coinsFlat.getD (s.val * d.msp.tailDim + k.val) 0 : ℕ) : ZMod d.modulus)
        let nonPivotInbox (s : Fin m) (i : I) : LinearShare d.msp i.val :=
          if hs : s ∈ I then subShare d.msp d.recomb s (uvI ⟨s, hs⟩) (κ s) i.val
          else linearShare d.msp (κ s) 0 i.val
        fun i => mulViewOf d.msp i.val (uvI i) (κ i.val) fun s =>
          if s = j₀ then yI i - ∑ s' ∈ Finset.univ.erase j₀, nonPivotInbox s' i
          else nonPivotInbox s i
    ProbComp.eval (mulSim d.msp d.recomb I uvI yI) =
      ((PMF.uniformOfFintype (Fin (m * d.msp.tailDim) → ZMod d.modulus)).map
        fun v => List.ofFn fun idx => (v idx).val).map post := by
  intro post
  rw [mulSim, hpiv, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbComp.eval_pure, PMF.map_comp]
  relabel_uniform ← prodKeyEquiv m d.msp.tailDim d.modulus with v
  have hκ : ∀ s : Fin m, ∀ k : Fin d.msp.tailDim,
      (((List.ofFn fun idx => (v idx).val).getD (s.val * d.msp.tailDim + k.val) 0 : ℕ) :
        ZMod d.modulus) = prodKeyEquiv m d.msp.tailDim d.modulus v s k := by
    intro s k
    have hlt : s.val * d.msp.tailDim + k.val < m * d.msp.tailDim := by
      rw [Nat.add_comm, Nat.mul_comm]
      exact (finProdFinEquiv (s, k)).isLt
    rw [List.getD_ofFn_of_lt _ hlt]
    have hidx : (⟨s.val * d.msp.tailDim + k.val, hlt⟩ : Fin (m * d.msp.tailDim)) =
        finProdFinEquiv (s, k) := Fin.ext (by
      rw [finProdFinEquiv_apply_val]
      ac_rfl)
    rw [hidx, ZMod.natCast_zmod_val]
    rfl
  simp only [Function.comp_def, post, hκ]
  exact congrArg PMF.pure (funext fun i =>
    mulViewOf_nonPivot_dec_eq d I (Classical.decPred _) (Finset.decidableMem · I) j₀ uvI yI
      (prodKeyEquiv m d.msp.tailDim d.modulus v) i)

/-- **Statistical closeness of `cdmMulSimApprox` to exact `mulSim`**: at every security parameter
`n`, public parameters `d`, coalition inputs `uvI`, and coalition outputs `yI`, the simulated
view distribution lies within total variation `1 / 2 ^ n` of `mulSim`. -/
theorem closeTo_cdmMulSimApprox {m : ℕ} (I : Finset (Fin m)) (n : ℕ) (d : CDMDesc m)
    (uvI : (i : I) → MulInput d.msp i) (yI : (i : I) → LinearShare d.msp i) :
    CloseTo (ProbComp.eval (mulSim d.msp d.recomb I uvI yI))
      (ProbComp.eval (cdmMulSimApprox m I n d uvI yI)) (1 / 2 ^ n) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  cases hpiv : cdmPivot m I with
  | none =>
    simp only [mulSim, cdmMulSimApprox, hpiv]
    exact (CloseTo.refl _).mono zero_le
  | some j₀ =>
    rw [mulSim_eq_map_idealCoins d I hpiv uvI yI]
    simp only [cdmMulSimApprox, hpiv, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (ProbComp.closeTo_replicate_sampleModNat_add_size
      (m * d.msp.tailDim) n d.modulus).map _

private theorem eval_sampleModNat_two {w : ℕ} (hw : 1 ≤ w) :
    ProbComp.eval (ProbComp.sampleModNat w 2) =
      (PMF.uniformOfFintype (ZMod 2)).map ZMod.val := by
  rw [ProbComp.sampleModNat, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat_eq_map_val,
    PMF.map_comp]
  let hHom : ZMod (2 ^ w) →+ ZMod 2 :=
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).toAddMonoidHom
  have hSurj : Function.Surjective hHom := by
    intro b
    refine ⟨(b.val : ZMod (2 ^ w)), ?_⟩
    simp only [hHom, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_natCast,
      ZMod.natCast_zmod_val]
  have hfun : ((· % 2) ∘ ZMod.val : ZMod (2 ^ w) → ℕ) = ZMod.val ∘ hHom := by
    funext x
    have hc : ((x.val % 2 : ℕ) : ZMod 2) = hHom x := by
      simp only [hHom, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ZMod.natCast_mod,
        ZMod.castHom_apply, ZMod.cast_eq_val]
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt x.val (by decide))] at hv
  rw [hfun, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_addHom hHom hSurj]

/-- Over `ZMod 2`, `cdmMulSimApprox` agrees **identically** with `mulSim` (`0` statistical error),
because reducing a `w`-bit fair number modulo `2` for `w ≥ 1` is exact. -/
theorem eval_cdmMulSimApprox_eq_mulSim_of_two {m : ℕ} (I : Finset (Fin m)) (n : ℕ)
    {d : CDMDesc m} (hq : d.modulus = 2) (uvI : (i : I) → MulInput d.msp i)
    (yI : (i : I) → LinearShare d.msp i) :
    ProbComp.eval (cdmMulSimApprox m I n d uvI yI) =
      ProbComp.eval (mulSim d.msp d.recomb I uvI yI) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  cases hpiv : cdmPivot m I with
  | none => simp only [cdmMulSimApprox, mulSim, hpiv]
  | some j₀ =>
    rw [mulSim_eq_map_idealCoins d I hpiv uvI yI]
    simp only [cdmMulSimApprox, hpiv, ProbComp.eval_bind, ProbComp.eval_pure]
    congr 1
    rcases d with ⟨q, hprime, P, ρ⟩
    dsimp only at hq ⊢
    subst hq
    have hsz : (2 : ℕ).size = 2 := by decide
    exact ProbComp.eval_replicate_of_uniform (m * P.tailDim) _ _
      (eval_sampleModNat_two (by
        rw [hsz]
        omega))

private theorem realGame_eq_idealGame_mulSim {m : ℕ} (I : Finset (Fin m))
    {setup : ℕ → PMF (CDMDesc m)}
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Z : Environment (cdmMulFamily m) I) (n : ℕ) :
    (cdmMulFamily m).realGame (fun _ _ => noOracleWorld) setup I Z n =
      (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
        (fun _ d => mulSim d.msp d.recomb I) Z n := by
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame]
  refine Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  refine congrArg (PMF.bind (ProbComp.eval (Z.choose n d))) (funext fun c => ?_)
  obtain ⟨hI, hne⟩ := hsetup n d hd
  rcases hne with hne | rfl
  · rw [idealJoint_mulFunctionality_eq_realJoint d.msp d.recomb hI hne c.inputs]
  · rw [idealJoint_mulFunctionality_eq_realJoint_zero d.msp d.recomb I c.inputs]

/-- **Concrete `(1 / 2 ^ n)`-secure `SemiHonestWithin` for `cdmMulFamily m`** against any static
coalition `I` that is rejected across the support of `setup` (either `I ≠ Finset.univ` or `m = 0`),
with uniform strict-PPT simulator `cdmMulSimApprox m I` and arbitrary distinguisher predicate
`Within`. -/
theorem cdmMulFamily_semiHonestWithin {Resource : Type*} {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Within : ℕ → Resource → Environment (cdmMulFamily m) I → Prop) :
    (cdmMulFamily m).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) Within
      (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  have hexact : Game.IndistinguishableWithin
      ((cdmMulFamily m).realGame (fun _ _ => noOracleWorld) setup I)
      ((cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
        (fun _ d => mulSim d.msp d.recomb I))
      Within (fun _ _ => 0) := fun n _ Z _ => by
    rw [realGame_eq_idealGame_mulSim I hsetup Z n, Game.advantage_self]
  have hsim := ProtocolFamily.SemiHonestWithin.of_close_sim hexact
    (isPPT_cdmMulSimApprox m I)
    (fun n d uvI yI k => by
      have hc := closeTo_cdmMulSimApprox I n d uvI yI
      exact Game.advantage_bind_le_of_closeTo (ε := (1 : ℝ≥0) / 2 ^ n) (by
        simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
          ENNReal.coe_ofNat] using hc) k)
  simpa only [zero_add] using hsim

/-- **Exact `0`-error concrete `SemiHonestWithin` over `ZMod 2`**: when every supported instance
in `setup` uses prime `2`, the uniform strict-PPT simulator `cdmMulSimApprox m I` has exact `0`
distinguishing advantage against arbitrary environments. -/
theorem cdmMulFamily_semiHonestWithin_zmod2 {Resource : Type*} {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support,
      d.modulus = 2 ∧ ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Within : ℕ → Resource → Environment (cdmMulFamily m) I → Prop) :
    (cdmMulFamily m).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) Within
      (fun _ _ => 0) := by
  refine ⟨cdmMulSimApprox m I, isPPT_cdmMulSimApprox m I, fun n _ Z _ => ?_⟩
  rw [realGame_eq_idealGame_mulSim I (fun n d hd => (hsetup n d hd).2) Z n]
  have hideal :
      (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
          (fun _ d => mulSim d.msp d.recomb I) Z n =
        (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
          (cdmMulSimApprox m I) Z n := by
    simp only [ProtocolFamily.idealGame]
    refine Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    refine congrArg (PMF.bind (ProbComp.eval (Z.choose n d))) (funext fun c => ?_)
    have hjoint : ProbComp.eval (idealJoint (mulFunctionality d.msp d.recomb) I
        (mulSim d.msp d.recomb I) c.inputs) =
        ProbComp.eval (idealJoint (mulFunctionality d.msp d.recomb) I
          (cdmMulSimApprox m I n d) c.inputs) := by
      simp only [eval_idealJoint]
      refine congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.map (fun x => (x, y))) ?_)
      exact (eval_cdmMulSimApprox_eq_mulSim_of_two I n (hsetup n d hd).1 _ _).symm
    rw [hjoint]
  rw [hideal, Game.advantage_self]

/-- **Asymptotic `SemiHonestSecure` of `cdmMulFamily m`** against any static coalition `I`
rejected across `setup` (with `I ≠ Finset.univ` or `m = 0`), unconditionally without computational
assumptions. -/
theorem cdmMulFamily_semiHonestSecure {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0)) :
    (cdmMulFamily m).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) := by
  refine (cdmMulFamily_semiHonestWithin I setup hsetup
    (fun _ (_ : Unit) _ => True)).semiHonestSecure_of_schedule
    (fun _ : ℕ → Unit => True) (fun _ _ => ⟨fun _ => (), trivial, .of_forall fun _ => trivial⟩)
    fun _ _ => ?_
  have hneg : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num)
  simpa only [one_div, inv_pow] using hneg

end Security

end AsymptoticFamily

end Cslib.Crypto.Protocols.MPC.CDM
