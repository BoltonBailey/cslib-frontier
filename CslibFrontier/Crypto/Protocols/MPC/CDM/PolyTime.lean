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

section JointPrivacy

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

/-- Deterministic honest pivot party outside `I`, returning `none` only when `I = Finset.univ`. -/
@[expose] noncomputable def cdmPivot (m : ℕ) (I : Finset (Fin m)) : Option (Fin m) :=
  letI : DecidablePred (· ∈ I) := Classical.decPred _
  (List.finRange m).find? fun j => !decide (j ∈ I)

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

/-- **Exact joint view-and-output privacy of `CDM.mulProtocol`**: for every coalition `I` rejected
by `P` that omits at least one party (`I ≠ Finset.univ`), `idealJoint` with `mulFunctionality P ρ`
and `mulSim P ρ I` reproduces `(mulProtocol P ρ).realJoint noOracleWorld I uv` identically. -/
theorem idealJoint_mulFunctionality_eq_realJoint (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (hne : I ≠ Finset.univ) (uv : (i : Fin m) → MulInput P i) :
    ProbComp.eval (idealJoint (mulFunctionality P ρ) I (mulSim P ρ I) uv) =
      (mulProtocol P ρ).realJoint noOracleWorld I uv := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have ⟨j, hj⟩ : ∃ j : Fin m, j ∉ I := not_forall.mp fun h => hne (Finset.eq_univ_of_forall h)
  obtain ⟨j₀, hpiv⟩ : ∃ j₀ : Fin m, cdmPivot m I = some j₀ := Option.isSome_iff_exists.mp <|
    List.find?_isSome.mpr ⟨j, List.mem_finRange j, by simp only [hj, decide_false, Bool.not_false]⟩
  have hj₀ : j₀ ∉ I := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using List.find?_some hpiv
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hI
  simp only [eval_idealJoint, mulFunctionality, mulSim, hpiv, bind_pure_comp, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.bind_map, Finset.restrict, Protocol.realJoint, evalWith_mulProtocol,
    PMF.map_comp]
  rw [← (PMF.uniformOfFintype (LinearKey P)).bind_const ((PMF.uniformOfFintype _).map _)]
  let δ : Fin m → LinearKey P := fun s =>
    if s ∈ I then 0 else localProduct P ρ s (uv s).fst (uv s).snd • Fin.tail x
  let f : LinearKey P × (Fin m → LinearKey P) → LinearKey P × (Fin m → LinearKey P) := fun p =>
    (p.2 j₀, Function.update (p.2 + δ) j₀ (p.1 - ∑ s' ∈ Finset.univ.erase j₀, (p.2 + δ) s'))
  have hf : Function.Bijective f := Finite.injective_iff_bijective.mp fun ⟨k₁, κ₁⟩ ⟨k₂, κ₂⟩ h => by
    have h2 : κ₁ = κ₂ := funext fun s => by
      by_cases hs : s = j₀
      · exact hs ▸ congrArg Prod.fst h
      · exact add_right_cancel <| by
          simpa only [f, Function.update_of_ne hs, Pi.add_apply] using
            congrFun (congrArg Prod.snd h) s
    subst h2
    exact Prod.ext (sub_left_injective <| by
      simpa only [f, Function.update_self] using congrFun (congrArg Prod.snd h) j₀) rfl
  relabel_uniform f with p
  rcases p with ⟨kTot, κ⟩
  set κ' := (f (kTot, κ)).2
  have hsumK : ∑ s, κ' s = kTot := by
    rw [← Finset.add_sum_erase Finset.univ κ' (Finset.mem_univ j₀),
      Finset.sum_congr rfl fun s' hs' => Function.update_of_ne (Finset.mem_erase.mp hs').1 _ _]
    simp only [κ', f, Function.update_self, sub_add_cancel]
  have hnonPiv (i : I) (s' : Fin m) (hs' : s' ≠ j₀) :
      subShare P ρ s' (uv s') (κ' s') i.val =
        if hs : s' ∈ I then subShare P ρ s' (uv s') (κ s') i.val
        else linearShare P (κ s') 0 i.val := by
    simp only [κ', f, Function.update_of_ne hs', Pi.add_apply, δ]
    split_ifs with hs'I
    · rw [add_zero]
    · let c := localProduct P ρ s' (uv s').fst (uv s').snd
      have hsm := linearShare_smul P c (Fin.tail x) 1 i.val
      rw [mul_one, show linearShare P (Fin.tail x) 1 i.val = 0 by
        rw [linearShare, ← hx0, Fin.cons_self_tail, hx i.val i.property], smul_zero] at hsm
      simpa only [subShare, zero_add, hsm, add_zero] using
        linearShare_add P (κ s') (c • Fin.tail x) 0 c i.val
  refine Prod.ext (funext fun i => ?_)
    (funext fun j => ((sum_linearShare P Finset.univ κ' _ j).trans (by rw [hsumK])).symm)
  simp only [Finset.restrict, Prod.map_apply, id_eq, show κ' i.val = κ i.val by
    simp only [κ', f, Function.update_of_ne (show i.val ≠ j₀ from fun h => hj₀ (h ▸ i.property)),
      Pi.add_apply, δ, i.property, ↓reduceIte, add_zero]]
  refine congrArg (mulViewOf P i.val (uv i.val) (κ i.val)) (funext fun s => ?_)
  by_cases hs0 : s = j₀
  · subst hs0
    rw [ite_eq_left rfl,
      Finset.sum_congr rfl fun s' hs' => (hnonPiv i s' (Finset.mem_erase.mp hs').1).symm]
    have htot := sum_linearShare P Finset.univ κ'
      (fun s' => localProduct P ρ s' (uv s').fst (uv s').snd) i.val
    rw [hsumK, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)] at htot
    exact htot ▸ add_sub_cancel_right _ _
  · rw [ite_eq_right hs0, ← hnonPiv i s hs0]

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
      (mulProtocol P ρ).realJoint noOracleWorld I uv :=
  @Cslib.Probability.PMF.eq_of_subsingleton _
    ⟨fun _ _ => Prod.ext (funext fun i => i.val.elim0) (funext fun j => j.elim0)⟩ _ _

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
    simp only [ProbComp.eval_bind,
      idealJoint_mulFunctionality_eq_realJoint (P κ) (ρ κ) (hI κ) (hne κ) (uv κ),
      Game.advantage_self, le_rfl]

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
    fun r => linearReconstruct P I fun i =>
      sumReceivedMsgs (spec := noOracleSpec) (allPairs m) i.val (r.1 i).received s₀ i.val
  have hreal (uv : (i : Fin m) → MulInput P i) :
      ((mulProtocol P ρ).realJoint noOracleWorld I uv).map test =
        PMF.pure (localProduct P ρ s₀ (uv s₀).fst (uv s₀).snd) := by
    rw [Protocol.realJoint, evalWith_mulProtocol, PMF.map_comp, PMF.map_comp]
    refine (PMF.map_congr_on_support _ _ (fun _ => _) fun κ _ => ?_).trans (PMF.map_const _ _)
    simp only [test, Function.comp_def, Function.const_apply, Prod.map_apply, Finset.restrict,
      mulViewOf, sumReceivedMsgs_receivedScheduleOfInbox, Pi.single_eq_same, subShare,
      linearReconstruct_linearShare P _ _ hI]
  have h01 := congrArg (PMF.map test) ((hS uv₀).symm.trans (hideal.trans (hS uv₁)))
  rw [hreal uv₀, hreal uv₁] at h01
  exact hs₀ <| by
    simpa only [_root_.PMF.support_pure, Set.singleton_eq_singleton_iff] using
      congrArg _root_.PMF.support h01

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
    Function.Injective (@ofFnZModVec n q) := fun _ _ huv =>
  funext fun j => ZMod.val_injective q (congrFun (List.ofFn_injective huv) j)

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
  exact foldlWith_nat_le (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
    (par := fun a => max (q a) 1) (list := fun a => (u a).zip (v a)) (init := fun _ => 0)
    (bound := fun a => max (q a) 1) (step := fun m acc p => (acc + p.1 * p.2) % m)
    hmax (by realize_ppt) (.const 0) hmax (by realize_ppt)
    (fun _ => Nat.zero_le _) fun a _ _ _ _ => (Nat.mod_lt _ (by omega : 0 < max (q a) 1)).le

@[local fun_prop]
private theorem computableInPolyTime_matVecMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {M : α → List (List ℕ)} {x : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hM : ComputableInPolyTime M enc encModMatrix)
    (hx : ComputableInPolyTime x enc encModVec) :
    ComputableInPolyTime (fun a => matVecMod (q a) (M a) (x a)) enc encModVec := by
  realize_ppt [matVecMod]

@[local fun_prop]
private theorem computableInPolyTime_cdmKeyAt {α : Type} {enc : α ↪ List Bool}
    {q td s : α → ℕ} {coins : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (htd : ComputableInPolyTime td enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encModVec) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => cdmKeyAt (q a) (td a) (coins a) (s a)) enc encModVec := by
  have hmax : ComputableInPolyTime (fun p : α × ℕ => max (q p.1) 1) (encProd enc encUnary) encNat :=
    binary_max' (hq.comp (fst enc encUnary)) (.const 1)
  exact listTabulate htd (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_singlePartyMsgWords {α : Type} {enc : α ↪ List Bool}
    {rd : α → List ℕ} {i : α → ℕ} {sub : α → List ℕ}
    (hrd : ComputableInPolyTime rd enc encUnaryList) (hi : ComputableInPolyTime i enc encUnary)
    (hsub : ComputableInPolyTime sub enc encModVec) :
    ComputableInPolyTime (fun a => singlePartyMsgWords (rd a) (i a) (sub a)) enc encModMatrix :=
  listTabulate ((length_list encUnary).comp hrd) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_cdmNonPivotSubshare {α : Type} {enc : α ↪ List Bool}
    {inp : α → CDMWordSimInput} {coins : α → List ℕ} {i s : α → ℕ}
    (hinp : ComputableInPolyTime inp enc encCDMWordSimInput)
    (hcoins : ComputableInPolyTime coins enc encModVec)
    (hi : ComputableInPolyTime i enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => cdmNonPivotSubshare (inp a) (coins a) (i a) (s a))
      enc encModVec := by
  have hmax : ComputableInPolyTime (fun a => max (inp a).modulus 1) enc encNat :=
    binary_max' (by realize_ppt) (.const 1)
  realize_ppt [cdmNonPivotSubshare, localProdMod, linearShareMod]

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
  have hsum : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => sumVecsMod p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) encModMatrix) encModVec := by
    have hmax := binary_max' ((fst encNat encUnary).comp (fst _ encModMatrix)) (.const 1)
    have hlen := (snd encNat encUnary).comp (fst (encProd encNat encUnary) encModMatrix)
    have hstep : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => vecAddModPad p.1.1.1 p.1.1.2 p.1.2 p.2)
        (encProd (encProd (encProd encNat encUnary) encModVec) encModVec) encModVec := by
      have hq' := binary_max' ((fst encNat encUnary).comp ((fst _ encModVec).comp
        ((fst _ encModVec).comp (fst _ encUnary)))) (.const 1)
      exact listTabulate ((snd encNat encUnary).comp ((fst _ _).comp (fst _ _))) (by realize_ppt)
    refine (foldlWith_inv (step := fun (ql : ℕ × ℕ) acc x => vecAddModPad ql.1 ql.2 acc x)
      (.fst (encProd encNat encUnary) encModMatrix) (.snd (encProd encNat encUnary) encModMatrix)
      (ComputableInPolyTime.replicate hlen (.const 0)) hstep
      (fun p acc => acc.length = p.1.2 ∧ ∀ y ∈ acc, y < max p.1.1 1)
      (fun _ => ⟨List.length_replicate, fun _ hy =>
        (List.mem_replicate.mp hy).2 ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)
      (fun _ _ _ _ _ => ⟨by simp only [vecAddModPad, List.length_map, List.length_range],
        fun _ hy => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          exact Nat.mod_lt _ (by omega)⟩)
      (size := fun p => p.1.2 * (2 * (encNat (max p.1.1 1)).length + 1)) (by growth_poly)
      fun _ _ ⟨hlen_acc, hy_acc⟩ =>
        length_encList_le_mul encNat hlen_acc.le fun y hy =>
          length_encNat_mono (hy_acc y hy).le).of_enc_eq fun _ => rfl
  have hinbox : ComputableInPolyTime
      (fun p : α × ℕ => cdmPivotInbox (inp p.1) (coins p.1) (i p.1) p.2)
      (encProd enc encUnary) encModMatrix := by
    let npSum (p : α × ℕ) : List ℕ :=
      sumVecsMod (inp p.1).modulus ((inp p.1).rowDim.getD (i p.1) 0)
        (((List.range (inp p.1).rowDim.length).filter (· != p.2)).map
          (cdmNonPivotSubshare (inp p.1) (coins p.1) (i p.1)))
    have hsub : ComputableInPolyTime npSum (encProd enc encUnary) encModVec :=
      hsum.comp (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ =>
        (((inp p.1).modulus, (inp p.1).rowDim.getD (i p.1) 0),
          ((List.range (inp p.1).rowDim.length).filter (· != p.2)).map
            (cdmNonPivotSubshare (inp p.1) (coins p.1) (i p.1))))
        (encProd enc encUnary) (encProd (encProd encNat encUnary) encModMatrix))
    have hpiv : ComputableInPolyTime
        (fun p : α × ℕ => vecSubModPad (inp p.1).modulus ((inp p.1).rowDim.getD (i p.1) 0)
          ((inp p.1).outputs.getD (i p.1) []) (npSum p))
        (encProd enc encUnary) encModVec := by
      have hq' : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => max (inp p.1.1).modulus 1)
          (encProd (encProd enc encUnary) encUnary) encNat :=
        binary_max' (by realize_ppt) (.const 1)
      exact listTabulate (by realize_ppt) (by realize_ppt)
    exact listTabulate
      (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (inp p.1).rowDim.length)
        (encProd enc encUnary) encUnary)
      (by realize_ppt)
  realize_ppt [cdmMulSimPartyViewWords, cdmPivotWord]

/-- **Uniform strict-PPT certificate for `cdmMulSimWords`**: a single Turing machine runs in
polynomial time across all `(secParam, modulus, tailDim, rowDim, matrices, recomb, corrupt, inputs,
outputs)`. -/
theorem isPPTOn_cdmMulSimWords :
    IsPPTOn encCDMWordSimInput (encList encCDMPartyViewWords) cdmMulSimWords := by
  have hq : ComputableInPolyTime (fun inp : CDMWordSimInput => inp.modulus)
      encCDMWordSimInput encNat := by
    realize_ppt
  have hqsize : ComputableInPolyTime (fun inp : CDMWordSimInput => inp.modulus.size)
      encCDMWordSimInput encUnary :=
    binary_size.comp hq
  have hsample := (isPPTOn_sampleModNat (by realize_ppt : ComputableInPolyTime
      (fun inp : CDMWordSimInput =>
        inp.secParam + inp.rowDim.length * inp.tailDim + inp.modulus.size)
      encCDMWordSimInput encUnary) hq).replicate (by realize_ppt : ComputableInPolyTime
        (fun inp : CDMWordSimInput => inp.rowDim.length * inp.tailDim)
        encCDMWordSimInput encUnary)
  have htail : ComputableInPolyTime
      (fun p : CDMWordSimInput × List ℕ =>
        (List.range p.1.rowDim.length).map (cdmMulSimPartyViewWords p.1 p.2))
      (encProd encCDMWordSimInput encModVec) (encList encCDMPartyViewWords) :=
    listTabulate (by realize_ppt)
      (computableInPolyTime_cdmMulSimPartyViewWords
        ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _))
  refine (hsample.map_with (f := fun inp coinsFlat =>
      (List.range inp.rowDim.length).map (cdmMulSimPartyViewWords inp coinsFlat))
    htail).congr fun inp => ?_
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
  rintro ⟨q₁, hq₁, ⟨td₁, rd₁, M₁⟩, ρ₁⟩ ⟨q₂, hq₂, ⟨td₂, rd₂, M₂⟩, ρ₂⟩ h
  have hmod : q₁ = q₂ := congrArg CDMDescWords.modulus h
  subst hmod
  have : NeZero q₁ := ⟨hq₁.ne_zero⟩
  have htd : td₁ = td₂ := congrArg CDMDescWords.tailDim h
  have hrd : rd₁ = rd₂ := List.ofFn_injective (congrArg CDMDescWords.rowDim h)
  subst htd
  subst hrd
  have hM : M₁ = M₂ := funext fun i => funext fun r => ofFnZModVec_injective <|
    congrFun (List.ofFn_injective (congrFun (List.ofFn_injective
      (congrArg CDMDescWords.matrices h)) i)) r
  have hρ : ρ₁ = ρ₂ := funext fun i => funext fun r => ofFnZModVec_injective <|
    congrFun (List.ofFn_injective (congrFun (List.ofFn_injective
      (congrArg CDMDescWords.recomb h)) i)) r
  subst hM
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

private def cdmCoinsKey {m : ℕ} (d : CDMDesc m) (coinsFlat : List ℕ) :
    Fin m → LinearKey d.msp :=
  fun s k => ((coinsFlat.getD (s.val * d.msp.tailDim + k.val) 0 : ℕ) : ZMod d.modulus)

private def cdmSimNonPivot {m : ℕ} (d : CDMDesc m) (I : Finset (Fin m))
    (uvI : (i : I) → MulInput d.msp i) (s : Fin m) (κ_s : LinearKey d.msp) (i : I) :
    LinearShare d.msp i.val :=
  if hs : s ∈ I then subShare d.msp d.recomb s (uvI ⟨s, hs⟩) κ_s i.val
  else linearShare d.msp κ_s 0 i.val

private theorem dite_eq_cdmSimNonPivot {m : ℕ} (d : CDMDesc m) (I : Finset (Fin m))
    (uvI : (i : I) → MulInput d.msp i) (s : Fin m) (κ_s : LinearKey d.msp) (i : I)
    (dec : Decidable (s ∈ I)) :
    @dite _ (s ∈ I) dec (fun hs => subShare d.msp d.recomb s (uvI ⟨s, hs⟩) κ_s i.val)
      (fun _ => linearShare d.msp κ_s 0 i.val) = cdmSimNonPivot d I uvI s κ_s i := by
  by_cases hs : s ∈ I <;> simp only [cdmSimNonPivot, hs, ↓reduceDIte]

private theorem dotProductMod_ofFn {q n : ℕ} [NeZero q] (a b : Fin n → ZMod q) :
    dotProductMod q (ofFnZModVec a) (ofFnZModVec b) = (a ⬝ᵥ b).val := by
  have hfold (l : List (ℕ × ℕ)) (init : ℕ) (hi : init < q) :
      l.foldl (fun acc p => (acc + p.1 * p.2) % q) init =
        ((init : ZMod q) + (l.map fun p => (p.1 : ZMod q) * p.2).sum).val := by
    induction l generalizing init with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
        ZMod.val_natCast_of_lt hi]
    | cons p l ih =>
      rw [List.foldl_cons, ih _ (Nat.mod_lt _ (NeZero.pos q))]
      simp only [List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        add_assoc]
  have hzip : (ofFnZModVec a).zip (ofFnZModVec b) =
      List.ofFn fun i : Fin n => ((a i).val, (b i).val) := by
    refine List.ext_getElem (by simp only [ofFnZModVec, List.length_zip, List.length_ofFn,
      min_self]) fun i hi _ => ?_
    simp only [ofFnZModVec, List.getElem_zip, List.getElem_ofFn]
  rw [dotProductMod, Nat.max_eq_left NeZero.one_le, hfold _ 0 (NeZero.pos q), hzip, List.map_ofFn,
    List.sum_ofFn, Nat.cast_zero, zero_add]
  exact congrArg ZMod.val (Finset.sum_congr rfl fun i _ => by
    simp only [Function.comp_apply, ZMod.natCast_zmod_val])

private theorem matVecMod_ofFn {q r c : ℕ} [NeZero q] (M : Matrix (Fin r) (Fin c) (ZMod q))
    (x : Fin c → ZMod q) :
    matVecMod q (ofFnZModMatrix M) (ofFnZModVec x) = ofFnZModVec (M *ᵥ x) := by
  simp only [matVecMod, ofFnZModMatrix, List.map_ofFn, Function.comp_def, ofFnZModVec]
  exact congrArg List.ofFn (funext fun i => dotProductMod_ofFn (M i) x)

private theorem receivedWords_mulViewOf {m : ℕ} (d : CDMDesc m) (i : Fin m)
    (uv_i : MulInput d.msp i) (κ_i : LinearKey d.msp) (inbox_i : Fin m → LinearShare d.msp i) :
    Schedule.receivedWords (allToAllSchedule m (SubShares d.msp))
        (cdmMsgEncodings d.msp (allPairs m))
        (mulViewOf d.msp i uv_i κ_i inbox_i).received =
      List.ofFn fun s : Fin m =>
        encModMatrix (singlePartyMsgWords (List.ofFn d.msp.rowDim) i.val
          (ofFnZModVec (inbox_i s))) := by
  have hL (m_fn : Fin m → SubShares d.msp) (L : List (Fin m × Fin m)) :
      Schedule.receivedWords (msgSchedule (spec := noOracleSpec) (SubShares d.msp) L)
          (cdmMsgEncodings d.msp L) (receivedScheduleOfInbox i m_fn L) =
        L.filterMap fun p => if i = p.2 then some (subSharesEnc d.msp (m_fn p.1)) else none := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      change (if _ : i = p.2 then subSharesEnc d.msp (m_fn p.1) ::
          Schedule.receivedWords (msgSchedule (SubShares d.msp) L) (cdmMsgEncodings d.msp L)
            (receivedScheduleOfInbox i m_fn L)
        else Schedule.receivedWords (msgSchedule (SubShares d.msp) L) (cdmMsgEncodings d.msp L)
          (receivedScheduleOfInbox i m_fn L)) = _
      by_cases hi : i = p.2 <;> simp only [hi, ↓reduceDIte, List.filterMap_cons, ↓reduceIte, ih]
  have hrow (y : List Bool) (L : List (Fin m)) (hn : L.Nodup) (hmem : i ∈ L) :
      (L.filterMap fun r => if i = r then some y else none) = [y] := by
    induction L with
    | nil => cases hmem
    | cons r L ih =>
      obtain ⟨hr_nmem, hn'⟩ := List.nodup_cons.mp hn
      by_cases hr : i = r
      · subst hr
        rw [List.filterMap_cons, ite_eq_left rfl, List.filterMap_eq_nil_iff.mpr fun r' hr' => by
          simp only [show i ≠ r' from fun h => hr_nmem (h ▸ hr'), ↓reduceIte]]
      · simp only [List.filterMap_cons, hr, ↓reduceIte,
          ih hn' ((List.mem_cons.mp hmem).resolve_left hr)]
  change Schedule.receivedWords (msgSchedule (SubShares d.msp) (allPairs m))
    (cdmMsgEncodings d.msp (allPairs m))
    (receivedScheduleOfInbox i (fun s => Pi.single i (inbox_i s)) (allPairs m)) = _
  rw [hL, allPairs, List.filterMap_flatMap]
  simp only [List.filterMap_map, Function.comp_def,
    hrow _ (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)]
  rw [← List.flatMap_map (f := fun a => subSharesEnc d.msp (Pi.single i (inbox_i a)))
      (g := fun y => [y]), List.flatMap_singleton', ← List.ofFn_eq_map]
  refine congrArg List.ofFn (funext fun s => ?_)
  simp only [subSharesEnc, singlePartyMsgWords, List.length_ofFn, List.map_range_eq_ofFn]
  refine congrArg encModMatrix (congrArg List.ofFn (funext fun j => ?_))
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Pi.single_eq_same]
  · simp only [Fin.val_ne_of_ne hji, ↓reduceIte, Pi.single_eq_of_ne hji, List.getD_ofFn,
      ofFnZModVec, Pi.zero_apply, ZMod.val_zero, List.ofFn_const]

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

private theorem cdmKeyAt_eq_ofFn {m : ℕ} (d : CDMDesc m) (coinsFlat : List ℕ) (s : Fin m) :
    cdmKeyAt d.modulus d.msp.tailDim coinsFlat s.val =
      ofFnZModVec (cdmCoinsKey d coinsFlat s) := by
  rw [cdmKeyAt, List.map_range_eq_ofFn, ofFnZModVec]
  simp only [cdmCoinsKey, Nat.max_eq_left NeZero.one_le, ZMod.val_natCast]

private theorem cdmNonPivotSubshare_simInput {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) (coinsFlat : List ℕ) (i : I) (s : Fin m) :
    cdmNonPivotSubshare (simInputToCDMWords x) coinsFlat i.val.val s.val =
      ofFnZModVec (cdmSimNonPivot x.desc I x.inputs s (cdmCoinsKey x.desc coinsFlat s) i) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have hlin (k : LinearKey x.desc.msp) (c : ZMod x.desc.modulus) :
      linearShareMod x.desc.modulus (ofFnZModMatrix (x.desc.msp.matrix i.val))
          (ofFnZModVec k) c.val =
        ofFnZModVec (linearShare x.desc.msp k c i.val) := by
    rw [linearShareMod, Nat.max_eq_left NeZero.one_le, Nat.mod_eq_of_lt (ZMod.val_lt c),
      show c.val :: ofFnZModVec k = ofFnZModVec (Fin.cons c k) by
        simp only [ofFnZModVec, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ],
      matVecMod_ofFn, linearShare]
  dsimp only [cdmNonPivotSubshare, cdmSimNonPivot]
  simp only [simInputToCDMWords, cdmDescToWords, List.getD_ofFn, cdmKeyAt_eq_ofFn]
  by_cases hs : s ∈ I
  · simp only [hs, decide_true, ↓reduceIte, ↓reduceDIte, localProdMod, matVecMod_ofFn,
      dotProductMod_ofFn, hlin, subShare, localProduct]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
      ← ZMod.val_zero (n := x.desc.modulus), hlin]

private theorem cdmMulSimPartyViewWords_eq_cdmViewRep {m : ℕ} {I : Finset (Fin m)}
    (x : SimInput (cdmMulFamily m) I) (coinsFlat : List ℕ) (i : I) :
    let κ := cdmCoinsKey x.desc coinsFlat
    cdmMulSimPartyViewWords (simInputToCDMWords x) coinsFlat i.val =
      cdmViewRep x.desc i.val
        (match cdmPivot m I with
        | some j₀ =>
            mulViewOf x.desc.msp i.val (x.inputs i) (κ i.val) fun s =>
              if s = j₀ then
                x.outputs i - ∑ s' ∈ Finset.univ.erase j₀,
                  cdmSimNonPivot x.desc I x.inputs s' (κ s') i
              else cdmSimNonPivot x.desc I x.inputs s (κ s) i
        | none => mulViewOf x.desc.msp i.val (x.inputs i) 0 0) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  have hpivWord : cdmPivotWord (simInputToCDMWords x).corrupt = (cdmPivot m I).map Fin.val := by
    rw [cdmPivotWord, cdmPivot, show (simInputToCDMWords x).corrupt.zipIdx =
        (List.finRange m).map fun j => (decide (j ∈ I), j.val) from
      List.ext_getElem
        (by simp only [simInputToCDMWords, List.length_zipIdx, List.length_ofFn, List.length_map,
          List.length_finRange])
        fun _ _ _ => by simp only [simInputToCDMWords, List.getElem_zipIdx, List.getElem_ofFn,
          List.getElem_map, List.getElem_finRange, Nat.zero_add, Fin.cast_mk],
      List.find?_map, Option.map_map]
    rfl
  dsimp only [cdmMulSimPartyViewWords, cdmViewRep]
  rw [hpivWord]
  cases hpiv : cdmPivot m I with
  | none =>
    rw [receivedWords_mulViewOf]
    simp only [Option.map_none, simInputToCDMWords, cdmDescToWords, List.getD_ofFn, i.property,
      ↓reduceDIte, List.length_ofFn, mulViewOf, ofFnZModVec, Pi.zero_apply, ZMod.val_zero,
      List.ofFn_const]
  | some j₀ =>
    simp only [Option.map_some, receivedWords_mulViewOf]
    congr 1
    · simp only [simInputToCDMWords, List.getD_ofFn, i.property, ↓reduceDIte, mulViewOf]
    · simp only [simInputToCDMWords, cdmDescToWords, cdmKeyAt_eq_ofFn, mulViewOf]
    · set np : Fin m → LinearShare x.desc.msp i.val := fun s =>
        cdmSimNonPivot x.desc I x.inputs s (cdmCoinsKey x.desc coinsFlat s) i
      rw [cdmPivotInbox, show (simInputToCDMWords x).rowDim = List.ofFn x.desc.msp.rowDim from rfl,
        show (simInputToCDMWords x).modulus = x.desc.modulus from rfl,
        List.length_ofFn, List.map_map, List.map_range_eq_ofFn]
      refine congrArg List.ofFn (funext fun s =>
        congrArg (fun sub => encModMatrix (singlePartyMsgWords _ _ sub)) ?_)
      by_cases hs0 : s = j₀
      · subst hs0
        simp only [↓reduceIte, List.getD_ofFn]
        rw [show (simInputToCDMWords x).outputs.getD i.val.val [] = ofFnZModVec (x.outputs i) by
            simp only [simInputToCDMWords, List.getD_ofFn, i.property, ↓reduceDIte],
          ← List.map_coe_finRange_eq_range (n := m), List.filter_map, List.map_map,
          List.map_congr_left
            (f := cdmNonPivotSubshare (simInputToCDMWords x) coinsFlat i.val.val ∘ Fin.val)
            (g := ofFnZModVec ∘ np)
            fun t _ => cdmNonPivotSubshare_simInput x coinsFlat i t,
          ← List.map_map, sumVecsMod, List.foldl_map,
          show List.replicate (x.desc.msp.rowDim i.val) 0 =
            ofFnZModVec (0 : LinearShare x.desc.msp i.val) by
            simp only [ofFnZModVec, Pi.zero_apply, ZMod.val_zero, List.ofFn_const],
          List.foldl_hom ofFnZModVec (g₁ := (· + ·)) fun a b => by
            simp only [vecAddModPad, List.map_range_eq_ofFn, ofFnZModVec, List.getD_ofFn,
              Nat.max_eq_left NeZero.one_le, Pi.add_apply, ZMod.val_add],
          ← List.sum_eq_foldl, ← List.sum_toFinset np ((List.nodup_finRange m).filter _),
          show ((List.finRange m).filter ((· != s.val) ∘ Fin.val)).toFinset = Finset.univ.erase s
            from Finset.ext fun t => by simp [Fin.val_inj],
          vecSubModPad, List.map_range_eq_ofFn, ofFnZModVec]
        refine congrArg List.ofFn (funext fun k => ?_)
        simpa only [ofFnZModVec, List.getD_ofFn, Nat.max_eq_left NeZero.one_le,
          Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val,
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos _)), Pi.sub_apply] using
          congrArg ZMod.val (ZMod.natCast_add_sub_mod_eq_sub x.desc.modulus
            (x.outputs i k).val ((∑ s' ∈ Finset.univ.erase s, np s') k).val)
      · simp only [Fin.val_ne_of_ne hs0, hs0, ↓reduceIte, cdmNonPivotSubshare_simInput]

end Bridge

/-! #### Efficiency certificate, closeness, and `SemiHonestSecure` for `cdmMulFamily` -/

section Security

/-- `cdmMulSimApprox m I` is a uniform strict-PPT simulator family for `cdmMulEncoding m`. -/
theorem isPPT_cdmMulSimApprox (m : ℕ) (I : Finset (Fin m)) :
    (cdmMulSimApprox m I).IsPPT (cdmMulEncoding m) := by
  let eI := encSimInput (I := I) (cdmMulEncoding m)
  have hx : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => x) eI eI := .id'
  have hd : ComputableInPolyTime (fun x : SimInput (cdmMulFamily m) I => cdmDescToWords x.desc)
      eI encCDMDescWords :=
    (encSimInput_desc_polyTime (cdmMulEncoding m) hx).of_enc_eq fun _ => rfl
  have hinp :
      ComputableInPolyTime (simInputToCDMWords (m := m) (I := I)) eI encCDMWordSimInput := by
    let : DecidablePred (· ∈ I) := Classical.decPred _
    have hin : ComputableInPolyTime (fun x => (simInputToCDMWords x).inputs) eI encModSharePairs :=
      .ofFn fun j => if hj : j ∈ I then
        (PartyEncoding.encCoalition_apply_polyTime (cdmMulEncoding m).input
          (encSimInput_inputs_polyTime (cdmMulEncoding m) hx) ⟨j, hj⟩).of_enc_eq fun _ => by
            simp only [hj, ↓reduceDIte]
            rfl
      else by simpa only [hj, ↓reduceDIte] using ComputableInPolyTime.const ([], [])
    have hout : ComputableInPolyTime (fun x => (simInputToCDMWords x).outputs) eI encModMatrix :=
      .ofFn fun j => if hj : j ∈ I then
        (PartyEncoding.encCoalition_apply_polyTime (cdmMulEncoding m).output
          (encSimInput_outputs_polyTime (cdmMulEncoding m) hx) ⟨j, hj⟩).of_enc_eq fun _ => by
            simp only [hj, ↓reduceDIte]
            rfl
      else by simpa only [hj, ↓reduceDIte] using ComputableInPolyTime.const []
    exact (encCDMWordSimInput_mk_polyTime (encSimInput_secParam_polyTime (cdmMulEncoding m) hx)
      (encCDMDescWords_modulus_polyTime hd) (encCDMDescWords_tailDim_polyTime hd)
      (encCDMDescWords_rowDim_polyTime hd) (encCDMDescWords_matrices_polyTime hd)
      (encCDMDescWords_recomb_polyTime hd) (.const _) hin hout).of_enc_eq fun _ => rfl
  have hproj : ComputableInPolyTime
      (fun vs : List CDMPartyViewWords => fun i : I => vs.getD i.val.val ⟨([], []), [], []⟩)
      (encList encCDMPartyViewWords) (encDPi fun i : I => (cdmMulEncoding m).view.enc i) :=
    ComputableInPolyTime.dpi fun i => by realize_ppt
  refine ((isPPTOn_cdmMulSimWords.preprocess hinp).map hproj).congr fun x => ?_
  change _ = ProbComp.eval ((fun v (i : I) => cdmViewRep x.desc i.val (v i)) <$>
    cdmMulSimApprox m I x.secParam x.desc x.inputs x.outputs)
  have hm_eq : (simInputToCDMWords x).rowDim.length = m := by
    simp only [simInputToCDMWords, cdmDescToWords, List.length_ofFn]
  simp only [cdmMulSimWords, hm_eq, bind_pure_comp, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def]
  dsimp only [cdmMulSimApprox]
  cases hpiv : cdmPivot m I with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_map]
    refine (PMF.map_congr_on_support _ _ (fun _ => _) fun coinsFlat _ => funext fun i => ?_).trans
      (PMF.map_const _ _)
    rw [List.getD_map_range _ _ i.val.isLt]
    simpa only [hpiv, Function.const_apply] using
      cdmMulSimPartyViewWords_eq_cdmViewRep x coinsFlat i
  | some j₀ =>
    simp only [bind_pure_comp, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun coinsFlat => funext fun i => ?_)
    rw [List.getD_map_range _ _ i.val.isLt]
    have hrep := cdmMulSimPartyViewWords_eq_cdmViewRep x coinsFlat i
    simp only [hpiv] at hrep
    simp only [dite_eq_cdmSimNonPivot]
    exact hrep

private theorem mulSim_eq_map_idealCoins {m : ℕ} (d : CDMDesc m) (I : Finset (Fin m))
    {j₀ : Fin m} (hpiv : cdmPivot m I = some j₀) (uvI : (i : I) → MulInput d.msp i)
    (yI : (i : I) → LinearShare d.msp i) :
    ProbComp.eval (mulSim d.msp d.recomb I uvI yI) =
      ((PMF.uniformOfFintype (Fin (m * d.msp.tailDim) → ZMod d.modulus)).map
        fun v => List.ofFn fun idx => (v idx).val).map fun coinsFlat i =>
          mulViewOf d.msp i.val (uvI i) (cdmCoinsKey d coinsFlat i.val) fun s =>
            if s = j₀ then
              yI i - ∑ s' ∈ Finset.univ.erase j₀,
                cdmSimNonPivot d I uvI s' (cdmCoinsKey d coinsFlat s') i
            else cdmSimNonPivot d I uvI s (cdmCoinsKey d coinsFlat s) i := by
  rw [mulSim, hpiv, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp only [ProbComp.eval_pure, PMF.map_comp]
  let e : (Fin (m * d.msp.tailDim) → ZMod d.modulus) ≃ (Fin m → LinearKey d.msp) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  relabel_uniform ← e with v
  have hκ : cdmCoinsKey d (List.ofFn fun idx => (v idx).val) = e v :=
    funext fun s => funext fun k => by
      have hidx : s.val * d.msp.tailDim + k.val = (finProdFinEquiv (s, k)).val := by
        rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
      rw [cdmCoinsKey, List.getD_ofFn_of_lt _ (hidx ▸ (finProdFinEquiv (s, k)).isLt),
        show (⟨s.val * d.msp.tailDim + k.val, _⟩ : Fin _) = finProdFinEquiv (s, k) from
          Fin.ext hidx,
        ZMod.natCast_zmod_val]
      rfl
  simp only [Function.comp_def, hκ, dite_eq_cdmSimNonPivot]

/-- **Statistical closeness of `cdmMulSimApprox` to exact `mulSim`**: at every security parameter
`n`, public parameters `d`, coalition inputs `uvI`, and coalition outputs `yI`, the simulated
view distribution lies within total variation `1 / 2 ^ n` of `mulSim`. -/
theorem closeTo_cdmMulSimApprox {m : ℕ} (I : Finset (Fin m)) (n : ℕ) (d : CDMDesc m)
    (uvI : (i : I) → MulInput d.msp i) (yI : (i : I) → LinearShare d.msp i) :
    CloseTo (ProbComp.eval (mulSim d.msp d.recomb I uvI yI))
      (ProbComp.eval (cdmMulSimApprox m I n d uvI yI)) (1 / 2 ^ n) := by
  cases hpiv : cdmPivot m I with
  | none =>
    simp only [mulSim, cdmMulSimApprox, hpiv]
    exact (CloseTo.refl _).mono zero_le
  | some j₀ =>
    rw [mulSim_eq_map_idealCoins d I hpiv uvI yI]
    simp only [cdmMulSimApprox, hpiv, bind_pure_comp, ProbComp.eval_map]
    exact (ProbComp.closeTo_replicate_sampleModNat_add_size
      (m * d.msp.tailDim) n d.modulus).map _

/-- Over `ZMod 2`, `cdmMulSimApprox` agrees **identically** with `mulSim` (`0` statistical error),
because reducing a `w`-bit fair number modulo `2` for `w ≥ 1` is exact. -/
theorem eval_cdmMulSimApprox_eq_mulSim_of_two {m : ℕ} (I : Finset (Fin m)) (n : ℕ)
    {d : CDMDesc m} (hq : d.modulus = 2) (uvI : (i : I) → MulInput d.msp i)
    (yI : (i : I) → LinearShare d.msp i) :
    ProbComp.eval (cdmMulSimApprox m I n d uvI yI) =
      ProbComp.eval (mulSim d.msp d.recomb I uvI yI) := by
  open scoped Cslib.Probability.PMF in
  cases hpiv : cdmPivot m I with
  | none => simp only [cdmMulSimApprox, mulSim, hpiv]
  | some j₀ =>
    rw [mulSim_eq_map_idealCoins d I hpiv uvI yI]
    simp only [cdmMulSimApprox, hpiv, bind_pure_comp, ProbComp.eval_map]
    congr 1
    rcases d with ⟨q, hprime, P, ρ⟩
    dsimp only at hq ⊢
    subst hq
    refine ProbComp.eval_replicate_of_uniform (m * P.tailDim) _ _ ?_
    set w := n + m * P.tailDim + (2 : ℕ).size
    have hw : w ≠ 0 := by
      have hsz : (2 : ℕ).size = 2 := by decide
      omega
    rw [ProbComp.eval_sampleModNat_eq_map_val, ProbComp.eval_map, ProbComp.eval_sampleModNat]
    congr 1
    rw [PMF.map_comp, show ((Nat.cast : ℕ → ZMod 2) ∘ fun x : Fin (2 ^ w) => x.val % 2) =
      fun x => (x.val : ZMod 2) from funext fun x => ZMod.natCast_mod _ _]
    have hdist := Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le (2 ^ w) 2
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hw), Nat.cast_zero, zero_div] at hdist
    exact dist_le_zero.mp hdist

private theorem realGame_eq_idealGame_mulSim {m : ℕ} (I : Finset (Fin m))
    {setup : ℕ → PMF (CDMDesc m)}
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Z : Environment (cdmMulFamily m) setup I) (n : ℕ) :
    (cdmMulFamily m).realGame (fun _ _ => noOracleWorld) setup I Z n =
      (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
        (fun _ d => mulSim d.msp d.recomb I) Z n := by
  refine Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  obtain ⟨hI, hne | rfl⟩ := hsetup n d hd
  · simp only [hd, ↓reduceDIte, idealJoint_mulFunctionality_eq_realJoint d.msp d.recomb hI hne]
  · simp only [hd, ↓reduceDIte, idealJoint_mulFunctionality_eq_realJoint_zero d.msp d.recomb I]

/-- **Concrete `(1 / 2 ^ n)`-secure `SemiHonestWithin` for `cdmMulFamily m`** against any static
coalition `I` that is rejected across the support of `setup` (either `I ≠ Finset.univ` or `m = 0`),
with uniform strict-PPT simulator `cdmMulSimApprox m I` and arbitrary distinguisher predicate
`Within`. -/
theorem cdmMulFamily_semiHonestWithin {Resource : Type*} {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Within : ℕ → Resource → Environment (cdmMulFamily m) setup I → Prop) :
    (cdmMulFamily m).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) Within
      (fun n _ => (1 : ℝ≥0) / 2 ^ n) := by
  simpa only [zero_add] using ProtocolFamily.SemiHonestWithin.of_close_sim
    (S := fun _ (d : CDMDesc m) => mulSim d.msp d.recomb I) (ε := fun _ _ => 0)
    (fun n _ Z _ => by rw [realGame_eq_idealGame_mulSim I hsetup Z n, Game.advantage_self])
    (isPPT_cdmMulSimApprox m I)
    fun n d uvI yI k => Game.advantage_bind_le_of_closeTo (ε := (1 : ℝ≥0) / 2 ^ n) (by
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat] using closeTo_cdmMulSimApprox I n d uvI yI) k

/-- **Exact `0`-error concrete `SemiHonestWithin` over `ZMod 2`**: when every supported instance
in `setup` uses prime `2`, the uniform strict-PPT simulator `cdmMulSimApprox m I` has exact `0`
distinguishing advantage against arbitrary environments. -/
theorem cdmMulFamily_semiHonestWithin_zmod2 {Resource : Type*} {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support,
      d.modulus = 2 ∧ ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0))
    (Within : ℕ → Resource → Environment (cdmMulFamily m) setup I → Prop) :
    (cdmMulFamily m).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) Within
      (fun _ _ => 0) := by
  refine ⟨cdmMulSimApprox m I, isPPT_cdmMulSimApprox m I, fun n _ Z _ => ?_⟩
  rw [realGame_eq_idealGame_mulSim I (fun n d hd => (hsetup n d hd).2) Z n]
  have hideal :
      (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
          (fun _ d => mulSim d.msp d.recomb I) Z n =
        (cdmMulFamily m).idealGame (fun _ d => mulFunctionality d.msp d.recomb) setup I
          (cdmMulSimApprox m I) Z n :=
    Cslib.Probability.PMF.bind_congr_on_support (setup n) _ _ fun d hd => by
      simp only [hd, ↓reduceDIte, eval_idealJoint,
        eval_cdmMulSimApprox_eq_mulSim_of_two I n (hsetup n d hd).1]
  rw [hideal, Game.advantage_self]

/-- **Asymptotic `SemiHonestSecure` of `cdmMulFamily m`** against any static coalition `I`
rejected across `setup` (with `I ≠ Finset.univ` or `m = 0`), unconditionally without computational
assumptions. -/
theorem cdmMulFamily_semiHonestSecure {m : ℕ} (I : Finset (Fin m))
    (setup : ℕ → PMF (CDMDesc m))
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, ¬ d.msp.Accepts I ∧ (I ≠ Finset.univ ∨ m = 0)) :
    (cdmMulFamily m).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ d => mulFunctionality d.msp d.recomb) setup I (cdmMulEncoding m) :=
  (cdmMulFamily_semiHonestWithin I setup hsetup
    (fun _ (_ : Unit) _ => True)).semiHonestSecure_of_schedule
    (fun _ : ℕ → Unit => True) (fun _ _ => ⟨fun _ => (), trivial, .of_forall fun _ => trivial⟩)
    fun _ _ => by
      simpa only [one_div, inv_pow] using
        negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)

end Security

end AsymptoticFamily

end Cslib.Crypto.Protocols.MPC.CDM
