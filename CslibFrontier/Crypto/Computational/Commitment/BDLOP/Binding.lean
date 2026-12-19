/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Basic
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector

import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# BDLOP Computational Relaxed-Opening Binding to Hermite Module-SIS

Reduces systematic-key relaxed-opening binding of BDLOP commitments (`bdlopBindingExperiment`)
to `ModuleSIS.hermiteExperiment` via an explicit uniform strict-PPT solver
`bdlopBindingToHermiteSIS`:

* Given the Hermite right block `A₁_right`, `bdlopBindingToHermiteSIS` samples the message block
  `A₂_right` via modular sampling (`sampleModMatrix`), runs the binding adversary `𝒜` on
  `bdlopSystematicKey A₁_right A₂_right`, and extracts the kernel difference
  `z = f₂ · r₁ - f₁ · r₂`.
* `isPPT_bdlopBindingToHermiteSIS` certifies that `bdlopBindingToHermiteSIS` is uniform strict PPT
  on `(bdlopSISParams ...).encInput` whenever the parameter schedules and `𝒜` are polynomial-time.
* `bdlop_binding_succProbability_le_hermiteExperiment` bounds the binding experiment's success
  probability by `ModuleSIS.hermiteExperiment` plus `(l * k_s * d) / 2 ^ prec` from modular
  sampling.

## Scope

* **Binding scope**: `bdlop_binding_succProbability_le_hermiteExperiment` reduces systematic-key
  relaxed binding via an `IsPPT`-certified solver to `ModuleSIS.hermiteExperiment`
  (`CslibFrontier.Crypto.Computational.SIS.Hermite`). `CslibFrontier` currently provides
  asymptotic `ModuleSIS` (`CslibFrontier.Crypto.Computational.SIS.Module`) only for unstructured
  uniform matrices and has no asymptotic Hermite Module-SIS assumption; bridging uniform and
  Hermite `ModuleSIS` requires invertible-subblock probabilities (not proved here).

## Main definitions

* `Cslib.Crypto.BDLOPBindingOutput`: adversary output containing a commitment and two relaxed
  openings.
* `Cslib.Crypto.encodeBDLOPRelaxedOpening`, `Cslib.Crypto.encodeBDLOPBindingOutput`: canonical
  prefix-free encodings for relaxed openings and binding adversary outputs.
* `Cslib.Crypto.bdlopSISParams`, `Cslib.Crypto.BDLOPBindingInput`,
  `Cslib.Crypto.BDLOPBindingAdversary`, `Cslib.Crypto.BDLOPBindingAdversary.IsPPT`: parameter
  bundle, input framing, and uniform strict-PPT adversary class.
* `Cslib.Crypto.bdlopBindingExperiment`, `Cslib.Crypto.sampleModMatrix`,
  `Cslib.Crypto.bdlopBindingToHermiteSIS`: binding experiment, modular matrix sampler, and
  Hermite Module-SIS reduction.

## Main results

* `Cslib.Crypto.isPPT_bdlopBindingToHermiteSIS`: uniform strict-PPT efficiency witness for
  `bdlopBindingToHermiteSIS`.
* `Cslib.Crypto.bdlop_binding_succProbability_le_hermiteExperiment`: concrete binding reduction
  bound to `ModuleSIS.hermiteExperiment`.

## Implementation notes

* The systematic-key residue builders (`BDLOP.hermiteResidues`, `BDLOP.a2Residues`) and their
  correctness and `@[fun_prop]` poly-time lemmas live under `Cslib.Crypto.BDLOP` so both
  `BDLOP.Binding` and `BDLOP.Hiding` reuse them without expanding the public import closure with
  `SIS.Native`.
* `extractBindingDiffWord` decodes the nested opening words via single-level `Decoder.pair` steps
  so neither source syntax nor elaborated terms contain depth-≥2 positional projection chains.

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Binding Adversary Output, Input Framing, and Experiment -/

/-- An adversary's attempted binding collision for BDLOP: one commitment and two relaxed openings
`opening₁` and `opening₂`. -/
@[ext]
structure BDLOPBindingOutput (d q n_b l k : ℕ) where
  /-- The commitment opened twice. -/
  com : BDLOPCommitment d q n_b l
  /-- First relaxed opening. -/
  opening₁ : BDLOPRelaxedOpening d q n_b l k
  /-- Second relaxed opening. -/
  opening₂ : BDLOPRelaxedOpening d q n_b l k

/-- Canonical prefix-free encoding of a `BDLOPRelaxedOpening`. -/
@[expose] def encodeBDLOPRelaxedOpening {d q n_b l k : ℕ}
    (op : BDLOPRelaxedOpening d q n_b l k) : List Bool :=
  encProd (encList encIntBin) (encProd (encList (encList encIntBin)) (encList (encList encNat)))
    (List.ofFn op.fBar, List.ofFn fun j => List.ofFn (op.r j),
      List.ofFn fun j => List.ofFn fun i => (op.m j i).val)

/-- Canonical prefix-free encoding of a `BDLOPBindingOutput`. -/
@[expose] def encodeBDLOPBindingOutput {d q n_b l k : ℕ}
    (out : BDLOPBindingOutput d q n_b l k) : List Bool :=
  encProd encBits (encProd encBits encBits)
    (encodeBDLOPCom out.com, encodeBDLOPRelaxedOpening out.opening₁,
      encodeBDLOPRelaxedOpening out.opening₂)

/-- `ModuleSISParams` matching the Hermite binding problem of systematic BDLOP keys at schedules
`(n_b, l, k_s, d, q, β_f, β_r)`: `n_b κ × (l κ + k_s κ)` over `ℤ_{q κ}[X]/(X^{d κ} + 1)` with
norm bound `2 * d κ * β_f κ * β_r κ`. -/
@[expose] def bdlopSISParams (n_b l k_s d q β_f β_r : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ)) :
    ModuleSISParams where
  n := d
  d := n_b
  k κ := l κ + k_s κ
  q := q
  β κ := 2 * d κ * β_f κ * β_r κ
  hq := hq

/-- Input to a BDLOP binding adversary over parameter schedules `(n_b, l, k_s, d, q)`. -/
structure BDLOPBindingInput (n_b l k_s d q : ℕ → ℕ) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Commitment key at `secParam`. -/
  key : BDLOPKey (d secParam) (q secParam) (n_b secParam) (l secParam)
    (n_b secParam + (l secParam + k_s secParam))

/-- Word layout `(κ, encodeBDLOPKey key)` of a BDLOP binding input. -/
@[expose] def BDLOPBindingInput.words {n_b l k_s d q : ℕ → ℕ}
    (x : BDLOPBindingInput n_b l k_s d q) : ℕ × List Bool :=
  (x.secParam, encodeBDLOPKey x.key)

theorem BDLOPBindingInput.words_injective {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)] :
    Function.Injective (BDLOPBindingInput.words (n_b := n_b) (l := l) (k_s := k_s) (d := d)
      (q := q)) := by
  rintro ⟨κ, key⟩ ⟨κ', key'⟩ h
  simp only [BDLOPBindingInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [encodeBDLOPKey_injective h]

/-- Canonical framing of `BDLOPBindingInput` matching `ModuleSISParams.encInput`. -/
@[expose] def BDLOPBindingInput.encInput (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    BDLOPBindingInput n_b l k_s d q ↪ List Bool :=
  (⟨BDLOPBindingInput.words, BDLOPBindingInput.words_injective⟩ :
    BDLOPBindingInput n_b l k_s d q ↪ _).trans (encProd encUnary encBits)

/-- Family-indexed BDLOP relaxed-binding adversary against systematic keys. -/
abbrev BDLOPBindingAdversary (n_b l k_s d q : ℕ → ℕ) : Type :=
  (κ : ℕ) → BDLOPKey (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ)) →
    ProbComp (BDLOPBindingOutput (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ)))

/-- Uniform strict-PPT efficiency predicate for a BDLOP binding adversary. -/
@[expose] def BDLOPBindingAdversary.IsPPT {n_b l k_s d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) : Prop :=
  IsPPTOn (BDLOPBindingInput.encInput n_b l k_s d q) encBits fun x =>
    encodeBDLOPBindingOutput <$> 𝒜 x.secParam x.key

/-- Fixed-parameter BDLOP relaxed-binding experiment under systematic keys: draw uniform
`A₁_right` and `A₂_right`, pass `bdlopSystematicKey A₁_right A₂_right` to `𝒜`, and accept when the
output contains two valid relaxed openings of `out.com` to distinct messages `m₁ ≠ m₂`. -/
@[expose] noncomputable def bdlopBindingExperiment {d q n_b l k_s : ℕ} [NeZero q]
    (β_f β_r : ℕ)
    (𝒜 : BDLOPKey d q n_b l (n_b + (l + k_s)) →
      ProbComp (BDLOPBindingOutput d q n_b l (n_b + (l + k_s)))) : ProbComp Bool :=
  open Classical in do
  let A₁_right ← ProbComp.uniform (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
  let A₂_right ← ProbComp.uniform (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
  let key := bdlopSystematicKey A₁_right A₂_right
  let out ← 𝒜 key
  return decide (out.opening₁.m ≠ out.opening₂.m ∧
    IsBDLOPRelaxedOpening key out.com out.opening₁ β_f β_r ∧
    IsBDLOPRelaxedOpening key out.com out.opening₂ β_f β_r)

/-- Modular matrix sampler drawing independent entries via `ProbComp.sampleModNat width q`. -/
@[expose] noncomputable def sampleModMatrix (rows cols deg width q : ℕ) :
    ProbComp (Matrix (Fin rows) (Fin cols) (Fin deg → ZMod q)) :=
  OracleComp.replicateFin rows (OracleComp.replicateFin cols
    (OracleComp.replicateFin deg ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)))

private theorem eval_sampleModMatrix (rows cols deg width q : ℕ) [NeZero q] :
    ProbComp.eval (sampleModMatrix rows cols deg width q) =
      (PMF.pi fun _ : Fin rows => PMF.pi fun _ : Fin cols => PMF.pi fun _ : Fin deg =>
        (ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)) := by
  change ProbComp.eval (OracleComp.replicateFin rows (OracleComp.replicateFin cols
      (OracleComp.replicateFin deg ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)))) =
    _
  simp only [ProbComp.eval_replicateFin, ProbComp.eval_map]

/-- Certified Hermite Module-SIS reduction from a systematic BDLOP binding adversary `𝒜`:
on Hermite right block `A₁_right`, sample `A₂_right` via `ProbComp.sampleModNat ((q κ).size +
prec κ) (q κ)`, run `𝒜` on `bdlopSystematicKey A₁_right A₂_right`, and return
`f₂ · r₁ - f₁ · r₂`. -/
@[expose] noncomputable def bdlopBindingToHermiteSIS
    (n_b l k_s d q prec : ℕ → ℕ)
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q)
    (κ : ℕ) (A₁_right : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ))) :
    ProbComp (Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ) := do
  let A₂_right ← sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ) (q κ)
  let out ← 𝒜 κ (bdlopSystematicKey A₁_right A₂_right)
  return fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
    negacyclicMul out.opening₁.fBar (out.opening₂.r j)

/-! ### Systematic-Key Residue Encoders (Shared with Hiding) -/

namespace BDLOP

/-- Residue-list representation of the Hermite matrix `[I_{n_b} | R]` given the right-block
residue rows `R`. -/
@[expose] def hermiteResidues (n_b d q : ℕ) (R : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  (List.range n_b).map fun i =>
    ((List.range n_b).map fun j =>
      if j = i then (List.range d).map fun t => if t = 0 then 1 % q else 0
      else List.replicate d 0) ++ R.getD i []

/-- Residue-list representation of the systematic BDLOP message matrix `[0 | I_l | R]` given the
right-block residue rows `R`. -/
@[expose] def a2Residues (n_b l d q : ℕ) (R : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  (List.range l).map fun i =>
    List.replicate n_b (List.replicate d 0) ++
    ((List.range l).map fun j =>
      if j = i then (List.range d).map fun t => if t = 0 then 1 % q else 0
      else List.replicate d 0) ++
    R.getD i []

private theorem polyResidues_unit {d q : ℕ} :
    polyResidues ((1 : Negacyclic (ZMod q) d).coeffs) =
      (List.range d).map fun t => if t = 0 then 1 % q else 0 := by
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  simp only [Negacyclic.coeffs_one]
  split_ifs <;> simp [ZMod.val_one_eq_one_mod]

private theorem polyResidues_zero {d q : ℕ} :
    polyResidues (0 : Fin d → ZMod q) = List.replicate d 0 := by
  simp [polyResidues, List.ofFn_const]

theorem hermiteResidues_eq {n_b k d q : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)) :
    hermiteResidues n_b d q
        (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A i j t).val) =
      List.ofFn fun i => List.ofFn fun j => List.ofFn fun t =>
        (ModuleSIS.hermiteMatrix A i j t).val := by
  apply List.ext_getElem (by simp [hermiteResidues]) fun i hi _ => ?_
  have hin : i < n_b := by simpa [hermiteResidues] using hi
  simp only [hermiteResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_ofFn_of_lt _ hin, ModuleSIS.hermiteMatrix]
  change _ = List.ofFn (polyResidues ∘ Fin.append _ _)
  rw [← List.map_ofFn, List.ofFn_fin_append, List.map_append, List.map_ofFn, List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  by_cases hj_i : j = i
  · simp [hj_i, polyResidues_unit]
  · simp [Fin.ext_iff, hj_i, polyResidues_zero]

theorem a2Residues_eq {n_b l k_s d q : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    a2Residues n_b l d q
        (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₂_right i j t).val) =
      List.ofFn fun i => List.ofFn fun j => List.ofFn fun t =>
        ((bdlopSystematicKey A₁_right A₂_right).A₂ i j t).val := by
  apply List.ext_getElem (by simp [a2Residues]) fun i hi _ => ?_
  have hil : i < l := by simpa [a2Residues] using hi
  simp only [a2Residues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_ofFn_of_lt _ hil, bdlopSystematicKey, List.append_assoc]
  change _ = List.ofFn (polyResidues ∘ Fin.append _ (Fin.append _ _))
  rw [← List.map_ofFn, List.ofFn_fin_append, List.ofFn_fin_append, List.map_append,
    List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  congr 1
  · simp [Function.comp_def, List.ofFn_const, polyResidues_zero]
  · congr 1
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    by_cases hj_i : j = i
    · simp [hj_i, polyResidues_unit]
    · simp [Fin.ext_iff, hj_i, polyResidues_zero]

@[fun_prop]
theorem computableInPolyTime_hermiteResidues {α : Type} {encIn : α ↪ List Bool}
    {n_b d q : α → ℕ} {R : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n_b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hR : ComputableInPolyTime R encIn (encList (encList (encList encNat)))) :
    ComputableInPolyTime (fun x => hermiteResidues (n_b x) (d x) (q x) (R x)) encIn
      (encList (encList (encList encNat))) := by
  realize_ppt [hermiteResidues]

@[fun_prop]
theorem computableInPolyTime_a2Residues {α : Type} {encIn : α ↪ List Bool}
    {n_b l d q : α → ℕ} {R : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n_b encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hR : ComputableInPolyTime R encIn (encList (encList (encList encNat)))) :
    ComputableInPolyTime (fun x => a2Residues (n_b x) (l x) (d x) (q x) (R x)) encIn
      (encList (encList (encList encNat))) := by
  realize_ppt [a2Residues]

end BDLOP

/-! ### Uniform Strict-PPT Certification of `bdlopBindingToHermiteSIS` -/

namespace BDLOP

/-- Word-level postprocessor extracting the encoded Hermite Module-SIS difference vector
`f₂ · r₁ - f₁ · r₂` from an encoded `BDLOPBindingOutput`. -/
def extractBindingDiffWord (k d : ℕ) (outWord : List Bool) : List Bool :=
  let pairDec := Decoder.pair Decoder.bits Decoder.bits
  let openHeadDec := Decoder.pair (Decoder.list Decoder.intBin) Decoder.bits
  let openTailDec := Decoder.pair (Decoder.list (Decoder.list Decoder.intBin))
    (Decoder.list (Decoder.list Decoder.nat))
  let openingsWord := (pairDec.decode outWord).2
  let openings := pairDec.decode openingsWord
  let head₁ := openHeadDec.decode openings.1
  let head₂ := openHeadDec.decode openings.2
  let r₁ := (openTailDec.decode head₁.2).1
  let r₂ := (openTailDec.decode head₂.2).1
  let flat := ((List.range k).map fun j =>
    let p₁ := mulZJet (2 * d) (head₂.1.take d) ((r₁.getD j []).take d)
    let p₂ := mulZJet (2 * d) (head₁.1.take d) ((r₂.getD j []).take d)
    (List.range d).map fun t => (p₁.getD t 0 - p₁.getD (d + t) 0) -
      (p₂.getD t 0 - p₂.getD (d + t) 0)).flatten
  encList encIntBin flat

private theorem mulZJet_sub_eq_negacyclicMul {d : ℕ} (a b : Fin d → ℤ) (t : Fin d) :
    (mulZJet (2 * d) (List.ofFn a) (List.ofFn b)).getD t.val 0 -
      (mulZJet (2 * d) (List.ofFn a) (List.ofFn b)).getD (d + t.val) 0 =
      negacyclicMul a b t := by
  rw [← _root_.Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← _root_.Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← negacyclicMul_eq_coeff_mul a b t]

private theorem decode_nested_encProd {α β γ : Type} {e₁ : α ↪ List Bool}
    {e₂ : β ↪ List Bool} {e₃ : γ ↪ List Bool}
    (d₁ : Decoder e₁) (x : α) (y : β) (z : γ) :
    (Decoder.pair d₁ Decoder.bits).decode (encProd e₁ (encProd e₂ e₃) (x, y, z)) =
      (x, encProd e₂ e₃ (y, z)) := by
  have heq : encProd e₁ (encProd e₂ e₃) (x, y, z) =
      encProd e₁ encBits (x, encProd e₂ e₃ (y, z)) := by
    simp [encProd_apply, encBits_apply]
  rw [heq]
  exact Decoder.decode_enc (Decoder.pair d₁ Decoder.bits) (x, encProd e₂ e₃ (y, z))

/-- `extractBindingDiffWord` on `encodeBDLOPBindingOutput out` produces the canonical encoding
`ModuleSIS.encodeVec` of `f₂ · r₁ - f₁ · r₂`. -/
theorem extractBindingDiffWord_encode {d q n_b l k : ℕ}
    (out : BDLOPBindingOutput d q n_b l k) :
    extractBindingDiffWord k d (encodeBDLOPBindingOutput out) =
      ModuleSIS.encodeVec (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
        negacyclicMul out.opening₁.fBar (out.opening₂.r j)) := by
  unfold extractBindingDiffWord ModuleSIS.encodeVec SIS.encodeVec
  dsimp only [encodeBDLOPBindingOutput, encodeBDLOPRelaxedOpening]
  rw [decode_nested_encProd, Decoder.decode_enc, decode_nested_encProd, decode_nested_encProd,
    Decoder.decode_enc, Decoder.decode_enc]
  dsimp only
  rw [List.take_of_length_le List.length_ofFn.le, List.take_of_length_le List.length_ofFn.le]
  have hrows : ((List.range k).map fun j =>
      let p₁ := mulZJet (2 * d) (List.ofFn out.opening₂.fBar)
        (((List.ofFn fun j => List.ofFn (out.opening₁.r j)).getD j []).take d)
      let p₂ := mulZJet (2 * d) (List.ofFn out.opening₁.fBar)
        (((List.ofFn fun j => List.ofFn (out.opening₂.r j)).getD j []).take d)
      (List.range d).map fun t => (p₁.getD t 0 - p₁.getD (d + t) 0) -
        (p₂.getD t 0 - p₂.getD (d + t) 0)) =
      List.ofFn fun j : Fin k => List.ofFn fun t : Fin d =>
        negacyclicMul out.opening₂.fBar (out.opening₁.r j) t -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j) t := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjk : j < k := by simpa using hj
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_ofFn_of_lt _ hjk, List.take_of_length_le List.length_ofFn.le]
    exact congrArg₂ (· - ·) (mulZJet_sub_eq_negacyclicMul _ _ ⟨t, htd⟩)
      (mulZJet_sub_eq_negacyclicMul _ _ ⟨t, htd⟩)
  change encList encIntBin _ = encList encIntBin _
  rw [hrows, List.ofFn_eq_map, ← List.flatMap_def, List.flatMap_ofFn_prod]
  rfl

/-- Polynomial-time computability of `extractBindingDiffWord`. -/
@[fun_prop]
theorem computableInPolyTime_extractBindingDiffWord {α : Type} {encIn : α ↪ List Bool}
    {k d : α → ℕ} {w : α → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => extractBindingDiffWord (k x) (d x) (w x)) encIn encBits := by
  have _ : ComputableInPolyTime (fun l : List (List ℤ) => l.flatten)
      (encList (encList encIntBin)) (encList encIntBin) := ComputableInPolyTime.flatten encIntBin
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list Decoder.intBin) Decoder.bits).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.intBin))
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
  realize_ppt [extractBindingDiffWord]

/-- Word-level constructor assembling `encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right)`
from an encoded Hermite right block `matWord` and `A₂_right` residue lists `A₂_list`. -/
private noncomputable def bdlopBindingKeyWord
    (n_b l k_s d q : ℕ) (matWord : List Bool) (A₂_list : List (List (List ℕ))) : List Bool :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let A₁_res := ModuleLWE.entryResidues n_b (l + k_s) d
    ((Decoder.list (Decoder.list Decoder.nat)).decode matWord)
  encProd encBits encBits
    (expand ((((n_b, n_b + (l + k_s)), d), q), hermiteResidues n_b d q A₁_res),
     expand ((((l, n_b + (l + k_s)), d), q), a2Residues n_b l d q A₂_list))

/-- Polynomial-time computability of `bdlopBindingKeyWord`. -/
@[fun_prop]
private theorem computableInPolyTime_bdlopBindingKeyWord {α : Type} {encIn : α ↪ List Bool}
    {n_b l k_s d q : α → ℕ} {matWord : α → List Bool} {A₂_list : α → List (List (List ℕ))}
    (hn_b : ComputableInPolyTime n_b encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hks : ComputableInPolyTime k_s encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hmat : ComputableInPolyTime matWord encIn encBits)
    (hA₂ : ComputableInPolyTime A₂_list encIn (encList (encList (encList encNat)))) :
    ComputableInPolyTime
      (fun x => bdlopBindingKeyWord (n_b x) (l x) (k_s x) (d x) (q x) (matWord x) (A₂_list x))
      encIn encBits := by
  have _ := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  realize_ppt [bdlopBindingKeyWord]

/-- `bdlopBindingKeyWord` on `ModuleSIS.encodeMatrix A₁_right` and `A₂_right` residues equals
`encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right)`. -/
private theorem bdlopBindingKeyWord_eq
    (n_b l k_s d q : ℕ) [NeZero q]
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    bdlopBindingKeyWord n_b l k_s d q (ModuleSIS.encodeMatrix A₁_right)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn fun t => (A₂_right i j t).val) =
      encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right) := by
  unfold bdlopBindingKeyWord
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
  dsimp only
  rw [ModuleLWE.entryResidues_encodeMatrix A₁_right]
  dsimp only [polyVecResidues, polyResidues]
  rw [hermiteResidues_eq A₁_right, a2Residues_eq A₁_right A₂_right,
    hexpand n_b _ d q (NeZero.pos q), hexpand l _ d q (NeZero.pos q)]
  rfl

end BDLOP

private noncomputable def bdlopBindingSolverWord
    (n_b l k_s d q prec : ℕ → ℕ) (W : ℕ × List Bool → ProbComp (List Bool))
    (κ : ℕ) (matWord : List Bool) : ProbComp (List Bool) := do
  let A₂_list ← OracleComp.replicate (l κ) (OracleComp.replicate (k_s κ)
    (OracleComp.replicate (d κ) (ProbComp.sampleModNat ((q κ).size + prec κ) (q κ))))
  let keyWord := BDLOP.bdlopBindingKeyWord (n_b κ) (l κ) (k_s κ) (d κ) (q κ) matWord A₂_list
  let outWord ← W (κ, keyWord)
  return BDLOP.extractBindingDiffWord (n_b κ + (l κ + k_s κ)) (d κ) outWord

section BindingReductions

variable (n_b l k_s d q : ℕ → ℕ)

private theorem isPPTOn_bdlopSampleModNat {α : Type} {encIn : α ↪ List Bool}
    {q prec : ℕ → ℕ} {sec : α → ℕ}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn encIn encNat fun x =>
      ProbComp.sampleModNat ((q (sec x)).size + prec (sec x)) (q (sec x)) := by
  have hq' : ComputableInPolyTime (fun x => q (sec x)) encIn encNat := hq_pt.comp' hsec
  have hsize : ComputableInPolyTime (fun x => (q (sec x)).size + prec (sec x)) encIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq') (hprec.comp' hsec)
  exact isPPTOn_sampleModNat hsize hq'

private theorem isPPTOn_bdlopBindingSolverWord_words (prec : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {W : ℕ × List Bool → ProbComp (List Bool)}
    (hW : IsPPTOn (encProd encUnary encBits) encBits W) :
    IsPPTOn (encProd encUnary encBits) encBits fun x : ℕ × List Bool =>
      bdlopBindingSolverWord n_b l k_s d q prec W x.1 x.2 := by
  have _ := isPPTOn_bdlopSampleModNat (ComputableInPolyTime.fst encUnary encBits) hq_pt hprec
  realize_ppt [bdlopBindingSolverWord]

/-- Uniform strict-PPT input sampler drawing `A₂_right` via modular sampling and packaging the
systematic BDLOP binding input `(κ, bdlopSystematicKey A₁_right A₂_right)`. -/
theorem isPPTOn_bdlopBindingSampleInput (β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput
      (BDLOPBindingInput.encInput n_b l k_s d q)
      (fun x => do
        let A₂_right ← sampleModMatrix (l x.secParam) (k_s x.secParam) (d x.secParam)
          ((q x.secParam).size + prec x.secParam) (q x.secParam)
        return ⟨x.secParam, bdlopSystematicKey x.matrix A₂_right⟩) := by
  let sampW : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input → ProbComp (List Bool) :=
    fun x => do
      let A₂_list ← OracleComp.replicate (l x.secParam) (OracleComp.replicate (k_s x.secParam)
        (OracleComp.replicate (d x.secParam)
          (ProbComp.sampleModNat ((q x.secParam).size + prec x.secParam) (q x.secParam))))
      return encProd encUnary encBits
        (x.secParam, BDLOP.bdlopBindingKeyWord (n_b x.secParam) (l x.secParam) (k_s x.secParam)
          (d x.secParam) (q x.secParam) (ModuleSIS.encodeMatrix x.matrix) A₂_list)
  have hsampW : IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits sampW := by
    have hwords : ComputableInPolyTime
        (ModuleSISParams.Input.words (M := bdlopSISParams n_b l k_s d q β_f β_r hq))
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput (encProd encUnary encBits) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hsec : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input => x.secParam)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp' hwords
    have _ : ComputableInPolyTime
        (fun x : (bdlopSISParams n_b l k_s d q β_f β_r hq).Input =>
          ModuleSIS.encodeMatrix x.matrix)
        (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp' hwords
    have _ := isPPTOn_bdlopSampleModNat hsec hq_pt hprec
    realize_ppt [sampW]
  refine isPPTOn_iff_encoded.mpr (hsampW.congr fun ⟨κ, A₁m⟩ => ?_)
  dsimp only [sampW, bdlopSISParams] at A₁m ⊢
  conv_lhs => rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map]
  conv_rhs =>
    rw [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, eval_sampleModMatrix]
  refine congrArg (PMF.bind _) (funext fun A₂ => ?_)
  simp only [Function.comp_def, ProbComp.eval_pure, PMF.pure_map]
  rw [BDLOP.bdlopBindingKeyWord_eq (n_b κ) (l κ) (k_s κ) (d κ) (q κ) A₁m A₂]
  rfl

private theorem isPPTOn_bdlopBindingSolverWord (β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {W : ℕ × List Bool → ProbComp (List Bool)}
    (hW : IsPPTOn (encProd encUnary encBits) encBits W) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits fun x =>
      bdlopBindingSolverWord n_b l k_s d q prec W x.secParam
        (ModuleSIS.encodeMatrix x.matrix) :=
  (isPPTOn_bdlopBindingSolverWord_words n_b l k_s d q prec hn_b hl hks hd hq_pt hprec hW).preprocess
    (prepare := ModuleSISParams.Input.words) (ComputableInPolyTime.of_eq fun _ => rfl)

/-- **Uniform strict-PPT witness for `bdlopBindingToHermiteSIS`**: whenever the parameter
schedules `n_b, l, k_s, d, prec` (unary) and `q` (binary) are poly-time and `𝒜` is uniform strict
PPT on `(κ, encodeBDLOPKey key)`, `bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜` is strict PPT
on `(bdlopSISParams n_b l k_s d q β_f β_r hq).encInput`. -/
theorem isPPT_bdlopBindingToHermiteSIS
    (β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    {𝒜 : BDLOPBindingAdversary n_b l k_s d q} (h𝒜 : 𝒜.IsPPT) :
    IsPPTOn (bdlopSISParams n_b l k_s d q β_f β_r hq).encInput encBits fun x =>
      ModuleSIS.encodeVec <$>
        bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 x.secParam x.matrix := by
  -- Factor `𝒜` through a uniform strict-PPT word-level program `W` on `(κ, encodeBDLOPKey key)`.
  obtain ⟨W, hW_ppt, hW_eq⟩ := h𝒜.exists_factor (words := encProd encUnary encBits)
    (toWords := BDLOPBindingInput.words) (fun _ => rfl) ComputableInPolyTime.id' (fun _ => rfl)
  refine (isPPTOn_bdlopBindingSolverWord n_b l k_s d q β_f β_r prec hq hn_b hl hks hd hq_pt hprec
    hW_ppt).congr fun x => ?_
  rcases x with ⟨κ, A₁m⟩
  dsimp only [bdlopSISParams] at A₁m ⊢
  unfold bdlopBindingSolverWord bdlopBindingToHermiteSIS
  -- Align the outer modular sampling of `A₂` between the word-level and semantic reductions.
  rw [ProbComp.eval_bind, eval_sampleModNat_coefficients, PMF.bind_map,
    ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, eval_sampleModMatrix]
  refine congrArg (PMF.bind _) (funext fun A₂ => ?_)
  dsimp only [Function.comp_def]
  let key := bdlopSystematicKey A₁m A₂
  let k := n_b κ + (l κ + k_s κ)
  rw [BDLOP.bdlopBindingKeyWord_eq (n_b κ) (l κ) (k_s κ) (d κ) (q κ) A₁m A₂]
  -- Match the inner post-processing `BDLOP.extractBindingDiffWord` with `ModuleSIS.encodeVec`.
  have h𝒜w := congrArg (PMF.map (BDLOP.extractBindingDiffWord k (d κ)))
    (congrArg ProbComp.eval (hW_eq ⟨κ, key⟩))
  simp only [BDLOPBindingInput.words, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def] at h𝒜w
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  change (ProbComp.eval (W (κ, encodeBDLOPKey key))).bind
      (PMF.pure ∘ BDLOP.extractBindingDiffWord k (d κ)) =
    PMF.map ModuleSIS.encodeVec ((ProbComp.eval (𝒜 κ key)).bind
      (PMF.pure ∘ fun out j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
        negacyclicMul out.opening₁.fBar (out.opening₂.r j)))
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp, PMF.map_comp, ← h𝒜w]
  exact congrArg (fun f => PMF.map f (ProbComp.eval (𝒜 κ key)))
    (funext BDLOP.extractBindingDiffWord_encode)

private theorem bdlop_binding_closeTo_hermite
    (β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) (κ : ℕ)
    (test : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)) →
      Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) → Game)
    (htest : ∀ A₁ A₂, test A₁ A₂ =
      (ProbComp.eval (𝒜 κ (bdlopSystematicKey A₁ A₂))).bind fun out =>
        PMF.pure (decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A₁)
          (2 * d κ * β_f κ * β_r κ)
          (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
            negacyclicMul out.opening₁.fBar (out.opening₂.r j))))) :
    CloseTo
      ((PMF.uniformOfFintype _).bind fun A₁ => (PMF.uniformOfFintype _).bind fun A₂ =>
        test A₁ A₂)
      (ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ)))
      (ENNReal.ofReal (((l κ * k_s κ * d κ : ℕ) : ℝ) / 2 ^ prec κ)) := by
  have hmat := closeTo_uniform_pi_sampleModNat_precision (l κ) (k_s κ) (d κ) (prec κ) (q κ)
  rw [← eval_sampleModMatrix] at hmat
  have hbind : ∀ A₁, CloseTo ((PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂)
      ((ProbComp.eval (sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ) (q κ))).bind
        fun A₂ => test A₁ A₂)
      (ENNReal.ofReal (((l κ * k_s κ * d κ : ℕ) : ℝ) / 2 ^ prec κ)) := fun A₁ => by
    refine (hmat.bind_left (fun A₂ => test A₁ A₂)).mono ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    push_cast
    simp only [mul_assoc]
    exact le_rfl
  have heq :
      ((PMF.uniformOfFintype _).bind fun A₁ =>
        (ProbComp.eval (sampleModMatrix (l κ) (k_s κ) (d κ) ((q κ).size + prec κ)
          (q κ))).bind fun A₂ => test A₁ A₂) =
      ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ)) := by
    unfold ModuleSIS.hermiteExperiment bdlopBindingToHermiteSIS
    simp only [htest, pmf_norm, ProbComp.eval_uniform]
  rw [← heq]
  exact CloseTo.bind_right _ fun A₁ _ => hbind A₁

/-- **Concrete Certified Binding Reduction to Hermite Module-SIS**: for any systematic BDLOP
binding adversary `𝒜`, its binding success probability at `(n_b, l, k_s, d, q, β_f, β_r)` is
bounded by the `ModuleSIS.hermiteExperiment` success probability of the `IsPPT`-certified solver
`bdlopBindingToHermiteSIS` plus `(l * k_s * d) / 2 ^ prec` from `ProbComp.sampleModNat`. -/
theorem bdlop_binding_succProbability_le_hermiteExperiment
    (β_f β_r prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (𝒜 : BDLOPBindingAdversary n_b l k_s d q) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment
        (β_f κ) (β_r κ) (𝒜 κ))) ≤
      Game.succProbability (ProbComp.eval (ModuleSIS.hermiteExperiment
        (2 * d κ * β_f κ * β_r κ) (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ))) +
        ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ := by
  let test : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)) →
      Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)) → Game := fun A₁ A₂ =>
    (ProbComp.eval (𝒜 κ (bdlopSystematicKey A₁ A₂))).bind fun out =>
      PMF.pure (decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A₁)
        (2 * d κ * β_f κ * β_r κ)
        (fun j => negacyclicMul out.opening₂.fBar (out.opening₁.r j) -
          negacyclicMul out.opening₁.fBar (out.opening₂.r j))))
  -- Step 1: every winning binding collision implies a valid `ModuleSIS.IsSolution`.
  have hmono :
      Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) ≤
      Game.succProbability ((PMF.uniformOfFintype _).bind fun A₁ =>
        (PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂) := by
    dsimp only [bdlopBindingExperiment, test]
    rhl_prob_le
    rhl_bind with A₁
    rhl_bind with A₂
    rhl_step
    rhl_pure
    simp only [decide_eq_true_eq]
    exact fun ⟨hm, ho₁, ho₂⟩ =>
      bdlop_binding_of_moduleSIS (bdlopSystematicKey A₁ A₂) out.com ho₁ ho₂ hm
  -- Step 2: bridge the uniform `A₂` to the modularly sampled `A₂` in `bdlopBindingToHermiteSIS`.
  have hp := (bdlop_binding_closeTo_hermite n_b l k_s d q β_f β_r prec hq 𝒜 κ test
      fun _ _ => rfl).abs_toReal_sub_le (by positivity) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hp
  have hadv : Game.advantage
      ((PMF.uniformOfFintype _).bind fun A₁ => (PMF.uniformOfFintype _).bind fun A₂ => test A₁ A₂)
      (ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ)
        (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜 κ))) ≤
      ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability]
    push_cast
    simpa only [Nat.cast_mul, mul_assoc] using hp
  exact hmono.trans (Game.succProbability_le_add_of_advantage_le hadv)

end BindingReductions

end Cslib.Crypto
