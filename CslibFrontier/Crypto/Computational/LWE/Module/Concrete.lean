/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Native

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Finite-control concrete Decision Module-LWE bridges and even-modulus refutations

Provides the shared finite-control admissibility predicate `WithinModuleLWEControl` over
`ModuleLWE.encInput`, asymptotic recovery of `DecisionModuleLWEWith` and `DecisionModuleLWE`
(`decisionModuleLWEWith_of_controlWithin`, `decisionModuleLWE_of_controlWithin`), and the
input-reading rank-1 parity-at-`1` break (`parityAtOneModuleLWEDistinguisher`,
`exists_withinModuleLWEControl_parityAtOne`, `moduleLWE_advantage_parityAtOne_eq_quarter`, and
`not_decisionModuleLWEWith_of_evenMod_zeroNoise`) for even moduli `2 ∣ q` with zero noise.

## Scope

* All concrete admissibility predicates here use fixed finite-control profiles (`ControlProfile` /
  `WithinControlProfile`, `#5285`) rather than unbounded-control halting-time predicates.
* `parityAtOneModuleLWEDistinguisher` is a computable uniform strict-PPT distinguisher
  evaluating `a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)` on encoded rank-1 `(A, b)` pairs; it achieves exact
  advantage `1 / 4` against rank-1 `ModuleLWE` for any `1 ≤ d`, even `2 ∣ q`, arbitrary secret
  distribution, and zero noise.

## Main definitions

* `Cslib.Crypto.WithinModuleLWEControl`: finite-control admissibility predicate for
  `ModuleLWE.Distinguisher m d n q` over `ModuleLWE.encInput`.
* `Cslib.Crypto.ModuleLWE.evalMod2`: evaluation of `Negacyclic (ZMod q) d` at `X = 1` mod `2`
  when `2 ∣ q`.
* `Cslib.Crypto.ModuleLWE.parityAtOneWord`, `Cslib.Crypto.ModuleLWE.parityAtOneDistinguisher`,
  `Cslib.Crypto.parityAtOneModuleLWEDistinguisher`: strict-PPT even-modulus parity-at-`1`
  distinguishers.

## Main results

* `Cslib.Crypto.decisionModuleLWEWith_of_controlWithin`,
  `Cslib.Crypto.decisionModuleLWE_of_controlWithin`: asymptotic `DecisionModuleLWEWith` /
  `DecisionModuleLWE` recovery from finite-control `WithinModuleLWEControl` bounds.
* `Cslib.Crypto.ModuleLWE.evalMod2_add`, `Cslib.Crypto.ModuleLWE.evalMod2_one`,
  `Cslib.Crypto.ModuleLWE.evalMod2_mul`, `Cslib.Crypto.ModuleLWE.uniform_evalMod2_zero_prob`:
  ring-homomorphism properties and uniform parity distribution of `evalMod2`.
* `Cslib.Crypto.ModuleLWE.computableInPolyTime_parityAtOneWord`,
  `Cslib.Crypto.ModuleLWE.exists_withinControlProfile_parityAtOne`,
  `Cslib.Crypto.exists_withinModuleLWEControl_parityAtOne`: polynomial-time and finite-control
  certificates for the parity-at-`1` attackers.
* `Cslib.Crypto.moduleLWE_advantage_parityAtOne_eq_quarter`,
  `Cslib.Crypto.not_decisionModuleLWEWith_of_evenMod_zeroNoise`: exact `1 / 4` advantage and
  asymptotic refutation of rank-1 `DecisionModuleLWEWith` at even modulus and zero noise.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010]
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*,
  Section 4][LangloisStehle2015]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal _root_.Matrix

/-- Finite-control admissibility predicate for `ModuleLWE.Distinguisher m d n q` over
`ModuleLWE.encInput`. -/
abbrev WithinModuleLWEControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (_κ : ℕ) (B : ControlProfile)
    (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool _κ B fun x =>
    D x.secParam x.matrix x.target

/-- Recover asymptotic `DecisionModuleLWEWith` from finite-control `WithinModuleLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionModuleLWEWith_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error := by
  intro D hD
  rcases exists_withinControlProfile_of_isPPTOn hD with ⟨B, hpoly, hB⟩
  exact negligible_of_le (hneg B hpoly) fun κ => hconc κ B D (hB κ)

/-- Recover uniform-secret `DecisionModuleLWE` from finite-control `WithinModuleLWEControl` bounds
that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem decisionModuleLWE_of_controlWithin (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    DecisionModuleLWE m d n q noise :=
  decisionModuleLWEWith_of_controlWithin m d n q _ _ hconc hneg

namespace ModuleLWE

/-! ### Even-modulus parity-at-`1` evaluation and distinguishers -/

/-- Evaluates a `Negacyclic (ZMod q) d` polynomial at `X = 1` modulo `2` when `2 ∣ q`. -/
@[expose] def evalMod2 (q d : ℕ) (h2 : 2 ∣ q) (p : Negacyclic (ZMod q) d) : ZMod 2 :=
  ∑ i : Fin d, ZMod.castHom h2 (ZMod 2) (p.coeffs i)

/-- `evalMod2` respects polynomial addition. -/
theorem evalMod2_add (q d : ℕ) (h2 : 2 ∣ q) (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a + b) = evalMod2 q d h2 a + evalMod2 q d h2 b := by
  simp only [evalMod2, Negacyclic.coeffs_add, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- `evalMod2` maps `1` to `1` when `1 ≤ d`. -/
theorem evalMod2_one (q d : ℕ) (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    evalMod2 q d h2 1 = 1 := by
  simp [evalMod2, Negacyclic.coeffs_one, apply_ite (ZMod.castHom h2 (ZMod 2)), map_one,
    show ∀ i : Fin d, (i.val = 0) ↔ (i = ⟨0, hd⟩) from fun i => by simp [Fin.ext_iff]]

/-- `evalMod2` respects negacyclic polynomial multiplication. -/
theorem evalMod2_mul (q d : ℕ) (h2 : 2 ∣ q) (a b : Negacyclic (ZMod q) d) :
    evalMod2 q d h2 (a * b) = evalMod2 q d h2 a * evalMod2 q d h2 b := by
  simp only [evalMod2, Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct,
    map_sum, map_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : NeZero d := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  rw [← Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight j)
    (fun i => ZMod.castHom h2 (ZMod 2) (Cslib.rotMatrix a.coeffs i j))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i.val + j.val < d
  · have hv : (i + j).val = i.val + j.val := by rw [Fin.val_add, Nat.mod_eq_of_lt hij]
    simp only [Cslib.rotMatrix, Matrix.of_apply, Equiv.coe_addRight, hv, Nat.le_add_left,
      ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  · have hv : (i + j).val = i.val + j.val - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Cslib.rotMatrix, Matrix.of_apply, Equiv.coe_addRight, hv,
      show ¬ j.val ≤ i.val + j.val - d by omega, ↓reduceDIte, map_neg,
      show ∀ x : ZMod 2, -x = x by decide, show d + (i.val + j.val - d) - j.val = i.val by omega,
      Fin.eta]

private lemma uniform_map_evalMod2 (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map (evalMod2 q d h2) =
      PMF.uniformOfFintype (ZMod 2) := by
  set μ := (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map (evalMod2 q d h2)
  have hshift : μ.map (Equiv.addRight (1 : ZMod 2)) = μ := by
    dsimp only [μ]
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight (1 : Negacyclic (ZMod q) d))]
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => by simp [evalMod2_add, evalMod2_one q d hd h2])
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : μ 0 = μ 1 := by
    simpa [PMF.map_apply, tsum_fintype, huniv] using congrFun (congrArg DFunLike.coe hshift) 1
  have hsum : 2 * μ 0 = 1 := by
    simpa [tsum_fintype, huniv, ← h01, ← two_mul] using μ.tsum_coe
  have h0 : μ 0 = (2 : ENNReal)⁻¹ := by
    simpa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)]
      using congrArg ((2 : ENNReal)⁻¹ * ·) hsum
  ext x
  rcases (by decide +revert : x = 0 ∨ x = 1) with rfl | rfl <;>
    simp [PMF.uniformOfFintype_apply, ← h01, h0]

/-- Under a uniform polynomial draw, `evalMod2 q d h2 a = 0` holds with probability `1 / 2`. -/
theorem uniform_evalMod2_zero_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        PMF.pure (decide (evalMod2 q d h2 a = 0))) true = (1 / 2 : ENNReal) := by
  have h := Probability.PMF.bind_pure_decide_eq_apply_true' (PMF.uniformOfFintype (ZMod 2)) 0
  rw [← uniform_map_evalMod2 d q hd h2, PMF.bind_map, uniform_map_evalMod2 d q hd h2] at h
  simpa [PMF.uniformOfFintype_apply, one_div] using h

/-- Folded bit-parity of a residue list `xs : List ℕ`. -/
@[expose] def natListParity (xs : List ℕ) : Bool :=
  xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) false

/-- Parity-at-`1` word recognizer for encoded rank-1 `ModuleLWE` samples `(A, b)`:
evaluates `!(sum of A's col-0 bits) && !(sum of b's bits)`, testing
`a(1) ≡ 0 ∧ b(1) ≡ 0 (mod 2)`. -/
@[expose] def parityAtOneWord (w : List Bool) : Bool :=
  let (aBits, bResidues) := sampleDecoder.decode w
  let rows := Decoder.nat.list.list.decode aBits
  !(natListParity (rows.map fun r => r.headD 0)) && !(natListParity bResidues)

/-- Input-reading word-level distinguisher running `parityAtOneWord`. -/
@[expose] def parityAtOneDistinguisher : Cslib.Crypto.Distinguisher :=
  fun _ w => pure (parityAtOneWord w)

private lemma foldl_parity_eq_sum_zmod2 (xs : List ℕ) (init : Bool) :
    ((xs.foldl (fun acc x => xor acc ((Nat.bits x).headD false)) init).toNat : ZMod 2) =
      (init.toNat : ZMod 2) + (xs.map (Nat.cast : ℕ → ZMod 2)).sum := by
  have hbit (n : ℕ) : (((Nat.bits n).headD false).toNat : ZMod 2) = (n : ZMod 2) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · conv_lhs => rw [← Nat.bit_bodd_div2 n,
        Nat.bits_append_bit n.div2 n.bodd (by grind [Nat.bodd_add_div2])]
      rw [List.headD_cons, ← ZMod.natCast_mod n 2, Nat.mod_two_of_bodd]
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    rw [← hbit x]
    cases init <;> cases (Nat.bits x).headD false <;> decide

/-- Folded bit-parity of the `.val` residue list of `v : Fin d → ZMod q` equals
`(evalMod2 q d h2 (Negacyclic.ofCoeffs v)).val`. -/
theorem foldl_parity_ofFn_zmod (d q : ℕ) [NeZero q] (h2 : 2 ∣ q)
    (v : Fin d → ZMod q) :
    (natListParity (List.ofFn fun i : Fin d => (v i).val)).toNat =
      (evalMod2 q d h2 (Negacyclic.ofCoeffs v)).val := by
  have hmod : ((natListParity (List.ofFn fun i : Fin d => (v i).val)).toNat : ZMod 2) =
      evalMod2 q d h2 (Negacyclic.ofCoeffs v) := by
    rw [natListParity, foldl_parity_eq_sum_zmod2, List.map_ofFn, List.sum_ofFn]
    simp [evalMod2, ← map_natCast (ZMod.castHom h2 (ZMod 2))]
  cases hfl : natListParity (List.ofFn fun i : Fin d => (v i).val) <;>
    simpa [hfl, ZMod.val_one] using congrArg ZMod.val hmod

/-- Negated bit-parity of `List.ofFn (fun i => (v i).val)` equals
`decide (evalMod2 q d h2 (ofCoeffs v) = 0)`. -/
theorem not_natListParity_ofFn_eq_decide_evalMod2 (d q : ℕ) [NeZero q] (h2 : 2 ∣ q)
    (v : Fin d → ZMod q) :
    (!natListParity (List.ofFn fun i : Fin d => (v i).val)) =
      decide (evalMod2 q d h2 (Negacyclic.ofCoeffs v) = 0) := by
  have hfl := foldl_parity_ofFn_zmod d q h2 v
  simp only [← ZMod.val_eq_zero, ← hfl]
  cases natListParity (List.ofFn fun i : Fin d => (v i).val) <;> decide

private lemma encodeMatrix_col0 (d q : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) :
    (Decoder.nat.list.list.decode (ModuleSIS.encodeMatrix A)).map (fun r => r.headD 0) =
      List.ofFn fun i : Fin d => (A 0 0 i).val := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have hi_d : i < d := by simpa using hi
  have hf1 : finProdFinEquiv (0, ⟨i, hi_d⟩) = (⟨i, by omega⟩ : Fin (1 * d)) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hf2 : finProdFinEquiv (0, (⟨0, hd⟩ : Fin d)) = (⟨0, by omega⟩ : Fin (1 * d)) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?,
    show 0 < d by omega, ← hf1, ← hf2, expandModuleMatrix_apply, Cslib.rotMatrix]

/-- Flattening a rank-1 polynomial vector gives its coefficient residue list in order. -/
theorem flattenPolyVec_list (d q : ℕ) (b : Fin 1 → Fin d → ZMod q) :
    (List.ofFn fun c : Fin (1 * d) => (flattenPolyVec b c).val) =
      List.ofFn fun i : Fin d => (b 0 i).val := by
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have hi_d : i < d := by simpa using hi
  simp [flattenPolyVec, Fin.divNat, Fin.modNat, Nat.div_eq_of_lt hi_d, Nat.mod_eq_of_lt hi_d]

/-- Characterization of `parityAtOneWord` on encoded rank-1 `ModuleLWE` samples `(A, b)`. -/
theorem parityAtOneWord_encodeSample (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q)
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (b : Fin 1 → Fin d → ZMod q) :
    parityAtOneWord (encodeSample (A, b)) =
      (decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (A 0 0)) = 0) &&
        decide (evalMod2 q d h2 (Negacyclic.ofCoeffs (b 0)) = 0)) := by
  unfold parityAtOneWord
  rw [encodeSample, sampleDecoder.decode_enc]
  exact congrArg₂ (· && ·)
    (encodeMatrix_col0 d q hd A ▸ not_natListParity_ofFn_eq_decide_evalMod2 d q h2 (A 0 0))
    (flattenPolyVec_list d q b ▸ not_natListParity_ofFn_eq_decide_evalMod2 d q h2 (b 0))

/-- Polynomial-time computability of `natListParity`. -/
@[fun_prop]
theorem computableInPolyTime_natListParity :
    ComputableInPolyTime natListParity (encList encNat) encBool :=
  ComputableInPolyTime.foldlWith (encIn := encList encNat) (encA := encNat)
    (encB := encBool) (encL := encList encNat) (encP := encUnit)
    (par := fun _ => ()) (list := fun xs => xs) (init := fun _ => false)
    (step := fun _ acc x => xor acc ((Nat.bits x).headD false))
    (by polytime) (by polytime) (by polytime) (by polytime) (B := fun _ => 1)
    (PolyBounded.of_forall_le 1 0 fun _ => by simp) fun _ _ _ => by simp

/-- Polynomial-time computability of `parityAtOneWord`. -/
theorem computableInPolyTime_parityAtOneWord :
    ComputableInPolyTime parityAtOneWord encBits encBool := by
  polytime [parityAtOneWord]

/-- Independent uniform pair `(a, b)` over `Negacyclic (ZMod q) d` satisfies `evalMod2 a = 0`
and `evalMod2 b = 0` simultaneously with probability `1 / 4` when `1 ≤ d` and `2 ∣ q`. -/
theorem uniform_evalMod2_pair_prob (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (h2 : 2 ∣ q) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun b =>
        PMF.pure (decide (evalMod2 q d h2 a = 0) && decide (evalMod2 q d h2 b = 0))) true =
      (1 / 4 : ENNReal) := by
  have h := Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map (evalMod2 q d h2))
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map (evalMod2 q d h2)) 0 0
  conv_lhs at h => simp only [PMF.bind_map]
  rw [uniform_map_evalMod2 d q hd h2, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h
  exact h.trans (by norm_num)

/-- Explicit `WithinDistinguisherControl` witness for `parityAtOneDistinguisher`. -/
theorem exists_withinControlProfile_parityAtOne :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B parityAtOneDistinguisher :=
  exists_withinControlProfile_of_isPPTOn
    (computableInPolyTime_parityAtOneWord.comp (by polytime)).isPPTOn

end ModuleLWE

/-- Input-reading rank-1 `ModuleLWE` distinguisher running `ModuleLWE.parityAtOneWord`. -/
@[expose] def parityAtOneModuleLWEDistinguisher (d q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q :=
  ModuleLWE.Distinguisher.ofWords ModuleLWE.parityAtOneDistinguisher

/-- `parityAtOneModuleLWEDistinguisher` is uniform strict PPT (`ModuleLWE.Distinguisher.IsPPT`)
and admits a uniform `WithinModuleLWEControl` profile across all security parameters. -/
theorem exists_withinModuleLWEControl_parityAtOne (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    (parityAtOneModuleLWEDistinguisher d q).IsPPT ∧
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q κ B
        (parityAtOneModuleLWEDistinguisher d q) := by
  have hppt : (parityAtOneModuleLWEDistinguisher d q).IsPPT :=
    (ModuleLWE.computableInPolyTime_parityAtOneWord.comp
      ((by polytime : ComputableInPolyTime Prod.snd (encProd encUnary encBits) encBits).comp
        (ComputableInPolyTime.of_eq (f := ModuleLWE.Input.words) fun _ => rfl))).isPPTOn
  exact ⟨hppt, exists_withinControlProfile_of_isPPTOn hppt⟩

private lemma moduleLWE_realGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.realGame (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 2 : ENNReal) := by
  rw [← ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2]
  congr 1
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, parityAtOneModuleLWEDistinguisher,
    ModuleLWE.Distinguisher.ofWords, ModuleLWE.parityAtOneDistinguisher, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind,
    ModuleLWE.parityAtOneWord_encodeSample (d κ) (q κ) hd h2]
  drop_uniform with s
  relabel_uniform ((Matrix.of.symm.trans ((Equiv.funUnique (Fin 1) _).trans
    (Equiv.funUnique (Fin 1) _))).trans Negacyclic.coeffsEquiv.symm) with A
  have hs : Negacyclic.ofCoeffs (ModuleLWE.sample A s 0 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) := by
    simpa [Matrix.mulVec, dotProduct, show Negacyclic.ofCoeffs (0 : Fin (d κ) → ZMod (q κ)) = 0
      from rfl] using congrFun (ModuleLWE.ofCoeffs_comp_sample A s 0) 0
  rw [hs, ModuleLWE.evalMod2_mul]
  by_cases ha : ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A 0 0)) = 0 <;>
    simp [ha, Negacyclic.coeffsEquiv]

private lemma moduleLWE_randomGame_parityAtOne_prob (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.randomGame (parityAtOneModuleLWEDistinguisher d q κ) true = (1 / 4 : ENNReal) := by
  rw [← ModuleLWE.uniform_evalMod2_pair_prob (d κ) (q κ) hd h2]
  congr 1
  simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment,
    parityAtOneModuleLWEDistinguisher, ModuleLWE.Distinguisher.ofWords,
    ModuleLWE.parityAtOneDistinguisher, ProbComp.eval_pure,
    ModuleLWE.parityAtOneWord_encodeSample (d κ) (q κ) hd h2]
  relabel_uniform ((Matrix.of.symm.trans ((Equiv.funUnique (Fin 1) _).trans
    (Equiv.funUnique (Fin 1) _))).trans Negacyclic.coeffsEquiv.symm) with A
  relabel_uniform ((Equiv.funUnique (Fin 1) _).trans Negacyclic.coeffsEquiv.symm)

/-- Exact `1 / 4` advantage of `parityAtOneModuleLWEDistinguisher` against rank-1 `ModuleLWE`
with even modulus `2 ∣ q κ`, `1 ≤ d κ`, arbitrary secret law, and zero noise. -/
theorem moduleLWE_advantage_parityAtOne_eq_quarter (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hd : 1 ≤ d κ) (h2 : 2 ∣ q κ) :
    ModuleLWE.advantage (secret κ) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher d q κ) = 1 / 4 := by
  rw [← NNReal.coe_inj, ModuleLWE.advantage, Game.coe_advantage, Game.succProbability,
    Game.succProbability, moduleLWE_realGame_parityAtOne_prob d q secret κ hd h2,
    moduleLWE_randomGame_parityAtOne_prob d q κ hd h2]
  simp only [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  norm_num

/-- Refutes asymptotic `DecisionModuleLWEWith` when `2 ∣ q κ`, `1 ≤ d κ`, and noise is zero. -/
theorem not_decisionModuleLWEWith_of_evenMod_zeroNoise (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, 1 ≤ d κ) (h2 : ∀ κ, 2 ∣ q κ)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret (fun _ => PMF.pure 0) :=
  fun hlwe => not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num) <| by
    simpa only [show ∀ κ, Game.advantage _ _ = (1 / 4 : ℝ≥0) from
      fun κ => moduleLWE_advantage_parityAtOne_eq_quarter d q secret κ (hd κ) (h2 κ)] using
      hlwe _ (exists_withinModuleLWEControl_parityAtOne d q).1

end Cslib.Crypto
