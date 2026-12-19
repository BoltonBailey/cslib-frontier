/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ExplicitObstructions.Basic
public import CslibFrontier.Computability.Complexity.ExplicitObstructions.PolyHash
public import CslibFrontier.Computability.Complexity.ExplicitObstructions.Unconditional
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Thresholds for Explicit Obstructions

Inspired by Ketan Mulmuley's notion of explicit obstructions in Geometric Complexity Theory,
Chen, Jin, and Williams [ChenJinWilliams2020] define an *explicit obstruction* against a class of
size-bounded formulas or circuits as a deterministic polynomial-time algorithm `A` that, on input
`1 ^ n` (`Turing.MultiTapeTM.encUnary`), outputs a list of input–output pairs
`[(x₁, b₁), …, (xₘ, bₘ)]` with pairwise distinct `xᵢ ∈ {0, 1} ^ n` such that every formula or
circuit within the size bound disagrees with the table on at least one entry.

This module re-exports the core definitions (`ExplicitObstructions.Basic`), algebraic `𝔽₂`-linear
polynomial hashing (`ExplicitObstructions.PolyHash`), and unconditional sub-threshold obstructions
(`ExplicitObstructions.Unconditional`), and establishes polynomial-time computability of
`polyHashMod` together with the sharp-threshold equivalences of [ChenJinWilliams2020] for both De
Morgan formulas and general Boolean circuits (in both infinitely-often and almost-everywhere forms):

1. **De Morgan formula sharp threshold at `n ^ (2 + ε)`**
   (`exists_explicitFormulaObstructionIO_superquad_iff_forall_poly`,
   `forall_poly_explicitFormulaObstructionIO_iff_E_hard`, and their almost-everywhere counterparts
   `exists_explicitFormulaObstructionAE_superquad_iff_forall_poly`,
   `forall_poly_explicitFormulaObstructionAE_iff_E_hard`):
   there exists `ε > 0` and an explicit obstruction against De Morgan formulas of leaf size
   `⌊n ^ (2 + ε)⌋₊` if and only if there is an explicit obstruction against `n ^ k`-size De Morgan
   formulas for every `k : ℕ`, if and only if `E ⊄ Formula[2 ^ o(n)]` (respectively
   `E ⊄ i.o.-Formula[2 ^ o(n)]`).
2. **Boolean circuit sharp threshold at `n ^ (1 + ε)`**
   (`exists_explicitCircuitObstructionIO_superlin_iff_forall_poly`,
   `forall_poly_explicitCircuitObstructionIO_iff_E_hard`, and their almost-everywhere counterparts
   `exists_explicitCircuitObstructionAE_superlin_iff_forall_poly`,
   `forall_poly_explicitCircuitObstructionAE_iff_E_hard`):
   the analogous three-way equivalences for De Morgan circuits (`Cslib.Circuits.Boolean.SIZE`) with
   threshold `n ^ (1 + ε)` and `E ⊄ SIZE[2 ^ o(n)]` (respectively `E ⊄ i.o.-SIZE[2 ^ o(n)]`).

The tighter unconditional `n ^ (2 - ε)` De Morgan formula explicit obstruction of
[ChenJinWilliams2020], which relies on derandomized subquadratic formula shrinkage, is outside
the scope of this module.

## Main results

* `Cslib.Complexity.computableInPolyTime_polyHashMod`: polynomial-time computability of
  `polyHashMod`.
* `Cslib.Complexity.exists_explicitFormulaObstructionIO_superquad_iff_forall_poly`,
  `Cslib.Complexity.forall_poly_explicitFormulaObstructionIO_iff_E_hard`,
  `Cslib.Complexity.exists_explicitFormulaObstructionAE_superquad_iff_forall_poly`,
  `Cslib.Complexity.forall_poly_explicitFormulaObstructionAE_iff_E_hard`: De Morgan formula sharp
  threshold equivalences at `n ^ (2 + ε)`.
* `Cslib.Complexity.exists_explicitCircuitObstructionIO_superlin_iff_forall_poly`,
  `Cslib.Complexity.forall_poly_explicitCircuitObstructionIO_iff_E_hard`,
  `Cslib.Complexity.exists_explicitCircuitObstructionAE_superlin_iff_forall_poly`,
  `Cslib.Complexity.forall_poly_explicitCircuitObstructionAE_iff_E_hard`: Boolean circuit sharp
  threshold equivalences at `n ^ (1 + ε)`.

## References

* [L. Chen, C. Jin, R. R. Williams, *Sharp Threshold Results for Computational
  Complexity*][ChenJinWilliams2020]
* [V. M. Khrapchenko, *A method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Filter Turing Turing.MultiTapeTM

/-! ### Polynomial-time computability of `polyHashMod` -/

/-- Input to binary-field multiplication modulo `modulus`: the modulus and the two operands. -/
private structure FieldMulIn where
  modulus : List Bool
  lhs : List Bool
  rhs : List Bool

private enc_structure encFieldMulIn : FieldMulIn where
  modulus : encBits,
  lhs : encBits,
  rhs : encBits

/-- Input to `polyHashMod`: the field modulus, evaluation point, and message bits. -/
private structure PolyHashIn where
  modulus : List Bool
  point : List Bool
  msg : List Bool

private enc_structure encPolyHashIn : PolyHashIn where
  modulus : encBits,
  point : encBits,
  msg : encBits

/-- Input to one `polyHashMod` fold step: modulus, point, current power, accumulator, and bit. -/
private structure PolyHashStepIn where
  modulus : List Bool
  point : List Bool
  pow : List Bool
  acc : List Bool
  bit : Bool

private enc_structure encPolyHashStepIn : PolyHashStepIn where
  modulus : encBits,
  point : encBits,
  pow : encBits,
  acc : encBits,
  bit : encBool

private theorem computableInPolyTime_fieldMulMod :
    ComputableInPolyTime
      (fun p : FieldMulIn => BinaryField.fieldMulMod p.modulus p.lhs p.rhs)
      encFieldMulIn encBits := by
  let word : List Bool → List Bool → List Bool := fun g x =>
    (x ++ List.replicate (g.length - 1) false).take (g.length - 1)
  have hword_eq : ∀ g x,
      (List.ofFn fun i : Fin (g.length - 1) => x.getD i false) = word g x := fun g x =>
    List.ext_getElem (by simp [word]) fun i hi _ => by
      simp only [List.getElem_ofFn, List.getElem_take, word]
      by_cases hx : i < x.length
      · rw [List.getD_eq_getElem _ _ hx, List.getElem_append_left hx]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          List.getElem_append_right (by omega), List.getElem_replicate]
  have hword_poly : ComputableInPolyTime (fun p : List Bool × List Bool => word p.1 p.2)
      (encProd encBits encBits) encBits := by polytime [word]
  have hcomp : ComputableInPolyTime
      (fun p : FieldMulIn => modMulBits p.modulus (word p.modulus p.lhs) (word p.modulus p.rhs))
      encFieldMulIn encBits := by polytime
  exact hcomp.of_enc_eq fun p => by simp only [encBits_apply, BinaryField.fieldMulMod, hword_eq]

private theorem computableInPolyTime_polyHashMod_in :
    ComputableInPolyTime
      (fun p : PolyHashIn => polyHashMod p.modulus p.point p.msg)
      encPolyHashIn encBits := by
  let stepFn : (List Bool × List Bool) → (List Bool × List Bool) → Bool →
      List Bool × List Bool := fun pa st b =>
    (BinaryField.fieldMulMod pa.1 st.1 pa.2, if b then st.2.zipWith xor st.1 else st.2)
  let oneBits : ℕ → List Bool := fun w => if w = 0 then [] else true :: List.replicate (w - 1) false
  have hstepStruct : ComputableInPolyTime
      (fun p : PolyHashStepIn => stepFn (p.modulus, p.point) (p.pow, p.acc) p.bit)
      encPolyHashStepIn (encProd encBits encBits) := by
    have hleft : ComputableInPolyTime
        (fun p : PolyHashStepIn => BinaryField.fieldMulMod p.modulus p.pow p.point)
        encPolyHashStepIn encBits :=
      computableInPolyTime_fieldMulMod.comp
        (encFieldMulIn_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
    have hright : ComputableInPolyTime
        (fun p : PolyHashStepIn => if p.bit then p.acc.zipWith xor p.pow else p.acc)
        encPolyHashStepIn encBits :=
      ComputableInPolyTime.ite (by fun_prop)
        (ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) (by fun_prop)) (by fun_prop)
    exact (hleft.prod hright).of_enc_eq fun p => by cases p.bit <;> simp [stepFn]
  have hstep : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool =>
        stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encBits encBits) (encProd encBits encBits)) encBool)
      (encProd encBits encBits) :=
    hstepStruct.comp (encPolyHashStepIn_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hone : ComputableInPolyTime oneBits encUnary encBits :=
    (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime (fun w : ℕ => decide (w = 0))
        encUnary encBool) (ComputableInPolyTime.const [])
      (by polytime : ComputableInPolyTime (fun w : ℕ => true :: List.replicate (w - 1) false)
        encUnary encBits)).of_enc_eq fun w => by by_cases hw : w = 0 <;> simp [oneBits, hw]
  have hw : ComputableInPolyTime (fun p : PolyHashIn => p.modulus.length - 1)
      encPolyHashIn encUnary := by polytime
  have hfold : ComputableInPolyTime
      (fun p : PolyHashIn =>
        p.msg.foldl (stepFn (p.modulus, p.point))
          (oneBits (p.modulus.length - 1), List.replicate (p.modulus.length - 1) false))
      encPolyHashIn (encProd encBits encBits) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encBool) (encL := encBits) (by fun_prop) (by fun_prop)
      ((hone.comp hw).prod ((ComputableInPolyTime.bitsReplicate false).comp hw)) hstep
      (growth := fun p => 2 * p.modulus.length + 4) (by growth_poly) fun p state b _ => ?_
    simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, stepFn,
      BinaryField.length_fieldMulMod]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_zipWith] <;> omega
  exact ((ComputableInPolyTime.snd encBits encBits).comp hfold).of_enc_eq fun _ => rfl

/-- `polyHashMod` is computable in polynomial time. -/
theorem computableInPolyTime_polyHashMod :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => polyHashMod p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits := by
  have hargs : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => PolyHashIn.mk p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encPolyHashIn := by polytime
  exact computableInPolyTime_polyHashMod_in.comp hargs

/-! ### Formula and circuit composition with substitutions and `𝔽₂`-linear maps -/

/-- Substituting variables and constants into a Boolean function does not increase formula leaf
size. -/
private theorem formulaSize_substitute_le {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool)
    (f : BooleanFunction m) :
    formulaSize (f ∘ substitute ρ) ≤ formulaSize f := by
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  let H : Fin m → Formula signature k := fun j => (ρ j).elim .input .const
  refine (formulaSize_le (F := F.bind H) fun z => ?_).trans
    ((Formula.leafSize_bind_le (fun j => by cases h : ρ j <;> simp [H, h]) F).trans hFL.le)
  rw [Formula.eval_bind, hF]
  exact congrArg f (funext fun j => by cases h : ρ j <;> simp [H, substitute, h])

private theorem leafSize_bind_le_mul {k n B : ℕ} {H : Fin k → Formula signature n}
    (hH : ∀ i, (H i).leafSize ≤ B) (F : Formula signature k) :
    (F.bind H).leafSize ≤ F.leafSize * B := by
  induction F with
  | input i => simpa using hH i
  | gate _ _ ih =>
    simp only [Formula.gate_bind, Formula.leafSize_gate, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Composing a `k`-input Boolean function `g` with `k` functions of leaf size at most `B`
increases formula leaf size by at most a factor of `B`. -/
private theorem formulaSize_comp_le {k n B : ℕ} (g : BooleanFunction k)
    (h : Fin k → BooleanFunction n) (hh : ∀ i, formulaSize (h i) ≤ B) :
    formulaSize (fun x => g (fun i => h i x)) ≤ formulaSize g * B := by
  obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq g
  choose H hH hHL using fun i => exists_computes_leafSize_eq (h i)
  refine (formulaSize_le (F := G.bind H) fun x => ?_).trans
    (hGL ▸ leafSize_bind_le_mul (fun i => (hHL i).le.trans (hh i)) G)
  rw [Formula.eval_bind, hG]
  exact congrArg g (funext fun i => hH i x)

/-- Every `𝔽₂`-linear Boolean function on `n` bits has De Morgan formula leaf size at most
`4 * n ^ 2`, obtained by substituting into the balanced power-of-two parity formula. -/
private theorem formulaSize_xorMask_le {n : ℕ} (mask : Fin n → Bool) :
    formulaSize (xorMask mask) ≤ 4 * n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (formulaSize_le (F := Formula.const false) fun _ => by simp [xorMask]).trans (by simp)
  · set d := Nat.clog 2 n
    obtain ⟨F, hF, hFL⟩ := exists_formula_parity_two_pow d
    let ρ : Fin (2 ^ d) → Fin n ⊕ Bool := fun i =>
      if h : i.val < n then (if mask ⟨i.val, h⟩ then .inl ⟨i.val, h⟩ else .inr false)
      else .inr false
    have hcomp : xorMask mask = parity (2 ^ d) ∘ substitute ρ := funext fun x => by
      rw [Function.comp_apply, xorMask, parity, parityOn_eq_sum, parityOn_eq_sum,
        Finset.sum_filter]
      have hle : n ≤ 2 ^ d := Nat.le_pow_clog one_lt_two n
      have hsub : (∑ i : Fin n, if mask i = true then x i else 0) =
          ∑ i ∈ Finset.univ.image (Fin.castLE hle), substitute ρ x i := by
        rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hle h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases h : mask i
        · simp only [Bool.false_eq_true, ↓reduceIte, substitute, ρ, Fin.val_castLE, i.isLt,
            ↓reduceDIte, Fin.eta, h, Sum.elim_inr, id_eq]
          rfl
        · simp [substitute, ρ, i.isLt, h]
      rw [hsub]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hge : ¬ i.val < n := fun hlt =>
          hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [substitute, ρ, hge, ↓reduceDIte, Sum.elim_inr, id_eq]
        rfl
    have hpow : (2 ^ d) ^ 2 ≤ 4 * n ^ 2 := by
      calc (2 ^ d) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (Nat.pow_clog_le_mul one_lt_two hn) 2
        _ = 4 * n ^ 2 := by ring
    rw [hcomp]
    exact (formulaSize_substitute_le ρ (parity (2 ^ d))).trans
      ((formulaSize_le hF).trans (hFL ▸ hpow))

/-- Composing a `k`-input Boolean function `g` with `k` `𝔽₂`-linear functions on `n` bits has
Boolean circuit complexity at most `k * (4 * n + 1) + complexity g`. -/
private theorem complexity_comp_xorMasks_le {k n : ℕ} (g : BooleanFunction k)
    (masks : Fin k → Fin n → Bool) :
    complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      k * (4 * n + 1) + complexity interpretation (single g) := by
  have hbit (i : Fin k) : complexity interpretation (single (xorMask (masks i))) ≤ 4 * n + 1 := by
    let idx : Finset (Fin n) := Finset.univ.filter fun j => masks i j = true
    have hs := Synthesis.sum idx (fun j (x : BitString n) => x j) (fun _ => 0)
      (fun j _ => Synthesis.of_mem (s := inputs n) ⟨j, rfl⟩)
    rw [show (fun x : BitString n => ∑ j ∈ idx, x j) = xorMask (masks i) from
      funext fun x => (parityOn_eq_sum idx x).symm] at hs
    refine hs.complexity_le.trans ?_
    have hcard : idx.card ≤ n := by simpa using Finset.card_le_univ idx
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    omega
  have hpi : complexity interpretation (fun x i => xorMask (masks i) x) ≤ k * (4 * n + 1) :=
    (complexity_pi_le (I := interpretation) fun i => xorMask (masks i)).trans
      ((Finset.sum_le_sum fun i _ => hbit i).trans (by simp))
  exact (complexity_comp_le (I := interpretation) (fun x i => xorMask (masks i) x) (single g)).trans
    (Nat.add_le_add_right hpi _)

/-! ### Sharp threshold equivalences (`E ⊄ Formula[2 ^ o(n)]` and `E ⊄ SIZE[2 ^ o(n)]`) -/

/-- The padded hash-lookup predicate on `(y, pad)`: parses `(nBits, qBits, αBits, zBits)` of
widths `(b, W * b, W * b, W * b)` where `b = y.length / (1 + 3 * W)`, evaluates `A n` (with
`n = boundedBinaryValue pad nBits`), and returns the label of the first table entry hashing to
`zBits` under `polyHashMod (qBits ++ [true]) αBits`. -/
private def hashLookupPred (A : ℕ → List (List Bool × Bool)) (W : ℕ)
    (p : List Bool × ℕ) : Bool :=
  let y := p.1
  let pad := p.2
  let b := y.length / (1 + 3 * W)
  let k := W * b
  let n := boundedBinaryValue pad (y.take b)
  let q := (y.drop b).take k ++ [true]
  let α := (y.drop (b + k)).take k
  let z := (y.drop (b + 2 * k)).take k
  (((A n).find? fun e => decide (polyHashMod q α e.1 = z)).getD ([], false)).2

/-- The language in `E` associated to an obstruction generator `A` and hash-width multiplier `W`. -/
private def hashLookupLang (A : ℕ → List (List Bool × Bool)) (W : ℕ) : Language Bool :=
  {y : List Bool | hashLookupPred A W (y, 2 ^ y.length) = true}

/-- Hash lookup query parameters for `hashLookupLang_mem_E`: modulus, point, and target hash. -/
private structure HashLookupPar where
  modulus : List Bool
  point : List Bool
  target : List Bool

private enc_structure encHashLookupPar : HashLookupPar where
  modulus : encBits,
  point : encBits,
  target : encBits

private theorem hashLookupLang_mem_E {A : ℕ → List (List Bool × Bool)}
    (hA : ComputableInPolyTime A encUnary encObstruction) (W : ℕ) :
    hashLookupLang A W ∈ E encBits := by
  refine setOf_mem_E_of_computableInPolyTime_pad (Ψ := hashLookupPred A W) ?_
  unfold hashLookupPred
  have htest : ComputableInPolyTime
      (fun r : HashLookupPar × (List Bool × Bool) =>
        decide (polyHashMod r.1.modulus r.1.point r.2.1 = r.1.target))
      (encProd encHashLookupPar (encProd encBits encBool)) encBool := by
    have hargs : ComputableInPolyTime
        (fun r : HashLookupPar × (List Bool × Bool) =>
          PolyHashIn.mk r.1.modulus r.1.point r.2.1)
        (encProd encHashLookupPar (encProd encBits encBool)) encPolyHashIn := by polytime
    exact ComputableInPolyTime.decide_eq' (computableInPolyTime_polyHashMod_in.comp hargs)
      (by polytime)
  have hpar : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        HashLookupPar.mk
          (((p.1.drop (p.1.length / (1 + 3 * W))).take (W * (p.1.length / (1 + 3 * W)))) ++ [true])
          ((p.1.drop (p.1.length / (1 + 3 * W) + W * (p.1.length / (1 + 3 * W)))).take
            (W * (p.1.length / (1 + 3 * W))))
          ((p.1.drop (p.1.length / (1 + 3 * W) + 2 * (W * (p.1.length / (1 + 3 * W))))).take
            (W * (p.1.length / (1 + 3 * W)))))
      (encProd encBits encUnary) encHashLookupPar := by polytime
  have hn : ComputableInPolyTime
      (fun p : List Bool × ℕ => boundedBinaryValue p.2 (p.1.take (p.1.length / (1 + 3 * W))))
      (encProd encBits encUnary) encUnary := by polytime
  have hfind := ComputableInPolyTime.findWith htest hpar (hA.comp hn)
  polytime

/-- Substitution placing a `k`-bit payload after a fixed prefix `pref` and trailing `false` padding
to total width `m`. -/
private def embedHashSub {k m : ℕ} (pref : List Bool) : Fin m → Fin k ⊕ Bool := fun j =>
  if h1 : j.val < pref.length then .inr pref[j.val]
  else if h2 : j.val < pref.length + k then .inl ⟨j.val - pref.length, by omega⟩
  else .inr false

private theorem list_ofFn_embedHashSub {k m : ℕ} (pref : List Bool) (hpos : pref.length + k ≤ m)
    (z : BitString k) :
    List.ofFn (substitute (embedHashSub (m := m) pref) z) =
      pref ++ List.ofFn z ++ List.replicate (m - (pref.length + k)) false := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  rw [List.getElem_ofFn]
  dsimp only [substitute, embedHashSub]
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]; rfl
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
      List.getElem_ofFn]; rfl
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; rfl

private theorem hashLookupPred_embedHashSub_eq {A : ℕ → List (List Bool × Bool)} {W n b m : ℕ}
    (hb : b = m / (1 + 3 * W)) (hn : n < 2 ^ b)
    {qBits : List Bool} (hq_eq : BinaryField.modulusBits (W * b) = qBits ++ [true])
    (hq_len : qBits.length = W * b) (α : BitString (W * b))
    (hpos : (binaryWord b n ++ qBits ++ List.ofFn α).length + W * b ≤ m)
    (z : BitString (W * b)) :
    hashLookupPred A W
        (List.ofFn (substitute (embedHashSub (m := m) (binaryWord b n ++ qBits ++ List.ofFn α)) z),
          2 ^ (List.ofFn (substitute
            (embedHashSub (m := m) (binaryWord b n ++ qBits ++ List.ofFn α)) z)).length) =
      (((A n).find? fun e =>
        decide (polyHashMod (BinaryField.modulusBits (W * b)) (List.ofFn α) e.1 = List.ofFn z)).getD
        ([], false)).2 := by
  let k := W * b
  let pref := binaryWord b n ++ qBits ++ List.ofFn α
  have hpos' : pref.length + k ≤ m := hpos
  have hbn_len : (binaryWord b n).length = b := length_binaryWord hn
  have hpref_len : pref.length = b + 2 * k := by simp [pref, hbn_len, hq_len, k]; omega
  let word := pref ++ List.ofFn z ++ List.replicate (m - (pref.length + k)) false
  have hword_len : word.length = m := by simp [word, k]; omega
  have htake_b : word.take b = binaryWord b n := by
    dsimp only [word, pref]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' hbn_len]
  have hdrop_q : (word.drop b).take k = qBits := by
    dsimp only [word, pref]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' hbn_len,
      List.take_left' hq_len]
  have hdrop_α : (word.drop (b + k)).take k = List.ofFn α := by
    have hlen1 : (binaryWord b n ++ qBits).length = b + k := by simp [hbn_len, hq_len, k]
    dsimp only [word, pref]
    rw [List.append_assoc, List.append_assoc, List.drop_left' hlen1,
      List.take_left' List.length_ofFn]
  have hdrop_z : (word.drop (b + 2 * k)).take k = List.ofFn z := by
    dsimp only [word]
    rw [List.append_assoc, List.drop_left' hpref_len, List.take_left' List.length_ofFn]
  have hbn : boundedBinaryValue (2 ^ m) (binaryWord b n) = n := by
    rw [boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right]
    exact hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega : b ≤ m))
  rw [list_ofFn_embedHashSub _ hpos]
  change hashLookupPred A W (word, 2 ^ word.length) = _
  dsimp only [hashLookupPred]
  rw [hword_len, ← hb, htake_b, hbn, hdrop_q, ← hq_eq, hdrop_α, hdrop_z]

/-- Hardwiring `pref` and trailing zeros into `hashLookupLang A W` recovers every entry of `A n`
whenever `polyHashMod` is injective on the keys of `A n`. -/
private theorem exists_agrees_compressed {A : ℕ → List (List Bool × Bool)} {W n b m : ℕ}
    (hW : 0 < W) (hb : b = m / (1 + 3 * W)) (hb0 : 0 < b) (hn : n < 2 ^ b)
    (hvalid : IsValidObstructionTable n (A n))
    (hcard : n * (A n).length * (A n).length < 2 ^ (W * b)) :
    ∃ (g : BooleanFunction (W * b)) (masks : Fin (W * b) → Fin n → Bool),
      AgreesWithTable (fun x => g (fun i => xorMask (masks i) x)) (A n) ∧
      formulaSize g ≤ formulaSize ((hashLookupLang A W).slice m) ∧
      complexity interpretation (single g) ≤
        complexity interpretation (single ((hashLookupLang A W).slice m)) + 2 := by
  classical
  set k := W * b
  have hk0 : k ≠ 0 := Nat.mul_ne_zero hW.ne' hb0.ne'
  let S : Finset (BitString n) :=
    ((A n).attach.map fun ⟨p, hp⟩ =>
      fun i : Fin n => p.1[i.val]'(by rw [hvalid.1 p hp]; exact i.isLt)).toFinset
  have hScard : S.card ≤ (A n).length := (List.toFinset_card_le _).trans (by simp)
  obtain ⟨α, hα_inj⟩ := exists_injective_polyHashMod S
    ((Nat.mul_le_mul (Nat.mul_le_mul_left n hScard) hScard).trans_lt hcard)
  obtain ⟨qBits, hq_eq, hq_len⟩ := BinaryField.exists_modulusBits_eq hk0
  let pref : List Bool := binaryWord b n ++ qBits ++ List.ofFn α
  have hpos : pref.length + k ≤ m := by
    have hpref_len : pref.length = b + 2 * k := by
      simp [pref, length_binaryWord hn, hq_len]; omega
    have hm_ge : (1 + 3 * W) * b ≤ m := hb ▸ Nat.mul_div_le m (1 + 3 * W)
    have : b + 2 * k + k = (1 + 3 * W) * b := by dsimp [k]; ring
    omega
  choose masks hmasks using fun i : Fin k => polyHashMod_eq_xorMask (n := n) (List.ofFn α) i
  refine ⟨(hashLookupLang A W).slice m ∘ substitute (embedHashSub (m := m) pref), masks, ?_,
    formulaSize_substitute_le _ _, complexity_substitute_le _ _⟩
  intro x v hxv
  let hvec : List Bool := polyHashMod (BinaryField.modulusBits k) (List.ofFn α) (List.ofFn x)
  have hhlen : hvec.length = k := by
    simpa [hvec, BinaryField.length_modulusBits hk0] using
      length_polyHashMod (BinaryField.modulusBits k) (List.ofFn α) (List.ofFn x)
  have hofFn : List.ofFn (fun i : Fin k => xorMask (masks i) x) = hvec :=
    List.ext_getElem (by simp [hhlen]) fun i hi hi' => by
      rw [List.getElem_ofFn, ← hmasks ⟨i, by simpa using hi⟩ x, List.getD_eq_getElem _ _ hi']
  dsimp only
  rw [Function.comp_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
  change hashLookupPred A W
      (List.ofFn (substitute (embedHashSub (m := m) pref) fun i => xorMask (masks i) x),
        2 ^ (List.ofFn (substitute (embedHashSub (m := m) pref)
          fun i => xorMask (masks i) x)).length) = true ↔ v = true
  rw [hashLookupPred_embedHashSub_eq hb hn hq_eq hq_len α hpos, hofFn]
  cases hfind : (A n).find? fun e =>
      decide (polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind _ hxv) (by simp [hvec])
  | some e =>
    have he_mem : e ∈ A n := List.mem_of_find?_eq_some hfind
    have he_eq : polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec :=
      of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
    let x' : BitString n := fun i => e.1[i.val]'(by rw [hvalid.1 e he_mem]; exact i.isLt)
    have hx'_ofFn : List.ofFn x' = e.1 :=
      List.ext_getElem (by simp [hvalid.1 e he_mem]) fun _ _ _ => by simp [x']
    have hx_memS : x ∈ S :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨(List.ofFn x, v), hxv⟩, List.mem_attach _ _,
        funext fun _ => by simp⟩)
    have hx'_memS : x' ∈ S :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨e, he_mem⟩, List.mem_attach _ _, rfl⟩)
    have hxx' : x' = x := hα_inj x' hx'_memS x hx_memS (by rw [hx'_ofFn, he_eq])
    simp [hvalid.consistent (by rw [← hxx', hx'_ofFn]; exact he_mem) hxv]

/-- Surjectivity of `n ↦ Nat.log 2 (n ^ D)` on all sufficiently large `m`: for `D ≥ 1` and
`m ≥ Nat.log 2 ((2 * D) ^ D) + 1`, there exists `n > 2 * D` with `Nat.log 2 (n ^ D) = m`. -/
private theorem exists_nat_log_pow_eq {D : ℕ} (hD : 1 ≤ D) {m : ℕ}
    (hm : Nat.log 2 ((2 * D) ^ D) + 1 ≤ m) :
    ∃ n : ℕ, 2 * D < n ∧ Nat.log 2 (n ^ D) = m := by
  classical
  have hex : ∃ n : ℕ, 2 ^ m ≤ n ^ D := ⟨2 ^ m, Nat.le_self_pow (by omega) _⟩
  let n := Nat.find hex
  have hn_ge : 2 ^ m ≤ n ^ D := Nat.find_spec hex
  have h2D_lt : (2 * D) ^ D < 2 ^ m :=
    (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right (by decide) hm)
  have hn_gt : 2 * D < n := by
    by_contra hle
    have := Nat.pow_le_pow_left (not_lt.mp hle) D
    omega
  have hpred_lt : (n - 1) ^ D < 2 ^ m := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  have hstep : n ^ D < 2 * (n - 1) ^ D := by
    set a := n - 1
    have ha : 2 * D ≤ a := by omega
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hrat : ((a + 1 : ℝ) / a) ^ D < 2 := by
      rw [show (a + 1 : ℝ) / a = 1 + 1 / (a : ℝ) by field_simp]
      exact ((Real.one_add_pow_le_exp (by positivity) D).trans_eq (by rw [mul_one_div])).trans_lt
        (by real_log [show (2 * D : ℝ) ≤ a by exact_mod_cast ha,
          show Real.exp 1 < (4 : ℝ) by linarith [Real.exp_one_lt_d9]])
    rw [div_pow, div_lt_iff₀ (pow_pos ha_pos D)] at hrat
    rw [show n = a + 1 by omega]
    exact_mod_cast hrat
  exact ⟨n, hn_gt, Nat.log_eq_of_pow_le_of_lt_pow hn_ge (by rw [pow_succ']; omega)⟩

/-- Polynomial-time truth-table obstruction generator for `L ∈ E encBits`: on input `1 ^ n`,
enumerates all `2 ^ m` strings of length `m = min n (Nat.log 2 (n ^ D))` and pads each with zeros
to length `n`, pairing it with `indicator L z`. -/
private noncomputable def truthTableObstruction (L : Language Bool) (D n : ℕ) :
    List (List Bool × Bool) :=
  let m := min n (Nat.log 2 (n ^ D))
  (enumList m).map fun z => (z ++ List.replicate (n - m) false, indicator L (z.take m))

private theorem isValid_truthTableObstruction (L : Language Bool) (D n : ℕ) :
    IsValidObstructionTable n (truthTableObstruction L D n) := by
  set m := min n (Nat.log 2 (n ^ D))
  have hm : m ≤ n := Nat.min_le_left _ _
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    simp only [List.length_append, length_of_mem_enumList hz, List.length_replicate]
    omega
  · simp only [truthTableObstruction, List.map_map, Function.comp_def]
    exact (nodup_enumList m).map fun _ _ h => List.append_inj_left' h rfl

private theorem computableInPolyTime_truthTableObstruction {L : Language Bool}
    (hL : L ∈ E encBits) (D : ℕ) :
    ComputableInPolyTime (truthTableObstruction L D) encUnary encObstruction := by
  obtain ⟨_, hc⟩ := mem_E_iff.mp hL
  have hindO := computableInO_indicator_of_mem_DTIME hc
  have hm_poly : ComputableInPolyTime (fun n : ℕ => min n (Nat.log 2 (n ^ D)))
      encUnary encUnary := by polytime
  have henum : ComputableInPolyTime
      (fun n : ℕ => enumList (min n (Nat.log 2 (n ^ D)))) encUnary (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hm_poly (by growth_poly)
  have htake_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take (min p.1 (Nat.log 2 (p.1 ^ D))))
      (encProd encUnary encBits) encBits := by polytime
  have heval_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => indicator L (p.2.take (min p.1 (Nat.log 2 (p.1 ^ D)))))
      (encProd encUnary encBits) encBool := by
    obtain ⟨_, _, _, _, htakeO⟩ := htake_poly.exists_computableInO
    refine (ComputableInOWithOutput.comp' hindO htakeO).computableInPolyTime ?_ ?_ <;>
      · simp only [encBits_apply]
        growth_poly [List.length_take_le]
  have hpad_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        p.2 ++ List.replicate (p.1 - min p.1 (Nat.log 2 (p.1 ^ D))) false)
      (encProd encUnary encBits) encBits := by polytime
  exact ComputableInPolyTime.mapWith (hpad_poly.prod heval_poly) ComputableInPolyTime.id' henum

private theorem slice_eq_of_agrees_truthTable {L : Language Bool} {D n : ℕ}
    {f : BooleanFunction n} (hag : AgreesWithTable f (truthTableObstruction L D n)) :
    L.slice (min n (Nat.log 2 (n ^ D))) = f ∘ substitute (embedHashSub (m := n) []) := by
  set m := min n (Nat.log 2 (n ^ D))
  funext u
  have hx_list := list_ofFn_embedHashSub (k := m) (m := n) [] (by simp [m]) u
  simp only [List.length_nil, List.nil_append, zero_add] at hx_list
  have hmem : (List.ofFn (substitute (embedHashSub (m := n) []) u), indicator L (List.ofFn u)) ∈
      truthTableObstruction L D n :=
    List.mem_map.mpr ⟨List.ofFn u, mem_enumList.mpr List.length_ofFn,
      Prod.ext hx_list.symm (congrArg (indicator L) (List.take_of_length_le List.length_ofFn.le))⟩
  rw [Function.comp_apply, hag _ _ hmem, Bool.eq_iff_iff, Language.slice_eq_true_iff]
  exact (indicator_eq_iff (A := (L : Set (List Bool)))).mp rfl (List.ofFn u)

/-- Helper: given a polynomial-time generator `A`, for some `W > 0` and all large `n`,
`n * (A n).length ^ 2 < 2 ^ (W * (Nat.log 2 n + 1))`. -/
private theorem eventually_hash_budget_ok {A : ℕ → List (List Bool × Bool)}
    (hA : ComputableInPolyTime A encUnary encObstruction) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      n * (A n).length * (A n).length < 2 ^ (W * (Nat.log 2 n + 1)) := by
  obtain ⟨c, d, hcd⟩ := hA.polyBounded_length.exists_le
  refine ⟨2 * d + 4, by omega, eventually_atTop.mpr ⟨max c 2, fun n hn => ?_⟩⟩
  set b := Nat.log 2 n + 1
  have hlt_n : n < 2 ^ b := Nat.lt_pow_succ_log_self one_lt_two n
  have hle_c : c ≤ 2 ^ b := (le_max_left c 2).trans (hn.trans hlt_n.le)
  have hAlen : (A n).length ≤ c * (n + 1) ^ d :=
    (SizedListEncoding.length_le (encA := encProd encBits encBool)
      (encL := encList (encProd encBits encBool)) (A n)).trans (by simpa using hcd n)
  have hA_pow : (A n).length ≤ 2 ^ ((d + 1) * b) := by
    calc (A n).length ≤ c * (n + 1) ^ d := hAlen
      _ ≤ 2 ^ b * (2 ^ b) ^ d := Nat.mul_le_mul hle_c (Nat.pow_le_pow_left hlt_n d)
      _ = 2 ^ ((d + 1) * b) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpos : 0 < 2 ^ ((d + 1) * b) := Nat.pow_pos (by decide)
  have h1 : n * (A n).length < 2 ^ b * 2 ^ ((d + 1) * b) :=
    (Nat.mul_le_mul_left n hA_pow).trans_lt (Nat.mul_lt_mul_of_pos_right hlt_n hpos)
  calc n * (A n).length * (A n).length
      ≤ n * (A n).length * 2 ^ ((d + 1) * b) := Nat.mul_le_mul_left _ hA_pow
    _ < (2 ^ b * 2 ^ ((d + 1) * b)) * 2 ^ ((d + 1) * b) := Nat.mul_lt_mul_of_pos_right h1 hpos
    _ = 2 ^ ((2 * d + 3) * b) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ ((2 * d + 4) * b) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))

private theorem formula_superquad_step {n W b fval : ℕ} {ε c : ℝ} (hn2 : 2 ≤ n) (hc : 0 < c)
    (hdom : (4 : ℝ) * c ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2))
    (hle : (fval : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2))
    {g : BooleanFunction (W * b)} (masks : Fin (W * b) → Fin n → Bool)
    (hfg : formulaSize g ≤ fval) :
    formulaSize (fun x => g (fun i => xorMask (masks i) x)) ≤ ⌊(n : ℝ) ^ (2 + ε)⌋₊ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hf_le := (formulaSize_comp_le g (fun i => xorMask (masks i))
    fun _ => formulaSize_xorMask_le _).trans (Nat.mul_le_mul_right _ hfg)
  exact Nat.le_floor <|
    (by exact_mod_cast hf_le : (formulaSize _ : ℝ) ≤ (fval : ℝ) * (4 * (n : ℝ) ^ 2)).trans <|
      (mul_le_mul_of_nonneg_right hle (by positivity)).trans (by real_log [hdom])

private theorem circuit_superlin_step {n W b cval : ℕ} {ε c : ℝ} (hn2 : 2 ≤ n) (hε : 0 < ε)
    (hc : 1 ≤ c) (hb : b = Nat.log 2 n + 1)
    (hlog : (10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ ε)
    (hpow : (4 : ℝ) * c ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2))
    (hle : (cval : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2))
    {g : BooleanFunction (W * b)} (masks : Fin (W * b) → Fin n → Bool)
    (hcg : complexity interpretation (single g) ≤ cval + 2) :
    complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      ⌊(n : ℝ) ^ (1 + ε)⌋₊ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hf_le : complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      (W * b) * (4 * n + 1) + cval + 2 := by
    simpa only [add_assoc] using
      (complexity_comp_xorMasks_le g masks).trans (Nat.add_le_add_left hcg _)
  have hb_r : (b : ℝ) = (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hb
  have h4n1 : (4 * (n : ℝ) + 1) ≤ 5 * (n : ℝ) := by cast_linarith [hn2]
  have hlin : ((W * b) * (4 * n + 1) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) := by
    calc ((W * b) * (4 * n + 1) : ℝ)
        = (W : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (4 * (n : ℝ) + 1) := by rw [hb_r]
      _ ≤ (W : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (5 * (n : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * ((10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1)) * (n : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε * (n : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) := by real_log
  have hge1 : (1 : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2) :=
    Real.one_le_rpow (by cast_nlinarith [hn2, hc]) (by linarith)
  have hrest : (cval : ℝ) + 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) :=
    (by cast_nlinarith [hn2, hge1, hle] :
      (cval : ℝ) + 2 ≤ 2 * ((c * (n : ℝ)) ^ (ε / 2) * (n : ℝ))).trans (by real_log [hpow])
  refine Nat.le_floor ?_
  have hf_r : (complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) : ℝ) ≤
      ((W * b) * (4 * n + 1) : ℝ) + (cval : ℝ) + 2 := by exact_mod_cast hf_le
  linarith

private theorem two_rpow_io_le {W n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn2 : 2 ≤ n) :
    let stride : ℕ := 1 + 3 * W
    (2 : ℝ) ^ ((ε / (2 * (stride : ℝ))) * ((stride * (Nat.log 2 n + 1) : ℕ) : ℝ)) ≤
      (2 * (n : ℝ)) ^ (ε / 2) := by
  intro stride
  have hstride_pos : (0 : ℝ) < stride := by positivity
  have h2b_le : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show 2 ^ (Nat.log 2 n + 1) ≤ 2 * n by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  real_log [h2b_le]

private theorem two_rpow_ae_le {W m : ℕ} {ε : ℝ} (hε : 0 < ε) (hb1 : 1 ≤ m / (1 + 3 * W)) :
    let stride : ℕ := 1 + 3 * W
    (2 : ℝ) ^ ((ε / (2 * (stride : ℝ))) * (m : ℝ)) ≤
      (4 * ((2 ^ (m / stride - 1) : ℕ) : ℝ)) ^ (ε / 2) := by
  intro stride
  set b := m / stride
  have hstride_pos : (0 : ℝ) < stride := by positivity
  have hδ : 0 < ε / (2 * (stride : ℝ)) := div_pos hε (by positivity)
  have hm_le : m ≤ stride * (b + 1) :=
    (Nat.lt_mul_div_succ m (by omega : 0 < stride)).le
  have h2b1 : 2 ^ (b + 1) = 4 * 2 ^ (b - 1) := by
    rw [show b + 1 = (b - 1) + 2 by omega, pow_add]
    ring
  have h2b1_le : (2 : ℝ) ^ (b + 1) ≤ 4 * ((2 ^ (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast h2b1.le
  have hn_pos : (0 : ℝ) < (2 ^ (b - 1) : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  real_log [show (m : ℝ) ≤ (stride : ℝ) * ((b + 1 : ℕ) : ℝ) by exact_mod_cast hm_le, h2b1_le]

private theorem E_hard_io_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hio : ∃ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
        (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool),
        (size ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1))) : ℝ) ≤
          (2 * (n : ℝ)) ^ (ε / 2) →
        formulaSize g ≤ formulaSize ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1))) →
        complexity interpretation (single g) ≤
          complexity interpretation
            (single ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1)))) + 2 →
        size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity), ?_⟩
  rw [Filter.frequently_atTop] at hio ⊢
  intro M
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and (hbud.and (hstep hW)))
  obtain ⟨n, hn_ge, hvalid, hobs⟩ := hio (max N₀ (2 ^ M))
  obtain ⟨hn2, hcard, hst⟩ := hN₀ n (le_trans (le_max_left _ _) hn_ge)
  set b := Nat.log 2 n + 1
  set m := (1 + 3 * W) * b
  have hm_ge : M ≤ m :=
    ((Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (le_trans (le_max_right _ _) hn_ge)).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left b (by omega)))
  refine ⟨m, hm_ge, ?_⟩
  by_contra hle; push Not at hle
  obtain ⟨g, masks, hag, hfg, hcg⟩ := exists_agrees_compressed (A := A) (W := W) hW
    (Nat.mul_div_cancel_left b (by omega)).symm (Nat.succ_pos _)
    (Nat.lt_pow_succ_log_self one_lt_two n) hvalid hcard
  exact hobs _ (hst g masks (hle.trans (two_rpow_io_le hε hn2)) hfg hcg) hag

private theorem E_hard_ae_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hae : ∀ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (m b : ℕ), b = m / (1 + 3 * W) → b = Nat.log 2 n + 1 →
        ∀ (g : BooleanFunction (W * b)) (masks : Fin (W * b) → Fin n → Bool),
          (size ((hashLookupLang A W).slice m) : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) →
          formulaSize g ≤ formulaSize ((hashLookupLang A W).slice m) →
          complexity interpretation (single g) ≤
            complexity interpretation (single ((hashLookupLang A W).slice m)) + 2 →
          size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity), ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and (hae.and (hbud.and (hstep hW))))
  refine Filter.eventually_atTop.mpr ⟨(1 + 3 * W) * (N₀ + 2), fun m hm => ?_⟩
  set b := m / (1 + 3 * W)
  have hb_ge : N₀ + 2 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)
  set n := 2 ^ (b - 1)
  have hn_ge : N₀ ≤ n := by have : b - 1 < 2 ^ (b - 1) := Nat.lt_two_pow_self; omega
  obtain ⟨_, ⟨hvalid, hobs⟩, hcard, hst⟩ := hN₀ n hn_ge
  have hb_log : b = Nat.log 2 n + 1 := by rw [Nat.log_pow one_lt_two (b - 1)]; omega
  by_contra hle; push Not at hle
  obtain ⟨g, masks, hag, hfg, hcg⟩ := exists_agrees_compressed (A := A) (W := W) hW rfl (by omega)
    (Nat.pow_lt_pow_right one_lt_two (by omega)) hvalid (hb_log.symm ▸ hcard)
  exact hobs _ (hst m b rfl hb_log g masks (hle.trans (two_rpow_ae_le hε (by omega))) hfg hcg) hag

private theorem eventually_le_rpow_of_pos (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ δ :=
  tendsto_atTop.mp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop) C

private theorem E_formula_hard_io_of_superquad {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  obtain ⟨A, hA, hio⟩ := h
  refine E_hard_io_of_obstruction hε hA hio fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_pos ((4 : ℝ) * (2 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hdom g masks hle hfg _
  exact formula_superquad_step hn2 (by norm_num) hdom hle masks hfg

private theorem E_formula_hard_ae_of_superquad {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  obtain ⟨A, hA, hae⟩ := h
  refine E_hard_ae_of_obstruction hε hA hae fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_pos ((4 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hdom m b _ _ g masks hle hfg _
  exact formula_superquad_step hn2 (by norm_num) hdom hle masks hfg

private theorem E_circuit_hard_io_of_superlin {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  obtain ⟨A, hA, hio⟩ := h
  refine E_hard_io_of_obstruction (size := fun f => complexity interpretation (single f)) hε hA hio
    fun {W} hW => ?_
  filter_upwards [eventually_ge_atTop 2,
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 1 (by positivity : (0 : ℝ) < 10 * W) hε,
    eventually_le_rpow_of_pos ((4 : ℝ) * (2 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hlog hpow g masks hle _ hcg
  exact circuit_superlin_step hn2 hε (c := 2) (by norm_num) rfl (by simpa using hlog) hpow hle
    masks hcg

private theorem E_circuit_hard_ae_of_superlin {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  obtain ⟨A, hA, hae⟩ := h
  refine E_hard_ae_of_obstruction (size := fun f => complexity interpretation (single f)) hε hA hae
    fun {W} hW => ?_
  filter_upwards [eventually_ge_atTop 2,
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 1 (by positivity : (0 : ℝ) < 10 * W) hε,
    eventually_le_rpow_of_pos ((4 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hlog hpow m b _ hb g masks hle _ hcg
  exact circuit_superlin_step hn2 hε (c := 4) (by norm_num) hb (by simpa using hlog) hpow hle
    masks hcg

private theorem eventually_log_pow_le_self (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 (n ^ D) ≤ n := by
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow 1 D one_lt_two] with n hn
  exact (Nat.log_mono_right ((Nat.pow_le_pow_left n.le_succ D).trans (by simpa using hn))).trans_eq
    (Nat.log_pow one_lt_two n)

private theorem eventually_poly_add_two_lt_two_pow_log {δ : ℝ} (hδ : 0 < δ) {k D : ℕ}
    (hD : ((k + 1 : ℕ) : ℝ) ≤ δ * (D : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ((n ^ k + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (δ * (Nat.log 2 (n ^ D) : ℝ)) := by
  have hbig : ∀ᶠ n : ℕ in atTop, (3 : ℝ) * (2 : ℝ) ^ δ < (n : ℝ) :=
    eventually_atTop.mpr ⟨⌈(3 : ℝ) * (2 : ℝ) ^ δ⌉₊ + 1, fun n hn => by
      have h1 : (3 : ℝ) * (2 : ℝ) ^ δ ≤ ⌈(3 : ℝ) * (2 : ℝ) ^ δ⌉₊ := Nat.le_ceil _
      cast_linarith [h1, hn]⟩
  filter_upwards [eventually_ge_atTop 2, hbig] with n hn2 hgt
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_gt : (n : ℝ) ^ D < (2 : ℝ) ^ (Nat.log 2 (n ^ D) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (n ^ D)
  have h4 : ((n ^ k + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ k := by
    push_cast
    have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact h4.trans_lt (by real_log [hD, hgt, hpow_gt])

private theorem exists_truthTable_degree {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ((k + 1 : ℕ) : ℝ) ≤ δ * (D : ℝ) :=
  ⟨max 1 ⌈((k + 1 : ℕ) : ℝ) / δ⌉₊, le_max_left _ _,
    ((div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))).trans_eq
      (mul_comm _ _)⟩

private theorem forall_poly_obstruction_io_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hslice : ∀ {L : Language Bool} {D n : ℕ} {f : BooleanFunction n},
      AgreesWithTable f (truthTableObstruction L D n) →
      size (L.slice (min n (Nat.log 2 (n ^ D)))) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∃ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hDδ⟩ := exists_truthTable_degree hδ k
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D, ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_log_pow_le_self D).and (eventually_poly_add_two_lt_two_pow_log hδ hDδ))
  rw [Filter.frequently_atTop] at hhard ⊢
  intro M
  let m₀ := max (Nat.log 2 ((2 * D) ^ D) + 1) (Nat.log 2 ((max M N₀) ^ D) + 1)
  obtain ⟨m, hm_ge, hm_hard⟩ := hhard m₀
  obtain ⟨n, _, hlog_eq⟩ := exists_nat_log_pow_eq hD1 (le_trans (le_max_left _ _) hm_ge)
  have hn_ge_max : max M N₀ ≤ n := by
    by_contra hlt
    have := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (le_of_not_ge hlt) D)
    have : Nat.log 2 ((max M N₀) ^ D) + 1 ≤ m := le_trans (le_max_right _ _) hm_ge
    omega
  obtain ⟨hlog_le_n, hpoly_lt⟩ := hN₀ n (le_trans (le_max_right _ _) hn_ge_max)
  refine ⟨n, le_trans (le_max_left _ _) hn_ge_max, isValid_truthTableObstruction L D n,
    fun f hf hag => ?_⟩
  have hsl := hslice hag
  rw [Nat.min_eq_right hlog_le_n, hlog_eq] at hsl
  rw [hlog_eq] at hpoly_lt
  cast_linarith [hsl, hf, hpoly_lt, hm_hard]

private theorem forall_poly_obstruction_ae_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hslice : ∀ {L : Language Bool} {D n : ℕ} {f : BooleanFunction n},
      AgreesWithTable f (truthTableObstruction L D n) →
      size (L.slice (min n (Nat.log 2 (n ^ D)))) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∀ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hDδ⟩ := exists_truthTable_degree hδ k
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D, ?_⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hhard
  filter_upwards [eventually_ge_atTop (2 ^ M₀), eventually_log_pow_le_self D,
    eventually_poly_add_two_lt_two_pow_log hδ hDδ] with n hnM hlog_le_n hpoly_lt
  have hm_ge : M₀ ≤ Nat.log 2 (n ^ D) :=
    (Nat.le_log_iff_pow_le one_lt_two
      (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos (by decide)) hnM)).ne').mpr
      (hnM.trans (Nat.le_self_pow (by omega) n))
  refine ⟨isValid_truthTableObstruction L D n, fun f hf hag => ?_⟩
  have hsl := hslice hag
  rw [Nat.min_eq_right hlog_le_n] at hsl
  have hhard_n := hM₀ (Nat.log 2 (n ^ D)) hm_ge
  cast_linarith [hsl, hf, hpoly_lt, hhard_n]

private theorem sharp_threshold_equivs {P : (ℕ → ℕ) → Prop} {Hard : Prop} {d : ℝ} {k : ℕ}
    (hd : d + 1 = (k : ℝ))
    (hmono : ∀ {S₁ S₂ : ℕ → ℕ}, (∀ n, S₁ n ≤ S₂ n) → P S₂ → P S₁)
    (h_to : ∀ {ε : ℝ}, 0 < ε → P (fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) → Hard)
    (h_from : Hard → ∀ j : ℕ, P fun n => n ^ j) :
    ((∃ ε : ℝ, 0 < ε ∧ P fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) ↔ ∀ j : ℕ, P fun n => n ^ j) ∧
    ((∀ j : ℕ, P fun n => n ^ j) ↔ Hard) := by
  have hfloor (n : ℕ) : ⌊(n : ℝ) ^ (d + 1)⌋₊ = n ^ k := by
    rw [hd, Real.rpow_natCast]
    exact_mod_cast Nat.floor_natCast (n ^ k)
  have hpoly_to_eps : (∀ j : ℕ, P fun n => n ^ j) → P fun n => ⌊(n : ℝ) ^ (d + 1)⌋₊ :=
    fun hall => hmono (fun n => (hfloor n).le) (hall k)
  exact ⟨⟨fun ⟨_, hε, hobs⟩ => h_from (h_to hε hobs), fun hall => ⟨1, one_pos, hpoly_to_eps hall⟩⟩,
    ⟨fun hall => h_to one_pos (hpoly_to_eps hall), h_from⟩⟩

/-- **Formula sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionIO_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k :=
  (sharp_threshold_equivs (d := 2) (k := 3) (by norm_num)
    (fun hle ⟨A, hA, hio⟩ => ⟨A, hA, hio.mono fun n h => h.mono (hle n)⟩)
    E_formula_hard_io_of_superquad
    (forall_poly_obstruction_io_of_E_hard fun hag =>
      (slice_eq_of_agrees_truthTable hag ▸ formulaSize_substitute_le _ _).trans (by omega))).1

/-- **Formula sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) :=
  (sharp_threshold_equivs (d := 2) (k := 3) (by norm_num)
    (fun hle ⟨A, hA, hio⟩ => ⟨A, hA, hio.mono fun n h => h.mono (hle n)⟩)
    E_formula_hard_io_of_superquad
    (forall_poly_obstruction_io_of_E_hard fun hag =>
      (slice_eq_of_agrees_truthTable hag ▸ formulaSize_substitute_le _ _).trans (by omega))).2

/-- **Formula sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionAE_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k :=
  (sharp_threshold_equivs (d := 2) (k := 3) (by norm_num)
    (fun hle ⟨A, hA, hae⟩ => ⟨A, hA, hae.mono fun n h => h.mono (hle n)⟩)
    E_formula_hard_ae_of_superquad
    (forall_poly_obstruction_ae_of_E_hard fun hag =>
      (slice_eq_of_agrees_truthTable hag ▸ formulaSize_substitute_le _ _).trans (by omega))).1

/-- **Formula sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ i.o.-Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) :=
  (sharp_threshold_equivs (d := 2) (k := 3) (by norm_num)
    (fun hle ⟨A, hA, hae⟩ => ⟨A, hA, hae.mono fun n h => h.mono (hle n)⟩)
    E_formula_hard_ae_of_superquad
    (forall_poly_obstruction_ae_of_E_hard fun hag =>
      (slice_eq_of_agrees_truthTable hag ▸ formulaSize_substitute_le _ _).trans (by omega))).2

/-- **Circuit sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean circuits
exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionIO_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k :=
  (sharp_threshold_equivs (d := 1) (k := 2) (by norm_num)
    (fun hle ⟨A, hA, hio⟩ => ⟨A, hA, hio.mono fun n h => h.mono (hle n)⟩)
    E_circuit_hard_io_of_superlin
    (forall_poly_obstruction_io_of_E_hard (size := fun f => complexity interpretation (single f))
      fun hag => slice_eq_of_agrees_truthTable hag ▸ complexity_substitute_le _ _)).1

/-- **Circuit sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) :=
  (sharp_threshold_equivs (d := 1) (k := 2) (by norm_num)
    (fun hle ⟨A, hA, hio⟩ => ⟨A, hA, hio.mono fun n h => h.mono (hle n)⟩)
    E_circuit_hard_io_of_superlin
    (forall_poly_obstruction_io_of_E_hard (size := fun f => complexity interpretation (single f))
      fun hag => slice_eq_of_agrees_truthTable hag ▸ complexity_substitute_le _ _)).2

/-- **Circuit sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean
circuits exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionAE_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k :=
  (sharp_threshold_equivs (d := 1) (k := 2) (by norm_num)
    (fun hle ⟨A, hA, hae⟩ => ⟨A, hA, hae.mono fun n h => h.mono (hle n)⟩)
    E_circuit_hard_ae_of_superlin
    (forall_poly_obstruction_ae_of_E_hard (size := fun f => complexity interpretation (single f))
      fun hag => slice_eq_of_agrees_truthTable hag ▸ complexity_substitute_le _ _)).1

/-- **Circuit sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ i.o.-SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) :=
  (sharp_threshold_equivs (d := 1) (k := 2) (by norm_num)
    (fun hle ⟨A, hA, hae⟩ => ⟨A, hA, hae.mono fun n h => h.mono (hle n)⟩)
    E_circuit_hard_ae_of_superlin
    (forall_poly_obstruction_ae_of_E_hard (size := fun f => complexity interpretation (single f))
      fun hag => slice_eq_of_agrees_truthTable hag ▸ complexity_substitute_le _ _)).2

end Cslib.Complexity
