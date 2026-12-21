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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.List.GetD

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

/-- `polyHashMod` is computable in polynomial time. -/
theorem computableInPolyTime_polyHashMod :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => polyHashMod p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits := by
  let stepFn : (List Bool × List Bool) → (List Bool × List Bool) → Bool → List Bool × List Bool :=
    fun pa st b =>
      let w := pa.1.length - 1
      (modMulBits pa.1 ((st.1 ++ List.replicate w false).take w)
          ((pa.2 ++ List.replicate w false).take w),
        if b then st.2.zipWith xor st.1 else st.2)
  have hstep : stepFn = fun pa st b =>
      (BinaryField.fieldMulMod pa.1 st.1 pa.2, if b then st.2.zipWith xor st.1 else st.2) := by
    funext pa st b
    simp only [stepFn, BinaryField.fieldMulMod, ← ofFn_ofList_eq_take, List.getD_eq_getElem?_getD]
    rfl
  have hfold : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      p.2.2.foldl (stepFn (p.1, p.2.1))
        ((true :: List.replicate (p.1.length - 1 - 1) false).take (p.1.length - 1),
          List.replicate (p.1.length - 1) false))
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encBool) (encL := encBits) (encP := encProd encBits encBits)
      (by polytime) (by polytime) (by polytime) (by polytime [stepFn])
      (growth := fun p => 2 * p.1.length + 4) (by growth_poly) fun p st b _ => by
        simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, hstep,
          BinaryField.length_fieldMulMod]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_zipWith] <;> omega
  exact ((ComputableInPolyTime.snd encBits encBits).comp hfold).of_enc_eq fun p => by
    simp only [encBits_apply, polyHashMod, hstep]
    cases h : p.1.length - 1 <;> simp [h]

/-! ### Formula and circuit composition with substitutions and `𝔽₂`-linear maps -/

/-- Composing a `k`-input Boolean function `g` with `k` functions of leaf size at most `B`
increases formula leaf size by at most a factor of `B`. -/
private theorem formulaSize_comp_le {k n B : ℕ} (g : BooleanFunction k)
    (h : Fin k → BooleanFunction n) (hh : ∀ i, formulaSize (h i) ≤ B) :
    formulaSize (fun x => g (fun i => h i x)) ≤ formulaSize g * B := by
  obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq g
  choose H hH hHL using fun i => exists_computes_leafSize_eq (h i)
  have hbind : ∀ F : Formula signature k, (F.bind H).leafSize ≤ F.leafSize * B := fun F => by
    induction F with
    | input i => simpa using (hHL i).le.trans (hh i)
    | gate _ _ ih => simpa only [Formula.gate_bind, Formula.leafSize_gate, Finset.sum_mul] using
        Finset.sum_le_sum fun j _ => ih j
  exact (formulaSize_le (F := G.bind H) fun x => by
    rw [Formula.eval_bind, hG]
    exact congrArg g (funext fun i => hH i x)).trans (hGL ▸ hbind G)

/-- Substituting variables and constants into a Boolean function does not increase formula leaf
size. -/
private theorem formulaSize_substitute_le {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool)
    (f : BooleanFunction m) :
    formulaSize (f ∘ substitute ρ) ≤ formulaSize f :=
  (formulaSize_comp_le (B := 1) f (fun j x => substitute ρ x j) fun j => by
    cases h : ρ j with
    | inl i =>
      exact (formulaSize_le (F := Formula.input i) fun _ => by simp [substitute, h]).trans le_rfl
    | inr b =>
      exact (formulaSize_le (F := Formula.const b) fun _ => by simp [substitute, h]).trans
        (by simp)).trans_eq
    (mul_one _)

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
      rw [Function.comp_apply, xorMask, parity, parityOn_eq_sum, parityOn_eq_sum, Finset.sum_filter]
      refine Finset.sum_of_injOn (Fin.castLE (Nat.le_pow_clog one_lt_two n))
        (Fin.castLE_injective _).injOn (fun _ _ => Finset.mem_univ _)
        (fun i _ hi => by
          simp [substitute, ρ, Bool.zero_eq_false,
            show ¬ i.val < n from fun h => hi ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩])
        fun i _ => by cases h : mask i <;> simp [substitute, ρ, h, Bool.zero_eq_false]
    exact hcomp ▸ (formulaSize_substitute_le ρ (parity (2 ^ d))).trans <|
      (formulaSize_le hF).trans
        (hFL ▸ (Nat.pow_le_pow_left (Nat.pow_clog_le_mul one_lt_two hn) 2).trans_eq (by ring))

/-- Composing a `k`-input Boolean function `g` with `k` `𝔽₂`-linear functions on `n` bits has
Boolean circuit complexity at most `k * (4 * n + 1) + complexity g`. -/
private theorem complexity_comp_xorMasks_le {k n : ℕ} (g : BooleanFunction k)
    (masks : Fin k → Fin n → Bool) :
    complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      k * (4 * n + 1) + complexity interpretation (single g) := by
  have hbit (i : Fin k) : complexity interpretation (single (xorMask (masks i))) ≤ 4 * n + 1 := by
    let idx := Finset.univ.filter fun j => masks i j = true
    have hs := Synthesis.sum idx (fun j (x : BitString n) => x j) (fun _ => 0)
      fun j _ => Synthesis.of_mem (s := inputs n) ⟨j, rfl⟩
    rw [show (fun x => ∑ j ∈ idx, x j) = xorMask (masks i) from
      funext fun x => (parityOn_eq_sum idx x).symm] at hs
    exact hs.complexity_le.trans (by
      simpa [Finset.sum_const, mul_comm] using Nat.add_le_add_right
        (Nat.mul_le_mul_left 4 ((Finset.card_le_univ idx).trans_eq (Fintype.card_fin n))) 1)
  exact (complexity_comp_le (I := interpretation) (fun x i => xorMask (masks i) x) (single g)).trans
    (Nat.add_le_add_right ((complexity_pi_le (I := interpretation) fun i => xorMask (masks i)).trans
      ((Finset.sum_le_sum fun i _ => hbit i).trans (by simp))) _)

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

private theorem hashLookupLang_mem_E {A : ℕ → List (List Bool × Bool)}
    (hA : ComputableInPolyTime A encUnary encObstruction) (W : ℕ) :
    hashLookupLang A W ∈ E encBits := by
  refine setOf_mem_E_of_computableInPolyTime_pad (Ψ := hashLookupPred A W) ?_
  unfold hashLookupPred
  have hfind := ComputableInPolyTime.findWith
    (ComputableInPolyTime.decide_eq'
      (computableInPolyTime_polyHashMod.comp
        (encIn := encProd (encProd encBits (encProd encBits encBits)) (encProd encBits encBool))
        (g := fun r => (r.1.1, r.1.2.1, r.2.1)) (by polytime))
      (right := fun r => r.1.2.2) (by polytime))
    (par := fun p : List Bool × ℕ =>
      ((p.1.drop (p.1.length / (1 + 3 * W))).take (W * (p.1.length / (1 + 3 * W))) ++ [true],
       (p.1.drop (p.1.length / (1 + 3 * W) + W * (p.1.length / (1 + 3 * W)))).take
          (W * (p.1.length / (1 + 3 * W))),
       (p.1.drop (p.1.length / (1 + 3 * W) + 2 * (W * (p.1.length / (1 + 3 * W))))).take
          (W * (p.1.length / (1 + 3 * W)))))
    (by polytime)
    (hA.comp (encIn := encProd encBits encUnary)
      (g := fun p => boundedBinaryValue p.2 (p.1.take (p.1.length / (1 + 3 * W)))) (by polytime))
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
  refine List.ext_getElem (by grind) fun i hi _ => ?_
  simp only [List.getElem_ofFn, substitute, embedHashSub, List.getElem_append,
    List.length_append, List.length_ofFn, List.getElem_replicate]
  split_ifs <;> first | rfl | omega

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
  have hbn_len : (binaryWord b n).length = b := length_binaryWord hn
  dsimp only [hashLookupPred]
  rw [List.length_ofFn, ← hb, list_ofFn_embedHashSub _ hpos]
  simp only [List.append_assoc, List.take_left' hbn_len, List.drop_left' hbn_len,
    List.take_left' hq_len, show 2 * (W * b) = W * b + W * b by omega, ← List.drop_drop,
    List.drop_left' hq_len, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    ← hq_eq, boundedBinaryValue_eq, binaryValue_binaryWord,
    Nat.min_eq_right (hn.le.trans (Nat.pow_le_pow_right (by decide) (hb ▸ Nat.div_le_self m _)))]

/-- Hardwiring `pref` and trailing zeros into `hashLookupLang A W` recovers every entry of `A n`
whenever `polyHashMod` is injective on the keys of `A n`. -/
private theorem exists_agrees_compressed {size : ∀ {k}, BooleanFunction k → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    {A : ℕ → List (List Bool × Bool)} {W n b m : ℕ}
    (hW : 0 < W) (hb : b = m / (1 + 3 * W)) (hb0 : 0 < b) (hn : n < 2 ^ b)
    (hvalid : IsValidObstructionTable n (A n))
    (hcard : n * (A n).length * (A n).length < 2 ^ (W * b)) :
    ∃ (g : BooleanFunction (W * b)) (masks : Fin (W * b) → Fin n → Bool),
      AgreesWithTable (fun x => g (fun i => xorMask (masks i) x)) (A n) ∧
      size g ≤ size ((hashLookupLang A W).slice m) + 2 := by
  classical
  set k := W * b
  have hk0 : k ≠ 0 := Nat.mul_ne_zero hW.ne' hb0.ne'
  let S : Finset (BitString n) := ((A n).map fun p => ofList n p.1).toFinset
  obtain ⟨α, hα_inj⟩ := exists_injective_polyHashMod S
    ((Nat.mul_le_mul (Nat.mul_le_mul_left n ((List.toFinset_card_le _).trans (by simp)))
      ((List.toFinset_card_le _).trans (by simp))).trans_lt hcard)
  obtain ⟨qBits, hq_eq, hq_len⟩ := BinaryField.exists_modulusBits_eq hk0
  let pref : List Bool := binaryWord b n ++ qBits ++ List.ofFn α
  have hpos : pref.length + k ≤ m := by
    simp only [pref, List.length_append, length_binaryWord hn, hq_len, List.length_ofFn, k]
    linarith [hb ▸ Nat.mul_div_le m (1 + 3 * W)]
  choose masks hmasks using fun i : Fin k => polyHashMod_eq_xorMask (n := n) (List.ofFn α) i
  refine ⟨(hashLookupLang A W).slice m ∘ substitute (embedHashSub (m := m) pref), masks, ?_,
    hsub _ _⟩
  intro x v hxv
  let hvec := polyHashMod (BinaryField.modulusBits k) (List.ofFn α) (List.ofFn x)
  have hofFn : List.ofFn (fun i : Fin k => xorMask (masks i) x) = hvec :=
    List.ext_getElem (by simp [hvec, BinaryField.length_modulusBits hk0, length_polyHashMod])
      fun i hi hi' => by
        rw [List.getElem_ofFn, ← hmasks ⟨i, by simpa using hi⟩ x, List.getD_eq_getElem _ _ hi']
  dsimp only
  rw [Function.comp_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
  change hashLookupPred A W _ = true ↔ v = true
  rw [hashLookupPred_embedHashSub_eq hb hn hq_eq hq_len α hpos, hofFn]
  cases hfind : (A n).find? fun e =>
      decide (polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec) with
  | none => exact absurd (List.find?_eq_none.mp hfind _ hxv) (by simp [hvec])
  | some e =>
    have he := List.mem_of_find?_eq_some hfind
    have hx' := ofFn_ofList (hvalid.1 e he)
    simp [hvalid.consistent (by
      rwa [← hα_inj (ofList n e.1) (List.mem_toFinset.mpr (List.mem_map_of_mem he)) x
        (ofList_ofFn x ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hxv))
        (hx'.symm ▸ of_decide_eq_true (by simpa using List.find?_some hfind)), hx']) hxv]

/-- Surjectivity of `n ↦ Nat.log 2 (n ^ D)` on all sufficiently large `m`: for `D ≥ 1` and
`m ≥ Nat.log 2 ((2 * D) ^ D) + 1`, there exists `n > 2 * D` with `Nat.log 2 (n ^ D) = m`. -/
private theorem exists_nat_log_pow_eq {D : ℕ} (hD : 1 ≤ D) {m : ℕ}
    (hm : Nat.log 2 ((2 * D) ^ D) + 1 ≤ m) :
    ∃ n : ℕ, 2 * D < n ∧ Nat.log 2 (n ^ D) = m := by
  classical
  have hex : ∃ n : ℕ, 2 ^ m ≤ n ^ D := ⟨2 ^ m, Nat.le_self_pow (by omega) _⟩
  let n := Nat.find hex
  have hn_gt : 2 * D < n := by_contra fun hle =>
    ((Nat.lt_pow_succ_log_self one_lt_two ((2 * D) ^ D)).trans_le
      (Nat.pow_le_pow_right (by decide) hm)).not_ge <|
      (Nat.find_spec hex).trans (Nat.pow_le_pow_left (not_lt.mp hle) D)
  have hstep : n ^ D < 2 * (n - 1) ^ D := by
    have hn0 : (0 : ℝ) < n := by cast_linarith [hn_gt]
    have hbern := one_add_mul_sub_le_pow (a := ((n - 1 : ℕ) : ℝ) / n)
      (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)) D
    rw [div_pow, le_div_iff₀ (pow_pos hn0 D), show ((n - 1 : ℕ) : ℝ) / n - 1 = -(1 / (n : ℝ)) by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hn0.ne', sub_sub_cancel_left],
      mul_neg, mul_one_div] at hbern
    exact_mod_cast (by
      nlinarith [pow_pos hn0 D,
        (div_lt_iff₀ hn0).mpr (by cast_linarith [hn_gt] : (D : ℝ) < 1 / 2 * n)] :
      (n : ℝ) ^ D < 2 * ((n - 1 : ℕ) : ℝ) ^ D)
  exact ⟨n, hn_gt, Nat.log_eq_of_pow_le_of_lt_pow (Nat.find_spec hex) <| pow_succ' 2 m ▸
    hstep.trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_not_ge (Nat.find_min hex (by omega))) two_pos)⟩

/-- Polynomial-time truth-table obstruction generator for `L ∈ E encBits`: on input `1 ^ n`,
enumerates all `2 ^ m` strings of length `m = min n (Nat.log 2 (n ^ D))` and pads each with zeros
to length `n`, pairing it with `indicator L z`. -/
private noncomputable def truthTableObstruction (L : Language Bool) (D n : ℕ) :
    List (List Bool × Bool) :=
  let m := min n (Nat.log 2 (n ^ D))
  (enumList m).map fun z => (z ++ List.replicate (n - m) false, indicator L (z.take m))

private theorem isValid_truthTableObstruction (L : Language Bool) (D n : ℕ) :
    IsValidObstructionTable n (truthTableObstruction L D n) :=
  ⟨List.forall_mem_map.mpr fun z hz => by
      simp [length_of_mem_enumList hz, Nat.add_sub_of_le (min_le_left _ _)],
   by simpa only [truthTableObstruction, List.map_map, Function.comp_def] using
     (nodup_enumList _).map fun _ _ h => List.append_inj_left' h rfl⟩

private theorem computableInPolyTime_truthTableObstruction {L : Language Bool}
    (hL : L ∈ E encBits) (D : ℕ) :
    ComputableInPolyTime (truthTableObstruction L D) encUnary encObstruction := by
  obtain ⟨_, hc⟩ := mem_E_iff.mp hL
  obtain ⟨_, _, _, _, htakeO⟩ := (show ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take (min p.1 (Nat.log 2 (p.1 ^ D))))
      (encProd encUnary encBits) encBits from by polytime).exists_computableInO
  refine ComputableInPolyTime.mapWith ((show ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2 ++ List.replicate (p.1 - min p.1 (Nat.log 2 (p.1 ^ D))) false)
      (encProd encUnary encBits) encBits from by polytime).prod
    ((ComputableInOWithOutput.comp' (computableInO_indicator_of_mem_DTIME hc)
      htakeO).computableInPolyTime ?_ ?_))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.bitsEnumList_of_polyBounded (by polytime) (by growth_poly)) <;>
    · simp only [encBits_apply]
      growth_poly [List.length_take_le]

private theorem not_agrees_truthTable {size : ∀ {k}, BooleanFunction k → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    {L : Language Bool} {D n k : ℕ} {δ : ℝ} (hlog_le : Nat.log 2 (n ^ D) ≤ n)
    (hpoly : ((n ^ k + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (δ * (Nat.log 2 (n ^ D) : ℝ)))
    (hhard : (2 : ℝ) ^ (δ * (Nat.log 2 (n ^ D) : ℝ)) < size (L.slice (Nat.log 2 (n ^ D))))
    (f : BooleanFunction n) (hf : size f ≤ n ^ k)
    (hag : AgreesWithTable f (truthTableObstruction L D n)) : False := by
  have hslice : L.slice (Nat.log 2 (n ^ D)) = f ∘ substitute (embedHashSub (m := n) []) :=
    funext fun u => by
    have hmem : (List.ofFn (substitute (embedHashSub (m := n) []) u), indicator L (List.ofFn u)) ∈
        truthTableObstruction L D n :=
      List.mem_map.mpr ⟨List.ofFn u, mem_enumList.mpr (by simp [Nat.min_eq_right hlog_le]),
        Prod.ext (by simpa [Nat.min_eq_right hlog_le] using
            (list_ofFn_embedHashSub (m := n) [] (by simp [hlog_le]) u).symm)
          (congrArg (indicator L) (List.take_of_length_le (by simp [Nat.min_eq_right hlog_le])))⟩
    rw [Function.comp_apply, hag _ _ hmem, Bool.eq_iff_iff, Language.slice_eq_true_iff]
    exact (indicator_eq_iff (A := (L : Set (List Bool)))).mp rfl (List.ofFn u)
  cast_linarith [hslice ▸ hsub (embedHashSub (m := n) []) f, hf, hpoly, hhard]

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
  have hAlen : (A n).length ≤ 2 ^ ((d + 1) * b) :=
    ((SizedListEncoding.length_le (encA := encProd encBits encBool)
      (encL := encObstruction) (A n)).trans (by simpa using hcd n)).trans <|
      (Nat.mul_le_mul ((le_max_left c 2).trans (hn.trans hlt_n.le))
        (Nat.pow_le_pow_left hlt_n d)).trans_eq
        (by rw [← pow_mul, ← pow_add, mul_comm b d, add_comm, ← Nat.succ_mul])
  refine ((Nat.mul_le_mul (Nat.mul_le_mul_left n hAlen) hAlen).trans_lt
    (by gcongr :
      n * 2 ^ ((d + 1) * b) * 2 ^ ((d + 1) * b) <
        2 ^ b * 2 ^ ((d + 1) * b) * 2 ^ ((d + 1) * b))).trans_le ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem lt_size_hashLookup_slice {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    {A : ℕ → List (List Bool × Bool)} {W n m k : ℕ} {ε : ℝ} (hε : 0 < ε) (hW : 0 < W)
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    (hb : Nat.log 2 n + 1 = m / (1 + 3 * W)) (hm : m ≤ (1 + 3 * W) * k)
    (h2k : (2 : ℝ) ^ k ≤ 4 * (n : ℝ)) (hvalid : IsValidObstructionTable n (A n))
    (hobs : ∀ f : BooleanFunction n, size f ≤ S n → ¬ AgreesWithTable f (A n))
    (hcard : n * (A n).length * (A n).length < 2 ^ (W * (Nat.log 2 n + 1)))
    (hst : ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
      (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
      (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) → size g ≤ val + 2 →
      size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    (2 : ℝ) ^ ((ε / (2 * ((1 + 3 * W : ℕ) : ℝ))) * (m : ℝ)) <
      size ((hashLookupLang A W).slice m) := by
  by_contra hle
  obtain ⟨g, masks, hag, hsg⟩ := exists_agrees_compressed hsub hW hb (Nat.succ_pos _)
    (Nat.lt_pow_succ_log_self one_lt_two n) hvalid hcard
  have h1 : (0 : ℝ) < (1 + 3 * W : ℕ) := by positivity
  have h2 : (0 : ℝ) < 4 * (n : ℝ) := lt_of_lt_of_le (by positivity) h2k
  have hrpow :
      (2 : ℝ) ^ ((ε / (2 * ((1 + 3 * W : ℕ) : ℝ))) * (m : ℝ)) ≤ (4 * (n : ℝ)) ^ (ε / 2) := by
    real_log [show (m : ℝ) ≤ ((1 + 3 * W : ℕ) : ℝ) * (k : ℝ) by exact_mod_cast hm, h2k]
  exact hobs _ (hst g masks _ ((not_lt.mp hle).trans hrpow) hsg) hag

private theorem eventually_le_rpow_of_pos (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ δ :=
  tendsto_atTop.mp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop) C

private theorem eventually_formula_superquad_step {ε : ℝ} (hε : 0 < ε) (W : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
      (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
      (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) → formulaSize g ≤ val + 2 →
      formulaSize (fun x => g (fun i => xorMask (masks i) x)) ≤ ⌊(n : ℝ) ^ (2 + ε)⌋₊ := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_pos ((12 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hdom g masks val hle hfg
  have hn_pos : (0 : ℝ) < n := by positivity
  have hge1 : (1 : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) :=
    Real.one_le_rpow (by cast_linarith [hn2]) (by linarith)
  exact Nat.le_floor <| (by
      exact_mod_cast (formulaSize_comp_le g (fun i => xorMask (masks i)) fun _ =>
        formulaSize_xorMask_le _).trans (Nat.mul_le_mul_right _ hfg) :
      (formulaSize _ : ℝ) ≤ ((val : ℝ) + 2) * (4 * (n : ℝ) ^ 2)).trans <|
    (mul_le_mul_of_nonneg_right
      (by linarith : (val : ℝ) + 2 ≤ 3 * (4 * (n : ℝ)) ^ (ε / 2)) (by positivity)).trans
      (by real_log [hdom])

private theorem eventually_circuit_superlin_step {ε : ℝ} (hε : 0 < ε) {W : ℕ} (hW : 0 < W) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
      (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
      (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) →
      complexity interpretation (single g) ≤ val + 2 →
      complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
        ⌊(n : ℝ) ^ (1 + ε)⌋₊ := by
  filter_upwards [eventually_ge_atTop 2,
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 0 1 1 (by positivity : (0 : ℝ) < 10 * W) hε,
    eventually_le_rpow_of_pos ((4 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hlog hpow g masks val hle hcg
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlin : ((W * (Nat.log 2 n + 1)) * (4 * n + 1) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) :=
    (by cast_nlinarith [hn2,
        show (10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ ε by simpa using hlog,
        show (0 : ℝ) ≤ (W : ℝ) * ((Nat.log 2 n : ℝ) + 1) by positivity] :
      ((W * (Nat.log 2 n + 1)) * (4 * n + 1) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε * (n : ℝ)).trans
      (by real_log)
  have hrest : (val : ℝ) + 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) :=
    (by cast_nlinarith [hn2, hle,
        Real.one_le_rpow (by cast_linarith [hn2] : (1 : ℝ) ≤ 4 * n)
          (by linarith : (0 : ℝ) ≤ ε / 2)] :
      (val : ℝ) + 2 ≤ 2 * ((4 * (n : ℝ)) ^ (ε / 2) * (n : ℝ))).trans (by real_log [hpow])
  exact Nat.le_floor (by
    cast_linarith [(complexity_comp_xorMasks_le g masks).trans (Nat.add_le_add_left hcg _),
      hlin, hrest])

private theorem E_hard_io_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hio : ∃ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
        (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
        (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) → size g ≤ val + 2 →
        size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and (hbud.and (hstep hW)))
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity),
    Filter.frequently_atTop.mpr fun M => ?_⟩
  obtain ⟨n, hn_ge, hvalid, hobs⟩ := Filter.frequently_atTop.mp hio (max N₀ (2 ^ M))
  obtain ⟨hn2, hcard, hst⟩ := hN₀ n (le_trans (le_max_left _ _) hn_ge)
  exact ⟨(1 + 3 * W) * (Nat.log 2 n + 1),
    ((Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (le_trans (le_max_right _ _) hn_ge)).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))),
    lt_size_hashLookup_slice hε hW hsub (Nat.mul_div_cancel_left _ (by omega)).symm le_rfl
      (by cast_linarith
        [pow_succ' 2 (Nat.log 2 n) ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))])
      hvalid hobs hcard hst⟩

private theorem E_hard_ae_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hae : ∀ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
        (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
        (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) → size g ≤ val + 2 →
        size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hae.and (hbud.and (hstep hW)))
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity),
    Filter.eventually_atTop.mpr ⟨(1 + 3 * W) * (N₀ + 2), fun m hm => ?_⟩⟩
  set b := m / (1 + 3 * W)
  have hb_ge : N₀ + 2 ≤ b :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (mul_comm (1 + 3 * W) (N₀ + 2) ▸ hm)
  obtain ⟨⟨hvalid, hobs⟩, hcard, hst⟩ :=
    hN₀ (2 ^ (b - 1)) ((by omega : N₀ ≤ b - 1).trans Nat.lt_two_pow_self.le)
  exact lt_size_hashLookup_slice hε hW hsub
    ((Nat.log_pow one_lt_two (b - 1)).symm ▸ Nat.sub_add_cancel (by omega : 1 ≤ b))
    (Nat.lt_mul_div_succ m (by omega)).le
    (by exact_mod_cast ((show b + 1 = (b - 1) + 2 by omega) ▸
      (pow_add 2 (b - 1) 2).trans (mul_comm _ 4) : 2 ^ (b + 1) = 4 * 2 ^ (b - 1)).le)
    hvalid hobs hcard hst

private theorem exists_truthTable_params {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, Nat.log 2 (n ^ D) ≤ n ∧
      ((n ^ k + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (δ * (Nat.log 2 (n ^ D) : ℝ)) := by
  let D := max 1 ⌈((k + 1 : ℕ) : ℝ) / δ⌉₊
  refine ⟨D, le_max_left _ _, ?_⟩
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow 1 D one_lt_two,
    eventually_ge_atTop (max 2 (⌈(3 : ℝ) * (2 : ℝ) ^ δ⌉₊ + 1))] with n hlog hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast ((le_max_left _ _).trans hn : 2 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  exact ⟨(Nat.log_mono_right
      ((Nat.pow_le_pow_left n.le_succ D).trans (by simpa using hlog))).trans_eq
      (Nat.log_pow one_lt_two n),
    (by cast_linarith [one_le_pow₀ hn1.le (n := k)] :
      ((n ^ k + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ k).trans_lt
      (by real_log [show ((k + 1 : ℕ) : ℝ) ≤ δ * (D : ℝ) from
          ((div_le_iff₀ hδ).mp
            ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))).trans_eq (mul_comm _ _),
        (show (3 : ℝ) * (2 : ℝ) ^ δ < n by
          cast_linarith [Nat.le_ceil ((3 : ℝ) * (2 : ℝ) ^ δ), (le_max_right _ _).trans hn]),
        (show (n : ℝ) ^ D < (2 : ℝ) ^ (Nat.log 2 (n ^ D) + 1) by
          exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (n ^ D))])⟩

private theorem forall_poly_obstruction_io_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∃ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hpar⟩ := exists_truthTable_params hδ k
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hpar
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D,
    Filter.frequently_atTop.mpr fun M => ?_⟩
  obtain ⟨m, hm_ge, hm_hard⟩ := Filter.frequently_atTop.mp hhard
    (max (Nat.log 2 ((2 * D) ^ D) + 1) (Nat.log 2 ((max M N₀) ^ D) + 1))
  obtain ⟨n, _, hlog_eq⟩ := exists_nat_log_pow_eq hD1 (le_trans (le_max_left _ _) hm_ge)
  have hn_ge : max M N₀ ≤ n := by_contra fun hlt => (le_trans (le_max_right _ _) hm_ge).not_gt <|
    hlog_eq ▸ Nat.lt_succ_of_le (Nat.log_mono_right (Nat.pow_le_pow_left (le_of_not_ge hlt) D))
  obtain ⟨hlog_le_n, hpoly_lt⟩ := hN₀ n (le_trans (le_max_right _ _) hn_ge)
  exact ⟨n, le_trans (le_max_left _ _) hn_ge, isValid_truthTableObstruction L D n,
    not_agrees_truthTable hsub hlog_le_n hpoly_lt (hlog_eq.symm ▸ hm_hard)⟩

private theorem forall_poly_obstruction_ae_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∀ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hpar⟩ := exists_truthTable_params hδ k
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hhard
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ M₀), hpar] with n hnM ⟨hlog_le_n, hpoly_lt⟩
  exact ⟨isValid_truthTableObstruction L D n, not_agrees_truthTable hsub hlog_le_n hpoly_lt <|
    hM₀ (Nat.log 2 (n ^ D)) <| (Nat.le_log_iff_pow_le one_lt_two
      (Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos (by decide)) hnM)).ne').mpr
      (hnM.trans (Nat.le_self_pow (by omega) n))⟩

private theorem sharp_threshold_equivs {P : (ℕ → ℕ) → Prop} {Hard : Prop} {d : ℝ} {k : ℕ}
    (hd : d + 1 = (k : ℝ))
    (hmono : ∀ {S₁ S₂ : ℕ → ℕ}, (∀ n, S₁ n ≤ S₂ n) → P S₂ → P S₁)
    (h_to : ∀ {ε : ℝ}, 0 < ε → P (fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) → Hard)
    (h_from : Hard → ∀ j : ℕ, P fun n => n ^ j) :
    ((∃ ε : ℝ, 0 < ε ∧ P fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) ↔ ∀ j : ℕ, P fun n => n ^ j) ∧
    ((∀ j : ℕ, P fun n => n ^ j) ↔ Hard) := by
  have hpoly_to_eps (hall : ∀ j : ℕ, P fun n => n ^ j) : P fun n => ⌊(n : ℝ) ^ (d + 1)⌋₊ :=
    hmono (fun n => (show ⌊(n : ℝ) ^ (d + 1)⌋₊ = n ^ k by
      rw [hd, Real.rpow_natCast]
      exact_mod_cast Nat.floor_natCast (n ^ k)).le) (hall k)
  exact ⟨⟨fun ⟨_, hε, hobs⟩ => h_from (h_to hε hobs), fun hall => ⟨1, one_pos, hpoly_to_eps hall⟩⟩,
    ⟨fun hall => h_to one_pos (hpoly_to_eps hall), h_from⟩⟩

private theorem sharp_threshold_all {size : ∀ {k}, BooleanFunction k → ℕ} {d : ℝ} {k : ℕ}
    (hd : d + 1 = (k : ℝ))
    (hsub : ∀ {m k : ℕ} (ρ : Fin m → Fin k ⊕ Bool) (f : BooleanFunction m),
      size (f ∘ substitute ρ) ≤ size f + 2)
    (hstep : ∀ {ε : ℝ}, 0 < ε → ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
        (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool) (val : ℕ),
        (val : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) → size g ≤ val + 2 →
        size (fun x => g (fun i => xorMask (masks i) x)) ≤ ⌊(n : ℝ) ^ (d + ε)⌋₊) :
    let Obs (n S : ℕ) (T : List (List Bool × Bool)) :=
      IsValidObstructionTable n T ∧ ∀ f : BooleanFunction n, size f ≤ S → ¬ AgreesWithTable f T
    let IO (S : ℕ → ℕ) :=
      ∃ A, ComputableInPolyTime A encUnary encObstruction ∧ ∃ᶠ n in atTop, Obs n (S n) (A n)
    let AE (S : ℕ → ℕ) :=
      ∃ A, ComputableInPolyTime A encUnary encObstruction ∧ ∀ᶠ n in atTop, Obs n (S n) (A n)
    (((∃ ε : ℝ, 0 < ε ∧ IO fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) ↔ ∀ j : ℕ, IO fun n => n ^ j) ∧
      ((∀ j : ℕ, IO fun n => n ^ j) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m))) ∧
    (((∃ ε : ℝ, 0 < ε ∧ AE fun n => ⌊(n : ℝ) ^ (d + ε)⌋₊) ↔ ∀ j : ℕ, AE fun n => n ^ j) ∧
      ((∀ j : ℕ, AE fun n => n ^ j) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m))) := by
  intro Obs IO AE
  exact ⟨sharp_threshold_equivs (P := IO) hd
      (fun hle ⟨A, hA, hio⟩ =>
        ⟨A, hA, hio.mono fun n ⟨h1, h2⟩ => ⟨h1, fun f hf => h2 f (hf.trans (hle n))⟩⟩)
      (fun hε ⟨_, hA, hio⟩ => E_hard_io_of_obstruction hε hsub hA hio (hstep hε))
      (forall_poly_obstruction_io_of_E_hard hsub),
    sharp_threshold_equivs (P := AE) hd
      (fun hle ⟨A, hA, hae⟩ =>
        ⟨A, hA, hae.mono fun n ⟨h1, h2⟩ => ⟨h1, fun f hf => h2 f (hf.trans (hle n))⟩⟩)
      (fun hε ⟨_, hA, hae⟩ => E_hard_ae_of_obstruction hε hsub hA hae (hstep hε))
      (forall_poly_obstruction_ae_of_E_hard hsub)⟩

private theorem formula_equivs :
    (((∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
        ∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k) ∧
      ((∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m))) ∧
    (((∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
        ∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k) ∧
      ((∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m))) :=
  sharp_threshold_all (size := formulaSize) (d := 2) (k := 3) (by norm_num)
    (fun ρ f => (formulaSize_substitute_le ρ f).trans (by omega))
    (fun hε _ _ => eventually_formula_superquad_step hε _)

private theorem circuit_equivs :
    (((∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
        ∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k) ∧
      ((∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
          (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)))) ∧
    (((∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
        ∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k) ∧
      ((∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k) ↔
        ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
          (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)))) :=
  sharp_threshold_all (size := fun f => complexity interpretation (single f)) (d := 1) (k := 2)
    (by norm_num) complexity_substitute_le (fun hε _ hW => eventually_circuit_superlin_step hε hW)

/-- **Formula sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionIO_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k :=
  formula_equivs.1.1

/-- **Formula sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) :=
  formula_equivs.1.2

/-- **Formula sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionAE_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k :=
  formula_equivs.2.1

/-- **Formula sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ i.o.-Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) :=
  formula_equivs.2.2

/-- **Circuit sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean circuits
exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionIO_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k :=
  circuit_equivs.1.1

/-- **Circuit sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) :=
  circuit_equivs.1.2

/-- **Circuit sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean
circuits exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionAE_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k :=
  circuit_equivs.2.1

/-- **Circuit sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ i.o.-SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) :=
  circuit_equivs.2.2

end Cslib.Complexity
