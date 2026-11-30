/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.LinearStrongExtractor
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit `𝔽₂`-Linear Strong Seeded Extractor via Polynomial Weak Designs and Trinomial Fields

Constructs an unconditional, closed-form `𝔽₂`-linear strong seeded extractor by combining:

1. **Polynomial weak designs (`polyWeakDesign`)**: for a prime `p ≥ t` and degree `D ≥ 1` with
   `m ≤ p ^ D`, mapping each index to the graph of its base-`p` degree-`< D` polynomial over
   `ZMod p` restricted to `Fin t` produces a closed-form `WeakDesign (p * p) t m (2 ^ (D - 1))`.
2. **Trinomial-field Reed–Solomon + Hadamard code (`trinomialRSHadamardCode`)**: concatenating
   Reed–Solomon evaluation over `Cslib.TrinomialField s` with the binary Hadamard code yields an
   `𝔽₂`-linear list-decodable binary code together with an equivalent carryless-multiplication
   word evaluator (`trinomialRSHadamardCodeFast`).
3. **Trevisan instantiation (`trevisanTrinomialExt`)**: combining `polyWeakDesign` and
   `trinomialRSHadamardCode` produces an explicit `IsLinearStrongExtractor`.

## Main definitions

- `Cslib.AffineDisperser.Li.polyEvalNat`, `polyWeakDesign`:
  closed-form polynomial weak design over `ZMod p`.
- `Cslib.AffineDisperser.Li.trinomialRSHadamardCode`,
  `trinomialRSHadamardCodeFast`: trinomial-field RS–Hadamard code and bitwise evaluator.
- `Cslib.AffineDisperser.Li.trevisanTrinomialExt`,
  `trevisanTrinomialExtFast`: explicit `𝔽₂`-linear strong seeded extractor.

## Main results

- `Cslib.AffineDisperser.Li.trinomialRSHadamardCodeFast_eq`:
  exact equivalence between the algebraic code and bitwise evaluator.
- `isLinearStrongExtractor_trevisanTrinomial`: strong extraction and `𝔽₂`-linearity of
  `trevisanTrinomialExt`.
-/

public section

namespace Cslib.AffineDisperser.Li

open Cslib Cslib.BitString Cslib.Code Cslib.Probability Cslib.Probability.PMF
open Cslib.AffineDisperser.Li
open scoped BigOperators Finset

/-! ### 1. Closed-form polynomial weak design (`polyWeakDesign`) -/

section PolyWeakDesign

/-- Evaluate the base-`p` degree-`< D` polynomial of `i : ℕ` at `x : ℕ`, reduced modulo `p`. -/
@[expose] def polyEvalNat (p D i x : ℕ) : ℕ :=
  ((Finset.range D).sum fun r => ((i / p ^ r) % p) * x ^ r) % p

private theorem nat_eq_of_baseP_digits_eq {p : ℕ} (hp : 1 < p) :
    ∀ {D a b : ℕ}, a < p ^ D → b < p ^ D →
      (∀ r < D, (a / p ^ r) % p = (b / p ^ r) % p) → a = b
  | 0, a, b, ha, hb, _ => by simp only [pow_zero] at ha hb; omega
  | D + 1, a, b, ha, hb, hdig => by
      have hp0 : 0 < p := by omega
      have h0 : a % p = b % p := by simpa using hdig 0 (Nat.succ_pos D)
      have hqa : a / p < p ^ D := by
        rw [Nat.div_lt_iff_lt_mul hp0]; simpa [pow_succ] using ha
      have hqb : b / p < p ^ D := by
        rw [Nat.div_lt_iff_lt_mul hp0]; simpa [pow_succ] using hb
      have hq : a / p = b / p :=
        nat_eq_of_baseP_digits_eq hp hqa hqb fun r hr => by
          have h := hdig (r + 1) (Nat.succ_lt_succ hr)
          simpa [Nat.div_div_eq_div_mul, pow_succ', mul_comm] using h
      have ha' := Nat.div_add_mod a p
      have hb' := Nat.div_add_mod b p
      rw [← ha', ← hb', hq, h0]

/-- The `i`-th block of the polynomial weak design inside `Fin (p * p)`: the graph
`{(x, polyEvalNat p D i x) : x < t}` encoded as `x * p + y`. -/
@[expose] def polyBlock (p D t m : ℕ) (hp : 0 < p) (ht : t ≤ p) (i : Fin m) :
    Finset (Fin (p * p)) :=
  Finset.univ.image fun x : Fin t =>
    ⟨x.val * p + polyEvalNat p D i.val x.val, by
      have hlt : polyEvalNat p D i.val x.val < p := Nat.mod_lt _ hp
      have hx : x.val + 1 ≤ p := lt_of_lt_of_le x.isLt ht
      nlinarith⟩

private theorem card_polyBlock (p D t m : ℕ) (hp : 0 < p) (ht : t ≤ p) (i : Fin m) :
    #(polyBlock p D t m hp ht i) = t := by
  unfold polyBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro x₁ x₂ h
    have hval : x₁.val * p + polyEvalNat p D i.val x₁.val =
        x₂.val * p + polyEvalNat p D i.val x₂.val :=
      congrArg Fin.val h
    have hm1 : polyEvalNat p D i.val x₁.val < p := Nat.mod_lt _ hp
    have hm2 : polyEvalNat p D i.val x₂.val < p := Nat.mod_lt _ hp
    have hx : x₁.val = x₂.val := by
      have h1 : (x₁.val * p + polyEvalNat p D i.val x₁.val) / p = x₁.val := by
        rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hm1, add_zero]
      have h2 : (x₂.val * p + polyEvalNat p D i.val x₂.val) / p = x₂.val := by
        rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hm2, add_zero]
      rw [← h1, hval, h2]
    exact Fin.ext hx

private theorem card_polyBlock_inter_le {p D t m : ℕ} [Fact p.Prime]
    (hD : 1 ≤ D) (ht : t ≤ p) (hm : m ≤ p ^ D) {i j : Fin m} (hij : i ≠ j) :
    #(polyBlock p D t m (Fact.out : p.Prime).pos ht i ∩
      polyBlock p D t m (Fact.out : p.Prime).pos ht j) ≤ D - 1 := by
  classical
  have hp : p.Prime := Fact.out
  let P (k : ℕ) : Polynomial (ZMod p) :=
    ∑ r ∈ Finset.range D, Polynomial.C (((k / p ^ r) % p : ℕ) : ZMod p) * Polynomial.X ^ r
  have hP_eval (k x : ℕ) : (P k).eval (x : ZMod p) = ((polyEvalNat p D k x : ℕ) : ZMod p) := by
    simp only [P, polyEvalNat]
    rw [ZMod.natCast_mod]
    change Polynomial.evalRingHom (x : ZMod p) _ = _
    rw [map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hP_coeff (k r : ℕ) :
      (P k).coeff r = if r < D then (((k / p ^ r) % p : ℕ) : ZMod p) else 0 := by
    change Polynomial.lcoeff (ZMod p) r (P k) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r < D
    · rw [ite_eq_left hr, Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; rw [ite_eq_right (Ne.symm hsr)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : r ≠ s := fun h => hr (h ▸ Finset.mem_range.mp hs)
      rw [ite_eq_right hne]
  have hP_ne : P i.val - P j.val ≠ 0 := by
    intro h0
    have heq : P i.val = P j.val := sub_eq_zero.mp h0
    apply hij
    apply Fin.ext
    refine nat_eq_of_baseP_digits_eq hp.one_lt (lt_of_lt_of_le i.isLt hm) (lt_of_lt_of_le j.isLt hm)
      fun r hr => ?_
    have hc := congrArg (fun Q => Q.coeff r) heq
    rw [hP_coeff i.val r, hP_coeff j.val r, ite_eq_left hr, ite_eq_left hr] at hc
    have hlt1 : (i.val / p ^ r) % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : (j.val / p ^ r) % p < p := Nat.mod_lt _ hp.pos
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  have hP_deg : (P i.val - P j.val).natDegree ≤ D - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
    have hnot : ¬ r < D := by omega
    rw [Polynomial.coeff_sub, hP_coeff i.val r, hP_coeff j.val r, ite_eq_right hnot,
      ite_eq_right hnot, sub_self]
  -- Map each intersection point `z = x * p + y` injectively into roots of `P i - P j`.
  have hpolyBlock_div : ∀ (k : Fin m) (z : Fin (p * p)) (x : Fin t),
      z = ⟨x.val * p + polyEvalNat p D k.val x.val, by
        have hlt : polyEvalNat p D k.val x.val < p := Nat.mod_lt _ hp.pos
        have hx : x.val + 1 ≤ p := lt_of_lt_of_le x.isLt ht
        nlinarith⟩ →
      z.val / p = x.val ∧ z.val % p = polyEvalNat p D k.val x.val := by
    intro k z x hzx
    have hval : z.val = x.val * p + polyEvalNat p D k.val x.val := congrArg Fin.val hzx
    have hlt : polyEvalNat p D k.val x.val < p := Nat.mod_lt _ hp.pos
    exact ⟨by rw [hval, mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero],
      by rw [hval, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩
  let proj : Fin (p * p) → ZMod p := fun z => ((z.val / p : ℕ) : ZMod p)
  have hmem_roots : ∀ z ∈ polyBlock p D t m hp.pos ht i ∩ polyBlock p D t m hp.pos ht j,
      proj z ∈ (P i.val - P j.val).roots.toFinset := by
    intro z hz
    rw [Finset.mem_inter] at hz
    obtain ⟨xi, -, hxi⟩ := Finset.mem_image.mp hz.1
    obtain ⟨xj, -, hxj⟩ := Finset.mem_image.mp hz.2
    obtain ⟨hdiv_i, hmod_i⟩ := hpolyBlock_div i z xi hxi.symm
    obtain ⟨hdiv_j, hmod_j⟩ := hpolyBlock_div j z xj hxj.symm
    have hxij : xi.val = xj.val := hdiv_i.symm.trans hdiv_j
    have hev : polyEvalNat p D i.val xi.val = polyEvalNat p D j.val xi.val := by
      rw [← hmod_i, hmod_j, hxij]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
      Polynomial.eval_sub]
    dsimp only [proj]
    rw [hdiv_i, hP_eval, hP_eval, hev, sub_self]
  have hinj : Set.InjOn proj
      ((polyBlock p D t m hp.pos ht i ∩ polyBlock p D t m hp.pos ht j : Finset _) : Set _) := by
    intro z₁ hz₁ z₂ hz₂ hproj
    obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz₁)).1
    obtain ⟨x₂, -, hx₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz₂)).1
    obtain ⟨hdiv1, _⟩ := hpolyBlock_div i z₁ x₁ hx₁.symm
    obtain ⟨hdiv2, _⟩ := hpolyBlock_div i z₂ x₂ hx₂.symm
    have hx_eq : x₁.val = x₂.val := by
      have hv := congrArg ZMod.val hproj
      dsimp only [proj] at hv
      rw [hdiv1, hdiv2, ZMod.val_natCast_of_lt (lt_of_lt_of_le x₁.isLt ht),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le x₂.isLt ht)] at hv
      exact hv
    rw [← hx₁, ← hx₂]
    exact Fin.ext (by dsimp only; rw [hx_eq])
  calc #(polyBlock p D t m hp.pos ht i ∩ polyBlock p D t m hp.pos ht j)
      = #((polyBlock p D t m hp.pos ht i ∩ polyBlock p D t m hp.pos ht j).image proj) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(P i.val - P j.val).roots.toFinset :=
        Finset.card_le_card fun a ha => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
          exact hmem_roots z hz
    _ ≤ (P i.val - P j.val).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P i.val - P j.val).natDegree := Polynomial.card_roots' _
    _ ≤ D - 1 := hP_deg

/-- **Closed-form polynomial weak design**: for any prime `p ≥ t` and `D ≥ 1` with `m ≤ p ^ D`,
`polyBlock p D t m` is a `WeakDesign (p * p) t m (2 ^ (D - 1))`. -/
def polyWeakDesign (p D t m : ℕ) [Fact p.Prime]
    (hD : 1 ≤ D) (ht : t ≤ p) (hm : m ≤ p ^ D) :
    WeakDesign (p * p) t m ((2 : ℝ) ^ (D - 1)) where
  block := polyBlock p D t m (Fact.out : p.Prime).pos ht
  card_block := card_polyBlock p D t m (Fact.out : p.Prime).pos ht
  sum_two_pow_inter_le i := by
    have hterm : ∀ j : Fin i,
        (2 : ℝ) ^ #(polyBlock p D t m (Fact.out : p.Prime).pos ht i ∩
          polyBlock p D t m (Fact.out : p.Prime).pos ht (Fin.castLE i.isLt.le j)) ≤
        (2 : ℝ) ^ (D - 1) := by
      intro j
      have hne : i ≠ Fin.castLE i.isLt.le j := fun h => by
        have hv : i.val = j.val := congrArg Fin.val h
        omega
      have hc := card_polyBlock_inter_le hD ht hm hne
      exact pow_le_pow_right₀ one_le_two hc
    calc ∑ j : Fin i, (2 : ℝ) ^ #(polyBlock p D t m (Fact.out : p.Prime).pos ht i ∩
            polyBlock p D t m (Fact.out : p.Prime).pos ht (Fin.castLE i.isLt.le j))
        ≤ ∑ _j : Fin i, (2 : ℝ) ^ (D - 1) := Finset.sum_le_sum fun j _ => hterm j
      _ = (i.val : ℝ) * (2 : ℝ) ^ (D - 1) := by simp
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (D - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
      _ = (2 : ℝ) ^ (D - 1) * (m : ℝ) := mul_comm _ _

/-- The `i`-th block of `polyWeakDesign` is `polyBlock`. -/
theorem polyWeakDesign_block (p D t m : ℕ) [Fact p.Prime]
    (hD : 1 ≤ D) (ht : t ≤ p) (hm : m ≤ p ^ D) :
    (polyWeakDesign p D t m hD ht hm).block =
      polyBlock p D t m (Fact.out : p.Prime).pos ht := by
  rfl

end PolyWeakDesign

/-! ### 2. Trinomial-field concatenated Reed–Solomon + Hadamard code -/

section TrinomialRSHadamard

/-- Number of `(2 * 3 ^ s)`-bit chunks needed to cover an `n`-bit message. -/
abbrev triDeg (n s : ℕ) : ℕ := rsDeg n (2 * 3 ^ s)

theorem triDeg_le (n s : ℕ) : triDeg n s ≤ n :=
  rsDeg_le n (2 * 3 ^ s) (Nat.pos_of_ne_zero (TrinomialField.deg_ne_zero s))

/-- **Explicit `𝔽₂`-linear concatenated Reed–Solomon + Hadamard code over `TrinomialField s`**,
instantiating the generic `rsHadamardCodeOf` layer. -/
noncomputable def trinomialRSHadamardCode (n s : ℕ) :
    BitString n → BitString (2 * 3 ^ s + 2 * 3 ^ s) → Bool :=
  rsHadamardCodeOf (TrinomialField.equivBits s) n

/-! ### 3. Computable carryless-multiplication evaluator for `trinomialRSHadamardCode` -/

/-- Computable `ℕ`-word multiplication in `TrinomialField s` via `clmul` and `reduceTrinomialCode`.
-/
@[expose] def triMulCode (s a b : ℕ) : ℕ :=
  reduceTrinomialCode s (clmul a b)

/-- Computable polynomial evaluation of `rsEvalOf (TrinomialField.equivBits s) n x` on integer
codes in `TrinomialField s`, summing each chunk coefficient times the separately computed power
`a ^ k`. -/
@[expose] def triEvalCodeAux (n s : ℕ) (x : BitString n) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let w := 2 * 3 ^ s
      let c := (BitString.equivFin w fun j =>
        if h : k * w + j.val < n then x ⟨k * w + j.val, h⟩ else false).val
      let acc := triEvalCodeAux n s x a k
      acc ^^^ triMulCode s c (Nat.rec 1 (fun _ prev => triMulCode s prev a) k)

/-- Computable word-level evaluator for `trinomialRSHadamardCode n s`. -/
@[expose] def trinomialRSHadamardCodeFast (n s : ℕ) (x : BitString n)
    (idx : BitString (2 * 3 ^ s + 2 * 3 ^ s)) : Bool :=
  let w := 2 * 3 ^ s
  let val := triEvalCodeAux n s x (BitString.equivFin w (BitString.fstBits idx)).val (triDeg n s)
  Cslib.parityOn {j : Fin w | BitString.sndBits idx j = true} (fun j => val.testBit j.val)

private theorem triPowCode_eq (s : ℕ) (a : TrinomialField s) :
    ∀ k : ℕ, (TrinomialField.equivFin s (a ^ k)).val =
      Nat.rec 1 (fun _ prev => triMulCode s prev (TrinomialField.equivFin s a).val) k
  | 0 => by
      have h1 : (1 : TrinomialField s) = AdjoinRoot.mk (trinomial s) (polyOfCode 1) := by
        have hp1 : polyOfCode 1 = 1 := by
          ext i
          rw [coeff_polyOfCode, Polynomial.coeff_one]
          cases i with
          | zero => decide
          | succ i =>
              have hb : Nat.testBit 1 (i + 1) = false := by
                rw [Nat.testBit_succ]; simp
              rw [hb]; rfl
        rw [hp1, map_one]
      have hlt : 1 < 2 ^ (2 * 3 ^ s) := by
        have hpos : 0 < 2 * 3 ^ s := Nat.pos_of_ne_zero (TrinomialField.deg_ne_zero s)
        exact Nat.one_lt_two_pow hpos.ne'
      rw [pow_zero, h1, TrinomialField.val_equivFin_mk_polyOfCode s hlt]
      rfl
  | k + 1 => by
      rw [pow_succ, TrinomialField.val_equivFin_mul, triPowCode_eq s a k]
      rfl

private theorem triEvalCodeAux_eq (n s : ℕ) (x : BitString n) (a : TrinomialField s) :
    ∀ k (hk : k ≤ triDeg n s),
      (TrinomialField.equivFin s (∑ c : Fin k,
        rsChunkOf (TrinomialField.equivBits s) n x ⟨c.val, lt_of_lt_of_le c.isLt hk⟩ *
        a ^ c.val)).val =
        triEvalCodeAux n s x (TrinomialField.equivFin s a).val k
  | 0, _ => by
      have h0 : (0 : TrinomialField s) = AdjoinRoot.mk (trinomial s) (polyOfCode 0) := by
        simp [polyOfCode_zero]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, triEvalCodeAux]
      rw [h0, TrinomialField.val_equivFin_mk_polyOfCode s (by positivity)]
  | k + 1, hk => by
      rw [Fin.sum_univ_castSucc, TrinomialField.val_equivFin_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [triEvalCodeAux_eq n s x a k (Nat.le_of_succ_le hk), TrinomialField.val_equivFin_mul,
        triPowCode_eq s a k]
      dsimp only [triEvalCodeAux, triMulCode, rsChunkOf, TrinomialField.equivFin]
      simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
        AddEquiv.apply_symm_apply]

/-- Exact equality between `trinomialRSHadamardCodeFast` and `trinomialRSHadamardCode`. -/
theorem trinomialRSHadamardCodeFast_eq (n s : ℕ) (x : BitString n)
    (idx : BitString (2 * 3 ^ s + 2 * 3 ^ s)) :
    trinomialRSHadamardCodeFast n s x idx = trinomialRSHadamardCode n s x idx := by
  let w := 2 * 3 ^ s
  let a : TrinomialField s := (TrinomialField.equivBits s).symm (BitString.fstBits idx)
  have ha : (TrinomialField.equivFin s a).val =
      (BitString.equivFin w (BitString.fstBits idx)).val := by
    simp only [a, TrinomialField.equivFin, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
      AddEquiv.coe_toEquiv, AddEquiv.apply_symm_apply]
    rfl
  have hev : (TrinomialField.equivFin s (rsEvalOf (TrinomialField.equivBits s) n x a)).val =
      triEvalCodeAux n s x (BitString.equivFin w (BitString.fstBits idx)).val (triDeg n s) := by
    rw [← ha, ← triEvalCodeAux_eq n s x a (triDeg n s) le_rfl]
    rfl
  have hbit (j : Fin w) :
      (triEvalCodeAux n s x (BitString.equivFin w (BitString.fstBits idx)).val
        (triDeg n s)).testBit j.val =
        TrinomialField.equivBits s (rsEvalOf (TrinomialField.equivBits s) n x a) j := by
    rw [← hev]
    dsimp only [TrinomialField.equivFin, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe,
      AddEquiv.coe_toEquiv]
    exact BitString.testBit_equivFin
      (TrinomialField.equivBits s (rsEvalOf (TrinomialField.equivBits s) n x a)) j
  dsimp only [trinomialRSHadamardCodeFast, trinomialRSHadamardCode, rsHadamardCodeOf]
  rw [BitString.dotProduct_eq_parityOn]
  congr 1
  funext j
  exact hbit j

end TrinomialRSHadamard

/-! ### 4. Polynomial-design Trevisan `𝔽₂`-linear strong seeded extractor -/

section TrevisanTrinomial

/-- **Explicit closed-form `𝔽₂`-linear strong seeded extractor** combining `polyWeakDesign` and
`trinomialRSHadamardCode` via `trevisanExt`. -/
@[expose] noncomputable def trevisanTrinomialExt (n m s p D : ℕ) [Fact p.Prime]
    (hD : 1 ≤ D) (ht : 2 * 3 ^ s + 2 * 3 ^ s ≤ p) (hm : m ≤ p ^ D)
    (x : BitString n) (z : BitString (p * p)) : BitString m :=
  trevisanExt (polyWeakDesign p D (2 * 3 ^ s + 2 * 3 ^ s) m hD ht hm)
    (trinomialRSHadamardCode n s) x z

/-- Computable fast evaluator for `trevisanTrinomialExt` using `trinomialRSHadamardCodeFast`. -/
@[expose] def trevisanTrinomialExtFast (n m s p D : ℕ) [Fact p.Prime]
    (hD : 1 ≤ D) (ht : 2 * 3 ^ s + 2 * 3 ^ s ≤ p) (hm : m ≤ p ^ D)
    (x : BitString n) (z : BitString (p * p)) : BitString m :=
  trevisanExt (polyWeakDesign p D (2 * 3 ^ s + 2 * 3 ^ s) m hD ht hm)
    (trinomialRSHadamardCodeFast n s) x z

theorem trevisanTrinomialExtFast_eq (n m s p D : ℕ) [Fact p.Prime]
    (hD : 1 ≤ D) (ht : 2 * 3 ^ s + 2 * 3 ^ s ≤ p) (hm : m ≤ p ^ D)
    (x : BitString n) (z : BitString (p * p)) :
    trevisanTrinomialExtFast n m s p D hD ht hm x z =
      trevisanTrinomialExt n m s p D hD ht hm x z := by
  funext i
  exact trinomialRSHadamardCodeFast_eq n s x _

/-- **`trevisanTrinomialExt` is an unconditional explicit `𝔽₂`-linear strong seeded extractor**:
for any prime `p ≥ 4 * 3 ^ s`, `D ≥ 1`, `0 < m ≤ p ^ D`, and `ε > 0` satisfying
`2 * n * m ^ 2 ≤ ε ^ 2 * 2 ^ (2 * 3 ^ s)`, `trevisanTrinomialExt` extracts `m` bits with error
`ε` from any source of min-entropy `k ≥ 2 ^ (D - 1) * m + 3 * log₂ (m / ε) + 2`. -/
theorem isLinearStrongExtractor_trevisanTrinomial {n m s p D : ℕ} [Fact p.Prime]
    (hm_pos : 0 < m) (hD : 1 ≤ D) (ht : 2 * 3 ^ s + 2 * 3 ^ s ≤ p) (hm : m ≤ p ^ D)
    {k ε : ℝ} (hε : 0 < ε)
    (hw_bound : 2 * (n : ℝ) * (m : ℝ) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ (2 * 3 ^ s))
    (hk : (2 : ℝ) ^ (D - 1) * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2 ≤ k) :
    IsLinearStrongExtractor (trevisanTrinomialExt n m s p D hD ht hm) k ε := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  set δ : ℝ := ε / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hparam : (triDeg n s : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ s)) ≤ δ ^ 2 := by
    have hdeg_le : (triDeg n s : ℝ) ≤ n := by exact_mod_cast triDeg_le n s
    calc (triDeg n s : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ s))
        ≤ (n : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ s)) := by gcongr
      _ ≤ (ε / (2 * (m : ℝ))) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hlist : ∀ recv : BitString (2 * 3 ^ s + 2 * 3 ^ s) → Bool,
      (#({x : BitString n |
          (1 / 2 + δ) * (2 : ℝ) ^ (2 * 3 ^ s + 2 * 3 ^ s) ≤
            #{z_i : BitString (2 * 3 ^ s + 2 * 3 ^ s) |
              trinomialRSHadamardCode n s x z_i = recv z_i}} :
        Finset (BitString n)) : ℝ) ≤ 1 / (2 * δ ^ 2) := by
    intro recv
    have hlt := card_filter_rsHadamardCodeOf_agree_mul_lt_one (TrinomialField.deg_ne_zero s)
      (TrinomialField.equivBits s) n hδ_pos.le hparam recv
    exact (le_div_iff₀ (by positivity)).mpr hlt.le
  refine isLinearStrongExtractor_trevisan hm_pos hε (by positivity : (0 : ℝ) ≤ 1 / (2 * δ ^ 2))
    (polyWeakDesign p D (2 * 3 ^ s + 2 * 3 ^ s) m hD ht hm) (trinomialRSHadamardCode n s)
    (rsHadamardCodeOf_add (TrinomialField.equivBits s) n) hlist ?_
  have hratio_pos : 0 < (m : ℝ) / ε := div_pos hmR hε
  have hpow : (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2) ≤
      (2 : ℝ) ^ k :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hk
  have hlog_pow : (2 : ℝ) ^ (3 * Real.logb 2 ((m : ℝ) / ε)) = ((m : ℝ) / ε) ^ 3 := by
    rw [mul_comm (3 : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hratio_pos, Real.rpow_ofNat]
  have hexpand : (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2) =
      4 * ((m : ℝ) / ε) ^ 3 * (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ)) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, hlog_pow, Real.rpow_ofNat]
    ring
  rw [hexpand] at hpow
  have hsimp : 1 / (2 * δ ^ 2) * (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ)) * (2 : ℝ) ^ (-k) =
      (2 * (m : ℝ) ^ 2 / ε ^ 2) * (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ)) / (2 : ℝ) ^ k := by
    simp only [δ, Real.rpow_neg zero_le_two]
    field_simp
  rw [hsimp, div_le_iff₀ (by positivity)]
  have hmul : (ε / (2 * (m : ℝ))) *
      (4 * ((m : ℝ) / ε) ^ 3 * (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ))) =
      2 * (m : ℝ) ^ 2 / ε ^ 2 * (2 : ℝ) ^ ((2 : ℝ) ^ (D - 1) * (m : ℝ)) := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ε / (2 * (m : ℝ)))]

end TrevisanTrinomial

end Cslib.AffineDisperser.Li
