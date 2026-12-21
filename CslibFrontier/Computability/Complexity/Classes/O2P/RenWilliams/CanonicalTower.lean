/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.EncodedHistory
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.Complexity.Classes.PNPRounds
public import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Completeness
import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Compression
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree

/-!
# Grid Polynomial Extensions, Canonical Non-Range Extraction, and Win-Win Termination

This module provides the polynomial-extension, circuit-hardness, and termination primitives used to
construct the Ren–Williams iterative win-win tower in downstream modules:

1. **Grid uniqueness and canonical polynomial lifts** (`eval_eq_of_restrictDegree_eq_grid`,
   `rwGridExtPoly`, `rwGridExtPoly_spec`, `rwZeroCheckPoly`, `rwZeroCheckPoly_eval`,
   `rwZeroCheckPoly_mem_restrictDegree`): any two polynomials in
   `MvPolynomial.restrictDegree (Fin m) F (h - 1)` agreeing on `H^m` (`|H| = h`) are identically
   equal everywhere on `F^m`; lifting `zeroCheckEval` produces a `2 * m`-variate polynomial of
   individual degree at most `4 * h`.
2. **Non-range circuit hardness, proof input widths, and GGM size arithmetic**
   (`rwSliceOfBits`, `complexity_rwSliceOfBits_gt`, `rwProofInputBits`,
   `rwProofInputBits_termination`, `rwGGM_circuit_size_le`, `rwGenCircuitDouble`): any string
   outside `Range(rwGenCircuit n)` yields a truth table of circuit complexity
   `> 2^n / (5 * (n + 1))`, and the GGM compression circuit size stays within
   `(rwFull n₀ (r + 1)) ^ 7`.
3. **Canonical lex-first non-range base string and abstract win-win termination**
   (`exists_nonrange_rwGenCircuit`, `rwBaseNonRangeNat`, `rwBaseNonRangeNat_spec`,
   `exists_minimal_winning_level`): for every `n₀ ≥ 16`, the trivial synthesis bound
   `rwProofInputBits_termination` forces any tower family
   `P : (r : ℕ) → BitString (rwProofInputBits n₀ r) → Bool` to have a unique minimal winning level
   `j ≤ n₀` with `complexity (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Code Cslib.Complexity Finset
open Cslib.ForMathlib.MvPolynomial (degreeOf_toMvPolynomial_le degreeOf_polynomial_aeval_le)

/-! ### 1. Grid polynomial uniqueness and canonical `2 * m`-variate extensions -/

/-- **Grid uniqueness for individual degree `≤ h - 1`**: if `P₁, P₂` have individual degree at most
`h - 1` (`0 < h`) and agree at every grid point `ι ∘ k` (`k : Fin m → Fin h`, `ι : Fin h ↪ F`),
then `P₁` and `P₂` evaluate identically everywhere on `F ^ m`. -/
theorem eval_eq_of_restrictDegree_eq_grid {F : Type*} [Field F] {h m : ℕ} (hh : 0 < h)
    (ι : Fin h ↪ F) {P₁ P₂ : MvPolynomial (Fin m) F}
    (hP₁ : P₁ ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1))
    (hP₂ : P₂ ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1))
    (hgrid : ∀ k : Fin m → Fin h,
      MvPolynomial.eval (fun i => ι (k i)) P₁ = MvPolynomial.eval (fun i => ι (k i)) P₂) :
    ∀ x : Fin m → F, MvPolynomial.eval x P₁ = MvPolynomial.eval x P₂ := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hdeg {P : MvPolynomial (Fin m) F}
      (hP : P ∈ MvPolynomial.restrictDegree (Fin m) F (h - 1)) (i : Fin m) :
      P.degreeOf i ≤ Fintype.card (Fin h) - 1 := by
    simpa only [Fintype.card_fin, MvPolynomial.degreeOf_le_iff] using fun s hs =>
      (MvPolynomial.mem_restrictDegree _ _ _).mp hP s hs i
  intro x
  rw [eval_eq_lowDegreeExtension ι (hdeg hP₁) x, eval_eq_lowDegreeExtension ι (hdeg hP₂) x]
  exact congrArg (lowDegreeExtension ι · x) (funext hgrid)

/-- Canonical `2 * m`-variate polynomial extending `f : (Fin m → Fin h) → ZMod p` on the first `m`
coordinates (individual degree `≤ h - 1`) and constant (degree `0`) in the last `m` coordinates. -/
@[expose] noncomputable def rwGridExtPoly {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (f : (Fin m → Fin h) → ZMod p) : MvPolynomial (Fin (2 * m)) (ZMod p) :=
  let ι := finEmbedZMod hp
  let L : Fin h → Polynomial (ZMod p) := fun a => Lagrange.basis univ ι a
  ∑ u : Fin m → Fin h,
    MvPolynomial.C (f u) * ∏ i : Fin m, (L (u i)).toMvPolynomial ⟨i.val, by omega⟩

theorem rwGridExtPoly_spec {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (f : (Fin m → Fin h) → ZMod p) :
    (∀ i : Fin (2 * m), (rwGridExtPoly hp f).degreeOf i ≤ if i.val < m then h - 1 else 0) ∧
    (∀ (k : Fin m → Fin h) (pad : Fin m → ZMod p),
      MvPolynomial.eval (fun j : Fin (2 * m) =>
        if hj : j.val < m then finEmbedZMod hp (k ⟨j.val, hj⟩) else pad ⟨j.val - m, by omega⟩)
        (rwGridExtPoly hp f) = f k) ∧
    (∀ x : Fin (2 * m) → ZMod p,
      MvPolynomial.eval x (rwGridExtPoly hp f) =
        lowDegreeExtension (finEmbedZMod hp) f (fun i : Fin m => x ⟨i.val, by omega⟩)) := by
  classical
  have hLdeg (a : Fin h) : (Lagrange.basis univ (finEmbedZMod hp) a).natDegree ≤ h - 1 := by
    rw [Lagrange.natDegree_basis (finEmbedZMod hp).injective.injOn (mem_univ a), card_univ,
      Fintype.card_fin]
  have heval (x : Fin (2 * m) → ZMod p) :
      MvPolynomial.eval x (rwGridExtPoly hp f) =
        lowDegreeExtension (finEmbedZMod hp) f (fun i : Fin m => x ⟨i.val, by omega⟩) := by
    simp only [rwGridExtPoly, lowDegreeExtension, map_sum, map_mul, MvPolynomial.eval_C,
      map_prod, MvPolynomial.eval_toMvPolynomial]
  refine ⟨fun w => ?_, fun k pad => ?_, heval⟩
  · refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ =>
      (MvPolynomial.degreeOf_C_mul_le _ w _).trans ((MvPolynomial.degreeOf_prod_le w _ _).trans ?_))
    refine (Finset.sum_le_sum (g := fun i : Fin m => if w.val = i.val then h - 1 else 0) fun i _ =>
      (degreeOf_toMvPolynomial_le _ _ w).trans ?_).trans ?_
    · simp only [Fin.ext_iff]
      split_ifs
      · exact hLdeg _
      · exact le_rfl
    · split_ifs with hw
      · simpa [Fin.ext_iff, eq_comm] using
          (Finset.sum_ite_eq' univ (⟨w.val, hw⟩ : Fin m) fun _ => h - 1).le
      · exact (Finset.sum_eq_zero fun i _ =>
          ite_eq_right fun (h : w.val = i.val) => hw (h ▸ i.isLt)).le
  · rw [heval]
    simpa only [Fin.isLt, ↓reduceDIte, Fin.eta] using
      lowDegreeExtension_apply_embed (finEmbedZMod hp) f k

/-- Canonical `2 * m`-variate polynomial representing `zeroCheckEval hp E i` on `(z, pref ++ pad)`.
For `E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (3 * h)`, it lies in
`MvPolynomial.restrictDegree (Fin (2 * m)) (ZMod p) (4 * h)`. -/
@[expose] noncomputable def rwZeroCheckPoly {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1)) :
    MvPolynomial (Fin (2 * m)) (ZMod p) :=
  let ι := finEmbedZMod hp
  ∑ suf : Fin (m - i.val) → Fin h,
    let kPoly : Fin m → MvPolynomial (Fin (2 * m)) (ZMod p) := fun j =>
      if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
      else MvPolynomial.C (ι (suf ⟨j.val - i.val, by omega⟩))
    (MvPolynomial.aeval (Sum.elim (fun j : Fin m => MvPolynomial.X ⟨j.val, by omega⟩) kPoly)
        (eqHPoly h m p hp)) *
      (MvPolynomial.aeval kPoly E)

theorem rwZeroCheckPoly_eval {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    (E : MvPolynomial (Fin m) (ZMod p)) (i : Fin (m + 1))
    (x : Fin (2 * m) → ZMod p) :
    MvPolynomial.eval x (rwZeroCheckPoly hp E i) =
      zeroCheckEval hp E i
        (fun j : Fin m => x ⟨j.val, by omega⟩)
        (fun j : Fin i.val => x ⟨m + j.val, by omega⟩) := by
  classical
  have hid : (MvPolynomial.eval x).comp
      (algebraMap (ZMod p) (MvPolynomial (Fin (2 * m)) (ZMod p))) = RingHom.id (ZMod p) :=
    RingHom.ext fun _ => by simp
  unfold rwZeroCheckPoly zeroCheckEval
  rw [map_sum]
  refine Finset.sum_congr rfl fun suf _ => ?_
  rw [map_mul, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval_eval₂, MvPolynomial.eval_eval₂, hid]
  change MvPolynomial.eval _ _ * MvPolynomial.eval _ _ = _
  congr 1
  · exact congrArg (MvPolynomial.eval · (eqHPoly h m p hp)) <| funext fun
      | Sum.inl j => by simp
      | Sum.inr j => by
          dsimp only [Sum.elim_inr]
          split_ifs <;> simp
  · exact congrArg (MvPolynomial.eval · E) <| funext fun j => by split_ifs <;> simp

theorem rwZeroCheckPoly_mem_restrictDegree {h m p : ℕ} (hp : h ≤ p) [Fact p.Prime]
    {E : MvPolynomial (Fin m) (ZMod p)}
    (hE : E ∈ MvPolynomial.restrictDegree (Fin m) (ZMod p) (3 * h)) (i : Fin (m + 1)) :
    rwZeroCheckPoly hp E i ∈ MvPolynomial.restrictDegree (Fin (2 * m)) (ZMod p) (4 * h) := by
  classical
  rw [MvPolynomial.mem_restrictDegree]
  intro mon hmon w
  refine (MvPolynomial.le_degreeOf_of_mem_support w hmon).trans
    ((MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun suf _ => ?_))
  set kPoly : Fin m → MvPolynomial (Fin (2 * m)) (ZMod p) := fun j =>
    if hj : j.val < i.val then MvPolynomial.X ⟨m + j.val, by omega⟩
    else MvPolynomial.C (finEmbedZMod hp (suf ⟨j.val - i.val, by omega⟩))
  have hw_lt := w.isLt
  let j₀ : Fin m := ⟨if w.val < m then w.val else w.val - m, by split_ifs <;> omega⟩
  have hsumDeg (j : Fin m) :
      (MvPolynomial.X (R := ZMod p) ⟨j.val, by omega⟩).degreeOf w + (kPoly j).degreeOf w ≤
        if j = j₀ then 1 else 0 := by
    dsimp only [kPoly]
    have := j.isLt
    by_cases hj : j.val < i.val
    · rw [dite_eq_left hj, MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_X]
      simp only [Fin.ext_iff, j₀]
      split_ifs <;> omega
    · rw [dite_eq_right hj, MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
      simp only [Fin.ext_iff, j₀]
      split_ifs <;> omega
  have hdegE : (MvPolynomial.aeval kPoly E).degreeOf w ≤ 3 * h := by
    refine MvPolynomial.degreeOf_aeval_le_of_support fun s hs => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    calc ∑ j : Fin m, s j * (kPoly j).degreeOf w
        ≤ ∑ j : Fin m, if j = j₀ then s j else 0 := Finset.sum_le_sum fun j _ => by
          simpa only [mul_ite, mul_one, mul_zero] using
            Nat.mul_le_mul_left (s j) (le_of_add_le_right (hsumDeg j))
      _ = s j₀ := by simp
      _ ≤ 3 * h := (MvPolynomial.mem_restrictDegree (Fin m) E (3 * h)).mp hE s hs j₀
  have hdegEq : (MvPolynomial.aeval
      (Sum.elim (fun j : Fin m => MvPolynomial.X ⟨j.val, by omega⟩) kPoly)
      (eqHPoly h m p hp)).degreeOf w ≤ h - 1 := by
    unfold eqHPoly
    rw [map_prod]
    refine (MvPolynomial.degreeOf_prod_le w _ _).trans <|
      (Finset.sum_le_sum (g := fun j : Fin m => if j = j₀ then h - 1 else 0) fun j _ => ?_).trans
        (by simp)
    rw [map_sum]
    refine (MvPolynomial.degreeOf_sum_le w _ _).trans (Finset.sup_le fun u _ => ?_)
    simp only [map_mul, MvPolynomial.aeval_toMvPolynomial, Sum.elim_inl, Sum.elim_inr]
    refine (MvPolynomial.degreeOf_mul_le w _ _).trans <|
      (Nat.add_le_add (degreeOf_polynomial_aeval_le _ _ w)
        (degreeOf_polynomial_aeval_le _ _ w)).trans ?_
    rw [← Nat.mul_add]
    simpa only [mul_ite, mul_one, mul_zero] using Nat.mul_le_mul
      (by rw [Lagrange.natDegree_basis (finEmbedZMod hp).injective.injOn (mem_univ u), card_univ,
        Fintype.card_fin]) (hsumDeg j)
  exact (MvPolynomial.degreeOf_mul_le w _ _).trans (by omega)

/-! ### 2. Canonical level-`0` and inductive Korten-GGM tower objects -/

/-- Truth-table slice `BitString n → Bool` extracted from a `2 ^ n`-bit vector `y`. -/
@[expose] def rwSliceOfBits {n : ℕ} (y : BitString (2 ^ n)) : BitString n → Bool :=
  fun x => y (BitString.equivFin n x)

/-- If `y : BitString (2 ^ n)` is outside the range of `rwGenCircuit n hn`, then `rwSliceOfBits y`
requires De Morgan circuit size strictly exceeding `2 ^ n / (5 * (n + 1))`. -/
theorem complexity_rwSliceOfBits_gt {n : ℕ} (hn : 6 ≤ n) {y : BitString (2 ^ n)}
    (hy : ∀ w : BitString (2 ^ (n - 1)), (rwGenCircuit n hn).eval interpretation w ≠ y) :
    2 ^ n / (5 * (n + 1)) < complexity interpretation (single (rwSliceOfBits y)) := by
  by_contra hle
  obtain ⟨D, hDcomp, hDsz⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (rwSliceOfBits y))
  obtain ⟨w, hw⟩ := rwGenCircuit_hits_of_size_le hn D (hDsz.le.trans (not_lt.mp hle))
  refine hy w (funext fun j => ?_)
  have hget := congrArg (·[j.val]?) hw
  have hcomp := congrFun (hDcomp ((BitString.equivFin n).symm j)) 0
  simp_all [MCSP.truthTable_apply, rwSliceOfBits]

/-- Number of input bits of the padded proof truth table `Π_r` at tower level `r`:
it is the exact domain `Fin (2 ^ (n_{r+1} - 1)) × (Fin m_{r+1} → Fin (2 ^ e_{r+1}))` of layer `0`
of level `r + 1`'s coordinate-wise GGM tree. -/
@[expose] def rwProofInputBits (n₀ r : ℕ) : ℕ :=
  (rwLen n₀ (r + 1) - 1) + (rwGridParams n₀ (r + 1)).e * (rwGridParams n₀ (r + 1)).m

/-- **Termination bound for `rwProofInputBits`**: for `n₀ ≥ 16`, at `r = n₀`,
`4 * 2 ^ (rwProofInputBits n₀ n₀) + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 7`. -/
theorem rwProofInputBits_termination {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    4 * 2 ^ rwProofInputBits n₀ n₀ + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 7 := by
  obtain ⟨hn0, -, -, -, -, he0_hi, -, -, hw0, -⟩ := rwGridParams_invariants hn₀ n₀ le_rfl
  have hn1 := rwLen_succ n₀ n₀
  have hge := rwLen_ge_self n₀ n₀
  have hmw := rwGridParams_top_mw_le hn₀
  have he1 : (rwGridParams n₀ (n₀ + 1)).e ≤ 2 * rwLen n₀ (n₀ + 1) :=
    rwNextGridParams_e_le (rwGridParams n₀ n₀) (by omega)
  have hem1 := rwNextGridParams_m_mul_e_le (rwGridParams n₀ n₀) (rwLen n₀ (n₀ + 1))
    (rwHalf n₀ (n₀ + 1))
  rw [Nat.max_eq_left (rwGridParams_w_pos n₀ n₀), Nat.mul_comm] at hem1
  calc 4 * 2 ^ rwProofInputBits n₀ n₀ + 2
      ≤ 2 ^ (rwProofInputBits n₀ n₀ + 3) := by
        have := Nat.one_le_two_pow (n := rwProofInputBits n₀ n₀)
        rw [pow_add]
        omega
    _ ≤ (rwFull n₀ (n₀ + 1)) ^ 7 := by
        rw [rwFull, ← pow_mul, hn1]
        refine Nat.pow_le_pow_right two_pos ?_
        unfold rwProofInputBits
        dsimp only [rwGridParams] at he1 ⊢
        omega

/-- **GGM circuit-size upper bound at level `r + 1`** (`r < n₀`): if all `e_{r+1} * m_{r+1}`
coordinate-wise GGM layers compress `Π_r` under `rwGenCircuit n_{r+1}`, the resulting circuit has
size at most `(rwFull n₀ (r + 1)) ^ 7`. -/
theorem rwGGM_circuit_size_le {n₀ r : ℕ} (hn₀ : 16 ≤ n₀) (hr : r < n₀) :
    let gp := rwGridParams n₀ (r + 1)
    let M := rwFull n₀ (r + 1)
    2 + (gp.e * gp.m) * (32 * M ^ 3 + 4 * gp.N) + 4 * gp.N ≤ M ^ 7 := by
  intro gp M
  obtain ⟨hn, hN, -, -, -, he_hi, -, hm_le, -, -⟩ := rwGridParams_invariants hn₀ (r + 1) (by omega)
  have hM_ge : 2 ^ 16 ≤ M := Nat.pow_le_pow_right two_pos (hn₀.trans (rwLen_ge_self n₀ (r + 1)))
  have hN_le : gp.N ≤ M := hN ▸ Nat.pow_le_pow_right two_pos (Nat.sub_le _ 1)
  have he_le : gp.e ≤ 2 * M := he_hi.trans (Nat.mul_le_mul_left 2 (hn ▸ Nat.lt_two_pow_self.le))
  have hm_le2 : gp.m ≤ M ^ 2 :=
    hm_le.trans
      ((Nat.pow_le_pow_right two_pos he_hi).trans_eq (by simp only [pow_mul', hn, M, rwFull]))
  have hem_le : gp.e * gp.m ≤ 2 * M ^ 3 := (Nat.mul_le_mul he_le hm_le2).trans_eq (by ring)
  have h1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
  have hM3 : M ≤ M ^ 3 := Nat.le_self_pow (by decide) M
  have hprod : (gp.e * gp.m) * (32 * M ^ 3 + 4 * gp.N) ≤ 72 * M ^ 6 :=
    (Nat.mul_le_mul hem_le (by omega : 32 * M ^ 3 + 4 * gp.N ≤ 36 * M ^ 3)).trans_eq (by ring)
  have hM6 : M ^ 3 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h78 : 78 * M ^ 6 ≤ M ^ 7 :=
    (Nat.mul_le_mul_right (M ^ 6) (by omega : 78 ≤ M)).trans_eq (by ring)
  omega

/-- Cast `rwGenCircuit n hn : Circuit signature (2 ^ (n - 1)) (2 ^ n)` to output width
`2 ^ (n - 1) + 2 ^ (n - 1)` for `exists_circuit_of_ggmCoord_layers`. -/
@[expose] def rwGenCircuitDouble (n : ℕ) (hn : 6 ≤ n) :
    Circuit signature (2 ^ (n - 1)) (2 ^ (n - 1) + 2 ^ (n - 1)) :=
  (Circuit.wiring signature fun i : Fin (2 ^ (n - 1) + 2 ^ (n - 1)) =>
    ⟨i.val, by
      have hi := i.isLt
      have h2 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      omega⟩).comp (rwGenCircuit n hn)

theorem size_rwGenCircuitDouble_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuitDouble n hn).size ≤ 32 * (2 ^ n) ^ 3 := by
  unfold rwGenCircuitDouble
  simp only [Circuit.size_comp, Circuit.size_wiring]
  exact size_rwGenCircuit_le hn

theorem eval_rwGenCircuitDouble {n : ℕ} (hn : 6 ≤ n) (w : BitString (2 ^ (n - 1)))
    (i : Fin (2 ^ (n - 1) + 2 ^ (n - 1))) :
    (rwGenCircuitDouble n hn).eval interpretation w i =
      (rwGenCircuit n hn).eval interpretation w ⟨i.val, by
        have hi := i.isLt
        have h2 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
        omega⟩ := by
  unfold rwGenCircuitDouble
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  rfl

/-- **Base non-range existence (`r = 0`)**: since `2 ^ (n - 1) < 2 ^ n`, there exists a
lexicographically smallest `y₀ : BitString (2 ^ n)` outside the range of `rwGenCircuit n hn`. -/
theorem exists_nonrange_rwGenCircuit {n : ℕ} (hn : 6 ≤ n) :
    ∃ y : BitString (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)), (rwGenCircuit n hn).eval interpretation w ≠ y := by
  classical
  by_contra hall
  push Not at hall
  have hle := Fintype.card_le_of_surjective _ hall
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  exact not_lt_of_ge hle
    (Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega)))

private theorem exists_nonrange_nat (n : ℕ) (hn : 6 ≤ n) :
    ∃ u : ℕ, ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩ := by
  obtain ⟨y, hy⟩ := exists_nonrange_rwGenCircuit hn
  refine ⟨(BitString.equivFin (2 ^ n) y).val, (BitString.equivFin (2 ^ n) y).isLt, fun w => ?_⟩
  simpa only [Fin.eta, Equiv.symm_apply_apply] using hy w

/-- Canonical lexicographically smallest natural number `y₀ < 2 ^ (2 ^ n)` whose `2 ^ n`-bit
vector lies outside the range of `rwGenCircuit n hn`. -/
noncomputable def rwBaseNonRangeNat (n : ℕ) (hn : 6 ≤ n) : ℕ :=
  @Nat.find (fun u : ℕ =>
    ∃ hu : u < 2 ^ (2 ^ n),
      ∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠ (BitString.equivFin (2 ^ n)).symm ⟨u, hu⟩)
    (Classical.decPred _) (exists_nonrange_nat n hn)

theorem rwBaseNonRangeNat_spec {n : ℕ} (hn : 6 ≤ n) :
    ∃ hlt : rwBaseNonRangeNat n hn < 2 ^ (2 ^ n),
      (∀ w : BitString (2 ^ (n - 1)),
        (rwGenCircuit n hn).eval interpretation w ≠
          (BitString.equivFin (2 ^ n)).symm ⟨rwBaseNonRangeNat n hn, hlt⟩) ∧
      ∀ u (hu : u < rwBaseNonRangeNat n hn),
        ∃ w : BitString (2 ^ (n - 1)),
          (rwGenCircuit n hn).eval interpretation w =
            (BitString.equivFin (2 ^ n)).symm ⟨u, hu.trans hlt⟩ := by
  unfold rwBaseNonRangeNat
  obtain ⟨hlt, hnon⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_nonrange_nat n hn)
  refine ⟨hlt, hnon, fun u hu => ?_⟩
  have hnot := @Nat.find_min _ (Classical.decPred _) (exists_nonrange_nat n hn) u hu
  push Not at hnot
  exact hnot (hu.trans hlt)

/-- **Abstract iterative win-win termination**: given any step-wise proof builder
`buildProof : (r : ℕ) → r ≤ n₀ → BitString (rwProofInputBits n₀ r) → Bool` (defined for all
levels up to the first winning level), there ALWAYS exists a **unique minimal** winning level
`j ≤ n₀` where `complexity (single (buildProof j)) ≤ (rwFull n₀ (j + 1)) ^ 7`! -/
theorem exists_minimal_winning_level {n₀ : ℕ} (hn₀ : 16 ≤ n₀)
    (P : (r : ℕ) → BitString (rwProofInputBits n₀ r) → Bool) :
    ∃ j ≤ n₀,
      complexity interpretation (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7 ∧
      ∀ r < j, (rwFull n₀ (r + 1)) ^ 7 < complexity interpretation (single (P r)) := by
  classical
  have hn₀_win : complexity interpretation (single (P n₀)) ≤ (rwFull n₀ (n₀ + 1)) ^ 7 := by
    obtain ⟨C, hCsz, hCev⟩ := exists_circuit_trivial_of_truthTable (P n₀)
    exact (complexity_le_of_computes C (Circuit.computes_single_iff.2 hCev)).trans
      (hCsz.trans (rwProofInputBits_termination hn₀))
  have hex : ∃ j, complexity interpretation (single (P j)) ≤ (rwFull n₀ (j + 1)) ^ 7 :=
    ⟨n₀, hn₀_win⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn₀_win, Nat.find_spec hex,
    fun r hr => not_le.mp (Nat.find_min hex hr)⟩

end Cslib.Complexity.RenWilliams
