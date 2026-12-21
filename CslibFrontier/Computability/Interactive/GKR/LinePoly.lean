/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Tactic.PolyTime

/-!
# Division-free modular prover helpers and line-restriction polynomial

Shared computable builders and slice lemmas used by both the core GKR honest prover
(`CslibFrontier.Computability.Interactive.GKR.CoreProver`) and the repeated-squaring honest prover
(`CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver`):

1. **Streamed modular range sums** (`rangeModSum`): left-fold summation modulo `m` with `ZMod` cast,
   congruence, and polynomial-time certificate (`rangeModSum_pt_of_range`).
2. **Coordinate-slice evaluation of multilinear extensions** (`aeval_multilinearExtension_slice`,
   `evalTableMLEMod_pt`): expresses `aeval ψ (multilinearExtension (tableFn p k W))` on a prefix,
   indeterminate `X`, and Boolean suffix in terms of `evalTableMLEMod`, together with the
   polynomial-time certificate of `evalTableMLEMod`.
3. **Line-restriction polynomial** (`linePolyCoeffs`): division-free `(k + 1)`-coefficient list of
   `restrictLine y w (tableFn p k W)` modulo `max p 1`, multiplying `k` linear factors via
   `Polynomial.scaleCoeffListMod` and `Polynomial.addCoeffListMod` and summing the first `M` table
   entries (defaulting to `2 ^ k`).

## Main definitions

* `Cslib.Interactive.GKR.rangeModSum`: streamed sum modulo `m` over `List.range n`.
* `Cslib.Interactive.GKR.linePolyCoeffs`: division-free `(k + 1)`-coefficient list of
  `restrictLine` modulo `max p 1`, parameterized by the summation count `M` (default `2 ^ k`).

## Main results

* `Cslib.Interactive.GKR.rangeModSum_eq_sum_mod`, `Cslib.Interactive.GKR.rangeModSum_lt`,
  `Cslib.Interactive.GKR.natCast_rangeModSum`, `Cslib.Interactive.GKR.rangeModSum_congr`,
  `Cslib.Interactive.GKR.rangeModSum_pt_of_range`: exact modular sum identity, `< m` bound, `ZMod`
  cast, congruence, and polynomial-time certificate for `rangeModSum`.
* `Cslib.Interactive.GKR.aeval_multilinearExtension_slice`,
  `Cslib.Interactive.GKR.evalTableMLEMod_pt`: unified multilinear-extension coordinate-slice lemma
  and polynomial-time certificate for `evalTableMLEMod`.
* `Cslib.Interactive.GKR.length_linePolyCoeffs`: `linePolyCoeffs` has length `k + 1`.
* `Cslib.Interactive.GKR.mem_linePolyCoeffs_lt`: every coefficient is strictly below `max p 1`.
* `Cslib.Interactive.GKR.ofNatCoeffList_linePolyCoeffs`: `linePolyCoeffs` computes `restrictLine`
  over `ZMod p` for every prime `p`.
* `Cslib.Interactive.GKR.linePolyCoeffs_pt`: polynomial-time certificate in binary modulus `p` and
  unary width `k` and count `M`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Streamed modular range sums and multilinear coordinate slices -/

/-- Streamed sum `(∑ t ∈ Finset.range n, f t) % m`, accumulating modulo `m` at each step. -/
def rangeModSum (f : ℕ → ℕ) (m n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc t => (acc + f t) % m) 0

theorem rangeModSum_eq_sum_mod (f : ℕ → ℕ) (m n : ℕ) :
    rangeModSum f m n = (∑ t ∈ Finset.range n, f t) % m := by
  simpa only [rangeModSum, Nat.zero_mod, zero_add] using Nat.foldl_range_add_mod f m 0 n

theorem rangeModSum_lt (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    rangeModSum f m n < m :=
  (rangeModSum_eq_sum_mod f m n) ▸ Nat.mod_lt _ hm

theorem natCast_rangeModSum {p : ℕ} [NeZero p] (f : ℕ → ℕ) (n : ℕ) :
    ((rangeModSum f (max p 1) n : ℕ) : ZMod p) = ∑ t ∈ Finset.range n, (f t : ZMod p) := by
  rw [rangeModSum_eq_sum_mod, max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod,
    Nat.cast_sum]

theorem rangeModSum_congr {f g : ℕ → ℕ} {m n : ℕ} (h : ∀ t < n, f t = g t) :
    rangeModSum f m n = rangeModSum g m n := by
  rw [rangeModSum_eq_sum_mod, rangeModSum_eq_sum_mod,
    Finset.sum_congr rfl fun t ht => h t (Finset.mem_range.mp ht)]

/-- Split a sum over `Finset.range (2 ^ k₁ * 2 ^ k₂)` via `binaryWord` quotient and remainder into
a double sum over `Fin k₁ → Bool` and `Fin k₂ → Bool`. -/
theorem sum_binaryWord_mul {M : Type*} [AddCommMonoid M] (k₁ k₂ : ℕ)
    (f : List Bool → List Bool → M) :
    (∑ t ∈ Finset.range (2 ^ k₁ * 2 ^ k₂),
      f (binaryWord k₁ (t / 2 ^ k₂)) (binaryWord k₂ (t % 2 ^ k₂))) =
      ∑ a : Fin k₁ → Bool, ∑ b : Fin k₂ → Bool, f (List.ofFn a) (List.ofFn b) := by
  rw [sum_range_mul_div_mod (2 ^ k₁) (2 ^ k₂) (fun x y => f (binaryWord k₁ x) (binaryWord k₂ y)),
    sum_binaryWord k₁ (fun aBits => ∑ y ∈ Finset.range (2 ^ k₂), f aBits (binaryWord k₂ y))]
  simp_rw [sum_binaryWord]

private theorem poly_eq_eval_zero_add_sub_mul_X {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.eval 0) + Polynomial.C (f.eval 1 - f.eval 0) * Polynomial.X := by
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hf
  simp [add_comm]

/-- Unified coordinate-slice evaluation of `multilinearExtension (tableFn p k W)` at a vector that
is `pref` below `pref.length`, `X` at `pref.length`, and Boolean bits `bits` above `pref.length`. -/
theorem aeval_multilinearExtension_slice {p k : ℕ} [Fact p.Prime] (W pref : List ℕ)
    (hpref : pref.length < k) (bits : Fin k → Bool) :
    let ψ : Fin k → Polynomial (ZMod p) := fun m =>
      if h : m.val < pref.length then Polynomial.C (vecOfList p pref.length pref ⟨m.val, h⟩)
      else if m.val = pref.length then Polynomial.X
      else Polynomial.C (if bits m then 1 else 0)
    let c0 := evalTableMLEMod p k W
      (pref ++ 0 :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat)
    let c1 := subModNat p (evalTableMLEMod p k W
      (pref ++ 1 :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat)) c0
    MvPolynomial.aeval ψ (multilinearExtension (tableFn p k W)) =
      Polynomial.C (c0 : ZMod p) + Polynomial.C (c1 : ZMod p) * Polynomial.X := by
  intro ψ c0 c1
  have hdeg : (MvPolynomial.aeval ψ (multilinearExtension (tableFn p k W))).natDegree ≤ 1 := by
    rw [multilinearExtension, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a _ => ?_)
    simp only [Function.comp_apply, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      indicatorPoly, map_prod]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun m _ => ?_).trans
        (by simp : (∑ m : Fin k, if m = ⟨pref.length, hpref⟩ then 1 else 0) ≤ 1)))
    have hsub : ∀ {q : Polynomial (ZMod p)} {n}, q.natDegree ≤ n → (1 - q).natDegree ≤ n :=
      fun h => (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h)
    cases a m <;> simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one,
      MvPolynomial.aeval_X, ψ, Fin.ext_iff] <;> split_ifs <;> simp [hsub]
  have hev (t : ℕ) :
      (MvPolynomial.aeval ψ (multilinearExtension (tableFn p k W))).eval (t : ZMod p) =
        (evalTableMLEMod p k W
          (pref ++ t :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat) : ZMod p) := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval,
      natCast_evalTableMLEMod]
    refine congrArg (MvPolynomial.eval · (multilinearExtension (tableFn p k W)))
      (funext fun m => ?_)
    simp only [ψ, vecOfList, List.getD_eq_getElem?_getD, Polynomial.coe_aeval_eq_eval]
    by_cases h1 : m.val < pref.length
    · simp [h1, List.getElem?_append_left h1]
    · by_cases h2 : m.val = pref.length
      · simp [h2]
      · cases hb : bits m <;> simp [h1, h2, hb,
          List.getElem?_append_right (by omega : pref.length ≤ m.val),
          show m.val - pref.length = (m.val - (pref.length + 1)) + 1 by omega,
          show pref.length + 1 + (m.val - (pref.length + 1)) = m.val by omega]
  rw [poly_eq_eval_zero_add_sub_mul_X hdeg]
  simpa only [Nat.cast_zero, Nat.cast_one, c0, c1, natCast_subModNat] using
    congrArg₂ (fun a b => Polynomial.C a + Polynomial.C (b - a) * Polynomial.X) (hev 0) (hev 1)

/-- Multiply a coefficient list by the linear polynomial `c₀ + c₁ * X` modulo `max p 1`. -/
private def mulLinearMod (p c₀ c₁ : ℕ) (cs : List ℕ) : List ℕ :=
  Polynomial.addCoeffListMod p
    (Polynomial.scaleCoeffListMod p c₀ cs)
    (0 :: Polynomial.scaleCoeffListMod p c₁ cs)

/-- Coefficients of the restriction of `indicatorPoly a` to the line through `y` and `w`, modulo
`max p 1`. -/
private def lineIndicatorCoeffs (p k : ℕ) (a : List Bool) (y w : List ℕ) : List ℕ :=
  (List.range k).foldl (fun cs j =>
    let yj := y.getD j 0
    let wj := w.getD j 0
    if a.getD j false then
      mulLinearMod p yj (subModNat p wj yj) cs
    else
      mulLinearMod p (subModNat p 1 yj) (subModNat p yj wj) cs) [1 % max p 1]

/-- Compute the `k + 1` coefficients (modulo `max p 1`) of `restrictLine y w W`, summing over the
first `M` Boolean-cube indices (defaulting to `2 ^ k`). -/
def linePolyCoeffs (p k : ℕ) (W y w : List ℕ) (M : ℕ := 2 ^ k) : List ℕ :=
  (List.range M).foldl (fun acc idx =>
    Polynomial.addCoeffListMod p acc
      (Polynomial.scaleCoeffListMod p (W.getD idx 0)
        (lineIndicatorCoeffs p k (binaryWord k idx) y w)))
    (List.replicate (k + 1) 0)

private theorem length_mulLinearMod (p c₀ c₁ : ℕ) (cs : List ℕ) :
    (mulLinearMod p c₀ c₁ cs).length = cs.length + 1 := by
  simp [mulLinearMod, Polynomial.addCoeffListMod_length, Polynomial.scaleCoeffListMod_length]

private theorem length_lineIndicatorCoeffs (p k : ℕ) (a : List Bool) (y w : List ℕ) :
    (lineIndicatorCoeffs p k a y w).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lineIndicatorCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    split_ifs <;> rw [length_mulLinearMod, ih]

private theorem mem_lineIndicatorCoeffs_lt (p k : ℕ) (a : List Bool) (y w : List ℕ) {v : ℕ}
    (hv : v ∈ lineIndicatorCoeffs p k a y w) : v < max p 1 := by
  cases k with
  | zero => exact (List.mem_singleton.mp hv) ▸ Nat.mod_lt _ (by omega)
  | succ k =>
    simp only [lineIndicatorCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hv
    split_ifs at hv <;> exact Polynomial.addCoeffListMod_lt _ _ _ hv

/-- `linePolyCoeffs` produces `k + 1` coefficients for every summation count `M`. -/
theorem length_linePolyCoeffs (p k : ℕ) (W y w : List ℕ) {M : ℕ} :
    (linePolyCoeffs p k W y w M).length = k + 1 := by
  induction M with
  | zero => simp [linePolyCoeffs]
  | succ M ih =>
    simp only [linePolyCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Polynomial.addCoeffListMod_length, Polynomial.scaleCoeffListMod_length,
      length_lineIndicatorCoeffs] at ih ⊢
    omega

/-- Every coefficient produced by `linePolyCoeffs` is strictly below `max p 1`. -/
theorem mem_linePolyCoeffs_lt (p k : ℕ) (W y w : List ℕ) {M c : ℕ}
    (hc : c ∈ linePolyCoeffs p k W y w M) : c < max p 1 := by
  cases M with
  | zero => exact (List.mem_replicate.mp hc).2 ▸ by omega
  | succ M =>
    simp only [linePolyCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hc
    exact Polynomial.addCoeffListMod_lt p _ _ hc

private theorem ofNatCoeffList_mulLinearMod {p : ℕ} [NeZero p] (c₀ c₁ : ℕ) (cs : List ℕ) :
    Polynomial.ofNatCoeffList p (mulLinearMod p c₀ c₁ cs) =
      (Polynomial.C (c₀ : ZMod p) + Polynomial.C (c₁ : ZMod p) * Polynomial.X) *
        Polynomial.ofNatCoeffList p cs := by
  have hshift : Polynomial.ofNatCoeffList p (0 :: Polynomial.scaleCoeffListMod p c₁ cs) =
      Polynomial.X * Polynomial.ofNatCoeffList p (Polynomial.scaleCoeffListMod p c₁ cs) := by
    simp [Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_cons]
  rw [mulLinearMod, Polynomial.ofNatCoeffList_addCoeffListMod, hshift,
    Polynomial.ofNatCoeffList_scaleCoeffListMod, Polynomial.ofNatCoeffList_scaleCoeffListMod,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  ring

private theorem ofNatCoeffList_lineIndicatorCoeffs {p : ℕ} [NeZero p] (n : ℕ)
    (a : List Bool) (y w : List ℕ) :
    Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p n a y w) =
      ∏ j : Fin n,
        if a.getD j.val false then
          Polynomial.C ((w.getD j.val 0 : ZMod p) - (y.getD j.val 0 : ZMod p)) * Polynomial.X +
            Polynomial.C (y.getD j.val 0 : ZMod p)
        else
          1 - (Polynomial.C ((w.getD j.val 0 : ZMod p) - (y.getD j.val 0 : ZMod p)) *
            Polynomial.X + Polynomial.C (y.getD j.val 0 : ZMod p)) := by
  induction n with
  | zero =>
    simp [lineIndicatorCoeffs, Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_singleton,
      max_eq_left (NeZero.one_le (n := p)), ZMod.natCast_mod]
  | succ n ih =>
    simp only [lineIndicatorCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Fin.prod_univ_castSucc] at ih ⊢
    cases ha : a.getD n false <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ofNatCoeffList_mulLinearMod, ih,
        natCast_subModNat, Nat.cast_one, Fin.val_castSucc, Fin.val_last, ha, map_sub, map_one] <;>
      ring

/-- `linePolyCoeffs` computes the exact line-restriction polynomial `restrictLine` over `ZMod p`. -/
theorem ofNatCoeffList_linePolyCoeffs {p : ℕ} [Fact p.Prime] (k : ℕ) (W y w : List ℕ) :
    Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w) =
      restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) := by
  have hfold (n : ℕ) :
      Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w n) =
        ∑ idx ∈ Finset.range n, Polynomial.C ((W.getD idx 0 : ℕ) : ZMod p) *
          Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k (binaryWord k idx) y w) := by
    induction n with
    | zero => simp [linePolyCoeffs, Polynomial.ofNatCoeffList, List.map_replicate]
    | succ n ih =>
      simpa only [linePolyCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Finset.sum_range_succ, Polynomial.ofNatCoeffList_addCoeffListMod,
        Polynomial.ofNatCoeffList_scaleCoeffListMod, Polynomial.smul_eq_C_mul] using
        congrArg (· + _) ih
  have hsum := sum_binaryWord k fun bits =>
    Polynomial.C ((W.getD (binaryValue bits) 0 : ℕ) : ZMod p) *
      Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k bits y w)
  simp only [binaryValue_binaryWord] at hsum
  rw [hfold, hsum, restrictLine, multilinearExtension, eval₂_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval₂_mul, eval₂_C, indicatorPoly, eval₂_prod, ofNatCoeffList_lineIndicatorCoeffs]
  exact congrArg _ (Finset.prod_congr rfl fun j _ => by cases ha : a j <;> simp [ha, vecOfList])

section PolyTime

open ComputableInPolyTime

attribute [local fun_prop] binaryWord_polyTime computableInPolyTime_subModNat binary_max'

/-- Polynomial-time binary-indexed lookup on a framed `List ℕ` with default `0`. -/
theorem listGetD_binary_zero {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} {i : α → ℕ} (hl : ComputableInPolyTime l enc encNatList)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD 0) enc encNat := by
  simpa only [List.getD_eq_getElem?_getD] using listGetD_binary (encA := encNat) 0 hl hi

/-- Polynomial-time unary-indexed lookup on a bit string (`List Bool`) with default `false`. -/
theorem bitsGetD_false {α : Type} {enc : α ↪ List Bool}
    {l : α → List Bool} {i : α → ℕ} (hl : ComputableInPolyTime l enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD false) enc encBool := by
  simpa only [List.getD_eq_getElem?_getD] using bitsGetDWithInput hl hi false

attribute [local fun_prop] bitsGetD_false

@[local fun_prop]
private lemma mulLinearMod_pt {α : Type} {enc : α ↪ List Bool} {p c₀ c₁ : α → ℕ}
    {cs : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hc₀ : ComputableInPolyTime c₀ enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => mulLinearMod (p x) (c₀ x) (c₁ x) (cs x)) enc encNatList := by
  polytime [mulLinearMod]

@[local fun_prop]
private lemma lineIndicatorCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k : α → ℕ}
    {a : α → List Bool} {y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (ha : ComputableInPolyTime a enc encBits)
    (hy : ComputableInPolyTime y enc encNatList) (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => lineIndicatorCoeffs (p x) (k x) (a x) (y x) (w x)) enc encNatList := by
  have _ : ComputableInPolyTime (fun x => max (p x) 1) enc encNat := by polytime
  unfold lineIndicatorCoeffs
  refine foldlWith (par := fun x => x) (encP := enc) (encA := encUnary) (encL := encList encUnary)
    (by fun_prop) (by polytime) (by polytime) (by polytime)
    (B := fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) (by growth_poly)
    fun x i _ => by
      rw [List.take_range]
      exact length_encList_le_mul encNat
        ((length_lineIndicatorCoeffs (p x) (min i (k x)) (a x) (y x) (w x)).le.trans (by omega))
        fun v hv => length_encNat_mono (mem_lineIndicatorCoeffs_lt _ _ _ _ _ hv).le

/-- `linePolyCoeffs` is polynomial-time computable in a binary modulus `p`, unary width `k`, and
unary summation count `M`. -/
lemma linePolyCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k M : α → ℕ}
    {W y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hW : ComputableInPolyTime W enc encNatList)
    (hy : ComputableInPolyTime y enc encNatList) (hw : ComputableInPolyTime w enc encNatList)
    (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime
      (fun x => linePolyCoeffs (p x) (k x) (W x) (y x) (w x) (M x)) enc encNatList := by
  have _ : ComputableInPolyTime (fun x => max (p x) 1) enc encNat := by polytime
  unfold linePolyCoeffs
  refine foldlWith (par := fun x => x) (encP := enc) (encA := encUnary) (encL := encList encUnary)
    (by fun_prop) (by polytime) (replicate (encA := encNat) (by polytime) (const 0)) (by polytime)
    (B := fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) (by growth_poly)
    fun x i _ => by
      rw [List.take_range]
      exact length_encList_le_mul encNat (length_linePolyCoeffs (p x) (k x) (W x) (y x) (w x)).le
        fun v hv => length_encNat_mono (mem_linePolyCoeffs_lt _ _ _ _ _ hv).le

/-- Polynomial-time certificate for `evalTableMLEMod`. -/
lemma evalTableMLEMod_pt {α : Type} {enc : α ↪ List Bool} {p k : α → ℕ} {vals r : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hvals : ComputableInPolyTime vals enc encNatList)
    (hr : ComputableInPolyTime r enc encNatList) :
    ComputableInPolyTime (fun x => evalTableMLEMod (p x) (k x) (vals x) (r x)) enc encNat := by
  obtain ⟨e, d, h⟩ := exists_computableInO_evalTableMLEMod
  have hlog (x : TablePoint × List ℕ) : Nat.log2 x.1.modulus ≤ (encNat x.1.modulus).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size x.1.modulus
  exact (h.computableInPolyTime (by growth_poly [hlog]) (by growth_poly [hlog])).comp
    ((encTablePoint_mk_polyTime hp hk hr).prod hvals)

/-- Polynomial-time certificate for `rangeModSum` modulo `max (modulus x) 1`, parameterized by a
range-list index encoding (`encNat` or `encUnary`). -/
lemma rangeModSum_pt_of_range {α : Type} {enc : α ↪ List Bool} {encI : ℕ ↪ List Bool}
    {encL : List ℕ ↪ List Bool} [ListEncoding encI encL] [SizedListEncoding encI encL]
    {f : α → ℕ → ℕ} {modulus count : α → ℕ}
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd enc encI) encNat)
    (hmod : ComputableInPolyTime modulus enc encNat)
    (hrange : ComputableInPolyTime (fun x => List.range (count x)) enc encL) :
    ComputableInPolyTime (fun x => rangeModSum (f x) (max (modulus x) 1) (count x))
      enc encNat :=
  foldlWith_nat_le (par := id)
    (step := fun par accV t => (accV + f par t) % max (modulus par) 1)
    (by fun_prop) hrange (by polytime) (by polytime) (by polytime) (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => (Nat.mod_lt _ (by omega)).le)

end PolyTime

end Cslib.Interactive.GKR
