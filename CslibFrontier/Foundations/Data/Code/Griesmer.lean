/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.Code.GriesmerBound
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Residual codes, the Griesmer bound, and simplex codes

Given a linear code `C : Submodule F (ι → F)` over a finite field `F` of size `q = |F|` and a
codeword `c ∈ C`, the *residual code* `Cslib.Code.residualLinear C c` punctures `C` to the
`n - wt(c)` coordinates `{i : ι // c i = 0}` where `c` vanishes [MacWilliamsSloane1977]. Summing
the Hamming weights of the `q` translates `x - a • c` (`a : F`) gives the identity
`∑_{a : F} wt(x - a • c) = q * wt(x|_{c = 0}) + (q - 1) * wt(c)`, from which both structural
properties of residual codes follow:

* Every nonzero codeword of `residualLinear C c` has weight at least
  `(q * d - (q - 1) * wt(c)) ⌈/⌉ q` whenever `d ≤ minDist C`
  (`Cslib.Code.le_minDist_residualLinear`).
* Whenever `c ≠ 0` and `(q - 1) * wt(c) < q * d`, the kernel of restriction to `{c = 0}` on `C` is
  spanned by `c`, so `dim_F (residualLinear C c) + 1 = dim_F C`
  (`Cslib.Code.finrank_residualLinear_add_one`).

Applying both properties inductively at a minimum-weight nonzero codeword yields the **Griesmer
bound** (Griesmer 1960; Solomon and Stiffler 1965; [MacWilliamsSloane1977]): every `[n, k, d]_q`
linear code satisfies
`∑_{i < k} d ⌈/⌉ q ^ i ≤ n` (`Cslib.Code.sum_ceilDiv_pow_le_card`). Since `d ⌈/⌉ q ^ 0 = d` and
`1 ≤ d ⌈/⌉ q ^ i` for `d ≥ 1`, the Griesmer sum is at least `d + (k - 1)`
(`Cslib.Code.add_sub_one_le_sum_ceilDiv_pow`), recovering and refining the linear Singleton bound
`k + d ≤ n + 1`.

Finally, evaluating `k`-dimensional linear forms `x ⬝ᵥ ·` on the projective representatives
`Cslib.Code.SimplexPoint F k` whose first nonzero coordinate is `1` defines the `$q$-ary simplex
code` `Cslib.Code.simplexCode F k` of length `(q ^ k - 1) / (q - 1) = ∑_{i < k} q ^ i`
(`Cslib.Code.card_simplexPoint`), dimension `k` (`Cslib.Code.finrank_simplexCode`), constant
nonzero codeword weight `q ^ (k - 1)` (`Cslib.Code.hammingNorm_simplexEncode`), and minimum
distance `q ^ (k - 1)` (`Cslib.Code.minDist_simplexCode`), attaining the Griesmer bound with exact
equality for every finite field `F` and every `k ≥ 1` (`Cslib.Code.sum_ceilDiv_pow_simplexCode`).

## Main definitions

* `Cslib.Code.residualLinear`: the residual code of `C` with respect to a word `c`.
* `Cslib.Code.SimplexPoint`: normalized projective points in `Fin k → F` with leading nonzero
  coordinate `1`.
* `Cslib.Code.simplexEncode`, `Cslib.Code.simplexCode`: the `$q$-ary simplex encoding map and
  linear code.

## Main results

* `Cslib.Code.le_minDist_residualLinear`: lower bound on the minimum distance of `residualLinear`.
* `Cslib.Code.finrank_residualLinear_add_one`: dimension of `residualLinear` when
  `(q - 1) * wt(c) < q * d`.
* `Cslib.Code.sum_ceilDiv_pow_le_card`: the Griesmer bound for linear codes over finite fields.
* `Cslib.Code.add_sub_one_le_sum_ceilDiv_pow`: comparison showing the Griesmer bound refines the
  linear Singleton bound.
* `Cslib.Code.card_simplexPoint`, `Cslib.Code.simplexEncode_injective`,
  `Cslib.Code.finrank_simplexCode`, `Cslib.Code.hammingNorm_simplexEncode`,
  `Cslib.Code.minDist_simplexCode`: parameters `[(q ^ k - 1) / (q - 1), k, q ^ (k - 1)]_q` and
  constant weight of `$q$-ary simplex codes.
* `Cslib.Code.sum_ceilDiv_pow_simplexCode`: `$q$-ary simplex codes meet the Griesmer bound with
  equality.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Finset
open scoped BigOperators

/-! ### Residual codes -/

/-- The *residual code* `Res(C, c)` of a linear code `C` with respect to a word `c : ι → M`:
the puncturing of `C` to the coordinates `{i : ι // c i = 0}` where `c` vanishes. -/
def residualLinear {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (c : ι → M) : Submodule R ({i : ι // c i = 0} → M) :=
  punctureLinear C Subtype.val

@[simp]
theorem mem_residualLinear {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Submodule R (ι → M)} {c : ι → M} {y : {i : ι // c i = 0} → M} :
    y ∈ residualLinear C c ↔ ∃ x ∈ C, x ∘ Subtype.val = y :=
  mem_punctureLinear

@[simp]
theorem coe_residualLinear {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (C : Submodule R (ι → M)) (c : ι → M) :
    (residualLinear C c : Set ({i : ι // c i = 0} → M)) =
      puncture (C : Set (ι → M)) Subtype.val :=
  coe_punctureLinear C Subtype.val

private theorem card_mul_le_of_forall_sub_smul_ne_zero {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] {C : Submodule F (ι → F)} {x c : ι → F} (hx : x ∈ C) (hc : c ∈ C)
    {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (hne : ∀ a : F, x - a • c ≠ 0) :
    Fintype.card F * d ≤
      Fintype.card F * hammingNorm (x ∘ (Subtype.val : {i : ι // c i = 0} → ι)) +
        (Fintype.card F - 1) * hammingNorm c :=
  calc Fintype.card F * d = ∑ _a : F, d := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ a : F, hammingNorm (x - a • c) := sum_le_sum fun a _ =>
        Nat.cast_le.1 ((le_minDist_iff_hammingNorm C).1 hd (x - a • c)
          (C.sub_mem hx (C.smul_mem a hc)) (hne a))
    _ = Fintype.card F * hammingNorm (x ∘ (Subtype.val : {i : ι // c i = 0} → ι)) +
          (Fintype.card F - 1) * hammingNorm c := by
        simpa only [hammingNorm, Function.comp_apply] using sum_card_filter_ne_zero_sub_smul x c

/-- **Minimum distance of a residual code**: if `C` has minimum distance at least `d` over a finite
field `F` of size `q = |F|` and `c ∈ C`, then
`((q * d - (q - 1) * wt(c)) ⌈/⌉ q : ℕ∞) ≤ minDist (residualLinear C c)`. -/
theorem le_minDist_residualLinear {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
    {C : Submodule F (ι → F)} {c : ι → F} (hc : c ∈ C) {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    (((Fintype.card F * d - (Fintype.card F - 1) * hammingNorm c) ⌈/⌉ Fintype.card F : ℕ) : ℕ∞) ≤
      minDist (residualLinear C c : Set ({i : ι // c i = 0} → F)) := by
  refine (le_minDist_iff_hammingNorm (residualLinear C c)).2 fun y hy hy0 => ?_
  obtain ⟨x, hx, rfl⟩ := mem_residualLinear.1 hy
  have hsum_ge := card_mul_le_of_forall_sub_smul_ne_zero hx hc hd fun a h0 => hy0 <| funext fun i =>
    by simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i.property, mul_zero, sub_zero,
      Pi.zero_apply, Function.comp_apply] using congrFun h0 i.val
  refine Nat.cast_le.2 ((ceilDiv_le_iff_le_mul Fintype.card_pos).2 ?_)
  omega

/-- **Dimension of a residual code**: if `C` has minimum distance at least `d` over a finite field
`F` of size `q = |F|` and `c ∈ C` is a nonzero codeword with `(q - 1) * wt(c) < q * d`, then
`dim_F (residualLinear C c) + 1 = dim_F C`. -/
theorem finrank_residualLinear_add_one {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {C : Submodule F (ι → F)} {c : ι → F} (hc : c ∈ C) (hc0 : c ≠ 0) {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hw : (Fintype.card F - 1) * hammingNorm c < Fintype.card F * d) :
    Module.finrank F (residualLinear C c) + 1 = Module.finrank F C := by
  let resMap : C →ₗ[F] ({i : ι // c i = 0} → F) :=
    (LinearMap.funLeft F F (Subtype.val : {i : ι // c i = 0} → ι)).comp C.subtype
  have hrange : LinearMap.range resMap = residualLinear C c :=
    Submodule.ext fun _ => by
      simp only [resMap, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        Subtype.exists, exists_prop, mem_residualLinear]
      rfl
  have hker : LinearMap.ker resMap = F ∙ (⟨c, hc⟩ : C) := le_antisymm
    (fun xSub hxker => by_contra fun hx_not => by
      have hsum_ge := card_mul_le_of_forall_sub_smul_ne_zero xSub.property hc hd fun a h0 =>
        hx_not (Submodule.mem_span_singleton.2 ⟨a, Subtype.ext (sub_eq_zero.1 h0).symm⟩)
      rw [show xSub.val ∘ (Subtype.val : {i : ι // c i = 0} → ι) = 0 from hxker,
        hammingNorm_zero, mul_zero, zero_add] at hsum_ge
      omega)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (funext fun i => i.property))
  have hrn := LinearMap.finrank_range_add_finrank_ker resMap
  rwa [hrange, hker, finrank_span_singleton (show (⟨c, hc⟩ : C) ≠ 0 from
    fun h => hc0 (congrArg Subtype.val h))] at hrn

/-! ### The Griesmer bound -/

/-- **The Griesmer bound** (Griesmer 1960; Solomon and Stiffler 1965; [MacWilliamsSloane1977]):
for any linear code `C` of length `n = |ι|` and minimum distance at least `d` over a finite field
`F` of size `q = |F|`, `∑_{i < dim_F C} d ⌈/⌉ q ^ i ≤ n`. -/
theorem sum_ceilDiv_pow_le_card {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    ∑ i ∈ range (Module.finrank F C), d ⌈/⌉ Fintype.card F ^ i ≤ Fintype.card ι :=
  sum_ceilDiv_pow_le_card_of_forall_card_ne_zero C fun x hx hx0 =>
    Nat.cast_le.1 ((le_minDist_iff_hammingNorm C).1 hd x hx hx0)

/-- For `1 ≤ d`, `1 ≤ k`, and `1 ≤ q`, the Griesmer sum `∑_{i < k} d ⌈/⌉ q ^ i` is at least
`d + (k - 1)`, showing that `sum_ceilDiv_pow_le_card` refines the linear Singleton bound
`k + d ≤ n + 1`. -/
theorem add_sub_one_le_sum_ceilDiv_pow {d k q : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    d + (k - 1) ≤ ∑ i ∈ range k, d ⌈/⌉ q ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [sum_range_succ', pow_zero, ceilDiv_one, add_tsub_cancel_right, add_comm _ d]
  exact Nat.add_le_add_left (le_trans (by simp) (sum_le_sum fun i _ =>
    Nat.pos_of_ne_zero fun h0 => by
      have := (ceilDiv_le_iff_le_mul (pow_pos (by omega) (i + 1))).1 h0.le
      omega)) d

/-! ### `$q$-ary simplex codes and tightness of the Griesmer bound -/

/-- Normalized projective points in `Fin k → F`: vectors whose first nonzero entry is `1`. -/
abbrev SimplexPoint (F : Type*) [Zero F] [One F] (k : ℕ) : Type _ :=
  {v : Fin k → F // ∃ i : Fin k, v i = 1 ∧ ∀ j < i, v j = 0}

private theorem simplexPoint_smul_ne_zero {F : Type*} [Field F] {k : ℕ}
    (p : SimplexPoint F k) (u : Fˣ) : (u : F) • p.val ≠ 0 := by
  obtain ⟨i, hi1, -⟩ := p.property
  exact fun h0 => u.ne_zero <| by
    simpa only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, Pi.zero_apply] using congrFun h0 i

private noncomputable def simplexPointProdUnitsEquivNeZero (F : Type*) [Field F] [DecidableEq F]
    (k : ℕ) : SimplexPoint F k × Fˣ ≃ {w : Fin k → F // w ≠ 0} where
  toFun pu := ⟨(pu.2 : F) • pu.1.val, simplexPoint_smul_ne_zero pu.1 pu.2⟩
  invFun w :=
    let S : Finset (Fin k) := univ.filter fun i => w.val i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 w.property; exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    let i₀ : Fin k := S.min' hS
    have hi₀ : w.val i₀ ≠ 0 := (mem_filter.1 (S.min'_mem hS)).2
    ⟨⟨(w.val i₀)⁻¹ • w.val, i₀, by simp [hi₀], fun j hj => by
        have hj_not : j ∉ S := fun hjS => not_le_of_gt hj (S.min'_le j hjS)
        have hj0 : w.val j = 0 := not_not.1 fun hne => hj_not (mem_filter.2 ⟨mem_univ j, hne⟩)
        simp [hj0]⟩,
      Units.mk0 (w.val i₀) hi₀⟩
  left_inv := by
    rintro ⟨⟨v, i, hi1, hzero⟩, u⟩
    dsimp only
    set w : Fin k → F := (u : F) • v
    let S : Finset (Fin k) := univ.filter fun idx => w idx ≠ 0
    have hiS : i ∈ S := mem_filter.2 ⟨mem_univ _, by simp [w, hi1, u.ne_zero]⟩
    have hmin_eq : S.min' ⟨i, hiS⟩ = i :=
      le_antisymm (S.min'_le i hiS) (not_lt.1 fun hlt' => by
        have hmem := (mem_filter.1 (S.min'_mem ⟨i, hiS⟩)).2
        simp [w, hzero _ hlt'] at hmem)
    have hwi : w (S.min' ⟨i, hiS⟩) = (u : F) := by rw [hmin_eq]; simp [w, hi1]
    refine Prod.ext (Subtype.ext ?_) (Units.ext hwi)
    change (w (S.min' _))⁻¹ • w = v
    rw [hwi, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
  right_inv := by
    rintro ⟨w, hw⟩
    ext idx
    dsimp only [Units.val_mk0]
    simp only [Pi.smul_apply, smul_eq_mul]
    set S : Finset (Fin k) := univ.filter fun i => w i ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw; exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    rw [← mul_assoc, mul_inv_cancel₀ (mem_filter.1 (S.min'_mem hS)).2, one_mul]

/-- Over a finite field `F` of size `q = |F|`, there are `∑_{i < k} q ^ i = (q ^ k - 1) / (q - 1)`
normalized projective points in `SimplexPoint F k`. -/
theorem card_simplexPoint (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype.card (SimplexPoint F k) = ∑ i ∈ range k, Fintype.card F ^ i := by
  have hbij := Fintype.card_congr (simplexPointProdUnitsEquivNeZero F k)
  rw [Fintype.card_prod, Fintype.card_units, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fun, Fintype.card_fin] at hbij
  refine Nat.mul_right_cancel (m := Fintype.card F - 1) (Nat.sub_pos_of_lt Fintype.one_lt_card) ?_
  zify [Fintype.one_lt_card.le, Nat.one_le_pow k (Fintype.card F) Fintype.card_pos] at hbij ⊢
  rw [hbij]
  simpa using (geom_sum_mul (Fintype.card F : ℤ) k).symm

/-- Linear encoding map of the `$q$-ary simplex code`: evaluates `x : Fin k → F` by dot product on
each normalized projective point `p : SimplexPoint F k`. -/
@[expose] def simplexEncode (F : Type*) [Field F] (k : ℕ) :
    (Fin k → F) →ₗ[F] (SimplexPoint F k → F) where
  toFun x p := x ⬝ᵥ p.val
  map_add' x y := funext fun p => add_dotProduct x y p.val
  map_smul' c x := funext fun p => smul_dotProduct c x p.val

@[simp]
theorem simplexEncode_apply {F : Type*} [Field F] {k : ℕ} (x : Fin k → F) (p : SimplexPoint F k) :
    simplexEncode F k x p = x ⬝ᵥ p.val :=
  rfl

/-- The `$q$-ary simplex code` of dimension `k` over `F`, as a submodule of
`SimplexPoint F k → F`. -/
def simplexCode (F : Type*) [Field F] (k : ℕ) : Submodule F (SimplexPoint F k → F) :=
  LinearMap.range (simplexEncode F k)

@[simp]
theorem mem_simplexCode {F : Type*} [Field F] {k : ℕ} {w : SimplexPoint F k → F} :
    w ∈ simplexCode F k ↔ ∃ x : Fin k → F, simplexEncode F k x = w :=
  Iff.rfl

/-- `simplexEncode F k` is injective over every field `F`. -/
theorem simplexEncode_injective (F : Type*) [Field F] (k : ℕ) :
    Function.Injective (simplexEncode F k) := fun _ _ hxy => by
  classical
  funext i
  have heval := congrFun hxy
    ⟨Pi.single i 1, i, Pi.single_eq_same i 1, fun _ hj => Pi.single_eq_of_ne hj.ne 1⟩
  simpa only [simplexEncode_apply, dotProduct_single, mul_one] using heval

/-- The `$q$-ary simplex code` `simplexCode F k` has dimension `k`. -/
@[simp]
theorem finrank_simplexCode (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (simplexCode F k) = k := by
  rw [simplexCode, LinearMap.finrank_range_of_inj (simplexEncode_injective F k),
    Module.finrank_fin_fun]

/-- **Constant weight of `$q$-ary simplex codewords**: over a finite field `F` of size `q = |F|`,
every nonzero message `x : Fin k → F` encodes to a codeword of Hamming weight `q ^ (k - 1)`. -/
theorem hammingNorm_simplexEncode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {x : Fin k → F} (hx : x ≠ 0) :
    hammingNorm (simplexEncode F k x) = Fintype.card F ^ (k - 1) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.1 hx
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin k → F))) (x ⬝ᵥ · = 0)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin,
    show #{w : Fin k → F | x ⬝ᵥ w = 0} = Fintype.card F ^ (k - 1) by
      simpa only [dotProduct_comm x, Fintype.card_fin] using Finset.card_filter_dotProduct_eq hx 0,
    show Fintype.card F ^ k = Fintype.card F ^ (k - 1) * Fintype.card F by
      rw [← pow_succ, Nat.sub_add_cancel (Fin.pos i₀)]] at hpart
  let e := simplexPointProdUnitsEquivNeZero F k
  have hbij : #{w : Fin k → F | x ⬝ᵥ w ≠ 0} =
      hammingNorm (simplexEncode F k x) * (Fintype.card F - 1) := by
    rw [show hammingNorm (simplexEncode F k x) * (Fintype.card F - 1) =
        #((univ.filter fun p : SimplexPoint F k => simplexEncode F k x p ≠ 0) ×ˢ
          (univ : Finset Fˣ)) by
      rw [card_product, card_univ, Fintype.card_units]
      rfl]
    refine (card_bij (fun pu _ => (e pu).val)
      (fun pu hpu => mem_filter.2 ⟨mem_univ _, by
        simpa [e, simplexPointProdUnitsEquivNeZero, dotProduct_smul, pu.2.ne_zero] using
          (mem_filter.1 (mem_product.1 hpu).1).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun w hw => ?_).symm
    have hw0 := (mem_filter.1 hw).2
    refine ⟨e.symm ⟨w, fun h0 => hw0 (by simp [h0])⟩,
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩, by simp⟩
    have hmul : ((e (e.symm ⟨w, fun h0 => hw0 (by simp [h0])⟩)).val) = w := by simp
    rw [← hmul] at hw0
    exact fun hz => hw0 (by
      change x ⬝ᵥ ((e.symm _).2.val • (e.symm _).1.val) = 0
      rw [dotProduct_smul, smul_eq_mul, show x ⬝ᵥ (e.symm _).1.val = 0 from hz, mul_zero])
  refine Nat.mul_right_cancel (Nat.sub_pos_of_lt Fintype.one_lt_card) (hbij.symm.trans ?_)
  rw [Nat.mul_sub_one, ← hpart, Nat.add_sub_cancel_left]

/-- For `k ≥ 1`, the `$q$-ary simplex code` `simplexCode F k` has minimum distance `q ^ (k - 1)`. -/
@[simp]
theorem minDist_simplexCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (hk : 1 ≤ k) :
    minDist (simplexCode F k : Set (SimplexPoint F k → F)) = Fintype.card F ^ (k - 1) := by
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm (simplexCode F k)).2 fun w hw hw0 =>
    let ⟨x, hx⟩ := mem_simplexCode.1 hw
    mod_cast (hx ▸ hammingNorm_simplexEncode fun h0 => hw0 (by simp [← hx, h0])).ge)
  have hx₀ : (Pi.single ⟨0, hk⟩ (1 : F) : Fin k → F) ≠ 0 :=
    fun h => (one_ne_zero (α := F)) (by simpa using congrFun h ⟨0, hk⟩)
  exact mod_cast (by
    simpa only [hammingDist_zero_right, hammingNorm_simplexEncode hx₀] using
      minDist_le_hammingDist (mem_simplexCode.2 ⟨_, rfl⟩) (simplexCode F k).zero_mem
        fun h => hx₀ (simplexEncode_injective F k (h.trans (simplexEncode F k).map_zero.symm)) :
    minDist (simplexCode F k : Set (SimplexPoint F k → F)) ≤ (Fintype.card F ^ (k - 1) : ℕ))

/-- **Tightness of the Griesmer bound**: for every finite field `F` and every dimension `k ≥ 1`,
`simplexCode F k` meets `sum_ceilDiv_pow_le_card` with exact equality. -/
theorem sum_ceilDiv_pow_simplexCode (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ i ∈ range (Module.finrank F (simplexCode F k)),
        Fintype.card F ^ (k - 1) ⌈/⌉ Fintype.card F ^ i =
      Fintype.card (SimplexPoint F k) := by
  rw [finrank_simplexCode, card_simplexPoint, ← sum_range_reflect (fun i => Fintype.card F ^ i) k]
  refine sum_congr rfl fun i hi => ?_
  rw [show Fintype.card F ^ (k - 1) = Fintype.card F ^ i • Fintype.card F ^ (k - 1 - i) by
      rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (by have := mem_range.1 hi; omega)],
    smul_ceilDiv (pow_pos Fintype.card_pos i)]

end Cslib.Code
