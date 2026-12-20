/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.ManinHeight
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Twists over `k(T)` and Manin's parallelogram law

Let `E` be a Weierstrass curve over a field `k`, let `D ≠ 0` in `k[T]`, and let `W` be a curve
over `k(T)` whose `b`-invariants are those of `E` times `D`, `D²`, `D³` and `D⁴`
(`Cslib.ForMathlib.WeierstrassCurve.Manin.HasScaledBInvariants`). Manin's height of a point of `W`
is `d P = max (deg r) (deg s)` where `x(P) / D = r / s` in lowest terms (and `d 0 = 0`). When
`Δ(E) ≠ 0` it satisfies the exact parallelogram law `d (P + Q) + d (P - Q) = 2 d P + 2 d Q`. The
proof conjugates Stoll's identity `WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x`
on `W` by `Λ = diag(1, D, D²)`, which turns it into the add-sub map of `E` applied to primitive
triples over `k[T]` (the add-sub map only involves the `b`-invariants), and then compares heights.
If `d Q = 1`, the law forces `d (P - n • Q) = n² + S n + d P` with `S = d (P - Q) - d P - 1`, and
evaluating at the integers nearest the vertex gives `S² ≤ 4 d P`. If the two nearest
integers are equally close, their corresponding points differ by `Q` and cannot both have
height zero by the parallelogram law.

Over a finite field `F` with `q` elements, the height of `P - Q` for a Frobenius point `P` is the
height of a fraction `N / (T^q - T)²`, which
`Cslib.ForMathlib.WeierstrassCurve.Manin.d_some_eq_sum_add_one` reads off from the divisibility of
`N` by powers of each `T - c`.

The basic example is the quadratic twist of `Y² = g(X)`, `g = X³ + α X² + β X + γ`, by `D = g(T)`:
the curve `Y² = X³ + α D X² + β D² X + γ D³` over `k(T)`. The map `(x, y) ↦ (x / D, y / D²)`
identifies it with `D Y² = g(X)`, which contains the generic point `P₀ = (D T, D²)`.

## Main definitions

* `Cslib.ForMathlib.WeierstrassCurve.Manin.HasScaledBInvariants`: the `b`-invariants of `W` are
  those of `E` scaled by `D`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.xPair`, `Cslib.ForMathlib.WeierstrassCurve.Manin.d`: the
  reduced pair of `x / D` and Manin's height.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.twistPoly`,
  `Cslib.ForMathlib.WeierstrassCurve.Manin.twist`: the quadratic twist of `Y² = g(X)` by `g(T)`
  over `k[T]` and over `k(T)`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.P₀`: the point `(D T, D²)` of the twist.

## Main results

* `Cslib.ForMathlib.WeierstrassCurve.Manin.parallelogram`:
  `d (P + Q) + d (P - Q) = 2 d P + 2 d Q`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.d_sub_zsmul`: if `d Q = 1`, then
  `d (P - n • Q) = n² + S n + d P`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.sq_le_of_d_eq_one`: if `d Q = 1`, then `S² ≤ 4 d P`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.d_some_eq_sum_add_one`: the height of a point with
  `x / D = N / (T^q - T)²`.
* `Cslib.ForMathlib.WeierstrassCurve.Manin.hasScaledBInvariants_twist`,
  `Cslib.ForMathlib.WeierstrassCurve.Manin.d_P₀`: the quadratic twist of `Y² = g(X)` has the
  required scaled invariants, and `d P₀ = 1`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2. The implementation
  notes of `ManinHeight` explain how this development follows it.
-/

public section

noncomputable section

open Polynomial

namespace Cslib.ForMathlib.WeierstrassCurve.Manin

open _root_.WeierstrassCurve

variable {k : Type*} [Field k]

/-! ### Twists and Manin's height -/

/-- The relation used in Manin's height law. For nonzero `D : k[T]`, the `b`-invariants
of `W` over `k(T)` are those of `E` over `k` multiplied by `D`, `D²`, `D³` and `D⁴`,
respectively. This records the coefficient identities needed for the add-sub map. -/
structure HasScaledBInvariants (W : WeierstrassCurve (RatFunc k)) (E : WeierstrassCurve k)
    (D : k[X]) : Prop where
  ne_zero : D ≠ 0
  b₂_eq : W.b₂ = algebraMap k[X] (RatFunc k) (D * C E.b₂)
  b₄_eq : W.b₄ = algebraMap k[X] (RatFunc k) (D ^ 2 * C E.b₄)
  b₆_eq : W.b₆ = algebraMap k[X] (RatFunc k) (D ^ 3 * C E.b₆)
  b₈_eq : W.b₈ = algebraMap k[X] (RatFunc k) (D ^ 4 * C E.b₈)

variable {W : WeierstrassCurve (RatFunc k)} {E : WeierstrassCurve k} {D : k[X]}

variable (D) in
/-- For `D ≠ 0`, the reduced pair `(num, denom)` of `x / D` at an affine point `(x, y)`
of `W`, and `(1, 0)` at infinity. Division in `RatFunc k` gives zero at an affine point
when `D = 0`. -/
def xPair : W.toAffine.Point → k[X] × k[X]
  | .zero => (1, 0)
  | .some x _ _ => ((x / algebraMap k[X] (RatFunc k) D).num,
      (x / algebraMap k[X] (RatFunc k) D).denom)

variable (D) in
/-- For `D ≠ 0`, Manin's height of a point of `W`: `max (deg r) (deg s)` for
`x / D = r / s` in lowest terms, and `0` at infinity. For `D = 0` the value is always `0`. -/
def d (P : W.toAffine.Point) : ℕ := max (xPair D P).1.natDegree (xPair D P).2.natDegree

variable (D) in
lemma xPair_some {x y : RatFunc k} (h : W.toAffine.Nonsingular x y) :
    xPair D (.some x y h) = ((x / algebraMap k[X] (RatFunc k) D).num,
      (x / algebraMap k[X] (RatFunc k) D).denom) := by
  simp only [xPair]

variable (D) in
lemma isCoprime_xPair (P : W.toAffine.Point) : IsCoprime (xPair D P).1 (xPair D P).2 := by
  cases P with
  | zero => exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom _

/-- The height of an affine point depends only on `x / D`. -/
lemma d_some_eq_of_div {x y : RatFunc k} (h : W.toAffine.Nonsingular x y) {r : RatFunc k}
    (hx : x / algebraMap k[X] (RatFunc k) D = r) :
    d D (.some x y h) = max r.num.natDegree r.denom.natDegree := by
  rw [d, xPair_some, hx]

/-- A point with `x`-coordinate `D f` for a polynomial `f` has height `deg f`. -/
lemma d_some_of_x_eq (hD : D ≠ 0) {x y : RatFunc k} (h : W.toAffine.Nonsingular x y) (f : k[X])
    (hx : x = algebraMap k[X] (RatFunc k) (D * f)) : d D (.some x y h) = f.natDegree := by
  rw [d_some_eq_of_div h (r := algebraMap k[X] (RatFunc k) f) (by
      rw [hx, map_mul, mul_div_cancel_left₀ _
        ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hD)]),
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

/-! ### The parallelogram law -/

/-- The components of `addSubMap` are homogeneous quadratics. -/
private lemma eval₂_smul_addSubMap {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (c : S) (v : Fin 3 → S) (j : Fin 3) :
    MvPolynomial.eval₂ f (c • v) (W.addSubMap j) =
      c ^ 2 * MvPolynomial.eval₂ f v (W.addSubMap j) := by
  fin_cases j <;> simp [addSubMap] <;> ring

variable (D) in
/-- The diagonal `![1, D, D²]` of the conjugation `Λ` between `W` and `E`. -/
private def twistScale : Fin 3 → RatFunc k :=
  ![1, algebraMap k[X] (RatFunc k) D, algebraMap k[X] (RatFunc k) D ^ 2]

/-- The add-sub map of `E` at `Λ u` is `Λ` applied to the add-sub map of `W` at `u`. -/
private lemma eval₂_addSubMap_twistScale (hW : HasScaledBInvariants W E D) (u : Fin 3 → RatFunc k)
    (j : Fin 3) :
    MvPolynomial.eval₂ ((algebraMap k[X] (RatFunc k)).comp C)
        (fun i ↦ twistScale D i * u i) (E.addSubMap j) =
      twistScale D j * MvPolynomial.eval u (W.addSubMap j) := by
  fin_cases j <;>
    simp [addSubMap, twistScale, hW.b₂_eq, hW.b₄_eq, hW.b₆_eq, hW.b₈_eq, map_ofNat] <;> ring

/-- `(xRep P 0, D · xRep P 1)` is a nonzero multiple of the reduced pair `xPair D P`. -/
private lemma exists_xRep_eq (hD : D ≠ 0) (P : W.toAffine.Point) :
    ∃ l : RatFunc k, l ≠ 0 ∧ P.xRep 0 = l * algebraMap k[X] (RatFunc k) (xPair D P).1 ∧
      algebraMap k[X] (RatFunc k) D * P.xRep 1 = l * algebraMap k[X] (RatFunc k) (xPair D P).2 := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by simp [← _root_.WeierstrassCurve.Affine.Point.zero_def, xPair],
      by simp [← _root_.WeierstrassCurve.Affine.Point.zero_def, xPair]⟩
  | some x y h =>
    simp only [_root_.WeierstrassCurve.Affine.Point.xRep_some, xPair_some, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    have hD' : algebraMap k[X] (RatFunc k) D ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hD
    set z := x / algebraMap k[X] (RatFunc k) D
    have hb : algebraMap k[X] (RatFunc k) z.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (RatFunc.denom_ne_zero _)
    refine ⟨algebraMap k[X] (RatFunc k) D / algebraMap k[X] (RatFunc k) z.denom,
      div_ne_zero hD' hb, ?_, by field_simp⟩
    rw [show x = algebraMap k[X] (RatFunc k) D * z by dsimp [z]; field_simp]
    conv_lhs => rw [← RatFunc.num_div_denom z]
    field_simp

/-- `Λ · sym2x P Q` is a nonzero multiple of the primitive triple
`sym2Pair (xPair D P) (xPair D Q)`. -/
private lemma exists_twistScale_sym2x (hD : D ≠ 0) (P Q : W.toAffine.Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧ (fun i ↦ twistScale D i * P.sym2x Q i) =
      c • fun i ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair D P).1 (xPair D P).2 (xPair D Q).1 (xPair D Q).2 i) := by
  obtain ⟨l, hl, h0, h1⟩ := exists_xRep_eq hD P
  obtain ⟨l', hl', h0', h1'⟩ := exists_xRep_eq hD Q
  refine ⟨l * l', mul_ne_zero hl hl', ?_⟩
  funext i
  fin_cases i
  · simp [twistScale, _root_.WeierstrassCurve.Affine.Point.sym2x_eq, sym2Pair, h0, h0']
    ring
  · simp only [twistScale, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      _root_.WeierstrassCurve.Affine.Point.sym2x_eq, Nat.succ_eq_add_one, Nat.reduceAdd, sym2Pair,
      Pi.smul_apply, map_add, map_mul, smul_eq_mul]
    linear_combination Q.xRep 0 * h1 + P.xRep 0 * h1' +
      l' * algebraMap k[X] (RatFunc k) (xPair D Q).2 * h0 +
      l * algebraMap k[X] (RatFunc k) (xPair D P).2 * h0'
  · simp only [twistScale, Fin.reduceFinMk, Matrix.cons_val,
      _root_.WeierstrassCurve.Affine.Point.sym2x_eq, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, sym2Pair, Pi.smul_apply, map_mul, smul_eq_mul]
    linear_combination (algebraMap k[X] (RatFunc k) D * Q.xRep 1) * h1 +
      l * algebraMap k[X] (RatFunc k) (xPair D P).2 * h1'

open scoped Classical in
/-- Stoll's identity conjugated by `Λ`: the add-sub map of `E` over `k[T]`, applied to the triple
of `(P, Q)`, is proportional to the triple of `(P + Q, P - Q)`. -/
private lemma exists_smul_eq_addSubMap (hW : HasScaledBInvariants W E D) (P Q : W.toAffine.Point) :
    ∃ s : RatFunc k, s • (fun j ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair D (P + Q)).1 (xPair D (P + Q)).2 (xPair D (P - Q)).1
          (xPair D (P - Q)).2 j)) =
      fun j ↦ algebraMap k[X] (RatFunc k) (MvPolynomial.eval
        (sym2Pair (xPair D P).1 (xPair D P).2 (xPair D Q).1 (xPair D Q).2)
        ((E.map C).addSubMap j)) := by
  obtain ⟨t, -, hts⟩ := _root_.WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  obtain ⟨c, hc, hcS⟩ := exists_twistScale_sym2x hW.ne_zero P Q
  obtain ⟨c', -, hcS'⟩ := exists_twistScale_sym2x hW.ne_zero (P + Q) (P - Q)
  refine ⟨t * c' / c ^ 2, funext fun j ↦ ?_⟩
  have h2 := congrFun hcS' j
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc), addSubMap_map, MvPolynomial.eval_map,
    MvPolynomial.eval₂_comp_left, mul_comm _ (c ^ 2), ← eval₂_smul_addSubMap, Function.comp_def,
    ← hcS, eval₂_addSubMap_twistScale hW, ← congrFun hts j, mul_assoc t, ← h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open scoped Classical in
/-- **Manin's parallelogram law.** On a twist, `d (P + Q) + d (P - Q) = 2 d P + 2 d Q` for all
points `P` and `Q`. -/
theorem parallelogram (hW : HasScaledBInvariants W E D) (hΔ : E.Δ ≠ 0) (P Q : W.toAffine.Point) :
    d D (P + Q) + d D (P - Q) = 2 * d D P + 2 * d D Q := by
  obtain ⟨s, hs⟩ := exists_smul_eq_addSubMap hW P Q
  have hw := isPrim_sym2Pair (isCoprime_xPair D P) (isCoprime_xPair D Q)
  have h := hgt_eq_of_smul_eq
    (isPrim_sym2Pair (isCoprime_xPair D (P + Q)) (isCoprime_xPair D (P - Q)))
    (isPrim_addSubMap E hΔ hw) hs
  rw [hgt_addSubMap _ hΔ hw, hgt_sym2Pair (isCoprime_xPair _ _) (isCoprime_xPair _ _),
    hgt_sym2Pair (isCoprime_xPair _ _) (isCoprime_xPair _ _)] at h
  simp only [d]
  omega

/-! ### Manin's closed form and the discriminant bound -/

/-- Two functions `ℤ → ℤ` that satisfy `f (m + 1) + f (m - 1) = 2 f m + 2` and agree at `0` and
`1` agree everywhere. -/
private lemma eq_of_rec {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ m, f (m + 1) + f (m - 1) = 2 * f m + 2)
    (hg : ∀ m, g (m + 1) + g (m - 1) = 2 * g m + 2) (n : ℤ) : f n = g n := by
  suffices h : f n = g n ∧ f (n + 1) = g (n + 1) from h.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    have a := hf ((i : ℤ) + 1)
    have b := hg ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at a b
    exact ⟨ih.2, by omega⟩
  | pred i ih =>
    rw [sub_add_cancel]
    exact ⟨by linarith [hf (-(i : ℤ)), hg (-(i : ℤ)), ih.1], ih.1⟩

open scoped Classical in
/-- **Manin's closed form.** If `d Q = 1`, then `d (P - n • Q) = n² + S n + d P` for every integer
`n`, where `S = d (P - Q) - d P - 1`. This is a two-sided induction from the parallelogram law
applied to `P - n • Q` and `Q`. -/
theorem d_sub_zsmul (hW : HasScaledBInvariants W E D) (hΔ : E.Δ ≠ 0) {P Q : W.toAffine.Point}
    (hQ : d D Q = 1) (n : ℤ) :
    (d D (P - n • Q) : ℤ) = n ^ 2 + ((d D (P - Q) : ℤ) - d D P - 1) * n + d D P := by
  refine eq_of_rec (f := fun n ↦ (d D (P - n • Q) : ℤ))
    (g := fun n ↦ n ^ 2 + ((d D (P - Q) : ℤ) - d D P - 1) * n + d D P)
    (by simp only [zero_zsmul, sub_zero]; ring) (by simp only [one_zsmul]; ring)
    (fun m ↦ ?_) (fun _ ↦ by ring) n
  have h := parallelogram hW hΔ (P - m • Q) Q
  have e1 : P - m • Q + Q = P - (m - 1) • Q := by rw [sub_zsmul, one_zsmul]; abel
  have e2 : P - m • Q - Q = P - (m + 1) • Q := by rw [add_zsmul, one_zsmul]; abel
  rw [hQ, e1, e2] at h
  omega

open scoped Classical in
/-- **Manin's discriminant bound.** If `d Q = 1`, then `S = d (P - Q) - d P - 1` satisfies
`S² ≤ 4 d P`. For odd `S`, the two minimizing integers correspond to points differing by `Q`.
The parallelogram law and `d Q = 1` prevent both heights from vanishing. -/
theorem sq_le_of_d_eq_one (hW : HasScaledBInvariants W E D) (hΔ : E.Δ ≠ 0) {P Q : W.toAffine.Point}
    (hQ : d D Q = 1) :
    ((d D (P - Q) : ℤ) - d D P - 1) ^ 2 ≤ 4 * d D P := by
  set S : ℤ := (d D (P - Q) : ℤ) - d D P - 1
  have height (n : ℤ) : (d D (P - n • Q) : ℤ) = n ^ 2 + S * n + d D P :=
    d_sub_zsmul hW hΔ hQ n
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' S
  · have h := height (-k)
    rw [hk] at h ⊢
    nlinarith only [h, Nat.cast_nonneg (α := ℤ) (d D (P - (-k) • Q))]
  · let U := P - (-(k + 1)) • Q
    let V := P - (-k) • Q
    have hU := height (-(k + 1))
    have hV := height (-k)
    rw [hk] at hU hV ⊢
    change (d D U : ℤ) = _ at hU
    change (d D V : ℤ) = _ at hV
    have hdiff : U - V = Q := by
      dsimp only [U, V]
      rw [neg_zsmul, neg_zsmul, sub_neg_eq_add, sub_neg_eq_add, add_zsmul, one_zsmul]
      abel
    have h := parallelogram hW hΔ U V
    rw [hdiff, hQ] at h
    have hpos : 0 < (d D U : ℤ) + d D V := by
      exact_mod_cast (show 0 < d D U + d D V by lia)
    have hq : k * (k + 1) < (d D P : ℤ) := by
      nlinarith only [hU, hV, hpos]
    nlinarith only [hq]

/-! ### Heights of fractions with denominator `(T^q - T)²` -/

/-- If `x = M / H` with `M` and `H` nonzero and coprime, then the reduced numerator and
denominator of `x` have the degrees of `M` and `H`. -/
private lemma natDegree_num_denom_of_eq_div {x : RatFunc k} {M H : k[X]} (hM : M ≠ 0)
    (hH : H ≠ 0) (hMH : IsCoprime M H)
    (hx : x = algebraMap k[X] (RatFunc k) M / algebraMap k[X] (RatFunc k) H) :
    x.num.natDegree = M.natDegree ∧ x.denom.natDegree = H.natDegree := by
  have e : x.num * H = M * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hH).2 hx
  have h1 : x.denom ∣ H :=
    (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨M, by rw [e, mul_comm]⟩
  have h2 : H ∣ x.denom := hMH.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← e, mul_comm]⟩
  have hdeg : x.denom.natDegree = H.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2))
  refine ⟨?_, hdeg⟩
  have hx0 : x ≠ 0 := hx ▸ div_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hM)
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hH)
  have := congrArg natDegree e
  rw [natDegree_mul (RatFunc.num_ne_zero hx0) hH, natDegree_mul hM (RatFunc.denom_ne_zero x),
    hdeg] at this
  omega

section FiniteField

variable {F : Type*} [Field F] [Fintype F]

/-- `X ^ q - X = ∏ c, (X - C c)` over `F`. -/
private lemma X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroots := FiniteField.roots_X_pow_card_sub_X F
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (R := F) <| by
      rw [degree_X]
      exact_mod_cast h1)
    (by rw [hroots, natDegree_X_pow_sub_X h1, Finset.card_val, Finset.card_univ])
  rw [← hprod, hroots]
  rfl

/-- Every `X - C c` divides `X ^ q - X` over `F`. -/
lemma X_sub_C_dvd_X_pow_card_sub_X (c : F) : X - C c ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

variable {W : WeierstrassCurve (RatFunc F)} {D : F[X]}

/-- **The height of `N / (T^q - T)²`.** Let `e c ≤ 2` for `c ∈ F`, and let `N` have degree
`2 q + 1`, be divisible by `(T - c)^(2 - e c)` for every `c`, and not by `(T - c)^(3 - e c)` when
`e c ≠ 0`. Then `N / (T^q - T)²` reduces to `M / ∏_c (T - c)^(e c)` with `deg M = 1 + ∑_c e c`,
so a point with `x / D = N / (T^q - T)²` has height `∑_c e c + 1`. -/
theorem d_some_eq_sum_add_one {x y : RatFunc F} (h : W.toAffine.Nonsingular x y) (e : F → ℕ)
    (he : ∀ c, e c ≤ 2) {N : F[X]} (hN : N.natDegree = 2 * Fintype.card F + 1)
    (hdvd : ∀ c, (X - C c) ^ (2 - e c) ∣ N) (hndvd : ∀ c, e c ≠ 0 → ¬ (X - C c) ^ (3 - e c) ∣ N)
    (hx : x / algebraMap F[X] (RatFunc F) D = algebraMap F[X] (RatFunc F) N /
      algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)) :
    d D (.some x y h) = ∑ c, e c + 1 := by
  classical
  set G : F[X] := ∏ c, (X - C c) ^ (2 - e c)
  set H : F[X] := ∏ c, (X - C c) ^ e c
  have hGH : G * H = (X ^ Fintype.card F - X) ^ 2 := by
    rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [← pow_add, Nat.sub_add_cancel (he c)]
  have hG0 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)
  have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)
  obtain ⟨M, hM⟩ : G ∣ N := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hab).pow)
    fun c _ ↦ hdvd c
  have hN0 : N ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hM0 : M ≠ 0 := fun h0 ↦ hN0 (by rw [hM, h0, mul_zero])
  -- a factor `T - c` of `M` with `e c ≠ 0` would give `(T - c)^(3 - e c) ∣ N`
  have hMH : IsCoprime M H := by
    refine IsCoprime.prod_right fun c _ ↦ ?_
    rcases eq_or_ne (e c) 0 with h0 | h0
    · rw [h0, pow_zero]
      exact isCoprime_one_right
    refine IsCoprime.pow_right ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hc ↦ ?_).symm
    have hG : (X - C c) ^ (2 - e c) ∣ G :=
      Finset.dvd_prod_of_mem (fun c ↦ (X - C c) ^ (2 - e c)) (Finset.mem_univ c)
    refine hndvd c h0 ?_
    rw [hM, show 3 - e c = 2 - e c + 1 by have := he c; omega, pow_succ]
    exact mul_dvd_mul hG hc
  have hGι : algebraMap F[X] (RatFunc F) G ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hG0
  have hr : x / algebraMap F[X] (RatFunc F) D =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) H := by
    rw [hx, hM, ← hGH, map_mul, map_mul, mul_div_mul_left _ _ hGι]
  obtain ⟨h1, h2⟩ := natDegree_num_denom_of_eq_div hM0 hH0 hMH rfl
  rw [d_some_eq_of_div h hr, h1, h2]
  have hdegN := hN
  rw [hM, natDegree_mul hG0 hM0] at hdegN
  have hdegQ := congrArg natDegree hGH
  rw [natDegree_mul hG0 hH0, natDegree_pow, natDegree_X_pow_sub_X Fintype.one_lt_card] at hdegQ
  have hdegH : H.natDegree = ∑ c, e c := by
    rw [natDegree_prod_of_monic _ _ fun c _ ↦ (monic_X_sub_C c).pow _]
    simp
  rw [max_eq_left (by omega)]
  omega

end FiniteField

/-! ### The quadratic twist of `Y² = g(X)` and the point `P₀` -/

/-- The twist `Y² = X³ + α D X² + β D² X + γ D³` over `k[T]`, where `D = g(T)` for
`g = X³ + α X² + β X + γ`. -/
@[expose] def twistPoly (α β γ : k) : WeierstrassCurve k[X] :=
  ⟨0, C α * cubicPoly α β γ, 0, C β * cubicPoly α β γ ^ 2, C γ * cubicPoly α β γ ^ 3⟩

/-- The twist over `k(T) = RatFunc k`. -/
@[expose] def twist (α β γ : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly α β γ).map (algebraMap k[X] (RatFunc k))

variable (α β γ : k)

@[simp] lemma twistPoly_a₁ : (twistPoly α β γ).a₁ = 0 := rfl
@[simp] lemma twistPoly_a₂ : (twistPoly α β γ).a₂ = C α * cubicPoly α β γ := rfl
@[simp] lemma twistPoly_a₃ : (twistPoly α β γ).a₃ = 0 := rfl
@[simp] lemma twistPoly_a₄ : (twistPoly α β γ).a₄ = C β * cubicPoly α β γ ^ 2 := rfl
@[simp] lemma twistPoly_a₆ : (twistPoly α β γ).a₆ = C γ * cubicPoly α β γ ^ 3 := rfl

/-- The discriminant of the twist is `D⁶` times that of `Y² = g(X)`. -/
lemma twistPoly_Δ : (twistPoly α β γ).Δ = cubicPoly α β γ ^ 6 * C (ofCubic α β γ).Δ := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄,
    twistPoly_a₆, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆, map_add, map_sub,
    map_mul, map_neg, map_pow, map_ofNat, map_zero]
  ring

/-- The twist of `Y² = g(X)` by `D = g(T)` has the corresponding scaled `b`-invariants. -/
theorem hasScaledBInvariants_twist :
    HasScaledBInvariants (twist α β γ) (ofCubic α β γ) (cubicPoly α β γ) where
  ne_zero := cubicPoly_ne_zero α β γ
  b₂_eq := by
    rw [twist, map_b₂]
    congr 1
    simp only [b₂, twistPoly_a₁, twistPoly_a₂, ofCubic_a₁, ofCubic_a₂, map_add, map_mul, map_pow,
      map_ofNat, map_zero]
    ring
  b₄_eq := by
    rw [twist, map_b₄]
    congr 1
    simp only [b₄, twistPoly_a₁, twistPoly_a₃, twistPoly_a₄, ofCubic_a₁, ofCubic_a₃, ofCubic_a₄,
      map_add, map_mul, map_ofNat, map_zero]
    ring
  b₆_eq := by
    rw [twist, map_b₆]
    congr 1
    simp only [b₆, twistPoly_a₃, twistPoly_a₆, ofCubic_a₃, ofCubic_a₆, map_add, map_mul, map_pow,
      map_ofNat, map_zero]
    ring
  b₈_eq := by
    rw [twist, map_b₈]
    congr 1
    simp only [b₈, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄, twistPoly_a₆,
      ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆, map_add, map_sub, map_mul,
      map_pow, map_ofNat, map_zero]
    ring

/-- `(D T, D²)` lies on the twist over `k[T]`. -/
lemma equation_P₀ :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X) (cubicPoly α β γ ^ 2) := by
  rw [_root_.WeierstrassCurve.Affine.equation_iff]
  simp only [twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄, twistPoly_a₆]
  unfold cubicPoly
  ring

variable {α β γ}

lemma twistPoly_Δ_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) : (twistPoly α β γ).Δ ≠ 0 := by
  rw [twistPoly_Δ]
  exact mul_ne_zero (pow_ne_zero _ (cubicPoly_ne_zero α β γ)) (C_ne_zero.2 hΔ)

/-- A solution over `k[T]` of a curve with nonzero discriminant is a nonsingular point of the
same curve over `k(T)`. -/
lemma nonsingular_map_of_equation {V : WeierstrassCurve k[X]} (hΔ : V.Δ ≠ 0) {x y : k[X]}
    (h : V.toAffine.Equation x y) :
    (V.map (algebraMap k[X] (RatFunc k))).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  (V.toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((_root_.WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 h)

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)` when `Δ ≠ 0`. -/
lemma nonsingular_of_equation (hΔ : (ofCubic α β γ).Δ ≠ 0) {x y : k[X]}
    (h : (twistPoly α β γ).toAffine.Equation x y) :
    (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  nonsingular_map_of_equation (twistPoly_Δ_ne_zero hΔ) h

variable (α β γ) in
open scoped Classical in
/-- The point `P₀ = (D T, D²)` of the twist (`0` if these coordinates are singular, which does
not happen when `Δ ≠ 0`, see `P₀_eq`). -/
def P₀ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) (cubicPoly α β γ * X))
      (algebraMap k[X] (RatFunc k) (cubicPoly α β γ ^ 2)) then .some _ _ h else .zero

lemma P₀_eq (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₀ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₀ α β γ)) := by
  rw [P₀, dite_eq_left (nonsingular_of_equation hΔ (equation_P₀ α β γ))]

lemma algebraMap_cubicPoly_ne_zero (α β γ : k) :
    algebraMap k[X] (RatFunc k) (cubicPoly α β γ) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (cubicPoly_ne_zero α β γ)

/-- `d P₀ = 1`. -/
theorem d_P₀ (hΔ : (ofCubic α β γ).Δ ≠ 0) : d (cubicPoly α β γ) (P₀ α β γ) = 1 := by
  rw [P₀_eq hΔ, d_some_of_x_eq (cubicPoly_ne_zero α β γ) _ X rfl, natDegree_X]

end Cslib.ForMathlib.WeierstrassCurve.Manin
