/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.GaussJacobi

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Diagonal Projective Hypersurface Point Counts and Weil's Formula

Purely algebraic foundation (built on Mathlib's `MulChar` and `finJacobiSum`, with zero `ℝ` or `ℂ`
in any statement or proof term) for counting rational points on smooth diagonal projective
hypersurfaces `∑_{i : Fin (n + 1)} a i * x i ^ d = 0` in `ℙ ^ n(F)`:

* Computable affine-cone and projective point counts `affDiagConeCount` and `projDiagCount`,
  together with the exact `Fˣ`-scaling homogeneity relation `(q - 1) * #X(F) + 1 = #C(F)`.
* Primitive middle Betti number `weilDiagBetti n d`, admissible exponent tuples
  `WeilDiagAdmTuple n d`, exact cardinality `|WeilDiagAdmTuple n d| = weilDiagBetti n d`, integer
  identity, and monotonicity in `d`.
* Weil's (1949) exact Jacobi-sum projective point-count formula `projDiagCount_eq_jacobiSum`.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.affDiagConeCount`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount`: affine-cone and projective point counts.
* `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti`: primitive middle Betti number `B(n, d)`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.WeilDiagAdmTuple`: admissible exponent tuples in
  `(ZMod d) ^ (n + 1)`.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount_mul_pred_card`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.card_weilDiagAdmTuple`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_mul_eq`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.weilDiagBetti_mono`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.projDiagCount_eq_jacobiSum`.

## References

* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 11.
-/

public section

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v

/-! ### Affine-cone and projective diagonal point counts -/

/-- Computable affine-cone point count `#{x : Fin (n + 1) → F | ∑ i, a i * x i ^ d = 0}`. -/
@[expose] def affDiagConeCount (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) → F)).filter fun x =>
    ∑ i : Fin (n + 1), a i * x i ^ d = 0).card

/-- Computable projective point count `#X(F)` of the diagonal hypersurface
`∑ i : Fin (n + 1), a i * x i ^ d = 0` in `ℙ ^ n(F)` (`d ≥ 1`). -/
@[expose] def projDiagCount (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) (d : ℕ) : ℕ :=
  (affDiagConeCount F a d - 1) / (Fintype.card F - 1)

/-- Exact homogeneity relation `(q - 1) * projDiagCount F a d + 1 = affDiagConeCount F a d`
(free scaling action of `Fˣ` on nonzero zeros for every `d ≥ 1`). -/
theorem projDiagCount_mul_pred_card (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (a : Fin (n + 1) → F) {d : ℕ} (hd : 1 ≤ d) :
    (Fintype.card F - 1) * projDiagCount F a d + 1 = affDiagConeCount F a d := by
  let S : Finset (Fin (n + 1) → F) :=
    Finset.univ.filter fun x => ∑ i : Fin (n + 1), a i * x i ^ d = 0
  have h0_mem : (0 : Fin (n + 1) → F) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.sum_eq_zero fun i _ => by simp [zero_pow (by omega : d ≠ 0)]⟩
  let orb : (Fin (n + 1) → F) → Finset (Fin (n + 1) → F) := fun x =>
    Finset.univ.image fun u : Fˣ => u • x
  have hscale : ∀ (u : Fˣ) {x : Fin (n + 1) → F}, x ∈ S.erase 0 → u • x ∈ S.erase 0 := by
    intro u x hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx ⊢
    refine ⟨fun h0 => hx.1 (by simpa using congrArg (u⁻¹ • ·) h0), Finset.mem_univ _, ?_⟩
    have hsum : (∑ i : Fin (n + 1), a i * ((u • x) i) ^ d) =
        (u : F) ^ d * ∑ i : Fin (n + 1), a i * x i ^ d := by
      simp [Finset.mul_sum, Units.smul_def, mul_pow, mul_left_comm]
    rw [hsum, hx.2.2, mul_zero]
  have hfib : ∀ x ∈ S.erase 0, ((S.erase 0).filter fun y => orb y = orb x) = orb x := by
    intro x hx
    ext y
    simp only [Finset.mem_filter, orb, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hy⟩ => ?_, fun ⟨u, hu⟩ => ⟨hu ▸ hscale u hx, ?_⟩⟩
    · have hy_mem : y ∈ orb y := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
      simpa only [orb, hy, Finset.mem_image, Finset.mem_univ, true_and] using hy_mem
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hu, smul_smul]
      exact ⟨fun ⟨v, hv⟩ => ⟨v * u, hv⟩, fun ⟨v, hv⟩ => ⟨v * u⁻¹, by simp [hv]⟩⟩
  have hcard_erase : (S.erase 0).card = (Fintype.card F - 1) * ((S.erase 0).image orb).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := orb) (t := (S.erase 0).image orb)
      (fun x hx => Finset.mem_image_of_mem orb hx),
      Finset.sum_congr rfl (g := fun _ => Fintype.card F - 1) fun O hO => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hx)
        rw [hfib x hx, Finset.card_image_of_injective _ fun u₁ u₂ h =>
          Units.ext (mul_right_cancel₀ hi (congrFun h i)), Finset.card_univ, Fintype.card_units],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_S : affDiagConeCount F a d = (Fintype.card F - 1) * ((S.erase 0).image orb).card + 1 :=
    (Finset.card_erase_add_one h0_mem).symm.trans (by rw [hcard_erase])
  rw [projDiagCount, hcard_S, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]

/-! ### Primitive middle Betti number and admissible tuples -/

/-- Primitive middle Betti number `B(n, d) = ((d - 1) * ((d - 1) ^ n - (-1) ^ n)) / d` of a smooth
degree-`d` hypersurface in `ℙ ^ n` (e.g. `B(n, 1) = 0`, `B(2, 3) = 2`, `B(3, 4) = 21`). -/
@[expose] def weilDiagBetti (n d : ℕ) : ℕ :=
  (((d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n)) / (d : ℤ)).toNat

/-- Admissible exponent tuples `e : Fin (n + 1) → ZMod d` with every `e i ≠ 0` and
`∑ i, e i = 0`. -/
abbrev WeilDiagAdmTuple (n d : ℕ) : Type :=
  {e : Fin (n + 1) → ZMod d // (∀ i : Fin (n + 1), e i ≠ 0) ∧ ∑ i : Fin (n + 1), e i = 0}

private theorem card_weilDiagAdmTuple_rec {m d : ℕ} [NeZero d] :
    Fintype.card (WeilDiagAdmTuple m d) + Fintype.card (WeilDiagAdmTuple (m + 1) d) =
      (d - 1) ^ (m + 1) := by
  have hcard : Fintype.card (Fin (m + 1) → {x : ZMod d // x ≠ 0}) = (d - 1) ^ (m + 1) := by
    simp [Fintype.card_subtype_compl]
  rw [← hcard, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun
        | Sum.inl e => fun i => ⟨e.val i, e.property.left i⟩
        | Sum.inr e => fun i => ⟨e.val i.castSucc, e.property.left i.castSucc⟩
      invFun := fun y =>
        if hz : (∑ i : Fin (m + 1), (y i).val) = 0 then
          Sum.inl ⟨fun i => (y i).val, ⟨fun i => (y i).property, hz⟩⟩
        else
          Sum.inr ⟨Fin.snoc (fun i => (y i).val) (-(∑ i : Fin (m + 1), (y i).val)),
            ⟨Fin.lastCases (by simpa using neg_ne_zero.mpr hz)
              (fun i => by simpa using (y i).property),
             by simp [Fin.sum_univ_castSucc]⟩⟩
      left_inv := fun
        | Sum.inl e => by simp [e.property.right]
        | Sum.inr e => by
          have hlast : (∑ i : Fin (m + 1), e.val i.castSucc) + e.val (Fin.last (m + 1)) = 0 := by
            simpa only [Fin.sum_univ_castSucc] using e.property.right
          have hz_ne : (∑ i : Fin (m + 1), e.val i.castSucc) ≠ 0 := fun h0 =>
            e.property.left (Fin.last (m + 1)) (by simpa [h0] using hlast)
          simp only [dite_eq_right hz_ne, Sum.inr.injEq]
          refine Subtype.ext ?_
          change Fin.snoc (Fin.init e.val) (-(∑ i : Fin (m + 1), e.val i.castSucc)) = e.val
          rw [show -(∑ i : Fin (m + 1), e.val i.castSucc) = e.val (Fin.last (m + 1)) by
            linear_combination -hlast]
          exact Fin.snoc_init_self e.val
      right_inv := fun y => by
        dsimp only
        split_ifs
        · rfl
        · exact funext fun i => Subtype.ext (by simp) }

/-- Degree-`1` Betti number vanishes (`weilDiagBetti n 1 = 0`). -/
theorem weilDiagBetti_one (n : ℕ) : weilDiagBetti n 1 = 0 := by
  simp [weilDiagBetti]

private theorem card_and_mul_weilDiagBetti {n : ℕ} (_ : 0 ≤ n) {d : ℕ} [NeZero d] :
    Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d ∧
      (weilDiagBetti n d : ℤ) * (d : ℤ) =
        (d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) := by
  have hd_pos : 1 ≤ d := NeZero.one_le
  induction n with
  | zero =>
    have hc0 : Fintype.card (WeilDiagAdmTuple 0 d) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun e => e.property.left 0 (by simpa using e.property.right)⟩
    simp [hc0, weilDiagBetti]
  | succ n ih =>
    have hrec_z : (weilDiagBetti n d : ℤ) + (Fintype.card (WeilDiagAdmTuple (n + 1) d) : ℤ) =
        (d - 1 : ℤ) ^ (n + 1) := by
      have hz := congrArg (Nat.cast (R := ℤ)) (card_weilDiagAdmTuple_rec (m := n) (d := d))
      rw [(ih (Nat.zero_le n)).1] at hz
      simpa [Nat.cast_sub hd_pos] using hz
    have hc_int : (Fintype.card (WeilDiagAdmTuple (n + 1) d) : ℤ) * (d : ℤ) =
        (d - 1 : ℤ) * ((d - 1 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) := by
      linear_combination (d : ℤ) * hrec_z - (ih (Nat.zero_le n)).2
    have hb_eq : weilDiagBetti (n + 1) d = Fintype.card (WeilDiagAdmTuple (n + 1) d) := by
      rw [weilDiagBetti, ← hc_int, Int.mul_ediv_cancel _ (by exact_mod_cast NeZero.ne d),
        Int.toNat_natCast]
    exact ⟨hb_eq.symm, hb_eq ▸ hc_int⟩

/-- Exact cardinality `Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d` (`1 ≤ n`). -/
theorem card_weilDiagAdmTuple {n d : ℕ} (hn : 1 ≤ n) [NeZero d] :
    Fintype.card (WeilDiagAdmTuple n d) = weilDiagBetti n d :=
  (card_and_mul_weilDiagBetti ((Nat.zero_le 1).trans hn)).1

/-- Exact integer identity `weilDiagBetti n d * d = (d - 1) * ((d - 1) ^ n - (-1) ^ n)`. -/
theorem weilDiagBetti_mul_eq {n d : ℕ} (hn : 1 ≤ n) [NeZero d] :
    (weilDiagBetti n d : ℤ) * (d : ℤ) = (d - 1 : ℤ) * ((d - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) :=
  (card_and_mul_weilDiagBetti ((Nat.zero_le 1).trans hn)).2

/-- Monotonicity `weilDiagBetti n g ≤ weilDiagBetti n d` for `1 ≤ n` and `1 ≤ g ≤ d`. -/
theorem weilDiagBetti_mono {n g d : ℕ} (hn : 1 ≤ n) (hg : 1 ≤ g) (hgd : g ≤ d) :
    weilDiagBetti n g ≤ weilDiagBetti n d := by
  have hpos : 0 < n := hn
  clear hpos hn
  by_cases hg1 : g = 1
  · simp [hg1, weilDiagBetti_one]
  have hstep : ∀ (m x : ℕ), 2 ≤ x →
      weilDiagBetti (m + 2) x = (x - 1) ^ (m + 1) * (x - 2) + weilDiagBetti m x := by
    intro m x hx
    have : NeZero x := ⟨by omega⟩
    have h1 := (card_and_mul_weilDiagBetti (Nat.zero_le (m + 2)) (d := x)).2
    have h0 := (card_and_mul_weilDiagBetti (Nat.zero_le m) (d := x)).2
    zify [show 1 ≤ x by omega, hx]
    exact mul_right_cancel₀ (by positivity : (x : ℤ) ≠ 0) (by linear_combination h1 - h0)
  have h1 : ∀ x : ℕ, 1 ≤ x → weilDiagBetti 1 x = x - 1 := by
    intro x hx
    have : NeZero x := ⟨by omega⟩
    have hm := (card_and_mul_weilDiagBetti (Nat.zero_le 1) (d := x)).2
    zify [hx]
    exact mul_right_cancel₀ (by positivity : (x : ℤ) ≠ 0) (by linear_combination hm)
  induction n using Nat.twoStepInduction with
  | zero => simp [weilDiagBetti]
  | one => rw [h1 g hg, h1 d (hg.trans hgd)]; omega
  | more m ih _ =>
    rw [hstep m g (by omega), hstep m d (by omega)]
    gcongr

/-! ### Weil's exact Jacobi-sum projective point-count formula -/

private theorem range_and_card_ker_mul_of_cyclic {G H : Type*} [Group G] [Group H] [Fintype G]
    {g₀ : G} (hgen : ∀ u : G, u ∈ Subgroup.zpowers g₀) (f : G →* H) :
    f.range = Subgroup.zpowers (f g₀) ∧ Nat.card f.ker * orderOf (f g₀) = Fintype.card G := by
  have hr : f.range = Subgroup.zpowers (f g₀) :=
    le_antisymm
      (by rintro _ ⟨v, rfl⟩; obtain ⟨k, rfl⟩ := hgen v; exact ⟨k, (map_zpow f g₀ k).symm⟩)
      (Subgroup.zpowers_le.mpr ⟨g₀, rfl⟩)
  refine ⟨hr, ?_⟩
  rw [← Nat.card_zpowers, ← hr, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index, Nat.card_eq_fintype_card]

private theorem card_units_pow_eq_one (F : Type u) [Field F] [Fintype F]
    {d g : ℕ} [NeZero g] (hg : g = Nat.gcd d (Fintype.card F - 1)) :
    Nat.card (powMonoidHom (α := Fˣ) d).ker = g := by
  classical
  set M := Fintype.card F - 1
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  have hmul := (range_and_card_ker_mul_of_cyclic hgen_g₀ (powMonoidHom (α := Fˣ) d)).right
  rw [Fintype.card_units, powMonoidHom_apply, orderOf_pow, hord_g₀, Nat.gcd_comm, ← hg] at hmul
  have hg_dvd_M : g ∣ M := hg ▸ Nat.gcd_dvd_right d M
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hg_dvd_M) (NeZero.pos g))
    (hmul.trans (Nat.mul_div_cancel' hg_dvd_M).symm)

private theorem char_eq_one_iff_exists_pow {F : Type u} {L : Type v} [Field F] [Fintype F]
    [Field L] {d g : ℕ} [NeZero g] (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) (u : Fˣ) :
    χ_g u = 1 ↔ ∃ v : Fˣ, v ^ d = u := by
  classical
  set M := Fintype.card F - 1
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  have hφ_range := (range_and_card_ker_mul_of_cyclic hgen_g₀ (powMonoidHom (α := Fˣ) d)).left
  have hψ_mul := (range_and_card_ker_mul_of_cyclic hgen_g₀ χ_g.toUnitHom).right
  have hord_ψ : orderOf (χ_g.toUnitHom g₀) = g := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (Units.ext <| by
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← MulChar.pow_apply_coe, ← hord,
        pow_orderOf_eq_one, MulChar.one_apply_coe, Units.val_one]))
    (hord ▸ orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff hgen_g₀ _ _).mpr <| by
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← MulChar.coe_toUnitHom,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]))
  have hcard_ψker : Nat.card χ_g.toUnitHom.ker = M / g := Nat.eq_of_mul_eq_mul_right (NeZero.pos g)
    (by rw [← hord_ψ, hψ_mul, Fintype.card_units, hord_ψ,
      Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_right d M)])
  have hle : (powMonoidHom (α := Fˣ) d).range ≤ χ_g.toUnitHom.ker := by
    rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, powMonoidHom_apply,
      Units.val_pow_eq_pow_val, map_pow, Units.val_one, ← MulChar.pow_apply_coe,
      orderOf_dvd_iff_pow_eq_one.mp (hord.symm ▸ hg ▸ Nat.gcd_dvd_left d M), MulChar.one_apply_coe]
  have heq : (powMonoidHom (α := Fˣ) d).range = χ_g.toUnitHom.ker :=
    Subgroup.eq_of_le_of_card_ge hle <| by
      rw [hφ_range, Nat.card_zpowers, powMonoidHom_apply, orderOf_pow, hord_g₀, Nat.gcd_comm, ← hg,
        hcard_ψker]
  simpa only [MonoidHom.mem_range, powMonoidHom_apply, MonoidHom.mem_ker, Units.ext_iff,
    MulChar.coe_toUnitHom, Units.val_one] using SetLike.ext_iff.mp heq.symm u

/-- Character-sum formula for the number of `d`-th roots of `y` in a finite field `F` via any
order-`g` multiplicative character `χ_g` where `g = gcd(d, |F| - 1)`. -/
theorem card_pow_eq_char_sum {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {d g : ℕ} [NeZero g] (hd : 1 ≤ d) (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) (y : F) :
    (((Finset.univ : Finset F).filter fun x : F => x ^ d = y).card : L) =
      ∑ k : ZMod g, if k = 0 ∧ y = 0 then (1 : L) else (χ_g ^ ZMod.val k) y := by
  by_cases hy0 : y = 0
  · subst hy0
    have hlhs : ((Finset.univ : Finset F).filter fun x : F => x ^ d = 0) = {0} := by
      ext x
      simp [pow_eq_zero_iff (by omega : d ≠ 0)]
    rw [hlhs, Finset.card_singleton, Nat.cast_one, Fintype.sum_eq_single (0 : ZMod g)]
    · simp
    · exact fun k hk0 => by rw [ite_eq_right (fun h => hk0 h.1), MulChar.map_zero]
  let u : Fˣ := Units.mk0 y hy0
  have hrhs : (∑ k : ZMod g, if k = 0 ∧ y = 0 then (1 : L) else (χ_g ^ ZMod.val k) y) =
      ∑ r ∈ Finset.range g, χ_g u ^ r := by
    simp_rw [ite_eq_right (fun h : _ ∧ y = 0 => hy0 h.2), show y = u.val from rfl,
      MulChar.pow_apply_coe]
    exact Finset.sum_bij (fun k _ => ZMod.val k) (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
      (fun _ _ _ _ h => ZMod.val_injective g h)
      (fun r hr =>
        ⟨(r : ZMod g), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
      (fun _ _ => rfl)
  rw [hrhs]
  by_cases hχu : χ_g u = 1
  · obtain ⟨v₀, hv₀⟩ := (char_eq_one_iff_exists_pow hg hord u).mp hχu
    have hfib_eq : ((Finset.univ : Finset F).filter fun x : F => x ^ d = y) =
        Finset.univ.image fun w : (powMonoidHom (α := Fˣ) d).ker => (w.val * v₀ : Fˣ).val := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hxd => ?_, ?_⟩
      · have hx0 : x ≠ 0 := fun h0 =>
          hy0 (hxd.symm.trans (by simp [h0, zero_pow (by omega : d ≠ 0)]))
        refine ⟨⟨Units.mk0 x hx0 * v₀⁻¹, ?_⟩, by simp⟩
        rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, hv₀,
          show Units.mk0 x hx0 ^ d = u from Units.ext hxd, mul_inv_cancel]
      · rintro ⟨w, rfl⟩
        rw [← Units.val_pow_eq_pow_val, mul_pow, show w.val ^ d = 1 from w.property, one_mul, hv₀]
        rfl
    have hcard_g : ((Finset.univ : Finset F).filter fun x : F => x ^ d = y).card = g := by
      rw [hfib_eq, Finset.card_image_of_injective _ fun w₁ w₂ h =>
        Subtype.ext (mul_right_cancel (Units.ext h)), Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_units_pow_eq_one F hg]
    simp [hcard_g, hχu]
  · have hempty : ((Finset.univ : Finset F).filter fun x : F => x ^ d = y) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hxd := (Finset.mem_filter.mp hx).right
        have hx0 : x ≠ 0 := fun h0 =>
          hy0 (hxd.symm.trans (by simp [h0, zero_pow (by omega : d ≠ 0)]))
        exact hχu ((char_eq_one_iff_exists_pow hg hord u).mpr ⟨Units.mk0 x hx0, Units.ext hxd⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hmul0 : (χ_g u - 1) * ∑ r ∈ Finset.range g, χ_g u ^ r = 0 := by
      rw [mul_comm, geom_sum_mul, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
        MulChar.one_apply_coe, sub_self]
    exact ((mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχu)).symm

private noncomputable def diagCharTerm {F : Type u} {L : Type v} [Field F] [Field L] {g : ℕ}
    (χ_g : MulChar F L) (k : ZMod g) (z : F) : L :=
  if k = 0 then 1 else (χ_g ^ ZMod.val k) z

private theorem termK_eq_diagCharTerm {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    {g : ℕ} (χ_g : MulChar F L) (k : ZMod g) (z : F) :
    (if k = 0 ∧ z = 0 then (1 : L) else (χ_g ^ ZMod.val k) z) = diagCharTerm χ_g k z := by
  unfold diagCharTerm
  by_cases hk : k = 0
  · subst hk
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]
  · simp [hk]

private theorem affDiagConeCount_eq_char_sum (F : Type u) {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L]
    {n d g : ℕ} [NeZero g] (hd : 1 ≤ d) {a : Fin (n + 1) → F} (ha : ∀ i, a i ≠ 0)
    (hg : g = Nat.gcd d (Fintype.card F - 1)) {χ_g : MulChar F L} (hord : orderOf χ_g = g) :
    (affDiagConeCount F a d : L) =
      ∑ k : Fin (n + 1) → ZMod g, ∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), diagCharTerm χ_g (k i) ((a i)⁻¹ * z i)
        else 0 := by
  have hstep1 : (affDiagConeCount F a d : L) =
      ∑ x : Fin (n + 1) → F, ∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), (if x i ^ d = (a i)⁻¹ * z i then (1 : L) else 0)
        else 0 := by
    rw [affDiagConeCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single (fun i => a i * x i ^ d)]
    · rw [Finset.prod_eq_one fun i _ => ite_eq_left (by rw [inv_mul_cancel_left₀ (ha i)]),
        apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    · intro z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have hne : x i ^ d ≠ (a i)⁻¹ * z i := fun h => hi (by rw [h, mul_inv_cancel_left₀ (ha i)])
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hne), ite_self]
  rw [hstep1, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) Finset.sum_comm
  by_cases hz : ∑ i : Fin (n + 1), z i = 0
  · simp_rw [ite_eq_left hz]
    rw [← Fintype.prod_sum (f := fun i x => if x ^ d = (a i)⁻¹ * z i then (1 : L) else 0),
      ← Fintype.prod_sum (f := fun i k => diagCharTerm χ_g k ((a i)⁻¹ * z i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcard := card_pow_eq_char_sum hd hg hord ((a i)⁻¹ * z i)
    simp_rw [termK_eq_diagCharTerm] at hcard
    simpa only [Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one,
      Nat.cast_zero] using hcard
  · simp [hz]

private theorem sum_hyperplane_prod_of_const_one {F : Type u} {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L]
    {n : ℕ} (i₀ : Fin (n + 1)) (f : Fin (n + 1) → F → L) (hf₀ : ∀ y : F, f i₀ y = 1) :
    (∑ z : Fin (n + 1) → F,
        if ∑ i : Fin (n + 1), z i = 0 then ∏ i : Fin (n + 1), f i (z i) else 0) =
      ∏ j : {j : Fin (n + 1) // j ≠ i₀}, ∑ y : F, f j.val y := by
  let e : (F × ({j : Fin (n + 1) // j ≠ i₀} → F)) ≃ (Fin (n + 1) → F) :=
    (Equiv.piSplitAt i₀ fun _ : Fin (n + 1) => F).symm
  have he_sum : ∀ y w, ∑ i : Fin (n + 1), e (y, w) i = y + ∑ j : {j // j ≠ i₀}, w j := fun y w => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    simp only [e, Equiv.piSplitAt_symm_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => dite_eq_right j.property
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_eq_single (-∑ j : {j : Fin (n + 1) // j ≠ i₀}, w j)]
  · rw [ite_eq_left (by rw [he_sum, neg_add_cancel]), Fintype.prod_eq_mul_prod_subtype_ne _ i₀,
      hf₀, one_mul]
    exact Finset.prod_congr rfl fun j _ => by
      simp only [e, Equiv.piSplitAt_symm_apply, dite_eq_right j.property]
  · intro y hy
    exact ite_eq_right fun hs => hy (by rw [he_sum] at hs; linear_combination hs)

/-- **Weil's Exact Jacobi-Sum Projective Point-Count Formula (1949):** valid over every finite
field `F` and every `d ≥ 1` in terms of an exact order-`g` character `χ_g` for
`g = Nat.gcd d (Fintype.card F - 1)`. -/
theorem projDiagCount_eq_jacobiSum (F : Type u) {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L] [CharZero L]
    {n d : ℕ} (hd : 1 ≤ d) {a : Fin (n + 1) → F} (ha : ∀ i, a i ≠ 0)
    {g : ℕ} [NeZero g] (hg : g = Nat.gcd d (Fintype.card F - 1))
    {χ_g : MulChar F L} (hord : orderOf χ_g = g) :
    (projDiagCount F a d : L) =
      (∑ j ∈ Finset.range n, (Fintype.card F : L) ^ j) -
        ∑ e : WeilDiagAdmTuple n g,
          (∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (e.val i)) (a i))⁻¹) *
            finJacobiSum (fun i => χ_g ^ ZMod.val (e.val i)) := by
  have hchar_nt {k : ZMod g} (hk : k ≠ 0) : χ_g ^ ZMod.val k ≠ 1 := fun h1 =>
    hk ((ZMod.val_eq_zero k).mp (Nat.eq_zero_of_dvd_of_lt
      (by simpa only [hord] using orderOf_dvd_of_pow_eq_one h1) (ZMod.val_lt k)))
  have hprod_pow_eq (k : Fin (n + 1) → ZMod g) :
      (∏ i : Fin (n + 1), χ_g ^ ZMod.val (k i)) = 1 ↔ ∑ i : Fin (n + 1), k i = 0 := by
    simp [Finset.prod_pow_eq_pow_sum, ← orderOf_dvd_iff_pow_eq_one, hord,
      ← ZMod.natCast_eq_zero_iff]
  have hcone_sum := affDiagConeCount_eq_char_sum F hd ha hg hord
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1) → ZMod g)),
    sum_hyperplane_prod_of_const_one 0
      (fun i z => diagCharTerm χ_g ((0 : Fin (n + 1) → ZMod g) i) ((a i)⁻¹ * z))
      (fun _ => by simp [diagCharTerm])] at hcone_sum
  have hother : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1) → ZMod g),
      (∑ z : Fin (n + 1) → F, if ∑ i : Fin (n + 1), z i = 0 then
        ∏ i : Fin (n + 1), diagCharTerm χ_g (k i) ((a i)⁻¹ * z i) else 0) =
      if (∀ i : Fin (n + 1), k i ≠ 0) ∧ ∑ i : Fin (n + 1), k i = 0 then
        -((Fintype.card F : L) - 1) *
          ((∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (k i)) (a i))⁻¹) *
            finJacobiSum (fun i => χ_g ^ ZMod.val (k i))) else 0 := by
    intro k hk
    by_cases hall_nz : ∀ i : Fin (n + 1), k i ≠ 0
    · have hrew : (∑ z : Fin (n + 1) → F, if ∑ i : Fin (n + 1), z i = 0 then
          ∏ i : Fin (n + 1), diagCharTerm χ_g (k i) ((a i)⁻¹ * z i) else 0) =
          (∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (k i)) (a i))⁻¹) *
            finJacobiSumZero (fun i => χ_g ^ ZMod.val (k i)) := by
        simp only [finJacobiSumZero, finJacobiSumAt, Finset.mul_sum, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun z _ => ite_congr rfl (fun _ => ?_) (fun _ => rfl)
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          rw [diagCharTerm, ite_eq_right (hall_nz i), map_mul, ← MulChar.inv_apply',
            MulChar.inv_apply_eq_inv']
      rw [hrew]
      have hnt_vec : ∀ i : Fin (n + 1), χ_g ^ ZMod.val (k i) ≠ 1 := fun i => hchar_nt (hall_nz i)
      by_cases hsum0 : ∑ i : Fin (n + 1), k i = 0
      · rw [ite_eq_left ⟨hall_nz, hsum0⟩,
          finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt_vec ((hprod_pow_eq k).mpr hsum0)]
        ring
      · rw [ite_eq_right (fun h => hsum0 h.2),
          finJacobiSumZero_eq_zero_of_prod_ne_one (Nat.le_add_left 1 n) hnt_vec
            (mt (hprod_pow_eq k).mp hsum0), mul_zero]
    · rw [ite_eq_right (fun h => hall_nz h.1)]
      push Not at hall_nz
      obtain ⟨i₀, hi₀⟩ := hall_nz
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hk)
      rw [sum_hyperplane_prod_of_const_one i₀
        (fun i z => diagCharTerm χ_g (k i) ((a i)⁻¹ * z))
        (fun _ => by simp [diagCharTerm, hi₀])]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i₁, fun h => hi₁ (h ▸ hi₀)⟩) ?_
      simp only [diagCharTerm, ite_eq_right (show k i₁ ≠ 0 from hi₁), map_mul, ← Finset.mul_sum,
        MulChar.sum_eq_zero_of_ne_one (hchar_nt hi₁), mul_zero]
  have hsub_adm :
      ∑ k ∈ (Finset.univ.erase 0).filter
          (fun k : Fin (n + 1) → ZMod g => (∀ i, k i ≠ 0) ∧ ∑ i, k i = 0),
        ((∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (k i)) (a i))⁻¹) *
          finJacobiSum (fun i => χ_g ^ ZMod.val (k i))) =
      ∑ e : WeilDiagAdmTuple n g,
        ((∏ i : Fin (n + 1), ((χ_g ^ ZMod.val (e.val i)) (a i))⁻¹) *
          finJacobiSum (fun i => χ_g ^ ZMod.val (e.val i))) :=
    Finset.sum_subtype _
      (fun k => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.right, fun h => ⟨fun h0 => h.left 0 (congrFun h0 0), h⟩⟩) _
  rw [Finset.sum_congr rfl hother, ← Finset.sum_filter, ← Finset.mul_sum, hsub_adm] at hcone_sum
  simp only [Pi.zero_apply, diagCharTerm, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_subtype_compl, Fintype.card_unique,
    Fintype.card_fin, Nat.add_sub_cancel] at hcone_sum
  have hhomog : ((Fintype.card F : L) - 1) * (projDiagCount F a d : L) + 1 =
      (affDiagConeCount F a d : L) := by
    simpa [Nat.cast_sub Fintype.card_pos] using
      congrArg (Nat.cast : ℕ → L) (projDiagCount_mul_pred_card F a hd)
  apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast Fintype.one_lt_card.ne' :
    (Fintype.card F : L) ≠ 1))
  linear_combination hhomog + hcone_sum - mul_geom_sum (Fintype.card F : L) n

end Cslib.NumberTheory.GaussJacobiAndWeil

end
