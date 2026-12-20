/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Shared
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.ValuedLift
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Cardinality

/-!
# Valuation-disk synchronization and shared prices over Hahn series

Over the rational Hahn-series field `HahnSeries ℚ E` with its canonical additive valuation
`HahnSeries.addVal ℚ E`, the valuation subring `HahnValRing E`
(`integralRing (HahnSeries.addVal ℚ E)`) contains the constant subfield `E` and admits fractional
uniformizers `HahnSeries.single q 1` of every rational valuation `q : ℚ`.

For any polynomial tensor family over `HahnValRing E`, a uniform bound on the open valuation disk
`{z | 0 < HahnSeries.addVal ℚ E z}` extends to the entire closed valuation disk `HahnValRing E`
(`Cslib.PartyTensor.IntegralClass.IsPolyFamily.bound_disk`): at degree `k`, placing `k + 1` nodes
at `HahnSeries.single (1 / (k + 1)) 1 * HahnSeries.C (u i)` clears every Lagrange denominator by a
single uniformizer `HahnSeries.single 1 1` independent of the tensor power.

Combining this boundary extension with `Cslib.PartyTensor.AdditiveSpectralPoint.exists_valued_lift`,
`Cslib.PartyTensor.IntegralSpectralPoint.lift_shared`, and
`Cslib.PartyTensor.AdditiveSpectralPoint.exists_extension_of_slack` shows that open-disk
synchronization (`Cslib.PartyTensor.DiskSync`) over `HahnSeries ℚ E` implies ordinary
`Cslib.PartyTensor.SharedPrice` over any infinite base field `F` embedded into `HahnValRing E`
(`Cslib.PartyTensor.sharedPrice_of_diskSync`). Every field `F` embeds into `HahnValRing E` for an
uncountable field `E` (`Cslib.PartyTensor.exists_uncountable_hahnExtension`).

## Main definitions

* `Cslib.PartyTensor.HahnValRing`: the valuation ring of `HahnSeries ℚ E`.
* `Cslib.PartyTensor.liftFamily`: lifting a polynomial tensor family along a base-field algebra.
* `Cslib.PartyTensor.DiskSync`: simultaneous strict-slack pricing on the open valuation disk.

## Main results

* `Cslib.PartyTensor.IntegralClass.IsPolyFamily.bound_disk`: extending bounds from the open
  valuation disk to the closed valuation ring.
* `Cslib.PartyTensor.IntegralSpectralPoint.lift_shared`: lifting parameter-wise ordinary product
  tests off a finite exceptional set to integral extensions at every integral parameter.
* `Cslib.PartyTensor.sharedPrice_of_diskSync`: open-disk synchronization implies `SharedPrice`.
* `Cslib.PartyTensor.exists_uncountable_hahnExtension`: uncountable Hahn-series extension over any
  field.

## References

* [OpenAI2026MatrixExponentNineFourths], §12 (open-disk synchronization and simultaneous pricing)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Valued.Uniform` and
  `OAI.LinearAlgebra.MatrixExponent.Valued.Shared`
-/

public section

namespace Cslib.PartyTensor

open Finset
open scoped NNReal

/-! ### Hahn-series valuation ring and open-to-closed disk interpolation -/

section HahnDisk

variable (E : Type*) [Field E]

/-- The valuation subring of the rational Hahn-series field `HahnSeries ℚ E`. -/
noncomputable abbrev HahnValRing : Subring (HahnSeries ℚ E) :=
  integralRing (HahnSeries.addVal ℚ E)

variable {E}

theorem hahnAddVal_single_one (q : ℚ) :
    HahnSeries.addVal ℚ E (HahnSeries.single q (1 : E)) = (q : WithTop ℚ) := by
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]

theorem hahnAddVal_C_nonneg (a : E) :
    (0 : WithTop ℚ) ≤ HahnSeries.addVal ℚ E (HahnSeries.C a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, AddValuation.map_zero]
    exact le_top
  · rw [HahnSeries.addVal_apply, HahnSeries.C_apply, HahnSeries.orderTop_single ha]
    exact le_rfl

theorem hahnC_mem_hahnValRing (a : E) : HahnSeries.C a ∈ HahnValRing E :=
  hahnAddVal_C_nonneg a

theorem constants_le_hahnValRing : constants E (HahnSeries ℚ E) ≤ HahnValRing E :=
  fun _ ⟨a, ha⟩ => ha ▸ hahnC_mem_hahnValRing a

/-- Scaling distinct base-field nodes by `s` clears every Lagrange denominator by `s ^ (k + 1)`. -/
private theorem scale_lagrange_basis {K : Type*} [Field K] (V : Subring K) (φ : E →+* K)
    (hφ : ∀ a, φ a ∈ V) {s : K} (hs : s ∈ V) (hs0 : s ≠ 0) {k : ℕ} (u : Fin (k + 1) → E)
    (x : K) (hx : x ∈ V) (i : Fin (k + 1)) :
    s ^ (k + 1) * (Lagrange.basis univ (fun j => s * φ (u j)) i).eval x ∈ V := by
  have hfac (j : Fin (k + 1)) :
      s * (Lagrange.basisDivisor (s * φ (u i)) (s * φ (u j))).eval x ∈ V := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, ← mul_assoc]
    refine V.mul_mem ?_ (V.sub_mem hx (V.mul_mem hs (hφ (u j))))
    rw [← mul_sub, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hs0, mul_one, ← map_sub, ← map_inv₀]
    exact hφ _
  rw [pow_succ', mul_assoc, Lagrange.basis, Polynomial.eval_prod]
  refine V.mul_mem hs ?_
  simpa only [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel] using V.prod_mem (t := univ.erase i) fun j _ => hfac j

/-- Construct `k + 1` distinct nodes in the open valuation disk whose Lagrange denominators at `x`
are uniformly cleared by `HahnSeries.single 1 1`. -/
private theorem exists_small_disk_nodes [Infinite E] (k : ℕ) (x : HahnSeries ℚ E)
    (hx : x ∈ HahnValRing E) :
    ∃ v : Fin (k + 1) → HahnSeries ℚ E, Function.Injective v ∧
      (∀ i, (0 : WithTop ℚ) < HahnSeries.addVal ℚ E (v i)) ∧
      ∀ i, HahnSeries.single (1 : ℚ) (1 : E) * (Lagrange.basis univ v i).eval x ∈
        HahnValRing E := by
  let s : HahnSeries ℚ E := HahnSeries.single (((k + 1 : ℕ) : ℚ)⁻¹) (1 : E)
  have hs_val : (0 : WithTop ℚ) < HahnSeries.addVal ℚ E s :=
    (hahnAddVal_single_one (E := E) _).symm ▸ WithTop.coe_pos.2 (by positivity)
  have hs0 : s ≠ 0 := by simp [s]
  have hs_pow : s ^ (k + 1) = HahnSeries.single (1 : ℚ) (1 : E) := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_inv_cancel₀ (by positivity)]
  let u : Fin (k + 1) ↪ E := Fin.valEmbedding.trans (Infinite.natEmbedding E)
  refine ⟨fun i => s * HahnSeries.C (u i),
    fun i j h => u.injective (HahnSeries.C_injective (mul_left_cancel₀ hs0 h)),
    fun i => ((HahnSeries.addVal ℚ E).map_mul _ _).symm ▸
      hs_val.trans_le (le_add_of_nonneg_right (hahnAddVal_C_nonneg (u i))),
    fun i => hs_pow ▸ scale_lagrange_basis (HahnValRing E) HahnSeries.C hahnC_mem_hahnValRing
      hs_val.le hs0 u x hx i⟩

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Open-to-closed valuation disk principle**: any monotone integral spectral point bounded by
`r` on the open valuation disk `{z | 0 < addVal z}` of a polynomial family is bounded by `r` on the
entire closed valuation ring `HahnValRing E`. -/
theorem IntegralClass.IsPolyFamily.bound_disk [Infinite E]
    {A : HahnSeries ℚ E → IntegralClass (HahnValRing E) I} {d : ℕ}
    (hA : IntegralClass.IsPolyFamily (HahnValRing E) A d)
    (G : IntegralSpectralPoint (HahnValRing E) I) {r : ℝ≥0}
    (hr : ∀ z : HahnSeries ℚ E, (0 : WithTop ℚ) < HahnSeries.addVal ℚ E z → G.toRingHom (A z) ≤ r)
    (x : HahnSeries ℚ E) (hx : x ∈ HahnValRing E) : G.toRingHom (A x) ≤ r := by
  let t1 : HahnSeries ℚ E := HahnSeries.single (1 : ℚ) (1 : E)
  have hpos : (0 : ℝ) < (G (PartyTensor.scalar (HahnSeries ℚ E) I t1) : ℝ) :=
    NNReal.coe_pos.2 (G.apply_scalar_pos (by simp [t1]))
  let H : ℝ := (G (PartyTensor.scalar (HahnSeries ℚ E) I t1) : ℝ)⁻¹
  have hsc (a : HahnSeries ℚ E) (ha : t1 * a ∈ HahnValRing E) :
      (G.toRingHom (IntegralClass.scalar (HahnValRing E) I a) : ℝ) ≤ H := by
    have h1 : (G.toRingHom (IntegralClass.scalar (HahnValRing E) I (t1 * a)) : ℝ) ≤ 1 :=
      NNReal.coe_le_coe.2 (G.apply_scalar_le_one ha)
    rw [IntegralClass.scalar_mul, map_mul, NNReal.coe_mul, mul_comm] at h1
    simpa only [H, one_div] using (le_div_iff₀ hpos).2 h1
  refine NNReal.coe_le_coe.1 <|
    le_of_forall_pow_le_poly_mul_pow (C := H * ((d : ℝ) + 1)) 1 fun n => ?_
  obtain ⟨v, hv_inj, hv_pos, hw⟩ := exists_small_disk_nodes (n * d) x hx
  have he : (G.toRingHom (A x) : ℝ) ^ n ≤ ∑ i,
      (G.toRingHom (IntegralClass.scalar (HahnValRing E) I
        ((Lagrange.basis univ v i).eval x)) : ℝ) * (G.toRingHom (A (v i)) : ℝ) ^ n := by
    simpa only [map_pow, map_sum, map_mul, NNReal.coe_pow, NNReal.coe_sum, NNReal.coe_mul] using
      NNReal.coe_le_coe.2 (G.monotone' ((hA.pow n).weighted (by simp) v hv_inj x))
  refine he.trans ((sum_le_sum fun i _ => mul_le_mul (hsc _ (hw i))
    (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hr _ (hv_pos i))) n)
    (by positivity) (by positivity)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hH : 0 ≤ H := by positivity
  cast_nlinarith

end HahnDisk

/-! ### Lifting polynomial families and open-disk synchronization to `SharedPrice` -/

section SharedBridge

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Lift a polynomial tensor family over `F` to an `F`-algebra `K` by mapping coefficients along
`algebraMap F K`. -/
@[expose] noncomputable def liftFamily {J : Type} (X : J → Type) [∀ q, Fintype (X q)]
    [∀ q, DecidableEq (X q)] (P : (∀ q, X q) → Polynomial F) (z : K) : PartyTensor K J :=
  evalFamily X (fun u => (P u).map (algebraMap F K)) z

theorem liftFamily_constant {J : Type} (X : J → Type) [∀ q, Fintype (X q)]
    [∀ q, DecidableEq (X q)] (P : (∀ q, X q) → Polynomial F) (x : F) :
    liftFamily (K := K) X P (algebraMap F K x) =
      (evalFamily X P x).mapEntries (algebraMap F K) := by
  unfold liftFamily evalFamily PartyTensor.mapEntries
  exact congrArg _ (funext fun _ => Polynomial.eval_map_apply _ x)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {O : Subring K}

/-- **Lifting parameter-wise ordinary tests to integral extensions**: if polynomial families over an
infinite field `F` pass all ordinary product tests away from a finite exceptional set `B`, then any
integral lift `G` of `Fpt` admits an integral extension pricing the lifted families at every
parameter `z ∈ O`. -/
theorem IntegralSpectralPoint.lift_shared [Infinite F] (hv : constants F K ≤ O)
    (Fpt : AdditiveSpectralPoint F I) (G : IntegralSpectralPoint O I)
    (hGF : G.comapBase hv = Fpt) (B : Finset F) {ι : Type*}
    (X : ι → I ⊕ Unit → Type) [∀ i q, Fintype (X i q)] [∀ i q, DecidableEq (X i q)]
    (P : ∀ i, (∀ q, X i q) → Polynomial F) (p : ι → ℝ≥0)
    (htest : ∀ z ∉ B, ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor F I),
      push Sum.inl s ≤ prod (fun k => evalFamily (X (w k)) (P (w k)) z) →
        Fpt s ≤ ∏ k, p (w k))
    (z : K) (hz : z ∈ O) :
    ∃ H : IntegralSpectralPoint O (I ⊕ Unit), (∀ s, H (push Sum.inl s) = G s) ∧
      ∀ i, H (liftFamily (K := K) (X i) (P i) z) ≤ p i := by
  classical
  rw [G.exists_extension_iff_assisted]
  intro n w
  obtain ⟨d, hd⟩ := IntegralClass.IsPolyFamily.prod (O := O)
    (fun k x => IntegralClass.mk O (liftFamily (K := K) (X (w k)) (P (w k)) x))
    fun _ => IntegralClass.IsPolyFamily.of_evalFamily _ _
  have hd' : IntegralClass.IsPolyFamily O
      (fun x => IntegralClass.mk O (prod fun k => liftFamily (K := K) (X (w k)) (P (w k)) x))
      d := by
    convert hd using 1
    funext x
    exact IntegralClass.mk_prod O _
  let _ : Infinite {y : F // y ∉ B} := B.finite_toSet.infinite_compl.to_subtype
  refine hd'.assisted_bound G (fun y : {y : F // y ∉ B} => algebraMap F K y.val)
    ((algebraMap F K).injective.comp Subtype.val_injective) (fun y => hv ⟨y.val, rfl⟩)
    (fun y₁ y₂ _ => by simpa only [map_sub, map_inv₀] using hv ⟨(y₁.val - y₂.val)⁻¹, rfl⟩)
    (fun y => ?_) z hz
  have hbase : (prod fun k => liftFamily (K := K) (X (w k)) (P (w k)) (algebraMap F K y.val)) =
      (prod fun k => evalFamily (X (w k)) (P (w k)) y.val).mapEntries (algebraMap F K) := by
    unfold PartyTensor.mapEntries prod liftFamily evalFamily
    exact congrArg _ (funext fun _ => by simp only [_root_.map_prod, Polynomial.eval_map_apply])
  rw [hbase]
  exact (G.lift_assisted hv Fpt hGF _).trans
    ((Fpt.exists_extension_iff_assisted (fun i => evalFamily (X i) (P i) y.val) p).1
      ((Fpt.exists_extension_iff (fun i => evalFamily (X i) (P i) y.val) p).2
        (htest y.val y.property)) n w)

end SharedBridge

section DiskSynchronization

/-- **Open valuation-disk synchronization** ([OpenAI2026MatrixExponentNineFourths, §12],
`Valued.DiskSync`): for finitely many polynomial tensor families over `HahnValRing E` with strict
slack `p i < q i`, pointwise feasibility on the closed valuation disk implies simultaneous pricing
on the open valuation disk `{z | 0 < addVal z}`. -/
@[expose] def DiskSync (E : Type*) [Field E] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : IntegralSpectralPoint (HahnValRing E) I) : Prop :=
  ∀ (κ : Type) [Fintype κ] (A : κ → HahnSeries ℚ E → PartyTensor (HahnSeries ℚ E) (I ⊕ Unit)),
    (∀ i, ∃ d, IntegralClass.IsPolyFamily (HahnValRing E)
      (fun z => IntegralClass.mk (HahnValRing E) (A i z)) d) →
    ∀ (p q : κ → ℝ≥0), (∀ i, p i < q i) →
    (∀ z ∈ HahnValRing E, ∃ H : IntegralSpectralPoint (HahnValRing E) (I ⊕ Unit),
      (∀ s, H (push Sum.inl s) = G s) ∧ ∀ i, H (A i z) ≤ p i) →
    ∃ H : IntegralSpectralPoint (HahnValRing E) (I ⊕ Unit),
      (∀ s, H (push Sum.inl s) = G s) ∧
      ∀ i z, (0 : WithTop ℚ) < HahnSeries.addVal ℚ E z → H (A i z) ≤ q i

/-- **Open-disk synchronization implies `SharedPrice`**: if every slope-`1` valued integral spectral
point over `HahnSeries ℚ E` satisfies `DiskSync`, then any infinite base field `F` embedded into
`HahnValRing E` satisfies `Cslib.PartyTensor.SharedPrice F`. -/
theorem sharedPrice_of_diskSync {F E : Type*} [Field F] [Infinite F] [Field E] [Infinite E]
    [Algebra F (HahnSeries ℚ E)] (hv : constants F (HahnSeries ℚ E) ≤ HahnValRing E)
    (hsync : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (G : IntegralSpectralPoint (HahnValRing E) I),
      (∀ (c : HahnSeries ℚ E) (q : ℚ), HahnSeries.addVal ℚ E c = ↑q →
        (G (PartyTensor.scalar (HahnSeries ℚ E) I c) : ℝ) = Real.exp (-(q : ℝ))) →
      DiskSync E G) : SharedPrice F := by
  classical
  intro I ι _ _ _ Fpt B X _ _ P p htest
  obtain ⟨G, hGF, hval⟩ := Fpt.exists_valued_lift (HahnSeries.addVal ℚ E) hv one_pos
  have hA (i : ι) : ∃ d, IntegralClass.IsPolyFamily (HahnValRing E)
      (fun z => IntegralClass.mk (HahnValRing E)
        (liftFamily (K := HahnSeries ℚ E) (X i) (P i) z)) d :=
    IntegralClass.IsPolyFamily.of_evalFamily _ _
  obtain ⟨Kext, hKe, hKb⟩ := Fpt.exists_extension_of_slack
    (fun j : ι × {y : F // y ∉ B} => evalFamily (X j.1) (P j.1) j.2.val) (fun j => p j.1)
    fun M ε hε => by
      obtain ⟨H, hHe, hHb⟩ := hsync I G (fun c q hq => by simpa only [mul_one] using hval c q hq)
        {i : ι // i ∈ M.image Prod.fst} (fun i => liftFamily (X i.val) (P i.val))
        (fun i => hA i.val) (fun i => p i.val) (fun i => p i.val + ε)
        (fun i => lt_add_of_pos_right _ hε) fun z hz => by
          obtain ⟨H, hHe, hHb⟩ := G.lift_shared hv Fpt hGF B X P p htest z hz
          exact ⟨H, hHe, fun i => hHb i.val⟩
      refine ⟨H.comapBase hv, fun s => (hHe (s.mapEntries _)).trans (congrArg (· s) hGF),
        fun j hj => ?_⟩
      obtain ⟨d, hd⟩ := hA j.1
      change H ((evalFamily (X j.1) (P j.1) j.2.val).mapEntries (algebraMap F _)) ≤ p j.1 + ε
      rw [← liftFamily_constant]
      exact hd.bound_disk H (hHb ⟨j.1, mem_image.2 ⟨j, hj, rfl⟩⟩)
        (algebraMap F (HahnSeries ℚ E) j.2.val) (hv ⟨j.2.val, rfl⟩)
  exact ⟨Kext, hKe, fun i z hz => hKb (i, ⟨z, hz⟩)⟩

/-- Every field `F` embeds into the valuation ring `HahnValRing E` of an uncountable Hahn-series
field. -/
theorem exists_uncountable_hahnExtension.{u} (F : Type u) [Field F] :
    ∃ (E : Type u) (_ : Field E) (_ : Uncountable E) (_ : Algebra F (HahnSeries ℚ E)),
      constants F (HahnSeries ℚ E) ≤ HahnValRing E := by
  let E := FractionRing (MvPolynomial ℝ F)
  let _ : Algebra F (HahnSeries ℚ E) := (HahnSeries.C.comp (algebraMap F E)).toAlgebra
  exact ⟨E, inferInstance,
    ((IsFractionRing.injective (MvPolynomial ℝ F) E).comp MvPolynomial.X_injective).uncountable,
    inferInstance, fun _ ⟨x, hx⟩ => hx ▸ hahnC_mem_hahnValRing (algebraMap F E x)⟩

end DiskSynchronization

end Cslib.PartyTensor
