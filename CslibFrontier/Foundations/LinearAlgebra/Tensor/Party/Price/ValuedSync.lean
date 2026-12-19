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
  rw [HahnSeries.addVal_apply]
  by_cases ha : a = 0
  · simp [ha]
  · change (0 : WithTop ℚ) ≤ (HahnSeries.single (0 : ℚ) a).orderTop
    rw [HahnSeries.orderTop_single ha]
    exact le_rfl

theorem hahnC_mem_hahnValRing (a : E) : HahnSeries.C a ∈ HahnValRing E :=
  hahnAddVal_C_nonneg a

theorem constants_le_hahnValRing : constants E (HahnSeries ℚ E) ≤ HahnValRing E := by
  rintro _ ⟨a, rfl⟩
  exact hahnC_mem_hahnValRing a

/-- Scaling distinct base-field nodes by `s` clears every Lagrange denominator by `s ^ (k + 1)`. -/
private theorem scale_lagrange_basis {K : Type*} [Field K] (V : Subring K) (φ : E →+* K)
    (hφ : ∀ a, φ a ∈ V) {s : K} (hs : s ∈ V) (hs0 : s ≠ 0) {k : ℕ} (u : Fin (k + 1) → E)
    (x : K) (hx : x ∈ V) (i : Fin (k + 1)) :
    s ^ (k + 1) * (Lagrange.basis univ (fun j => s * φ (u j)) i).eval x ∈ V := by
  let v (j : Fin (k + 1)) : K := s * φ (u j)
  have hv (j : Fin (k + 1)) : v j ∈ V := V.mul_mem hs (hφ (u j))
  have hfac (j : Fin (k + 1)) : s * (Lagrange.basisDivisor (v i) (v j)).eval x ∈ V := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [← mul_assoc]
    refine V.mul_mem ?_ (V.sub_mem hx (hv j))
    dsimp only [v]
    rw [← mul_sub, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hs0, mul_one, ← map_sub, ← map_inv₀]
    exact hφ _
  have hprod := V.prod_mem (t := univ.erase i) fun j _ => hfac j
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at hprod
  rw [pow_succ', mul_assoc, Lagrange.basis, Polynomial.eval_prod]
  exact V.mul_mem hs hprod

/-- Construct `k + 1` distinct nodes in the open valuation disk whose Lagrange denominators at `x`
are uniformly cleared by `HahnSeries.single 1 1`. -/
private theorem exists_small_disk_nodes [Infinite E] (k : ℕ) (x : HahnSeries ℚ E)
    (hx : x ∈ HahnValRing E) :
    ∃ v : Fin (k + 1) → HahnSeries ℚ E, Function.Injective v ∧
      (∀ i, (0 : WithTop ℚ) < HahnSeries.addVal ℚ E (v i)) ∧
      ∀ i, HahnSeries.single (1 : ℚ) (1 : E) * (Lagrange.basis univ v i).eval x ∈
        HahnValRing E := by
  let s : HahnSeries ℚ E := HahnSeries.single (((k + 1 : ℕ) : ℚ)⁻¹) (1 : E)
  have hs_val : (0 : WithTop ℚ) < HahnSeries.addVal ℚ E s := by
    rw [hahnAddVal_single_one]
    exact WithTop.coe_pos.2 (by positivity)
  have hs0 : s ≠ 0 := (HahnSeries.addVal ℚ E).ne_top_iff.1 (by
    rw [hahnAddVal_single_one]; exact WithTop.coe_ne_top)
  have hs_pow : s ^ (k + 1) = HahnSeries.single (1 : ℚ) (1 : E) := by
    dsimp only [s]
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_inv_cancel₀ (by positivity)]
  let u : Fin (k + 1) ↪ E := Fin.valEmbedding.trans (Infinite.natEmbedding E)
  let v (i : Fin (k + 1)) : HahnSeries ℚ E := s * HahnSeries.C (u i)
  have hv_inj : Function.Injective v := fun i j h =>
    u.injective (HahnSeries.C_injective (mul_left_cancel₀ hs0 h))
  have hv_pos (i : Fin (k + 1)) : (0 : WithTop ℚ) < HahnSeries.addVal ℚ E (v i) := by
    dsimp only [v]
    rw [AddValuation.map_mul]
    exact hs_val.trans_le (le_add_of_nonneg_right (hahnAddVal_C_nonneg (u i)))
  refine ⟨v, hv_inj, hv_pos, fun i => ?_⟩
  rw [← hs_pow]
  exact scale_lagrange_basis (HahnValRing E) HahnSeries.C hahnC_mem_hahnValRing hs_val.le hs0
    u x hx i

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
  have ht1_ne : t1 ≠ 0 := (HahnSeries.addVal ℚ E).ne_top_iff.1 (by
    rw [hahnAddVal_single_one]; exact WithTop.coe_ne_top)
  have hpos : (0 : ℝ) < (G (PartyTensor.scalar (HahnSeries ℚ E) I t1) : ℝ) :=
    NNReal.coe_pos.2 (G.apply_scalar_pos ht1_ne)
  let H : ℝ := (G (PartyTensor.scalar (HahnSeries ℚ E) I t1) : ℝ)⁻¹
  have hH : 0 < H := inv_pos.2 hpos
  have hsc (a : HahnSeries ℚ E) (ha : t1 * a ∈ HahnValRing E) :
      (G (PartyTensor.scalar (HahnSeries ℚ E) I a) : ℝ) ≤ H := by
    have h1 := NNReal.coe_le_coe.2 (G.apply_scalar_le_one ha)
    change (G.toRingHom (IntegralClass.scalar (HahnValRing E) I (t1 * a)) : ℝ) ≤ 1 at h1
    rw [IntegralClass.scalar_mul, map_mul, NNReal.coe_mul, mul_comm] at h1
    dsimp only [H]
    rw [← one_div, le_div_iff₀ hpos]
    exact h1
  refine NNReal.coe_le_coe.1 <|
    le_of_forall_pow_le_poly_mul_pow (C := max 1 (H * ((d : ℝ) + 1))) 1 fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Nat.cast_zero, zero_add, pow_one, mul_one]
    exact le_max_left 1 _
  · obtain ⟨v, hv_inj, hv_pos, hw⟩ := exists_small_disk_nodes (n * d) x hx
    have he := NNReal.coe_le_coe.2 (G.monotone' ((hA.pow n).weighted (by simp) v hv_inj x))
    rw [map_pow, map_sum, NNReal.coe_pow, NNReal.coe_sum] at he
    refine he.trans ?_
    calc
      ∑ i : Fin (n * d + 1),
          (G.toRingHom (IntegralClass.scalar (HahnValRing E) I
            ((Lagrange.basis univ v i).eval x) * A (v i) ^ n) : ℝ)
        ≤ ∑ _i : Fin (n * d + 1), H * (r : ℝ) ^ n := by
          refine sum_le_sum fun i _ => ?_
          rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow]
          exact mul_le_mul (hsc _ (hw i))
            (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hr _ (hv_pos i))) n)
            (pow_nonneg (NNReal.coe_nonneg _) n) hH.le
      _ = ((n * d + 1 : ℕ) : ℝ) * H * (r : ℝ) ^ n := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ max 1 (H * ((d : ℝ) + 1)) * ((n : ℝ) + 1) ^ 1 * (r : ℝ) ^ n := by
          rw [pow_one]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r.coe_nonneg n)
          exact (show ((n * d + 1 : ℕ) : ℝ) * H ≤ H * ((d : ℝ) + 1) * ((n : ℝ) + 1) by
            cast_nlinarith).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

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
  congr 1
  funext u
  exact Polynomial.eval_map_apply (algebraMap F K) x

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
  let A (x : K) : PartyTensor K (I ⊕ Unit) :=
    prod fun k => liftFamily (K := K) (X (w k)) (P (w k)) x
  have hA : ∃ d, IntegralClass.IsPolyFamily O (fun x => IntegralClass.mk O (A x)) d := by
    have hfac (k : Fin n) : ∃ d, IntegralClass.IsPolyFamily O
        (fun x => IntegralClass.mk O (liftFamily (K := K) (X (w k)) (P (w k)) x)) d :=
      IntegralClass.IsPolyFamily.of_evalFamily _ _
    obtain ⟨d, hd⟩ := IntegralClass.IsPolyFamily.prod _ hfac
    refine ⟨d, ?_⟩
    convert hd using 1
    funext x
    exact IntegralClass.mk_prod O _
  obtain ⟨d, hd⟩ := hA
  let _ : Infinite {y : F // y ∉ B} := B.finite_toSet.infinite_compl.to_subtype
  let v (y : {y : F // y ∉ B}) : K := algebraMap F K y.val
  have hv_inj : Function.Injective v :=
    (algebraMap F K).injective.comp Subtype.val_injective
  have hv_mem (y : {y : F // y ∉ B}) : v y ∈ O := hv ⟨y.val, rfl⟩
  have hv_diff (y₁ y₂ : {y : F // y ∉ B}) (_ : y₁ ≠ y₂) : (v y₁ - v y₂)⁻¹ ∈ O := by
    dsimp only [v]
    rw [← map_sub, ← map_inv₀]
    exact hv ⟨(y₁.val - y₂.val)⁻¹, rfl⟩
  refine hd.assisted_bound G v hv_inj hv_mem hv_diff (fun y => ?_) z hz
  have hbase : A (v y) =
      (prod fun k => evalFamily (X (w k)) (P (w k)) y.val).mapEntries (algebraMap F K) := by
    unfold A PartyTensor.mapEntries prod liftFamily evalFamily
    congr 1
    funext x
    rw [_root_.map_prod]
    exact prod_congr rfl fun k _ => Polynomial.eval_map_apply (algebraMap F K) y.val
  rw [hbase]
  refine (G.lift_assisted hv Fpt hGF _).trans ?_
  exact (Fpt.exists_extension_iff_assisted (fun i => evalFamily (X i) (P i) y.val) p).1
    ((Fpt.exists_extension_iff (fun i => evalFamily (X i) (P i) y.val) p).2
      (htest y.val y.property)) n w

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
  have hval1 (c : HahnSeries ℚ E) (q : ℚ) (hq : HahnSeries.addVal ℚ E c = ↑q) :
      (G (PartyTensor.scalar (HahnSeries ℚ E) I c) : ℝ) = Real.exp (-(q : ℝ)) := by
    simpa only [mul_one] using hval c q hq
  let A (i : ι) (z : HahnSeries ℚ E) : PartyTensor (HahnSeries ℚ E) (I ⊕ Unit) :=
    liftFamily (K := HahnSeries ℚ E) (X i) (P i) z
  have hA (i : ι) : ∃ d, IntegralClass.IsPolyFamily (HahnValRing E)
      (fun z => IntegralClass.mk (HahnValRing E) (A i z)) d :=
    IntegralClass.IsPolyFamily.of_evalFamily _ _
  let ι' := ι × {y : F // y ∉ B}
  obtain ⟨Kext, hKe, hKb⟩ := Fpt.exists_extension_of_slack
    (fun j : ι' => evalFamily (X j.1) (P j.1) j.2.val) (fun j : ι' => p j.1) fun M ε hε => by
      let L : Finset ι := M.image Prod.fst
      obtain ⟨H, hHe, hHb⟩ := hsync I G hval1 {i : ι // i ∈ L} (fun i => A i.val)
        (fun i => hA i.val) (fun i => p i.val) (fun i => p i.val + ε)
        (fun i => lt_add_of_pos_right (p i.val) hε) fun z hz => by
          obtain ⟨H, hHe, hHb⟩ := G.lift_shared hv Fpt hGF B X P p htest z hz
          exact ⟨H, hHe, fun i => hHb i.val⟩
      refine ⟨H.comapBase hv, fun s => ?_, fun j hj => ?_⟩
      · change H ((push Sum.inl s).mapEntries (algebraMap F (HahnSeries ℚ E))) = Fpt s
        have hpush : (push (Sum.inl : I → I ⊕ Unit) s).mapEntries
            (algebraMap F (HahnSeries ℚ E)) =
            push Sum.inl (s.mapEntries (algebraMap F (HahnSeries ℚ E))) := rfl
        rw [hpush, hHe, ← hGF]
        rfl
      · have hjL : j.1 ∈ L := mem_image.2 ⟨j, hj, rfl⟩
        obtain ⟨d, hd⟩ := hA j.1
        have hdisk := hd.bound_disk H (hHb ⟨j.1, hjL⟩) (algebraMap F (HahnSeries ℚ E) j.2.val)
          (hv ⟨j.2.val, rfl⟩)
        change H ((evalFamily (X j.1) (P j.1) j.2.val).mapEntries (algebraMap F _)) ≤ p j.1 + ε
        rw [← liftFamily_constant]
        exact hdisk
  exact ⟨Kext, hKe, fun i z hz => hKb (i, ⟨z, hz⟩)⟩

/-- Every field `F` embeds into the valuation ring `HahnValRing E` of an uncountable Hahn-series
field. -/
theorem exists_uncountable_hahnExtension.{u} (F : Type u) [Field F] :
    ∃ (E : Type u) (_ : Field E) (_ : Uncountable E) (_ : Algebra F (HahnSeries ℚ E)),
      constants F (HahnSeries ℚ E) ≤ HahnValRing E := by
  let R := MvPolynomial ℝ F
  let E := FractionRing R
  have hE : Uncountable E :=
    ((IsFractionRing.injective R E).comp MvPolynomial.X_injective).uncountable
  let φ : F →+* HahnSeries ℚ E := HahnSeries.C.comp (algebraMap F E)
  let _ : Algebra F (HahnSeries ℚ E) := φ.toAlgebra
  refine ⟨E, inferInstance, hE, inferInstance, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hahnC_mem_hahnValRing (algebraMap F E x)

end DiskSynchronization

end Cslib.PartyTensor
