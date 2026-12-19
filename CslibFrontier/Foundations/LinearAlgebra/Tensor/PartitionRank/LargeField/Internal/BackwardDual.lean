/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField.Internal.GibbsWalk
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.GeomSum

/-!
# Backward dual-number induction for uniform coordinate tensors

Internal backward-induction stage of the large-field partition-rank proof (`d ≥ 3`). Develops
iterated dual-number rings `IterDual F lv` and disjoint dual-multilinearity `IsDualMultilinear` /
`HasDualPrk`, evaluates the polynomial adjugate-projection tower in `IterDual F lv` (`evalDual`,
`scriptY`, `psiFn`), establishes the base Schur-complement decomposition at level `d - 2`,
inductively peels off one dual coordinate per step, and proves the uniform-coordinate theorem
`hasPartitionRank_uniform_of_large_field`.
-/

namespace Cslib.Tensor.LargeField.Internal

open scoped BigOperators Matrix DualNumber

/-! ### Multilinear restrictions on uniform coordinates -/

section UniformExtension

private def IsMultilinearOn {R : Type*} [CommSemiring R] {d N : ℕ}
    (S : Finset (Fin d)) (Φ : (Fin d → Fin N → R) → R) : Prop :=
  (∀ x y, (∀ k ∈ S, x k = y k) → Φ x = Φ y) ∧
  (∀ k ∈ S, ∀ x (u v : Fin N → R) (a b : R),
    Φ (Function.update x k (a • u + b • v)) =
      a * Φ (Function.update x k u) + b * Φ (Function.update x k v))

private lemma extendZero_update {R : Type*} [Zero R] {d N : ℕ} {S : Finset (Fin d)}
    [DecidableEq ↥S] (m : ∀ _ : ↥S, Fin N → R) (j : ↥S) (w : Fin N → R) :
    (fun k => if h : k ∈ S then Function.update m j w ⟨k, h⟩ else 0) =
      Function.update (fun k => if h : k ∈ S then m ⟨k, h⟩ else 0) j.val w := by
  funext k
  by_cases hk : k = j.val
  · simp [hk, j.property]
  · rw [Function.update_of_ne hk]
    split_ifs with hS
    · exact Function.update_of_ne (fun h : (⟨k, hS⟩ : ↥S) = j => hk (congrArg Subtype.val h)) w m
    · rfl

private def toSubsetMultilinear {R : Type*} [CommSemiring R] {d N : ℕ} {S : Finset (Fin d)}
    {Φ : (Fin d → Fin N → R) → R} (hΦ : IsMultilinearOn S Φ) :
    (∀ _ : ↥S, Fin N → R) →ₘₗ[R] R where
  toFun y := Φ fun k => if h : k ∈ S then y ⟨k, h⟩ else 0
  map_update_add' m j u v := by
    rw [extendZero_update, extendZero_update, extendZero_update]
    simpa only [one_smul, one_mul] using hΦ.2 j.val j.property _ u v 1 1
  map_update_smul' m j c u := by
    rw [extendZero_update, extendZero_update]
    simpa only [zero_smul, add_zero, zero_mul, RingHom.id_apply, smul_eq_mul] using
      hΦ.2 j.val j.property _ u 0 c 0

private lemma toSubsetMultilinear_apply_restrict {R : Type*} [CommSemiring R] {d N : ℕ}
    {S : Finset (Fin d)} {Φ : (Fin d → Fin N → R) → R} (hΦ : IsMultilinearOn S Φ)
    (x : Fin d → Fin N → R) :
    toSubsetMultilinear hΦ (fun k => x k.val) = Φ x :=
  hΦ.1 _ _ fun k hk => by simp only [hk, ↓reduceDIte]

end UniformExtension

/-! ### Iterated `DualNumber` rings and disjoint dual-multilinearity -/

section IteratedDual

private abbrev IterDual (F : Type*) : ℕ → Type _
  | 0 => F
  | lv + 1 => DualNumber (IterDual F lv)

private instance iterDualCommRing (F : Type*) [CommRing F] : (lv : ℕ) → CommRing (IterDual F lv)
  | 0 => inferInstance
  | lv + 1 =>
    letI := iterDualCommRing F lv
    inferInstance

private instance iterDualAlgebra (F : Type*) [CommRing F] : (lv : ℕ) → Algebra F (IterDual F lv)
  | 0 => Algebra.id F
  | lv + 1 =>
    letI := iterDualCommRing F lv
    letI := iterDualAlgebra F lv
    inferInstance

private abbrev mkDual {R : Type*} [Add R] [Zero R] (a b : R) : DualNumber R :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

@[local simp]
private lemma mkDual_fst {R : Type*} [AddMonoid R] (a b : R) : (mkDual a b).fst = a := by
  simp [mkDual]

@[local simp]
private lemma mkDual_snd {R : Type*} [AddMonoid R] (a b : R) : (mkDual a b).snd = b := by
  simp [mkDual]

private def constCoeff (F : Type*) [CommRing F] : (lv : ℕ) → IterDual F lv →ₐ[F] F
  | 0 => AlgHom.id F F
  | lv + 1 => (constCoeff F lv).comp (TrivSqZeroExt.fstHom F (IterDual F lv) (IterDual F lv))

private lemma constCoeff_succ {F : Type*} [CommRing F] {lv : ℕ} (x : IterDual F (lv + 1)) :
    constCoeff F (lv + 1) x = constCoeff F lv x.fst := rfl

private noncomputable def dualInv (F : Type*) [Field F] : (lv : ℕ) → IterDual F lv → IterDual F lv
  | 0, a => a⁻¹
  | lv + 1, x =>
    let ai := dualInv F lv x.fst
    TrivSqZeroExt.inl ai - TrivSqZeroExt.inr (ai * x.snd * ai)

private lemma mul_dualInv_of_constCoeff_ne_zero {F : Type*} [Field F] :
    ∀ {lv : ℕ} {x : IterDual F lv}, constCoeff F lv x ≠ 0 → x * dualInv F lv x = 1
  | 0, _, hx => mul_inv_cancel₀ hx
  | lv + 1, x, hx => by
    have ih : x.fst * dualInv F lv x.fst = 1 := mul_dualInv_of_constCoeff_ne_zero (lv := lv) hx
    apply TrivSqZeroExt.ext
    · simp [dualInv, ih]
    · simp only [dualInv, DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        sub_zero, zero_sub, TrivSqZeroExt.snd_one]
      have h : x.fst * -(dualInv F lv x.fst * x.snd * dualInv F lv x.fst) +
          x.snd * dualInv F lv x.fst =
          -((x.fst * dualInv F lv x.fst) * (x.snd * dualInv F lv x.fst)) +
            x.snd * dualInv F lv x.fst := by ring
      rw [h, ih]
      ring

private def liftDual (F : Type*) [CommRing F] :
    {lv₁ lv₂ : ℕ} → lv₁ ≤ lv₂ → IterDual F lv₁ →ₐ[F] IterDual F lv₂
  | lv₁, 0, h =>
    Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F 0) (AlgHom.id F _)
      (Nat.eq_zero_of_le_zero h).symm
  | lv₁, lv₂ + 1, h =>
    if hlt : lv₁ ≤ lv₂ then
      (TrivSqZeroExt.inlAlgHom F (IterDual F lv₂) (IterDual F lv₂)).comp (liftDual F hlt)
    else
      Eq.rec (motive := fun k _ => IterDual F k →ₐ[F] IterDual F (lv₂ + 1)) (AlgHom.id F _)
        (by omega : lv₂ + 1 = lv₁)

private lemma liftDual_refl {F : Type*} [CommRing F] {lv : ℕ} {h : lv ≤ lv} (x : IterDual F lv) :
    liftDual F h x = x := by
  cases lv with
  | zero => rfl
  | succ lv =>
    simp only [liftDual, show ¬ (lv + 1 ≤ lv) by omega, ↓reduceDIte, AlgHom.id_apply]

private lemma liftDual_succ {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    liftDual F (Nat.le_succ_of_le h) x = TrivSqZeroExt.inl (liftDual F h x) := by
  simp only [liftDual, h, ↓reduceDIte, AlgHom.comp_apply, TrivSqZeroExt.inlAlgHom_apply]

private lemma liftDual_trans {F : Type*} [CommRing F] {lv₁ lv₂ lv₃ : ℕ}
    (h₁ : lv₁ ≤ lv₂) (h₂ : lv₂ ≤ lv₃) (x : IterDual F lv₁) :
    liftDual F h₂ (liftDual F h₁ x) = liftDual F (le_trans h₁ h₂) x := by
  induction lv₃ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h₂
    obtain rfl := Nat.eq_zero_of_le_zero h₁
    rfl
  | succ lv₃ ih =>
    by_cases hlt : lv₂ ≤ lv₃
    · rw [liftDual_succ hlt, liftDual_succ (h₁.trans hlt), ih hlt]
    · obtain rfl : lv₂ = lv₃ + 1 := by omega
      rw [liftDual_refl]

private lemma constCoeff_liftDual {F : Type*} [CommRing F] {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂)
    (x : IterDual F lv₁) :
    constCoeff F lv₂ (liftDual F h x) = constCoeff F lv₁ x := by
  induction lv₂ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt]
      exact ih hlt
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      rw [liftDual_refl]

private def freeModes (d lv : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun k : Fin d => k.val = 0 ∨ lv < k.val

private lemma mem_freeModes_iff {d lv : ℕ} {k : Fin d} :
    k ∈ freeModes d lv ↔ k.val = 0 ∨ lv < k.val := by
  simp only [freeModes, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma succ_mem_freeModes {d lv : ℕ} (h : lv + 1 < d) :
    (⟨lv + 1, h⟩ : Fin d) ∈ freeModes d lv :=
  mem_freeModes_iff.mpr (Or.inr (Nat.lt_succ_self lv))

private lemma freeModes_succ_spec {d lv : ℕ} {S : Finset (Fin d)} (hlv : lv + 1 < d)
    (hS : S ⊆ freeModes d (lv + 1)) :
    (⟨lv + 1, hlv⟩ : Fin d) ∉ S ∧ S ⊆ freeModes d lv ∧
      insert ⟨lv + 1, hlv⟩ S ⊆ freeModes d lv := by
  have hsub : S ⊆ freeModes d lv := fun k hk =>
    mem_freeModes_iff.mpr ((mem_freeModes_iff.mp (hS hk)).imp id Nat.lt_of_succ_lt)
  exact ⟨fun hm => (mem_freeModes_iff.mp (hS hm)).elim (Nat.succ_ne_zero _) (Nat.lt_irrefl _),
    hsub, Finset.insert_subset_iff.mpr ⟨succ_mem_freeModes hlv, hsub⟩⟩

section DualML

variable {F : Type*} [Field F] {d N : ℕ}

private def IsDualMultilinear :
    (lv : ℕ) → (hlv : lv ≤ d - 2) → Finset (Fin d) →
    ((Fin d → Fin N → F) → IterDual F lv) → Prop
  | 0, _, S, Φ => IsMultilinearOn S Φ
  | lv + 1, hlv, S, Φ =>
    let mStar : Fin d := ⟨lv + 1, by omega⟩
    mStar ∉ S ∧
      IsDualMultilinear lv (by omega) S (fun x => (Φ x).fst) ∧
      IsDualMultilinear lv (by omega) (insert mStar S) (fun x => (Φ x).snd)

private structure DualPrkTerm (lv : ℕ) (hlv : lv ≤ d - 2) (E : Finset (Fin d)) where
  part : Finset (Fin d)
  left : (Fin d → Fin N → F) → IterDual F lv
  right : (Fin d → Fin N → F) → IterDual F lv
  subset : part ⊆ E
  part_nonempty : part.Nonempty
  compl_nonempty : (E \ part).Nonempty
  left_ml : IsDualMultilinear lv hlv part left
  right_ml : IsDualMultilinear lv hlv (E \ part) right

private def HasDualPrk (lv : ℕ) (hlv : lv ≤ d - 2) (E : Finset (Fin d)) (r : ℕ)
    (Φ : (Fin d → Fin N → F) → IterDual F lv) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ r) (terms : Fin k → DualPrkTerm lv hlv E),
    ∀ x, Φ x = ∑ i : Fin k, (terms i).left x * (terms i).right x

private lemma isDualMultilinear_zero :
    ∀ {lv : ℕ} (hlv : lv ≤ d - 2) {S : Finset (Fin d)}, S ⊆ freeModes d lv →
      IsDualMultilinear lv hlv S (fun (_ : Fin d → Fin N → F) => (0 : IterDual F lv))
  | 0, _, _, _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  | lv + 1, hlv, _, hS => by
    obtain ⟨hm, hS', hS''⟩ := freeModes_succ_spec (by omega) hS
    exact ⟨hm, isDualMultilinear_zero (by omega) hS', isDualMultilinear_zero (by omega) hS''⟩

private lemma isDualMultilinear_liftDual {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (hlv₂ : lv₂ ≤ d - 2)
    {S : Finset (Fin d)} (hS : S ⊆ freeModes d lv₂)
    {Φ : (Fin d → Fin N → F) → IterDual F lv₁} (hΦ : IsDualMultilinear lv₁ (by omega) S Φ) :
    IsDualMultilinear lv₂ hlv₂ S (fun x => liftDual F h (Φ x)) := by
  induction lv₂ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact (funext fun x => liftDual_refl (Φ x)).symm ▸ hΦ
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · simp_rw [liftDual_succ hlt]
      obtain ⟨hm, hS', hS''⟩ := freeModes_succ_spec (by omega) hS
      exact ⟨hm, by simpa only [TrivSqZeroExt.fst_inl] using ih hlt (by omega) hS' hΦ,
        by simpa only [TrivSqZeroExt.snd_inl] using isDualMultilinear_zero (by omega) hS''⟩
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      exact (funext fun x => liftDual_refl (Φ x)).symm ▸ hΦ

private lemma isDualMultilinear_const {lv : ℕ} (hlv : lv ≤ d - 2) (c : F) :
    IsDualMultilinear lv hlv ∅
      (fun (_ : Fin d → Fin N → F) => algebraMap F (IterDual F lv) c) := by
  simpa only [← (liftDual F (Nat.zero_le lv)).commutes, Algebra.algebraMap_self,
    RingHom.id_apply] using isDualMultilinear_liftDual (Nat.zero_le lv) hlv (Finset.empty_subset _)
    (⟨fun _ _ _ => rfl, fun _ hk => absurd hk (Finset.notMem_empty _)⟩ :
      IsDualMultilinear 0 (Nat.zero_le _) ∅ fun (_ : Fin d → Fin N → F) => c)

private lemma isDualMultilinear_coord {lv : ℕ} (hlv : lv ≤ d - 2) {k : Fin d}
    (hk : k ∈ freeModes d lv) (i : Fin N) :
    IsDualMultilinear lv hlv {k}
      (fun x : Fin d → Fin N → F => algebraMap F (IterDual F lv) (x k i)) := by
  simpa only [← (liftDual F (Nat.zero_le lv)).commutes, Algebra.algebraMap_self,
    RingHom.id_apply] using
    isDualMultilinear_liftDual (Nat.zero_le lv) hlv (Finset.singleton_subset_iff.mpr hk)
      (⟨fun _ _ hxy => congrFun (hxy k (Finset.mem_singleton_self k)) i,
        fun m hm _ _ _ _ _ => by simp [Finset.mem_singleton.mp hm]⟩ :
        IsDualMultilinear 0 (Nat.zero_le _) {k} fun x : Fin d → Fin N → F => x k i)

private lemma isDualMultilinear_single {lv : ℕ} (hlv : lv ≤ d - 2) (j i : Fin N) :
    IsDualMultilinear lv hlv ∅
      (fun _ : Fin d → Fin N → F =>
        (Pi.single j (1 : IterDual F lv) : Fin N → IterDual F lv) i) := by
  by_cases h : i = j
  · simpa only [h, Pi.single_eq_same, map_one] using isDualMultilinear_const (N := N) hlv (1 : F)
  · simpa only [Pi.single_eq_of_ne h] using
      isDualMultilinear_zero (F := F) (N := N) hlv (Finset.empty_subset _)

private lemma isDualMultilinear_add :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
      {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv S Φ → IsDualMultilinear lv hlv S Ψ →
      IsDualMultilinear lv hlv S (fun x => Φ x + Ψ x)
  | 0, _, _, _, _, hΦ, hΨ =>
    ⟨fun x y hxy => congrArg₂ (· + ·) (hΦ.1 x y hxy) (hΨ.1 x y hxy),
     fun k hk x u v a b => by
       dsimp only
       rw [hΦ.2 k hk x u v a b, hΨ.2 k hk x u v a b]
       ring⟩
  | lv + 1, _, _, _, _, ⟨hm, hΦ1, hΦ2⟩, ⟨_, hΨ1, hΨ2⟩ =>
    ⟨hm, isDualMultilinear_add hΦ1 hΨ1, isDualMultilinear_add hΦ2 hΨ2⟩

private lemma isDualMultilinear_sum {ι : Type*} {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d lv) (t : Finset ι) (Φ : ι → (Fin d → Fin N → F) → IterDual F lv)
    (hΦ : ∀ i ∈ t, IsDualMultilinear lv hlv S (Φ i)) :
    IsDualMultilinear lv hlv S (fun x => ∑ i ∈ t, Φ i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isDualMultilinear_zero hlv hS
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualMultilinear_add (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

private lemma isDualMultilinear_mkDual {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d (lv + 1)) {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv (by omega) S Φ)
    (hΨ : IsDualMultilinear lv (by omega) (insert ⟨lv + 1, by omega⟩ S) Ψ) :
    IsDualMultilinear (lv + 1) hlv S (fun x => mkDual (Φ x) (Ψ x)) :=
  ⟨(freeModes_succ_spec (by omega) hS).1, by simpa using hΦ, by simpa using hΨ⟩

private lemma isDualMultilinear_mul :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {S₁ S₂ : Finset (Fin d)} (_hdisj : Disjoint S₁ S₂)
      {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv S₁ Φ → IsDualMultilinear lv hlv S₂ Ψ →
      IsDualMultilinear lv hlv (S₁ ∪ S₂) (fun x => Φ x * Ψ x)
  | 0, _, S₁, S₂, hdisj, Φ, Ψ, hΦ, hΨ => by
    have hstep : ∀ {A B : Finset (Fin d)} {f g : (Fin d → Fin N → F) → F},
        Disjoint A B → IsMultilinearOn A f → IsMultilinearOn B g →
        ∀ k ∈ A, ∀ x u v a b,
          f (Function.update x k (a • u + b • v)) * g (Function.update x k (a • u + b • v)) =
            a * (f (Function.update x k u) * g (Function.update x k u)) +
            b * (f (Function.update x k v) * g (Function.update x k v)) :=
      fun {A B f g} hd hf hg k hk x u v a b => by
      have hgeq : ∀ w, g (Function.update x k w) = g x := fun w =>
        hg.1 _ _ fun m hm => Function.update_of_ne
          (fun h : m = k => Finset.disjoint_left.mp hd hk (h ▸ hm)) _ _
      rw [hf.2 k hk x u v a b, hgeq, hgeq, hgeq]
      ring
    exact ⟨fun x y hxy => congrArg₂ (· * ·)
        (hΦ.1 x y fun m hm => hxy m (Finset.mem_union_left S₂ hm))
        (hΨ.1 x y fun m hm => hxy m (Finset.mem_union_right S₁ hm)),
      fun k hk x u v a b => (Finset.mem_union.mp hk).elim
        (fun hk1 => hstep hdisj hΦ hΨ k hk1 x u v a b)
        (fun hk2 => by simpa only [mul_comm] using hstep hdisj.symm hΨ hΦ k hk2 x u v a b)⟩
  | lv + 1, hlv, S₁, S₂, hdisj, _, _, ⟨hm1, hΦ1, hΦ2⟩, ⟨hm2, hΨ1, hΨ2⟩ =>
    ⟨by simp [hm1, hm2], isDualMultilinear_mul hdisj hΦ1 hΨ1, isDualMultilinear_add
      (Finset.union_insert (⟨lv + 1, by omega⟩ : Fin d) S₁ S₂ ▸
        isDualMultilinear_mul (Finset.disjoint_insert_right.mpr ⟨hm1, hdisj⟩) hΦ1 hΨ2)
      (Finset.insert_union (⟨lv + 1, by omega⟩ : Fin d) S₁ S₂ ▸
        isDualMultilinear_mul (Finset.disjoint_insert_left.mpr ⟨hm2, hdisj⟩) hΦ2 hΨ1)⟩

private lemma isDualMultilinear_mul_empty_left {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv ∅ Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.empty_union] using isDualMultilinear_mul (Finset.disjoint_empty_left S) hΦ hΨ

private lemma isDualMultilinear_mul_empty_right {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv ∅ Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x * Ψ x) := by
  simpa only [Finset.union_empty] using isDualMultilinear_mul (Finset.disjoint_empty_right S) hΦ hΨ

private lemma isDualMultilinear_neg {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ : (Fin d → Fin N → F) → IterDual F lv} (hΦ : IsDualMultilinear lv hlv S Φ) :
    IsDualMultilinear lv hlv S (fun x => -Φ x) := by
  simpa only [map_neg, map_one, neg_one_mul] using
    isDualMultilinear_mul_empty_left (isDualMultilinear_const hlv (-1 : F)) hΦ

private lemma isDualMultilinear_sub {lv : ℕ} {hlv : lv ≤ d - 2} {S : Finset (Fin d)}
    {Φ Ψ : (Fin d → Fin N → F) → IterDual F lv}
    (hΦ : IsDualMultilinear lv hlv S Φ) (hΨ : IsDualMultilinear lv hlv S Ψ) :
    IsDualMultilinear lv hlv S (fun x => Φ x - Ψ x) := by
  simpa only [sub_eq_add_neg] using isDualMultilinear_add hΦ (isDualMultilinear_neg hΨ)

private lemma isDualMultilinear_prod {ι : Type*} {lv : ℕ} {hlv : lv ≤ d - 2} (U : Finset ι)
    (S : ι → Finset (Fin d)) (Φ : ι → (Fin d → Fin N → F) → IterDual F lv)
    (hdisj : (U : Set ι).PairwiseDisjoint S)
    (hΦ : ∀ i ∈ U, IsDualMultilinear lv hlv (S i) (Φ i)) :
    IsDualMultilinear lv hlv (U.biUnion S) (fun x => ∏ i ∈ U, Φ i x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [Finset.biUnion_empty, Finset.prod_empty, map_one] using
      isDualMultilinear_const hlv (1 : F)
  | @insert a s ha ih =>
    simp_rw [Finset.biUnion_insert, Finset.prod_insert ha]
    refine isDualMultilinear_mul (Finset.disjoint_left.mpr fun m hma hms => by
        obtain ⟨b, hb, hmb⟩ := Finset.mem_biUnion.mp hms
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_insert_self a s)
          (Finset.mem_insert_of_mem hb) fun h => ha (h ▸ hb)) hma hmb)
      (hΦ a (Finset.mem_insert_self a s))
      (ih (hdisj.subset (Finset.subset_insert a s)) fun b hb => hΦ b (Finset.mem_insert_of_mem hb))

private lemma isDualMultilinear_dualInv :
    ∀ {lv : ℕ} {hlv : lv ≤ d - 2} {Φ : (Fin d → Fin N → F) → IterDual F lv},
      IsDualMultilinear lv hlv ∅ Φ →
      IsDualMultilinear lv hlv ∅ (fun x => dualInv F lv (Φ x))
  | 0, _, _, hΦ =>
    ⟨fun x y _ => congrArg Inv.inv (hΦ.1 x y fun _ h => absurd h (Finset.notMem_empty _)),
     fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | lv + 1, _, _, ⟨hm, hΦ1, hΦ2⟩ => by
    have hai := isDualMultilinear_dualInv hΦ1
    refine ⟨hm, by simpa [dualInv] using hai, by
      simpa [dualInv] using isDualMultilinear_neg
        (isDualMultilinear_mul_empty_right (isDualMultilinear_mul_empty_left hai hΦ2) hai)⟩

private lemma hasDualPrk_of_sum {lv : ℕ} {hlv : lv ≤ d - 2} {E : Finset (Fin d)} {k₁ k₂ r : ℕ}
    (hk : k₁ + k₂ ≤ r) (t₁ : Fin k₁ → DualPrkTerm lv hlv E) (t₂ : Fin k₂ → DualPrkTerm lv hlv E)
    {Φ : (Fin d → Fin N → F) → IterDual F lv}
    (heq : ∀ x, Φ x = (∑ i, (t₁ i).left x * (t₁ i).right x) +
      ∑ i, (t₂ i).left x * (t₂ i).right x) :
    HasDualPrk lv hlv E r Φ := by
  let e := finSumFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ + k₂, hk, Sum.elim t₁ t₂ ∘ e.symm, fun x => ?_⟩
  simp only [Function.comp_apply, heq x]
  rw [← Fintype.sum_equiv e
    (fun s => (Sum.elim t₁ t₂ s).left x * (Sum.elim t₁ t₂ s).right x)
    (fun i => (Sum.elim t₁ t₂ (e.symm i)).left x * (Sum.elim t₁ t₂ (e.symm i)).right x)
    (fun _ => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
  rfl

private lemma hasDualPrk_add {lv : ℕ} {hlv : lv ≤ d - 2} {E : Finset (Fin d)} {r₁ r₂ : ℕ}
    {Φ₁ Φ₂ : (Fin d → Fin N → F) → IterDual F lv}
    (h₁ : HasDualPrk lv hlv E r₁ Φ₁) (h₂ : HasDualPrk lv hlv E r₂ Φ₂) :
    HasDualPrk lv hlv E (r₁ + r₂) (fun x => Φ₁ x + Φ₂ x) := by
  rcases h₁ with ⟨k₁, hk₁, t₁, heq₁⟩
  rcases h₂ with ⟨k₂, hk₂, t₂, heq₂⟩
  exact hasDualPrk_of_sum (Nat.add_le_add hk₁ hk₂) t₁ t₂ fun x => by rw [heq₁ x, heq₂ x]

private lemma hasDualPrk_snd {lv : ℕ} (hlv : lv + 1 ≤ d - 2) {E : Finset (Fin d)}
    (hE : E ⊆ freeModes d (lv + 1)) {r : ℕ} {Φ : (Fin d → Fin N → F) → IterDual F (lv + 1)}
    (hΦ : HasDualPrk (lv + 1) hlv E r Φ) :
    HasDualPrk lv (by omega) (insert ⟨lv + 1, by omega⟩ E) (2 * r) (fun x => (Φ x).snd) := by
  set mStar : Fin d := ⟨lv + 1, by omega⟩
  have hmE : mStar ∉ E := (freeModes_succ_spec (by omega) hE).1
  rcases hΦ with ⟨k, hk, terms, heq⟩
  let mkL (i : Fin k) : DualPrkTerm lv (by omega) (insert mStar E) :=
    have hsdiff : insert mStar E \ (terms i).part = insert mStar (E \ (terms i).part) := by
      have hmI : mStar ∉ (terms i).part := fun h => hmE ((terms i).subset h)
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      grind
    ⟨(terms i).part, fun x => ((terms i).left x).fst, fun x => ((terms i).right x).snd,
      (terms i).subset.trans (Finset.subset_insert mStar E), (terms i).part_nonempty,
      hsdiff.symm ▸ ⟨mStar, Finset.mem_insert_self _ _⟩,
      match (terms i).left_ml with | ⟨_, h, _⟩ => h,
      hsdiff.symm ▸ match (terms i).right_ml with | ⟨_, _, h⟩ => h⟩
  let mkR (i : Fin k) : DualPrkTerm lv (by omega) (insert mStar E) :=
    have hsdiff : insert mStar E \ insert mStar (terms i).part = E \ (terms i).part := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      grind
    ⟨insert mStar (terms i).part, fun x => ((terms i).left x).snd, fun x => ((terms i).right x).fst,
      Finset.insert_subset_insert mStar (terms i).subset, ⟨mStar, Finset.mem_insert_self _ _⟩,
      hsdiff.symm ▸ (terms i).compl_nonempty,
      match (terms i).left_ml with | ⟨_, _, h⟩ => h,
      hsdiff.symm ▸ match (terms i).right_ml with | ⟨_, h, _⟩ => h⟩
  exact hasDualPrk_of_sum (by omega) mkL mkR fun x => by
    rw [heq x, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl

end DualML

end IteratedDual

/-! ### Iterated dual evaluation of the polynomial tower -/

section DualEvaluation

private lemma extendTensor_dual_snd {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {d N : ℕ} (T : (Fin d → Fin N → F) →ₘₗ[F] F) (s : Fin d)
    (Z : Fin d → Fin N → R) (u v : Fin N → R) :
    (extendTensor (R := DualNumber R) T (fun k =>
      if k = s then fun i => mkDual (u i) (v i)
      else fun i => TrivSqZeroExt.inl (Z k i))).snd =
    extendTensor (R := R) T (Function.update Z s v) := by
  simp only [extendTensor_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hprod_inl : (∏ k ∈ Finset.univ.erase s,
      (if k = s then fun i => mkDual (u i) (v i)
      else fun i => TrivSqZeroExt.inl (Z k i)) (idx k)) =
      TrivSqZeroExt.inl (∏ k ∈ Finset.univ.erase s, Z k (idx k)) := by
    change _ = TrivSqZeroExt.inlHom R R (∏ k ∈ Finset.univ.erase s, Z k (idx k))
    rw [map_prod (TrivSqZeroExt.inlHom R R)]
    exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  have hprod_upd : ∏ k ∈ Finset.univ.erase s, Function.update Z s v k (idx k) =
      ∏ k ∈ Finset.univ.erase s, Z k (idx k) :=
    Finset.prod_congr rfl fun k hk =>
      congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _) _
  rw [hprod_inl, hprod_upd, Function.update_self]
  simp only [↓reduceIte, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, mkDual_fst, mkDual_snd,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
  change algebraMap F R (T fun k => Pi.single (idx k) 1) *
      (u (idx s) * 0 + v (idx s) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) +
      0 * (u (idx s) * ∏ k ∈ Finset.univ.erase s, Z k (idx k)) = _
  ring

variable {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d) (u : TowerVar d N → F)

private abbrev modeOf (t : Fin (d - 2)) : Fin d := ⟨t.val + 1, by omega⟩

private def evalDualVar (x : Fin d → Fin N → F) (v : TowerVar d N) : IterDual F (v.1.val + 1) :=
  mkDual (algebraMap F (IterDual F v.1.val) (u v))
    (algebraMap F (IterDual F v.1.val) (x (modeOf hd v.1) v.2))

private noncomputable def evalDual (lv : ℕ) (x : Fin d → Fin N → F) :
    MvPolynomial (TowerVar d N) F →ₐ[F] IterDual F lv :=
  MvPolynomial.aeval fun v : TowerVar d N =>
    if hle : v.1.val + 1 ≤ lv then liftDual F hle (evalDualVar hd u x v) else 0

private lemma isDualMultilinear_evalDual (lv : ℕ) (hlv : lv ≤ d - 2)
    (p : MvPolynomial (TowerVar d N) F) :
    IsDualMultilinear lv hlv ∅ (fun x => evalDual hd u lv x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [evalDual, MvPolynomial.aeval_C] using isDualMultilinear_const hlv a
  | add _ _ hp hq => simpa only [map_add] using isDualMultilinear_add hp hq
  | mul_X _ v hp =>
    simp only [map_mul, evalDual, MvPolynomial.aeval_X]
    refine isDualMultilinear_mul_empty_left hp ?_
    split_ifs with hle
    · exact isDualMultilinear_liftDual hle hlv (Finset.empty_subset _)
        (isDualMultilinear_mkDual (by omega) (Finset.empty_subset _)
          (isDualMultilinear_const (by omega) (u v))
          (isDualMultilinear_coord (by omega) (succ_mem_freeModes (modeOf hd v.1).isLt) v.2))
    · exact isDualMultilinear_zero hlv (Finset.empty_subset _)

private lemma map_evalDual_of_vars {R : Type*} [CommRing R] {lv : ℕ} (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1))
    (φ : IterDual F lv →+* R) (g : F →+* R)
    (hcomp : φ.comp (algebraMap F (IterDual F lv)) = g) (val : TowerVar d N → R)
    (hval : ∀ (v : TowerVar d N) (hle : v.1.val + 1 ≤ lv),
      φ (liftDual F hle (evalDualVar hd u x v)) = val v) :
    φ (evalDual hd u lv x p) = MvPolynomial.eval₂ g val p := by
  simp only [evalDual, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.hom_eval₂, hcomp]
  refine MvPolynomial.eval₂Hom_congr' (f₁ := g) rfl (fun v hv _ => ?_) rfl
  have hle : v.1.val + 1 ≤ lv := Nat.le_of_lt_succ (mem_varLt_iff.mp (hvars hv))
  simpa only [hle, ↓reduceDIte] using hval v hle

private lemma evalDual_lift_succ {lv : ℕ} (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1)) :
    evalDual hd u (lv + 1) x p = TrivSqZeroExt.inl (evalDual hd u lv x p) := by
  symm
  change TrivSqZeroExt.inlHom (IterDual F lv) (IterDual F lv) (evalDual hd u lv x p) = _
  exact map_evalDual_of_vars hd u x hvars (TrivSqZeroExt.inlHom (IterDual F lv) (IterDual F lv))
    (algebraMap F (IterDual F (lv + 1))) (RingHom.ext fun _ => rfl)
    (fun v => if hle : v.1.val + 1 ≤ lv + 1 then liftDual F hle (evalDualVar hd u x v) else 0)
    fun v hle => by
      simp only [Nat.le_succ_of_le hle, ↓reduceDIte]
      exact (liftDual_succ hle _).symm

private lemma evalDual_lift {lv₁ lv₂ : ℕ} (h : lv₁ ≤ lv₂) (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv₁ + 1)) :
    evalDual hd u lv₂ x p = liftDual F h (evalDual hd u lv₁ x p) := by
  induction lv₂ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [liftDual_refl]
  | succ lv₂ ih =>
    by_cases hlt : lv₁ ≤ lv₂
    · rw [liftDual_succ hlt, ← ih hlt]
      exact evalDual_lift_succ hd u x (hvars.trans (varLt_mono (by omega)))
    · obtain rfl : lv₁ = lv₂ + 1 := by omega
      rw [liftDual_refl]

private lemma constCoeff_evalDual (lv : ℕ) (x : Fin d → Fin N → F)
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (lv + 1)) :
    constCoeff F lv (evalDual hd u lv x p) = MvPolynomial.eval u p := by
  change (constCoeff F lv).toRingHom (evalDual hd u lv x p) = MvPolynomial.eval₂ (RingHom.id F) u p
  refine map_evalDual_of_vars hd u x hvars (constCoeff F lv).toRingHom (RingHom.id F)
    (RingHom.ext fun c => (constCoeff F lv).commutes c) u fun v hle => ?_
  change constCoeff F lv (liftDual F hle _) = u v
  rw [constCoeff_liftDual, constCoeff_succ, evalDualVar, mkDual_fst]
  exact (constCoeff F v.1.val).commutes (u v)

end DualEvaluation

/-! ### Dualized Schur-complement coefficients and backward induction on `psiFn` -/

section BackwardInduction

variable {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d)
  (T : (Fin d → Fin N → F) →ₘₗ[F] F) (ω : Anchor d N F) (u : TowerVar d N → F)

private abbrev mZero : Fin d := ⟨0, by omega⟩

private abbrev mLast : Fin d := ⟨d - 1, by omega⟩

private abbrev sLast : Fin (d - 1) := ⟨d - 2, by omega⟩

private lemma mZero_ne_mLast : mZero hd ≠ mLast hd :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.sub_pos_of_lt (by omega)))

private noncomputable def pDual (s : Fin (d - 1)) (x : Fin d → Fin N → F) : IterDual F s.val :=
  evalDual hd u s.val x (towerDet hd T ω s)

private lemma constCoeff_pDual_eq (s : Fin (d - 1)) (x : Fin d → Fin N → F) :
    ⇑(constCoeff F s.val) (pDual hd T ω u s x) = MvPolynomial.eval u (towerDet hd T ω s) :=
  constCoeff_evalDual hd u s.val x
    (vars_det_submatrix_subset (towerMat_and_Y_vars_subset hd T ω s).1 _ _)

private lemma pDual_mul_dualInv (s : Fin (d - 1))
    (hu : MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) (x : Fin d → Fin N → F) :
    pDual hd T ω u s x * dualInv F s.val (pDual hd T ω u s x) = 1 :=
  mul_dualInv_of_constCoeff_ne_zero (by rwa [constCoeff_pDual_eq])

private noncomputable def pDualProd (x : Fin d → Fin N → F) : IterDual F (d - 2) :=
  ∏ t : Fin (d - 2), liftDual F (by omega : t.val ≤ d - 2) (pDual hd T ω u (stepOf hd t) x)

private noncomputable def betaCoeff (s : Fin (d - 1)) (α : Fin (towerRank hd T ω s))
    (x : Fin d → Fin N → F) (v : Fin N → F) : IterDual F s.val :=
  dualInv F s.val (pDual hd T ω u s x) *
    ∑ β : Fin (towerRank hd T ω s), ∑ ν : Fin N,
      evalDual hd u s.val x
        (((towerMat hd T ω s).submatrix (towerI hd T ω s) (towerJ hd T ω s)).adjugate α β) *
      evalDual hd u s.val x (towerMat hd T ω s (towerI hd T ω s β) ν) *
      algebraMap F (IterDual F s.val) (v ν)

private lemma pDual_mul_betaCoeff (s : Fin (d - 1))
    (hu : MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) (α : Fin (towerRank hd T ω s))
    (x : Fin d → Fin N → F) (v : Fin N → F) :
    pDual hd T ω u s x * betaCoeff hd T ω u s α x v =
      ∑ β : Fin (towerRank hd T ω s), ∑ ν : Fin N,
        evalDual hd u s.val x
          (((towerMat hd T ω s).submatrix (towerI hd T ω s) (towerJ hd T ω s)).adjugate α β) *
        evalDual hd u s.val x (towerMat hd T ω s (towerI hd T ω s β) ν) *
        algebraMap F (IterDual F s.val) (v ν) := by
  dsimp only [betaCoeff]
  rw [← mul_assoc, pDual_mul_dualInv hd T ω u s hu x, one_mul]

private lemma isDualMultilinear_betaCoeff (s : Fin (d - 1)) {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d s.val) (v : (Fin d → Fin N → F) → Fin N → F)
    (hv : ∀ ν, IsDualMultilinear s.val (by omega) S
      (fun x => algebraMap F (IterDual F s.val) (v x ν)))
    (α : Fin (towerRank hd T ω s)) :
    IsDualMultilinear s.val (by omega) S (fun x => betaCoeff hd T ω u s α x (v x)) :=
  isDualMultilinear_mul_empty_left
    (isDualMultilinear_dualInv (isDualMultilinear_evalDual hd u s.val (by omega) _))
    (isDualMultilinear_sum hS _ _ fun _ _ => isDualMultilinear_sum hS _ _ fun ν _ =>
      isDualMultilinear_mul_empty_left
        (isDualMultilinear_mul_empty_left
          (isDualMultilinear_evalDual hd u s.val (by omega) _)
          (isDualMultilinear_evalDual hd u s.val (by omega) _))
        (hv ν))

private noncomputable def piDual (s : Fin (d - 1)) (x : Fin d → Fin N → F)
    (v : Fin N → F) : Fin N → IterDual F s.val := fun ν =>
  algebraMap F (IterDual F s.val) (v ν) -
    ∑ α : Fin (towerRank hd T ω s),
      betaCoeff hd T ω u s α x v *
        (Pi.single (towerJ hd T ω s α) (1 : IterDual F s.val) : Fin N → IterDual F s.val) ν

private lemma isDualMultilinear_piDual (s : Fin (d - 1)) {S : Finset (Fin d)}
    (hS : S ⊆ freeModes d s.val) (v : (Fin d → Fin N → F) → Fin N → F)
    (hv : ∀ ν, IsDualMultilinear s.val (by omega) S
      (fun x => algebraMap F (IterDual F s.val) (v x ν)))
    (ν : Fin N) :
    IsDualMultilinear s.val (by omega) S (fun x => piDual hd T ω u s x (v x) ν) :=
  isDualMultilinear_sub (hv ν) (isDualMultilinear_sum hS _ _ fun α _ =>
    isDualMultilinear_mul_empty_right (isDualMultilinear_betaCoeff hd T ω u s hS v hv α)
      (isDualMultilinear_single (by omega) _ ν))

private noncomputable def scriptY (t : Fin (d - 2)) (x : Fin d → Fin N → F) :
    Fin N → IterDual F (t.val + 1) := fun ν =>
  mkDual (piDual hd T ω u (stepOf hd t) x (fun i => u (t, i)) ν)
    (piDual hd T ω u (stepOf hd t) x (x (modeOf hd t)) ν)

private lemma isDualMultilinear_scriptY (t : Fin (d - 2)) (ν : Fin N) :
    IsDualMultilinear (t.val + 1) (by omega) ∅ (fun x => scriptY hd T ω u t x ν) :=
  have hs := succ_mem_freeModes (modeOf hd t).isLt
  isDualMultilinear_mkDual (by omega) (Finset.empty_subset _)
    (isDualMultilinear_piDual hd T ω u (stepOf hd t) (Finset.empty_subset _)
      (fun _ i => u (t, i)) (fun _ => isDualMultilinear_const (by omega) _) ν)
    (isDualMultilinear_piDual hd T ω u (stepOf hd t) (Finset.singleton_subset_iff.mpr hs)
      (fun x => x (modeOf hd t)) (fun i => isDualMultilinear_coord (by omega) hs i) ν)

private lemma evalDual_towerY_eq (t : Fin (d - 2))
    (hu : MvPolynomial.eval u (towerDet hd T ω (stepOf hd t)) ≠ 0)
    (x : Fin d → Fin N → F) (ν : Fin N) :
    evalDual hd u (t.val + 1) x (towerY hd T ω t ν) =
      TrivSqZeroExt.inl (pDual hd T ω u (stepOf hd t) x) * scriptY hd T ω u t x ν := by
  set s := stepOf hd t
  set ev1 := evalDual hd u (t.val + 1) x
  set M := towerMat hd T ω s
  set B := M.submatrix (towerI hd T ω s) (towerJ hd T ω s)
  rw [congrFun (towerY_eq_adjProj hd T ω t) ν, adjProj_apply]
  have hvarsM := (towerMat_and_Y_vars_subset hd T ω s).1
  have hM_ev : ∀ i j, ev1 (M i j) = TrivSqZeroExt.inl (evalDual hd u t.val x (M i j)) :=
    fun i j => evalDual_lift_succ hd u x (hvarsM i j)
  have hAdj_ev : ∀ α β, ev1 (B.adjugate α β) =
      TrivSqZeroExt.inl (evalDual hd u t.val x (B.adjugate α β)) := fun α β =>
    evalDual_lift_succ hd u x (vars_adjugate_submatrix_subset hvarsM _ _ α β)
  have hevX : ∀ i : Fin N, ev1 (MvPolynomial.X (t, i)) = evalDualVar hd u x (t, i) := fun i => by
    simp only [ev1, evalDual, MvPolynomial.aeval_X, le_rfl, ↓reduceDIte]
    exact liftDual_refl _
  have hterm : ∀ α,
      ev1 ((∑ β, B.adjugate α β * M.mulVec (fun j => MvPolynomial.X (t, j)) (towerI hd T ω s β)) *
        (Pi.single (towerJ hd T ω s α) (1 : MvPolynomial (TowerVar d N) F) :
          Fin N → MvPolynomial (TowerVar d N) F) ν) =
      mkDual (pDual hd T ω u s x * betaCoeff hd T ω u s α x (fun i => u (t, i)))
        (pDual hd T ω u s x * betaCoeff hd T ω u s α x (x (modeOf hd t))) *
      TrivSqZeroExt.inl ((Pi.single (towerJ hd T ω s α) (1 : IterDual F t.val) :
        Fin N → IterDual F t.val) ν) := fun α => by
    rw [map_mul, map_piSingle_one ev1, ← map_piSingle_one (TrivSqZeroExt.inlHom _ _)]
    congr 1
    simp only [map_sum, map_mul, Matrix.mulVec, dotProduct, hAdj_ev, hM_ev, hevX, evalDualVar]
    apply TrivSqZeroExt.ext <;>
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sum,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mkDual_fst,
        mkDual_snd, zero_mul, add_zero]
      rw [pDual_mul_betaCoeff hd T ω u s hu]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have hdet_ev : ev1 (towerDet hd T ω s) = TrivSqZeroExt.inl (pDual hd T ω u s x) :=
    evalDual_lift_succ hd u x (vars_det_submatrix_subset hvarsM _ _)
  rw [map_sub, map_mul, map_sum]
  change ev1 (towerDet hd T ω s) * ev1 (MvPolynomial.X (t, ν)) - ∑ α, _ = _
  rw [hdet_ev, hevX ν, Finset.sum_congr rfl fun α _ => hterm α]
  apply TrivSqZeroExt.ext <;>
    simp only [scriptY, piDual, pDual, evalDualVar, s, stepOf, DualNumber.snd_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mkDual_fst, mkDual_snd,
      zero_mul, mul_zero, add_zero, zero_add, mul_sub, Finset.mul_sum, Finset.sum_const_zero,
      sub_self, mul_assoc]

private noncomputable def psiArgs (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) :
    Fin d → Fin N → IterDual F lv := fun m =>
  if h0 : m.val = 0 then fun i => algebraMap F (IterDual F lv) (x m i)
  else if hlt : m.val ≤ lv then
    fun i => liftDual F (by omega : m.val - 1 + 1 ≤ lv)
      (scriptY hd T ω u ⟨m.val - 1, by omega⟩ x i)
  else fun i => algebraMap F (IterDual F lv) (x m i)

private noncomputable def psiFn (lv : ℕ) (hlv : lv ≤ d - 2) (x : Fin d → Fin N → F) :
    IterDual F lv :=
  extendTensor T (psiArgs hd T ω u lv hlv x)

private lemma isDualMultilinear_psiSlice (lv : ℕ) (hlv : lv ≤ d - 2) (c : Fin N → IterDual F lv)
    (hc : ∀ i, IsDualMultilinear lv hlv ∅ (fun _ : Fin d → Fin N → F => c i)) :
    IsDualMultilinear lv hlv (freeModes d lv \ {⟨lv + 1, by omega⟩})
      (fun x => extendTensor T
        (Function.update (psiArgs hd T ω u lv hlv x) ⟨lv + 1, by omega⟩ c)) := by
  classical
  set mCur : Fin d := ⟨lv + 1, by omega⟩
  set Sact : Finset (Fin d) := freeModes d lv \ {mCur}
  simp only [extendTensor_apply]
  refine isDualMultilinear_sum Finset.sdiff_subset Finset.univ _ fun idx _ =>
    isDualMultilinear_mul_empty_left (isDualMultilinear_const hlv _) ?_
  let f (m : Fin d) (x : Fin d → Fin N → F) : IterDual F lv :=
    Function.update (psiArgs hd T ω u lv hlv x) mCur c m (idx m)
  have hprod_empty : IsDualMultilinear lv hlv ∅ (fun x => ∏ m ∈ Finset.univ \ Sact, f m x) := by
    have hemp : (Finset.univ \ Sact).biUnion (fun _ => (∅ : Finset (Fin d))) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ h => by simp at h
    simpa only [hemp] using
      isDualMultilinear_prod (Finset.univ \ Sact) (fun _ => ∅) f
        (fun _ _ _ _ _ => Finset.disjoint_empty_left ∅) fun m hm => by
          by_cases hmc : m = mCur
          · simpa only [hmc, f, Function.update_self] using hc (idx mCur)
          · have hm_not : m ∉ freeModes d lv := fun h =>
              (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mpr ⟨h, Finset.notMem_singleton.mpr hmc⟩)
            have hm_le : m.val ≠ 0 ∧ m.val ≤ lv := by
              have := mt mem_freeModes_iff.mpr hm_not
              omega
            simp only [f, Function.update_of_ne hmc, psiArgs, hm_le.1, hm_le.2, ↓reduceDIte]
            exact isDualMultilinear_liftDual (by omega) hlv (Finset.empty_subset _)
              (isDualMultilinear_scriptY hd T ω u ⟨m.val - 1, by omega⟩ (idx m))
  have hprod_act : IsDualMultilinear lv hlv Sact (fun x => ∏ m ∈ Sact, f m x) := by
    simpa only [Finset.biUnion_singleton_eq_self] using
      isDualMultilinear_prod Sact (fun m => {m}) f
        (fun _ _ _ _ hne => Finset.disjoint_singleton.mpr hne) fun a haS => by
          have hne : a ≠ mCur := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp haS).2
          have hfree : a ∈ freeModes d lv := (Finset.mem_sdiff.mp haS).1
          simp only [f, Function.update_of_ne hne, psiArgs]
          split_ifs with ha0 hale
          · exact isDualMultilinear_coord hlv hfree (idx a)
          · exact absurd (mem_freeModes_iff.mp hfree) (by omega)
          · exact isDualMultilinear_coord hlv hfree (idx a)
  change IsDualMultilinear lv hlv Sact (fun x => ∏ m : Fin d, f m x)
  simp_rw [← Finset.prod_sdiff (Finset.subset_univ Sact)]
  exact isDualMultilinear_mul_empty_left hprod_empty hprod_act

private lemma evalDual_towerMat_last_eq
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0)
    (x : Fin d → Fin N → F) (i₀ j₀ : Fin N) :
    evalDual hd u (d - 2) x (towerMat hd T ω (sLast hd) i₀ j₀) =
      pDualProd hd T ω u x * extendTensor T (Function.update
        (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) (mZero hd) (Pi.single i₀ 1))
        (mLast hd) (Pi.single j₀ 1)) := by
  simp only [towerMat, towerSliceMat]
  rw [extendTensor_map]
  simp only [extendTensor_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← mul_assoc, mul_comm (pDualProd hd T ω u x), mul_assoc]
  congr 1
  have hmode : ∀ m : Fin d,
      evalDual hd u (d - 2) x (towerSliceArgs hd ω (towerY hd T ω) (sLast hd) i₀ j₀ m (idx m)) =
        (if 1 ≤ m.val ∧ m.val < d - 1 then
          liftDual F (by omega : m.val - 1 ≤ d - 2) (pDual hd T ω u ⟨m.val - 1, by omega⟩ x)
        else 1) *
        Function.update (Function.update (psiArgs hd T ω u (d - 2) le_rfl x) (mZero hd)
          (Pi.single i₀ 1)) (mLast hd) (Pi.single j₀ 1) m (idx m) := fun m => by
    by_cases hm0 : m = mZero hd
    · subst hm0
      simp only [towerSliceArgs, mZero, show ¬ (1 ≤ 0 ∧ 0 < d - 1) by omega, ↓reduceDIte,
        ↓reduceIte, one_mul, Function.update_of_ne (mZero_ne_mLast hd), Function.update_self]
      exact map_piSingle_one (evalDual hd u (d - 2) x) i₀ (idx (mZero hd))
    · by_cases hmd : m = mLast hd
      · subst hmd
        simp only [mLast, towerSliceArgs, Function.update_self,
          show ¬ (1 ≤ d - 1 ∧ d - 1 < d - 1) by omega, show d - 1 ≠ 0 by omega,
          show d - 2 + 1 = d - 1 by omega, ↓reduceDIte, ↓reduceIte, one_mul]
        exact map_piSingle_one (evalDual hd u (d - 2) x) j₀ (idx (mLast hd))
      · have hcond : 1 ≤ m.val ∧ m.val < d - 1 := by
          have : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
          have : m.val ≠ d - 1 := fun h => hmd (Fin.ext h)
          omega
        simp only [towerSliceArgs, show m.val ≠ 0 by omega, show m.val ≠ d - 2 + 1 by omega,
          show m.val < d - 2 + 1 by omega, hcond, and_self, ↓reduceDIte, ↓reduceIte,
          Function.update_of_ne hmd, Function.update_of_ne hm0, psiArgs,
          show m.val ≤ d - 2 by omega]
        set t : Fin (d - 2) := ⟨m.val - 1, by omega⟩
        rw [evalDual_lift hd u (lv₁ := t.val + 1) (by omega) x
            ((towerMat_and_Y_vars_subset hd T ω (stepOf hd t)).2 t.isLt (idx m)),
          evalDual_towerY_eq hd T ω u t (hu (stepOf hd t)) x (idx m), map_mul]
        congr 1
        have h1 := liftDual_succ (F := F) (le_refl t.val) (pDual hd T ω u (stepOf hd t) x)
        rw [liftDual_refl] at h1
        rw [← h1, liftDual_trans]
  simp_rw [hmode, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun t _ => modeOf hd t)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos t.val,
      Nat.lt_of_lt_of_eq (Nat.succ_lt_succ t.isLt) (by omega)⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun m hm => ⟨⟨m.val - 1, by
        have := (Finset.mem_filter.mp hm).2
        omega⟩,
      Finset.mem_univ _, Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp hm).2.1)⟩)
    (fun _ _ => rfl)

private lemma psiFn_base_eq_sum
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0)
    (x : Fin d → Fin N → F) :
    psiFn hd T ω u (d - 2) le_rfl x =
      ∑ α : Fin (towerRank hd T ω (sLast hd)),
        extendTensor T (Function.update (psiArgs hd T ω u (d - 2) le_rfl x)
          (mLast hd) (Pi.single (towerJ hd T ω (sLast hd) α) 1)) *
        betaCoeff hd T ω u (sLast hd) α x (x (mLast hd)) := by
  set sL := sLast hd
  set Z := psiArgs hd T ω u (d - 2) le_rfl x
  set M := towerMat hd T ω sL
  set I := towerI hd T ω sL
  set J := towerJ hd T ω sL
  set ev := evalDual hd u (d - 2) x
  set Λ := pDualProd hd T ω u x
  set pL := pDual hd T ω u sL x
  set M_ev : Fin N → Fin N → IterDual F (d - 2) := fun i j => ev (M i j)
  have hM_fac : ∀ i₀ j₀, M_ev i₀ j₀ = Λ * extendTensor T (Function.update
      (Function.update Z (mZero hd) (Pi.single i₀ 1)) (mLast hd) (Pi.single j₀ 1)) :=
    evalDual_towerMat_last_eq hd T ω u hu x
  have hschur : ∀ i₀ j₀, pL * M_ev i₀ j₀ =
      ∑ α, ∑ β, M_ev i₀ (J α) * ev ((M.submatrix I J).adjugate α β) * M_ev (I β) j₀ :=
    fun i₀ j₀ => by
    have h := congrArg ev (adjugate_schur_identity M (towerDet_ne_zero hd T ω sL) i₀ j₀)
    simp only [map_mul, map_sum] at h
    exact h
  have hA_exp : ∀ α, Λ * extendTensor T (Function.update Z (mLast hd) (Pi.single (J α) 1)) =
      ∑ i₀, algebraMap F (IterDual F (d - 2)) (x (mZero hd) i₀) * M_ev i₀ (J α) := fun α => by
    rw [multilinear_expand_mode (extendTensor T) _ (mZero hd), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    simp only [Function.update_of_ne (mZero_ne_mLast hd), Z, psiArgs, mZero, ↓reduceDIte]
    rw [hM_fac i₀ (J α), Function.update_comm (mZero_ne_mLast hd)]
    ring
  have hpsi_exp := multilinear_expand_two_modes (extendTensor T) Z (mZero_ne_mLast hd)
  simp only [Z, psiArgs, mZero, mLast, show d - 1 ≠ 0 by omega,
    show ¬ (d - 1 ≤ d - 2) by omega, ↓reduceDIte] at hpsi_exp
  have hR : Λ * pL * psiFn hd T ω u (d - 2) le_rfl x =
      Λ * pL * ∑ α, extendTensor T (Function.update Z (mLast hd) (Pi.single (J α) 1)) *
        betaCoeff hd T ω u sL α x (x (mLast hd)) := by
    calc Λ * pL * psiFn hd T ω u (d - 2) le_rfl x
        = ∑ i₀, ∑ j₀, algebraMap F (IterDual F (d - 2)) (x (mZero hd) i₀) * (pL * M_ev i₀ j₀) *
            algebraMap F (IterDual F (d - 2)) (x (mLast hd) j₀) := by
          rw [psiFn, hpsi_exp]
          simp_rw [hM_fac]
          sum_ring
      _ = ∑ α, (Λ * extendTensor T (Function.update Z (mLast hd) (Pi.single (J α) 1))) *
            (pL * betaCoeff hd T ω u sL α x (x (mLast hd))) := by
          simp_rw [hschur, hA_exp]
          refine Eq.trans ?_ (Finset.sum_congr rfl fun α _ =>
            congrArg (_ * ·) (pDual_mul_betaCoeff hd T ω u sL (hu sL) α x (x (mLast hd))).symm)
          dsimp only [M_ev, ev, M, I, J]
          sum_ring
      _ = _ := by sum_ring
  have hΛ_inv : Λ * dualInv F (d - 2) Λ = 1 :=
    mul_dualInv_of_constCoeff_ne_zero (by
      simp only [Λ, pDualProd, map_prod, constCoeff_liftDual]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by
        change ⇑(constCoeff F (stepOf hd t).val) (pDual hd T ω u (stepOf hd t) x) ≠ 0
        rw [constCoeff_pDual_eq]
        exact hu (stepOf hd t))
  have hunit : (dualInv F (d - 2) Λ * dualInv F (d - 2) pL) * (Λ * pL) = 1 := by
    rw [mul_mul_mul_comm, mul_comm _ Λ, mul_comm _ pL, hΛ_inv,
      pDual_mul_dualInv hd T ω u sL (hu sL) x, one_mul]
  rw [← one_mul (psiFn hd T ω u (d - 2) le_rfl x), ← hunit, mul_assoc, hR, ← mul_assoc, hunit,
    one_mul]

private lemma hasDualPrk_psiSlice_tail (lv : ℕ) (hlv : lv ≤ d - 2) :
    let sF : Fin (d - 1) := ⟨lv, by omega⟩
    let mCur : Fin d := ⟨lv + 1, by omega⟩
    HasDualPrk lv hlv (freeModes d lv) (towerRank hd T ω sF)
      (fun x => ∑ α : Fin (towerRank hd T ω sF),
        extendTensor T (Function.update (psiArgs hd T ω u lv hlv x) mCur
          (Pi.single (towerJ hd T ω sF α) 1)) * betaCoeff hd T ω u sF α x (x mCur)) := by
  intro sF mCur
  have hmFree : mCur ∈ freeModes d lv := succ_mem_freeModes (by omega)
  have hsdiff : freeModes d lv \ (freeModes d lv \ {mCur}) = {mCur} :=
    Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hmFree)
  exact ⟨towerRank hd T ω sF, le_rfl, fun α =>
    ⟨freeModes d lv \ {mCur},
      fun x => extendTensor T (Function.update (psiArgs hd T ω u lv hlv x) mCur
        (Pi.single (towerJ hd T ω sF α) 1)),
      fun x => betaCoeff hd T ω u sF α x (x mCur), Finset.sdiff_subset,
      ⟨mZero hd, Finset.mem_sdiff.mpr ⟨mem_freeModes_iff.mpr (Or.inl rfl),
        Finset.notMem_singleton.mpr (Fin.ne_of_val_ne (Nat.zero_ne_add_one lv))⟩⟩,
      hsdiff.symm ▸ ⟨mCur, Finset.mem_singleton_self _⟩,
      isDualMultilinear_psiSlice hd T ω u lv hlv _ fun i => isDualMultilinear_single hlv _ i,
      hsdiff.symm ▸ isDualMultilinear_betaCoeff hd T ω u sF (Finset.singleton_subset_iff.mpr hmFree)
        (fun x => x mCur) (fun i => isDualMultilinear_coord hlv hmFree i) α⟩,
    fun _ => rfl⟩

private lemma hasDualPrk_psiFn_base
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    HasDualPrk (d - 2) le_rfl (freeModes d (d - 2)) (towerRank hd T ω (sLast hd))
      (psiFn hd T ω u (d - 2) le_rfl) := by
  have htail := hasDualPrk_psiSlice_tail hd T ω u (d - 2) le_rfl
  dsimp only at htail
  rw [show (⟨d - 2 + 1, by omega⟩ : Fin d) = mLast hd from Fin.ext (by
    change d - 2 + 1 = d - 1
    omega)] at htail
  rwa [show _ = psiFn hd T ω u (d - 2) le_rfl from
    funext fun x => (psiFn_base_eq_sum hd T ω u hu x).symm] at htail

private lemma psiFn_succ_snd {lv : ℕ} (hlv : lv + 1 ≤ d - 2) (x : Fin d → Fin N → F) :
    (psiFn hd T ω u (lv + 1) hlv x).snd =
      extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x)
        ⟨lv + 1, by omega⟩ (piDual hd T ω u ⟨lv, by omega⟩ x (x ⟨lv + 1, by omega⟩))) := by
  let u0 := piDual hd T ω u ⟨lv, by omega⟩ x (fun j => u (⟨lv, by omega⟩, j))
  let v0 := piDual hd T ω u ⟨lv, by omega⟩ x (x ⟨lv + 1, by omega⟩)
  have hargs : psiArgs hd T ω u (lv + 1) hlv x = fun m =>
      if m = ⟨lv + 1, by omega⟩ then fun i => mkDual (u0 i) (v0 i)
      else fun i => TrivSqZeroExt.inl (psiArgs hd T ω u lv (by omega) x m i) := funext fun m => by
    by_cases hm : m = ⟨lv + 1, by omega⟩
    · subst hm
      simp only [psiArgs, show lv + 1 ≠ 0 by omega, le_rfl, ↓reduceDIte, ↓reduceIte]
      exact funext fun i => liftDual_refl _
    · have hm_val : m.val ≠ lv + 1 := fun h => hm (Fin.ext h)
      simp only [hm, ↓reduceIte, psiArgs]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceDIte]
        rfl
      · by_cases hlt : m.val ≤ lv
        · simp only [hm0, hlt, show m.val ≤ lv + 1 by omega, ↓reduceDIte]
          exact funext fun _ => liftDual_succ (by omega : m.val - 1 + 1 ≤ lv) _
        · simp only [hm0, hlt, show ¬ (m.val ≤ lv + 1) by omega, ↓reduceDIte]
          rfl
  change (extendTensor (R := DualNumber (IterDual F lv)) T
    (psiArgs hd T ω u (lv + 1) hlv x)).snd = _
  rw [hargs]
  exact extendTensor_dual_snd T ⟨lv + 1, by omega⟩ (psiArgs hd T ω u lv (by omega) x) u0 v0

private lemma hasDualPrk_psiFn_step {lv r : ℕ} (hlv : lv + 1 ≤ d - 2)
    (hnext : HasDualPrk (lv + 1) hlv (freeModes d (lv + 1)) r (psiFn hd T ω u (lv + 1) hlv)) :
    HasDualPrk lv (by omega) (freeModes d lv) (2 * r + towerRank hd T ω ⟨lv, by omega⟩)
      (psiFn hd T ω u lv (by omega)) := by
  have hact_insert :
      insert (⟨lv + 1, by omega⟩ : Fin d) (freeModes d (lv + 1)) = freeModes d lv := by
    ext m
    simp only [Finset.mem_insert, mem_freeModes_iff, Fin.ext_iff]
    omega
  set sF : Fin (d - 1) := ⟨lv, by omega⟩
  set mCur : Fin d := ⟨lv + 1, by omega⟩
  have hdecomp : ∀ x, psiFn hd T ω u lv (by omega) x =
      (psiFn hd T ω u (lv + 1) hlv x).snd +
      ∑ α : Fin (towerRank hd T ω sF),
        extendTensor T (Function.update (psiArgs hd T ω u lv (by omega) x) mCur
          (Pi.single (towerJ hd T ω sF α) 1)) * betaCoeff hd T ω u sF α x (x mCur) :=
    fun x => by
    rw [psiFn_succ_snd hd T ω u hlv x]
    have hvec : psiArgs hd T ω u lv (by omega) x mCur =
        piDual hd T ω u sF x (x mCur) +
        ∑ α : Fin (towerRank hd T ω sF),
          betaCoeff hd T ω u sF α x (x mCur) •
            (Pi.single (towerJ hd T ω sF α) (1 : IterDual F lv) : Fin N → IterDual F lv) :=
      funext fun ν => by
        simp only [psiArgs, mCur, sF, show lv + 1 ≠ 0 by omega, show ¬ (lv + 1 ≤ lv) by omega,
          ↓reduceDIte, piDual, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          sub_add_cancel]
    dsimp only [psiFn]
    conv_lhs => rw [← Function.update_eq_self mCur (psiArgs hd T ω u lv (by omega) x), hvec]
    rw [(extendTensor T).map_update_add, (extendTensor T).map_update_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [(extendTensor T).map_update_smul, RingHom.id_apply, smul_eq_mul, mul_comm])
  have hcomb := hasDualPrk_add (hact_insert ▸ hasDualPrk_snd hlv Finset.Subset.rfl hnext)
    (hasDualPrk_psiSlice_tail hd T ω u lv (by omega))
  rwa [show (fun x => (psiFn hd T ω u (lv + 1) hlv x).snd + _) = psiFn hd T ω u lv (by omega) from
    funext fun x => (hdecomp x).symm] at hcomb

private abbrev tailFilter (d lv : ℕ) : Finset (Fin (d - 1)) :=
  Finset.univ.filter fun t : Fin (d - 1) => lv ≤ t.val

private lemma hasDualPrk_psiFn_down
    (hu : ∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    ∀ (k lv : ℕ) (hlv : lv ≤ d - 2), lv + k = d - 2 →
      HasDualPrk lv hlv (freeModes d lv)
        (∑ t ∈ tailFilter d lv, 2 ^ (t.val - lv) * towerRank hd T ω t)
        (psiFn hd T ω u lv hlv)
  | 0, lv, hlv, hsum => by
    obtain rfl : lv = d - 2 := by omega
    rw [show tailFilter d (d - 2) = {sLast hd} by
      ext t
      simp only [tailFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, sLast]
      omega, Finset.sum_singleton, sLast, Nat.sub_self, pow_zero, one_mul]
    exact hasDualPrk_psiFn_base hd T ω u hu
  | k + 1, lv, hlv, hsum => by
    have hstep := hasDualPrk_psiFn_step hd T ω u (by omega)
      (hasDualPrk_psiFn_down hu k (lv + 1) (by omega) (by omega))
    let tLv : Fin (d - 1) := ⟨lv, by omega⟩
    have hins : insert tLv (tailFilter d (lv + 1)) = tailFilter d lv := by
      ext t
      simp only [tailFilter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, tLv]
      omega
    have hsum_eq : 2 * (∑ t ∈ tailFilter d (lv + 1),
          2 ^ (t.val - (lv + 1)) * towerRank hd T ω t) + towerRank hd T ω tLv =
        ∑ t ∈ tailFilter d lv, 2 ^ (t.val - lv) * towerRank hd T ω t := by
      rw [← hins, Finset.sum_insert (by simp [tailFilter, tLv]), Nat.sub_self, pow_zero, one_mul,
        add_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun t ht => ?_)
      have hge : lv + 1 ≤ t.val := (Finset.mem_filter.mp ht).2
      rw [← mul_assoc, ← pow_succ', show t.val - (lv + 1) + 1 = t.val - lv by omega]
    rwa [hsum_eq] at hstep

end BackwardInduction

public section

/-- Uniform-coordinate large-field partition-rank bound (`d ≥ 3`): over a finite field `F`
satisfying `2 * d - 2 ≤ |F|` and `2 * ((A + 2) * ∑ j ∈ range (d - 2), (A + 1) ^ j - (d - 2)) ≤ |F|`,
an integer analytic-rank bound `A` on `T : (Fin d → Fin N → F) →ₘₗ[F] F` implies
`HasPartitionRank ((2 ^ (d - 1) - 1) * A) T`. -/
theorem hasPartitionRank_uniform_of_large_field {F : Type*} [Field F] [Fintype F]
    {d N : ℕ} (hd : 3 ≤ d) {A : ℕ} (hq_2d : 2 * d - 2 ≤ Fintype.card F)
    (hq_2D : 2 * ((A + 2) * ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j - (d - 2)) ≤ Fintype.card F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset ⟨0, by omega⟩ T).card ≥
      ∏ _k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ N) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  obtain ⟨ω, u, hω, hu⟩ := exists_good_anchor_and_eval hd T hq_2d
    (by simpa only [muSeq, show d - 1 - 1 = d - 2 by omega] using hq_2D) hark
  have h0 := hasDualPrk_psiFn_down hd T ω u hu (d - 2) 0 (Nat.zero_le _) (zero_add _)
  have hact0 : freeModes d 0 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun m =>
    mem_freeModes_iff.mpr (by omega)
  have hpsi0 : psiFn hd T ω u 0 (Nat.zero_le _) = fun x => T x := funext fun x => by
    rw [psiFn, show psiArgs hd T ω u 0 (Nat.zero_le _) x = x from funext fun m => by
      simp only [psiArgs]
      split_ifs <;> first | rfl | omega, extendTensor_self]
  have hbound : (∑ t ∈ tailFilter d 0, 2 ^ (t.val - 0) * towerRank hd T ω t) ≤
      (2 ^ (d - 1) - 1) * A := by
    rw [show tailFilter d 0 = Finset.univ from Finset.filter_true_of_mem fun _ _ => Nat.zero_le _]
    refine (Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hω t)).trans_eq ?_
    simp_rw [Nat.sub_zero]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul_add (1 : ℕ) (d - 1)
    simp only [mul_one, Nat.reduceAdd] at hgeom
    exact congrArg (· * A) (by omega)
  rw [hact0, hpsi0] at h0
  rcases h0 with ⟨k, hk, terms, heq⟩
  refine ⟨k, hk.trans hbound, fun i => (terms i).part,
    fun i => toSubsetMultilinear (terms i).left_ml,
    fun i => toSubsetMultilinear (terms i).right_ml,
    fun i => ⟨(terms i).part_nonempty, (terms i).compl_nonempty⟩, fun x => ?_⟩
  change (fun x => T x) x = _
  rw [heq x]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
    (toSubsetMultilinear_apply_restrict (terms i).left_ml x).symm
    (toSubsetMultilinear_apply_restrict (terms i).right_ml x).symm

end

end Cslib.Tensor.LargeField.Internal
