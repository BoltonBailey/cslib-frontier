/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Schanuel's Lemma and Long Projective-Syzygy Invariance

Short and iterated `k`-step Schanuel lemmas over arbitrary (possibly noncommutative) rings
`[Ring R]`, showing that any two `k`-step projective syzygy chains of a module `M` have stably
isomorphic `k`-th syzygies and equivalent projectivity.

## Main definitions

* `Cslib.Algebra.Homological.FiniteProjSyzygyChain`: `k`-step projective syzygy chain
  `0 → syzygy → P_{k-1} → ⋯ → P_0 → M → 0`.

## Main results

* `Cslib.Algebra.Homological.schanuel_lemma`: Schanuel's Lemma `P₁ × ker p₂ ≃ₗ[R] P₂ × ker p₁`.
* `Cslib.Algebra.Homological.long_schanuel_and_proj_invariance`: iterated `k`-step Schanuel stable
  isomorphism and projectivity invariance of `k`-th syzygies.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

universe u v

private abbrev pullbackSubmod {R : Type u} {A B M : Type v} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module R A] [Module R B] [Module R M]
    (q₁ : A →ₗ[R] M) (q₂ : B →ₗ[R] M) : Submodule R (A × B) :=
  LinearMap.ker (q₁.comp (LinearMap.fst R A B) - q₂.comp (LinearMap.snd R A B))

private theorem pullback_split_equiv {R : Type u} {A B M : Type v} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module R A] [Module R B] [Module R M] [Module.Projective R A]
    (q₁ : A →ₗ[R] M) (q₂ : B →ₗ[R] M) (hq₂ : Function.Surjective q₂) :
    Nonempty (pullbackSubmod q₁ q₂ ≃ₗ[R] (LinearMap.ker q₂ × A)) := by
  let Q := pullbackSubmod q₁ q₂
  let π : Q →ₗ[R] A := (LinearMap.fst R A B).comp Q.subtype
  let ι : LinearMap.ker q₂ →ₗ[R] Q :=
    ((LinearMap.inr R A B).comp (LinearMap.ker q₂).subtype).codRestrict Q fun x =>
      LinearMap.mem_ker.mpr (by simp [LinearMap.mem_ker.mp x.property])
  have hex : Function.Exact ι π := fun ⟨⟨a, b⟩, hq⟩ =>
    ⟨fun ha =>
      let ha' : a = 0 := ha
      ⟨⟨b, LinearMap.mem_ker.mpr (by simpa [ha'] using LinearMap.mem_ker.mp hq)⟩,
        Subtype.ext (Prod.ext ha'.symm rfl)⟩,
     fun ⟨_, hx⟩ => congrArg (Prod.fst ∘ Subtype.val) hx.symm⟩
  have hπ_surj : Function.Surjective π := fun a => by
    obtain ⟨b, hb⟩ := hq₂ (q₁ a)
    exact ⟨⟨(a, b), LinearMap.mem_ker.mpr (by simp [hb])⟩, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.mpr hπ_surj)
  exact ⟨(hex.splitSurjectiveEquiv
    (fun _ _ h => Subtype.ext (congrArg (Prod.snd ∘ Subtype.val) h)) ⟨s, hs⟩).val⟩

public section

/-- **Schanuel's Lemma (S. H. Schanuel 1958, arbitrary `[Ring R]`):** if `p₁ : P₁ → M` and
`p₂ : P₂ → M` are surjective maps from projective `R`-modules, then
`P₁ × ker p₂ ≃ₗ[R] P₂ × ker p₁`. -/
theorem schanuel_lemma {R : Type u} {P₁ P₂ M : Type v} [Ring R]
    [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup M]
    [Module R P₁] [Module R P₂] [Module R M]
    [Module.Projective R P₁] [Module.Projective R P₂]
    {p₁ : P₁ →ₗ[R] M} {p₂ : P₂ →ₗ[R] M}
    (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂) :
    Nonempty ((P₁ × LinearMap.ker p₂) ≃ₗ[R] (P₂ × LinearMap.ker p₁)) := by
  obtain ⟨e₁⟩ := pullback_split_equiv p₁ p₂ hp₂
  obtain ⟨e₂⟩ := pullback_split_equiv p₂ p₁ hp₁
  let swapKer {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      {q₁ : A →ₗ[R] M} {q₂ : B →ₗ[R] M} (x : pullbackSubmod q₁ q₂) : pullbackSubmod q₂ q₁ :=
    ⟨(x.val.snd, x.val.fst), LinearMap.mem_ker.mpr
      (sub_eq_zero.mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)).symm)⟩
  let eSwap : pullbackSubmod p₁ p₂ ≃ₗ[R] pullbackSubmod p₂ p₁ :=
    { toFun := swapKer, invFun := swapKer, left_inv := fun _ => Subtype.ext rfl,
      right_inv := fun _ => Subtype.ext rfl, map_add' := fun _ _ => Subtype.ext rfl,
      map_smul' := fun _ _ => Subtype.ext rfl }
  exact ⟨(LinearEquiv.prodComm R P₁ (LinearMap.ker p₂)).trans
    (e₁.symm.trans (eSwap.trans (e₂.trans (LinearEquiv.prodComm R (LinearMap.ker p₁) P₂))))⟩

/-- A `k`-step projective syzygy chain `0 → syzygy → P_{k-1} → ⋯ → P_0 → M → 0` over `[Ring R]`. -/
structure FiniteProjSyzygyChain (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] (k : ℕ) where
  /-- Projective modules `P_i` for `0 ≤ i < k`. -/
  proj : Fin k → Type v
  /-- Additive group structure on each `P_i`. -/
  [instAddCommGroupProj : ∀ i : Fin k, AddCommGroup (proj i)]
  /-- `R`-module structure on each `P_i`. -/
  [instModuleProj : ∀ i : Fin k, Module R (proj i)]
  /-- Projectivity of each `P_i`. -/
  [instProjective : ∀ i : Fin k, Module.Projective R (proj i)]
  /-- The `k`-th syzygy module `Ω^k(M)`. -/
  syzygy : Type v
  /-- Additive group structure on `syzygy`. -/
  [instAddCommGroupSyz : AddCommGroup syzygy]
  /-- `R`-module structure on `syzygy`. -/
  [instModuleSyz : Module R syzygy]
  /-- Augmentation surjection `P_0 →ₗ[R] M` when `k > 0`. -/
  aug : (hk : 0 < k) → proj ⟨0, hk⟩ →ₗ[R] M
  /-- Internal differentials `P_{j+1} →ₗ[R] P_j` for `j + 1 < k`. -/
  diff : ∀ (j : ℕ) (hj : j + 1 < k), proj ⟨j + 1, hj⟩ →ₗ[R] proj ⟨j, Nat.lt_of_succ_lt hj⟩
  /-- Syzygy inclusion `syzygy →ₗ[R] P_{k-1}` when `i.val + 1 = k`. -/
  inc : ∀ i : Fin k, i.val + 1 = k → syzygy →ₗ[R] proj i
  /-- Identification `syzygy ≃ₗ[R] M` when `k = 0`. -/
  zeroEquiv : k = 0 → syzygy ≃ₗ[R] M
  /-- Surjectivity of `aug` when `k > 0`. -/
  aug_surjective : ∀ hk : 0 < k, Function.Surjective (aug hk)
  /-- Exactness at `P_0` when `k > 1`. -/
  exact_zero : ∀ hk : 1 < k, Function.Exact (diff 0 hk) (aug (Nat.lt_trans Nat.zero_lt_one hk))
  /-- Exactness at `P_{j+1}` when `j + 2 < k`. -/
  exact_mid : ∀ (j : ℕ) (hj : j + 2 < k),
    Function.Exact (diff (j + 1) hj) (diff j (Nat.lt_of_succ_lt hj))
  /-- Exactness of `syzygy → P_0 → M` when `k = 1`. -/
  exact_inc_one : ∀ (hk₀ : 0 < k) (hk : 1 = k),
    Function.Exact (inc ⟨0, hk₀⟩ hk) (aug hk₀)
  /-- Exactness of `syzygy → P_{k-1} → P_{k-2}` when `k ≥ 2`. -/
  exact_inc_succ : ∀ (j : ℕ) (hj : j + 1 < k) (hk : j + 2 = k),
    Function.Exact (inc ⟨j + 1, hj⟩ hk) (diff j hj)
  /-- Injectivity of `inc`. -/
  inc_injective : ∀ (i : Fin k) (hi : i.val + 1 = k), Function.Injective (inc i hi)

attribute [instance] FiniteProjSyzygyChain.instAddCommGroupProj
  FiniteProjSyzygyChain.instModuleProj FiniteProjSyzygyChain.instProjective
  FiniteProjSyzygyChain.instAddCommGroupSyz FiniteProjSyzygyChain.instModuleSyz

end

section LongSchanuelPrivate

variable {R : Type u} [Ring R]

section Peel

variable {M Q : Type v} [AddCommGroup M] [Module R M] {m : ℕ}

private abbrev peelProj (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) : Fin (m + 1) → Type v
  | ⟨0, _⟩ => Q × C.proj ⟨1, by omega⟩
  | ⟨j + 1, _⟩ => C.proj ⟨j + 2, by omega⟩

private instance peelAddCommGroup [AddCommGroup Q]
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
    ∀ i : Fin (m + 1), AddCommGroup (peelProj (Q := Q) C i)
  | ⟨0, _⟩ => Prod.instAddCommGroup
  | ⟨j + 1, _⟩ => C.instAddCommGroupProj ⟨j + 2, by omega⟩

private instance peelModule [AddCommGroup Q] [Module R Q]
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
    ∀ i : Fin (m + 1), @Module R (peelProj (Q := Q) C i) _ (peelAddCommGroup C i).toAddCommMonoid
  | ⟨0, _⟩ => Prod.instModule
  | ⟨j + 1, _⟩ => C.instModuleProj ⟨j + 2, by omega⟩

private instance peelProjective [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
    ∀ i : Fin (m + 1), Module.Projective R (peelProj (Q := Q) C i)
  | ⟨0, _⟩ => inferInstance
  | ⟨j + 1, _⟩ => C.instProjective ⟨j + 2, by omega⟩

private noncomputable def peelChain {N : Type v} [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (C : FiniteProjSyzygyChain.{u, v} R M (m + 2))
    (e : (Q × LinearMap.ker (C.aug (Nat.succ_pos _))) ≃ₗ[R] N) :
    FiniteProjSyzygyChain.{u, v} R N (m + 1) :=
  let h12 : 1 < m + 2 := Nat.succ_lt_succ (Nat.succ_pos m)
  let mkZeroMap {A : Type v} [AddCommGroup A] [Module R A]
      (g : A →ₗ[R] C.proj ⟨1, h12⟩) : A →ₗ[R] (Q × C.proj ⟨1, h12⟩) :=
    (LinearMap.inr R Q (C.proj ⟨1, h12⟩)).comp g
  let augMap : (Q × C.proj ⟨1, h12⟩) →ₗ[R] N := e.toLinearMap.comp
    (LinearMap.prodMap LinearMap.id
      ((C.diff 0 h12).codRestrict _ fun x =>
        LinearMap.mem_ker.mpr ((C.exact_zero h12).apply_apply_eq_zero x)))
  let exactHead {A : Type v} [AddCommGroup A] [Module R A]
      (g : A →ₗ[R] C.proj ⟨1, h12⟩) (hg : Function.Exact g (C.diff 0 h12)) :
      Function.Exact (mkZeroMap g) augMap := fun ⟨_, x₁⟩ =>
    ⟨fun hker =>
      let he0 := e.injective (hker.trans (map_zero e).symm)
      let ⟨x₂, hx₂⟩ := (hg x₁).mp (congrArg (fun p => p.snd.val) he0)
      ⟨x₂, Prod.ext (congrArg Prod.fst he0).symm hx₂⟩,
     fun ⟨x, hx⟩ =>
      (congrArg augMap hx.symm).trans
        ((congrArg e (Prod.ext (rfl : (0 : Q) = 0)
          (Subtype.ext (hg.apply_apply_eq_zero x) :
            (⟨C.diff 0 h12 (g x), _⟩ : LinearMap.ker (C.aug (Nat.succ_pos _))) = 0))).trans
          (map_zero e))⟩
  let exactStep {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      {g : A →ₗ[R] B} {h : B →ₗ[R] C.proj ⟨1, h12⟩} (hgh : Function.Exact g h) :
      Function.Exact g (mkZeroMap h) := fun x =>
    ⟨fun hx => (hgh x).mp (congrArg Prod.snd hx), fun hx => Prod.ext rfl ((hgh x).mpr hx)⟩
  { proj := peelProj (Q := Q) C
    instAddCommGroupProj := peelAddCommGroup C
    instModuleProj := peelModule C
    instProjective := peelProjective C
    syzygy := C.syzygy
    aug := fun _ => augMap
    diff := fun
      | 0, hj => mkZeroMap (C.diff 1 (Nat.succ_lt_succ hj))
      | j' + 1, hj => C.diff (j' + 2) (Nat.succ_lt_succ hj)
    inc := fun
      | ⟨0, _⟩, hi => mkZeroMap (C.inc ⟨1, h12⟩ (congrArg Nat.succ hi))
      | ⟨i' + 1, hi'⟩, hi => C.inc ⟨i' + 2, Nat.succ_lt_succ hi'⟩ (congrArg Nat.succ hi)
    zeroEquiv := fun h => absurd h (Nat.succ_ne_zero m)
    aug_surjective := fun _ y =>
      let ⟨⟨q, k⟩, hqk⟩ := e.surjective y
      let ⟨x₁, hx₁⟩ := (C.exact_zero h12 k.val).mp (LinearMap.mem_ker.mp k.property)
      ⟨(q, x₁), (show e (q, ⟨C.diff 0 h12 x₁, _⟩) = e (q, k) from
        congrArg e (Prod.ext rfl (Subtype.ext hx₁))).trans hqk⟩
    exact_zero := fun hk =>
      exactHead (C.diff 1 (Nat.succ_lt_succ hk)) (C.exact_mid 0 (Nat.succ_lt_succ hk))
    exact_mid := fun
      | 0, hj => exactStep (C.exact_mid 1 (Nat.succ_lt_succ hj))
      | j' + 1, hj => C.exact_mid (j' + 2) (Nat.succ_lt_succ hj)
    exact_inc_one := fun _ hk =>
      exactHead (C.inc ⟨1, h12⟩ (congrArg Nat.succ hk))
        (C.exact_inc_succ 0 h12 (congrArg Nat.succ hk))
    exact_inc_succ := fun
      | 0, hj, hk => exactStep (C.exact_inc_succ 1 (Nat.succ_lt_succ hj) (congrArg Nat.succ hk))
      | j' + 1, hj, hk => C.exact_inc_succ (j' + 2) (Nat.succ_lt_succ hj) (congrArg Nat.succ hk)
    inc_injective := fun
      | ⟨0, _⟩, hi => fun _ _ hxy =>
        C.inc_injective ⟨1, h12⟩ (congrArg Nat.succ hi) (congrArg Prod.snd hxy)
      | ⟨i' + 1, hi'⟩, hi =>
        C.inc_injective ⟨i' + 2, Nat.succ_lt_succ hi'⟩ (congrArg Nat.succ hi) }

private noncomputable def syzygyEquivKerAug (C : FiniteProjSyzygyChain.{u, v} R M 1) :
    C.syzygy ≃ₗ[R] LinearMap.ker (C.aug Nat.zero_lt_one) :=
  LinearEquiv.ofBijective
    ((C.inc ⟨0, Nat.zero_lt_one⟩ rfl).codRestrict _ fun x =>
      LinearMap.mem_ker.mpr ((C.exact_inc_one Nat.zero_lt_one rfl).apply_apply_eq_zero x))
    ⟨fun _ _ h => C.inc_injective ⟨0, Nat.zero_lt_one⟩ rfl (congrArg Subtype.val h),
     fun ⟨y, hy⟩ =>
       let ⟨x, hx⟩ := (C.exact_inc_one Nat.zero_lt_one rfl y).mp (LinearMap.mem_ker.mp hy)
       ⟨x, Subtype.ext hx⟩⟩

private noncomputable def peelParityEquivAux (b b' : ℕ) (hb : m % 2 = b) (hb' : (m + 1) % 2 = b')
    (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :
    ((∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = b}, D₂.proj i.val) ×
      (∀ i : {i : Fin (m + 2) // (m + 2 - 1 - i.val) % 2 = b'}, D₁.proj i.val)) ≃ₗ[R]
    ((∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = b},
        peelProj (Q := D₁.proj ⟨0, Nat.succ_pos _⟩) D₂ i.val) ×
      (∀ i : {i : Fin (m + 1) // (m + 1 - 1 - i.val) % 2 = b'},
        peelProj (Q := D₂.proj ⟨0, Nat.succ_pos _⟩) D₁ i.val)) :=
  let hpar {t c : ℕ} (h : (m + 1 - 1 - t) % 2 = c) : (m + 2 - 1 - (t + 1)) % 2 = c := by omega
  let hpar' {t c : ℕ} (h : (m + 2 - 1 - (t + 1)) % 2 = c) : (m + 1 - 1 - t) % 2 = c := by omega
  let hno0 (hi : (m + 1 - 1 - 0) % 2 = b') : False := by omega
  let hnoA (hi : (m + 2 - 1 - 0) % 2 = b) : False := by omega
  let hnoB (hi : (m + 2 - 1 - 1) % 2 = b') : False := by omega
  { toFun := fun p =>
      (fun
        | ⟨⟨0, _⟩, _⟩ =>
          (p.snd ⟨⟨0, by omega⟩, show (m + 2 - 1 - 0) % 2 = b' by omega⟩,
           p.fst ⟨⟨1, by omega⟩, show (m + 2 - 1 - 1) % 2 = b by omega⟩)
        | ⟨⟨k + 1, _⟩, hj⟩ => p.fst ⟨⟨k + 2, by omega⟩, hpar hj⟩,
       fun
        | ⟨⟨0, _⟩, hj⟩ => (hno0 hj).elim
        | ⟨⟨k + 1, _⟩, hj⟩ => p.snd ⟨⟨k + 2, by omega⟩, hpar hj⟩)
    invFun := fun q =>
      (fun
        | ⟨⟨0, _⟩, hi⟩ => (hnoA hi).elim
        | ⟨⟨1, _⟩, _⟩ => (q.fst ⟨⟨0, by omega⟩, show (m + 1 - 1 - 0) % 2 = b by omega⟩).snd
        | ⟨⟨k + 2, _⟩, hi⟩ => q.fst ⟨⟨k + 1, by omega⟩, hpar' hi⟩,
       fun
        | ⟨⟨0, _⟩, _⟩ => (q.fst ⟨⟨0, by omega⟩, show (m + 1 - 1 - 0) % 2 = b by omega⟩).fst
        | ⟨⟨1, _⟩, hi⟩ => (hnoB hi).elim
        | ⟨⟨k + 2, _⟩, hi⟩ => q.snd ⟨⟨k + 1, by omega⟩, hpar' hi⟩)
    left_inv := fun _ => Prod.ext
      (funext fun | ⟨⟨0, _⟩, hi⟩ => (hnoA hi).elim | ⟨⟨1, _⟩, _⟩ => rfl | ⟨⟨_ + 2, _⟩, _⟩ => rfl)
      (funext fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, hi⟩ => (hnoB hi).elim | ⟨⟨_ + 2, _⟩, _⟩ => rfl)
    right_inv := fun _ => Prod.ext (funext fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl)
      (funext fun | ⟨⟨0, _⟩, hj⟩ => (hno0 hj).elim | ⟨⟨_ + 1, _⟩, _⟩ => rfl)
    map_add' := fun _ _ => Prod.ext (funext fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl)
      (funext fun | ⟨⟨0, _⟩, hj⟩ => (hno0 hj).elim | ⟨⟨_ + 1, _⟩, _⟩ => rfl)
    map_smul' := fun _ _ => Prod.ext (funext fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨_ + 1, _⟩, _⟩ => rfl)
      (funext fun | ⟨⟨0, _⟩, hj⟩ => (hno0 hj).elim | ⟨⟨_ + 1, _⟩, _⟩ => rfl) }

end Peel

private theorem long_schanuel_equiv_aux :
    ∀ (k : ℕ) {M : Type v} [AddCommGroup M] [Module R M]
      (C₁ C₂ : FiniteProjSyzygyChain.{u, v} R M k),
      Nonempty ((C₁.syzygy ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)) ≃ₗ[R]
        (C₂.syzygy ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
          (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val)))
  | 0, M, _, _, C₁, C₂ =>
    let e0 := (C₁.zeroEquiv rfl).trans (C₂.zeroEquiv rfl).symm
    let ext0 {α : Type v} {F G : Fin 0 → Type v}
        {f g : α × (∀ i : {i : Fin 0 // (0 - 1 - i.val) % 2 = 0}, F i.val) ×
          (∀ i : {i : Fin 0 // (0 - 1 - i.val) % 2 = 1}, G i.val)} (h : f.fst = g.fst) : f = g :=
      Prod.ext h (Prod.ext (funext fun i => Fin.elim0 i.val) (funext fun i => Fin.elim0 i.val))
    ⟨{ toFun := fun p => (e0 p.fst, fun i => Fin.elim0 i.val, fun i => Fin.elim0 i.val)
       invFun := fun q => (e0.symm q.fst, fun i => Fin.elim0 i.val, fun i => Fin.elim0 i.val)
       left_inv := fun _ => ext0 (e0.symm_apply_apply _)
       right_inv := fun _ => ext0 (e0.apply_symm_apply _)
       map_add' := fun _ _ => ext0 (map_add e0 _ _)
       map_smul' := fun _ _ => ext0 (map_smul e0 _ _) }⟩
  | 1, M, _, _, C₁, C₂ => by
    let _ : Unique {i : Fin 1 // (1 - 1 - i.val) % 2 = 0} :=
      ⟨⟨⟨⟨0, by decide⟩, by decide⟩⟩, fun ⟨i, _⟩ =>
        Subtype.ext (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)))⟩
    have : IsEmpty {i : Fin 1 // (1 - 1 - i.val) % 2 = 1} :=
      ⟨fun ⟨i, hi⟩ => by
        have := i.isLt
        omega⟩
    obtain ⟨eSch⟩ :=
      schanuel_lemma (C₁.aug_surjective Nat.zero_lt_one) (C₂.aug_surjective Nat.zero_lt_one)
    let mkOne (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M 1) :=
      (LinearEquiv.refl R D₁.syzygy).prodCongr
        ((LinearEquiv.prodUnique (R := R)
            (M := ∀ i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 0}, D₂.proj i.val)
            (M₂ := ∀ i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 1}, D₁.proj i.val)).trans
          (LinearEquiv.piUnique R
            (fun i : {i : Fin 1 // (1 - 1 - i.val) % 2 = 0} => D₂.proj i.val)))
    exact ⟨(mkOne C₁ C₂).trans (((syzygyEquivKerAug C₁).prodCongr (LinearEquiv.refl R _)).trans
      ((LinearEquiv.prodComm R _ _).trans (eSch.symm.trans ((LinearEquiv.prodComm R _ _).trans
        (((syzygyEquivKerAug C₂).symm.prodCongr (LinearEquiv.refl R _)).trans
          (mkOne C₂ C₁).symm)))))⟩
  | m + 2, M, _, _, C₁, C₂ => by
    obtain ⟨e₀⟩ := schanuel_lemma (C₁.aug_surjective (Nat.succ_pos _))
      (C₂.aug_surjective (Nat.succ_pos _))
    let N := C₂.proj ⟨0, Nat.succ_pos _⟩ × LinearMap.ker (C₁.aug (Nat.succ_pos _))
    obtain ⟨eIH⟩ := long_schanuel_equiv_aux (m + 1)
      (peelChain C₁ (LinearEquiv.refl R N)) (peelChain C₂ e₀)
    let hstep (D₁ D₂ : FiniteProjSyzygyChain.{u, v} R M (m + 2)) :=
      if hm0 : m % 2 = 0 then peelParityEquivAux 0 1 hm0 (by omega) D₁ D₂
      else (LinearEquiv.prodComm R _ _).trans
        ((peelParityEquivAux 1 0 (by omega) (by omega) D₂ D₁).trans (LinearEquiv.prodComm R _ _))
    dsimp only [peelChain] at eIH
    exact ⟨((LinearEquiv.refl R C₁.syzygy).prodCongr (hstep C₁ C₂)).trans
      (eIH.trans ((LinearEquiv.refl R C₂.syzygy).prodCongr (hstep C₂ C₁)).symm)⟩

end LongSchanuelPrivate

public section

/-- **Long Schanuel Lemma and Projective-Syzygy Invariance (arbitrary `[Ring R]`):** any two
`k`-step projective syzygy chains for `M` have stably isomorphic `k`-th syzygies (up to finite
alternating products of projective terms), so `C₁.syzygy` is projective iff `C₂.syzygy` is. -/
theorem long_schanuel_and_proj_invariance {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] {k : ℕ}
    (C₁ C₂ : FiniteProjSyzygyChain R M k) :
    Nonempty ((C₁.syzygy ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)) ≃ₗ[R]
      (C₂.syzygy ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
        (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val))) ∧
    (Module.Projective R C₁.syzygy ↔ Module.Projective R C₂.syzygy) := by
  obtain ⟨e⟩ := long_schanuel_equiv_aux k C₁ C₂
  let R₁ := (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₂.proj i.val) ×
    (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₁.proj i.val)
  let R₂ := (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 0}, C₁.proj i.val) ×
    (∀ i : {i : Fin k // (k - 1 - i.val) % 2 = 1}, C₂.proj i.val)
  refine ⟨⟨e⟩, ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · have : Module.Projective R C₁.syzygy := h1
    have : Module.Projective R (C₂.syzygy × R₂) := Module.Projective.of_equiv e
    exact Module.Projective.of_split (LinearMap.inl R C₂.syzygy R₂)
      (LinearMap.fst R C₂.syzygy R₂) rfl
  · have : Module.Projective R C₂.syzygy := h2
    have : Module.Projective R (C₁.syzygy × R₁) := Module.Projective.of_equiv e.symm
    exact Module.Projective.of_split (LinearMap.inl R C₁.syzygy R₁)
      (LinearMap.fst R C₁.syzygy R₁) rfl

end

end Cslib.Algebra.Homological
