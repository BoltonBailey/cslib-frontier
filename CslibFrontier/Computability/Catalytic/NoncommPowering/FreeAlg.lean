/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.Basic
import Mathlib.Tactic.Abel

/-!
# Free Associative Algebra Infrastructure for Non-Commutative Powering

Provides the foundational algebraic API for `FreeAlg K m = K⟨X, τ_0, …, τ_m⟩`:
- Word-length and snoc decomposition lemmas (`wordLen_*`, `word_snoc_of_pos`,
  `word_snoc2_of_ge_two`),
- Augmentation-ideal powers `InAugPow q` and congruence `ModAugEq q`,
- Universal algebra homomorphisms (`mkGenEndo`, `mkEndo`, `evalFreeInAlg`) and their preservation
  and congruence-shift properties (`algHom_preserves_inAugPow`, `algHom_word_sub_inAugPow`,
  `algHom_sub_inAugPow`),
- Pure-`τ` subalgebra closure (`IsPureTau`) and the `X ↦ 0` projection `killXHom`,
- Basis coefficient extraction lemmas (`coeff_algebraMap_one`, `coeff_genTau_of_*`,
  `coeff_genX_of_*`, `pow_genX_eq_of_replicate`).
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section FreeAlgBasics
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. Word Length, Snoc Decomposition, and Basis Coefficients -/

@[simp] lemma wordLen_one : wordLen (1 : Word m) = 0 := rfl
@[simp] lemma wordLen_of (s : Sym m) : wordLen (FreeMonoid.of s) = 1 := rfl
@[simp] lemma wordLen_mul (u v : Word m) : wordLen (u * v) = wordLen u + wordLen v := by
  simp [wordLen]

lemma wordLen_eq_zero_iff {w : Word m} : wordLen w = 0 ↔ w = 1 := by
  cases w using FreeMonoid.mulCasesOn with
  | one => simp
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of]
    refine ⟨fun h => by omega, fun h => ?_⟩
    have hlen := congrArg wordLen h
    rw [wordLen_mul, wordLen_of, wordLen_one] at hlen
    omega

/-- Any nonempty word decomposes on the right as `ws * of s`. -/
lemma word_snoc_of_pos {w : Word m} (hw : 1 ≤ wordLen w) :
    ∃ (ws : Word m) (s : Sym m), w = ws * FreeMonoid.of s := by
  have hne : FreeMonoid.toList w ≠ [] := by
    intro h0
    unfold wordLen at hw
    rw [h0] at hw
    simp at hw
  obtain ⟨last, init, hL⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  refine ⟨FreeMonoid.ofList init.reverse, last, FreeMonoid.ext_iff.mpr ?_⟩
  have hrev := congrArg List.reverse hL
  rw [List.reverse_reverse, List.reverse_cons] at hrev
  simpa using hrev

/-- Any word of length `≥ 2` decomposes on the right as `u * of s₁ * of s₂`. -/
lemma word_snoc2_of_ge_two {w : Word m} (hw : 2 ≤ wordLen w) :
    ∃ (u : Word m) (s₁ s₂ : Sym m), w = u * FreeMonoid.of s₁ * FreeMonoid.of s₂ := by
  obtain ⟨w₁, s₂, rfl⟩ := word_snoc_of_pos (w := w) (by omega)
  rw [wordLen_mul, wordLen_of] at hw
  obtain ⟨u, s₁, rfl⟩ := word_snoc_of_pos (w := w₁) (by omega)
  exact ⟨u, s₁, s₂, rfl⟩

lemma pow_genX_eq_of_replicate : ∀ k : ℕ,
    (genX K m) ^ k = MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (List.replicate k none))
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_genX_eq_of_replicate k, genX, ← map_mul,
      List.replicate_succ, FreeMonoid.ofList_cons]

lemma coeff_algebraMap_one (c : K) :
    (algebraMap K (FreeAlg K m) c).coeff 1 = c := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FreeAlg K m) (w : Word m) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  rw [MonoidAlgebra.coeff_sum, sum_apply]

lemma coeff_genTau_of_some (i r : Fin (m + 1)) :
    (genTau K i).coeff (FreeMonoid.of (some r)) = if i = r then 1 else 0 := by
  classical
  rw [genTau, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hir : i = r
  · subst hir
    simp
  · have hne : (FreeMonoid.of (some i) : Word m) ≠ FreeMonoid.of (some r) :=
      fun h => hir (Option.some.inj (FreeMonoid.of_injective h))
    simp [hir, hne.symm]

lemma coeff_genTau_of_none (i : Fin (m + 1)) :
    (genTau K i).coeff (FreeMonoid.of none) = 0 := by
  classical
  rw [genTau, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : (FreeMonoid.of (some i) : Word m) ≠ FreeMonoid.of none :=
    fun h => by cases FreeMonoid.of_injective h
  simp [hne.symm]

lemma coeff_genX_of_none : (genX K m).coeff (FreeMonoid.of none) = 1 := by
  classical
  simp [genX, MonoidAlgebra.coeff_single]

lemma coeff_genX_of_some (r : Fin (m + 1)) :
    (genX K m).coeff (FreeMonoid.of (some r)) = 0 := by
  classical
  rw [genX, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : (FreeMonoid.of none : Word m) ≠ FreeMonoid.of (some r) :=
    fun h => by cases FreeMonoid.of_injective h
  simp [hne.symm]

/-! ### 2. Augmentation Ideal Powers `InAugPow` and Congruence `ModAugEq` -/

lemma inAugPow_zero (P : FreeAlg K m) : InAugPow 0 P :=
  fun _ h => (Nat.not_lt_zero _ h).elim

lemma inAugPow_zero_elem (q : ℕ) : InAugPow q (0 : FreeAlg K m) := fun _ _ => rfl

lemma inAugPow_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {P : FreeAlg K m} (hP : InAugPow q₂ P) :
    InAugPow q₁ P :=
  fun w hw => hP w (lt_of_lt_of_le hw hq)

/-- Every word in the support of an element of `𝔪^q` has length `≥ q`. -/
lemma mem_support_wordLen_ge {q : ℕ} {P : FreeAlg K m} (hP : InAugPow q P)
    {w : Word m} (hw : w ∈ P.coeff.support) : q ≤ wordLen w := by
  by_contra hlt
  exact Finsupp.mem_support_iff.mp hw (hP w (Nat.lt_of_not_le hlt))

lemma inAugPow_add {q : ℕ} {A B : FreeAlg K m} (hA : InAugPow q A) (hB : InAugPow q B) :
    InAugPow q (A + B) := fun w hw => by
  simp [hA w hw, hB w hw]

lemma inAugPow_neg {q : ℕ} {A : FreeAlg K m} (hA : InAugPow q A) : InAugPow q (-A) := fun w hw => by
  simp [hA w hw]

lemma inAugPow_sub {q : ℕ} {A B : FreeAlg K m} (hA : InAugPow q A) (hB : InAugPow q B) :
    InAugPow q (A - B) := by
  rw [sub_eq_add_neg]
  exact inAugPow_add hA (inAugPow_neg hB)

lemma inAugPow_smul {q : ℕ} (c : K) {A : FreeAlg K m} (hA : InAugPow q A) :
    InAugPow q (c • A) := fun w hw => by
  change c * A.coeff w = 0
  rw [hA w hw, mul_zero]

lemma inAugPow_sum {ι : Type*} (s : Finset ι) {q : ℕ} {f : ι → FreeAlg K m}
    (hf : ∀ i ∈ s, InAugPow q (f i)) : InAugPow q (∑ i ∈ s, f i) := fun w hw => by
  rw [coeff_finset_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi w hw

lemma inAugPow_single {q : ℕ} {w : Word m} {c : K} (hw : q ≤ wordLen w) :
    InAugPow q (MonoidAlgebra.single w c) := by
  classical
  intro u hu
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    omega
  · rfl

lemma inAugPow_mul {q₁ q₂ : ℕ} {A B : FreeAlg K m}
    (hA : InAugPow q₁ A) (hB : InAugPow q₂ B) : InAugPow (q₁ + q₂) (A * B) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun w₁ _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun w₂ _ => ?_
  split_ifs with heq
  · subst heq
    rw [wordLen_mul] at hw
    by_cases h1 : wordLen w₁ < q₁
    · rw [hA w₁ h1, zero_mul]
    · rw [hB w₂ (by omega), mul_zero]
  · rfl

lemma inAugPow_one_iff_coeff_one {P : FreeAlg K m} : InAugPow 1 P ↔ P.coeff 1 = 0 := by
  refine ⟨fun h => h 1 (by simp), fun h0 w hw => ?_⟩
  rw [wordLen_eq_zero_iff.mp (by omega : wordLen w = 0)]
  exact h0

lemma inAugPow_genX : InAugPow 1 (genX K m) :=
  inAugPow_single (by simp [wordLen_of])

lemma inAugPow_genTau (j : Fin (m + 1)) : InAugPow 1 (genTau K j) :=
  inAugPow_single (by simp [wordLen_of])

lemma pow_genX_inAugPow : ∀ k : ℕ, InAugPow k ((genX K m) ^ k)
  | 0 => by simpa using inAugPow_zero (1 : FreeAlg K m)
  | k + 1 => by
    rw [pow_succ]
    exact inAugPow_mul (pow_genX_inAugPow k) inAugPow_genX

lemma modAugEq_refl (q : ℕ) (A : FreeAlg K m) : ModAugEq q A A := by
  simpa [ModAugEq] using inAugPow_zero_elem q

lemma modAugEq_symm {q : ℕ} {A B : FreeAlg K m} (h : ModAugEq q A B) : ModAugEq q B A := by
  unfold ModAugEq at h ⊢
  rw [← neg_sub]
  exact inAugPow_neg h

lemma modAugEq_trans {q : ℕ} {A B C : FreeAlg K m}
    (h1 : ModAugEq q A B) (h2 : ModAugEq q B C) : ModAugEq q A C := by
  unfold ModAugEq at *
  have heq : A - C = (A - B) + (B - C) := by abel
  rw [heq]
  exact inAugPow_add h1 h2

lemma modAugEq_add {q : ℕ} {A₁ B₁ A₂ B₂ : FreeAlg K m}
    (h1 : ModAugEq q A₁ B₁) (h2 : ModAugEq q A₂ B₂) : ModAugEq q (A₁ + A₂) (B₁ + B₂) := by
  unfold ModAugEq at *
  have heq : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := by abel
  rw [heq]
  exact inAugPow_add h1 h2

lemma modAugEq_sub {q : ℕ} {A₁ B₁ A₂ B₂ : FreeAlg K m}
    (h1 : ModAugEq q A₁ B₁) (h2 : ModAugEq q A₂ B₂) : ModAugEq q (A₁ - A₂) (B₁ - B₂) := by
  unfold ModAugEq at *
  have heq : (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) := by abel
  rw [heq]
  exact inAugPow_sub h1 h2

/-! ### 3. Universal Algebra Homomorphisms & Augmentation Preservation -/

/-- Unique `K`-algebra endomorphism of `FreeAlg K m` sending `X ↦ xImg` and `τ_j ↦ r j`. -/
@[expose] def mkGenEndo (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m) :
    FreeAlg K m →ₐ[K] FreeAlg K m :=
  MonoidAlgebra.lift K (FreeAlg K m) (Word m)
    (FreeMonoid.lift fun s => match s with | none => xImg | some j => r j)

@[simp] lemma mkGenEndo_genX (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m) :
    mkGenEndo xImg r (genX K m) = xImg := by
  simp [mkGenEndo, genX]

@[simp] lemma mkGenEndo_genTau (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m)
    (j : Fin (m + 1)) : mkGenEndo xImg r (genTau K j) = r j := by
  simp [mkGenEndo, genTau]

/-- Unique `X`-fixing `K`-algebra endomorphism sending `τ_j ↦ r j`. -/
@[expose] def mkEndo (r : Fin (m + 1) → FreeAlg K m) : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkGenEndo (genX K m) r

@[simp] lemma mkEndo_genX (r : Fin (m + 1) → FreeAlg K m) : mkEndo r (genX K m) = genX K m :=
  mkGenEndo_genX _ _

@[simp] lemma mkEndo_genTau (r : Fin (m + 1) → FreeAlg K m) (j : Fin (m + 1)) :
    mkEndo r (genTau K j) = r j :=
  mkGenEndo_genTau _ _ j

/-- Universal evaluation homomorphism from `FreeAlg K m` into any `K`-algebra `A`. -/
@[expose] def evalFreeInAlg {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) : FreeAlg K m →ₐ[K] A :=
  MonoidAlgebra.lift K A (Word m)
    (FreeMonoid.lift fun s => match s with | none => x | some j => tau j)

@[simp] lemma evalFreeInAlg_genX {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) : evalFreeInAlg x tau (genX K m) = x := by
  simp [evalFreeInAlg, genX]

@[simp] lemma evalFreeInAlg_genTau {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) (j : Fin (m + 1)) :
    evalFreeInAlg x tau (genTau K j) = tau j := by
  simp [evalFreeInAlg, genTau]

lemma freeAlg_algHom_ext {A : Type*} [Ring A] [Algebra K A]
    {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] A}
    (hX : Φ₁ (genX K m) = Φ₂ (genX K m))
    (hTau : ∀ j : Fin (m + 1), Φ₁ (genTau K j) = Φ₂ (genTau K j)) : Φ₁ = Φ₂ := by
  have hmon : (Φ₁ : FreeAlg K m →* A).comp (MonoidAlgebra.of K (Word m)) =
      (Φ₂ : FreeAlg K m →* A).comp (MonoidAlgebra.of K (Word m)) := by
    refine FreeMonoid.hom_eq fun s => ?_
    cases s with
    | none => exact hX
    | some j => exact hTau j
  refine MonoidAlgebra.algHom_ext' hmon ?_
  ext

lemma algHom_word_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    (w : Word m) : InAugPow (wordLen w) (Φ (MonoidAlgebra.of K (Word m) w)) := by
  induction w using FreeMonoid.mulRecOn with
  | one => simpa using inAugPow_zero _
  | of_mul s ws ih =>
    rw [map_mul, map_mul, wordLen_mul, wordLen_of]
    have hs : InAugPow 1 (Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) := by
      cases s with
      | none => exact hX
      | some j => exact hTau j
    exact inAugPow_mul hs ih

lemma algHom_preserves_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    {q : ℕ} {P : FreeAlg K m} (hP : InAugPow q P) : InAugPow q (Φ P) := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
  refine inAugPow_sum _ fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← Algebra.smul_def]
  exact inAugPow_smul _ (inAugPow_mono (mem_support_wordLen_ge hP hw)
    (algHom_word_inAugPow hX hTau w))

lemma modAugEq_algHom {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    {q : ℕ} {A B : FreeAlg K m} (h : ModAugEq q A B) : ModAugEq q (Φ A) (Φ B) := by
  unfold ModAugEq at *
  rw [← map_sub]
  exact algHom_preserves_inAugPow hX hTau h

/-- If `Φ` shifts every generator by an element of `𝔪^{d+1}`, then
    `Φ(of w) - of w ∈ 𝔪^{|w| + d}` for every word `w`. -/
lemma algHom_word_sub_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m} {d : ℕ}
    (hXd : InAugPow (d + 1) (Φ (genX K m) - genX K m))
    (hTaud : ∀ j, InAugPow (d + 1) (Φ (genTau K j) - genTau K j))
    (w : Word m) :
    InAugPow (wordLen w + d)
      (Φ (MonoidAlgebra.of K (Word m) w) - MonoidAlgebra.of K (Word m) w) := by
  have hX1 : InAugPow 1 (Φ (genX K m)) := by
    rw [show Φ (genX K m) = (Φ (genX K m) - genX K m) + genX K m by abel]
    exact inAugPow_add (inAugPow_mono (by omega) hXd) inAugPow_genX
  have hTau1 : ∀ j, InAugPow 1 (Φ (genTau K j)) := fun j => by
    rw [show Φ (genTau K j) = (Φ (genTau K j) - genTau K j) + genTau K j by abel]
    exact inAugPow_add (inAugPow_mono (by omega) (hTaud j)) (inAugPow_genTau j)
  induction w using FreeMonoid.mulRecOn with
  | one =>
    rw [map_one, map_one, sub_self]
    exact inAugPow_zero_elem _
  | of_mul s ws ih =>
    set os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
    set ows := MonoidAlgebra.of K (Word m) ws
    have hsplit : Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) -
        MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws) =
        (Φ os - os) * Φ ows + os * (Φ ows - ows) := by
      rw [map_mul, map_mul, sub_mul, mul_sub]
      abel
    rw [hsplit, wordLen_mul, wordLen_of]
    have hA : InAugPow (d + 1) (Φ os - os) := by
      cases s with
      | none => exact hXd
      | some j => exact hTaud j
    have h1 : InAugPow (1 + wordLen ws + d) ((Φ os - os) * Φ ows) := by
      have hm := inAugPow_mul hA (algHom_word_inAugPow hX1 hTau1 ws)
      have heq : (d + 1) + wordLen ws = 1 + wordLen ws + d := by omega
      rwa [← heq]
    have h2 : InAugPow (1 + wordLen ws + d) (os * (Φ ows - ows)) := by
      have hos : InAugPow 1 os := inAugPow_single (by simp [wordLen_of])
      simpa [Nat.add_assoc] using inAugPow_mul hos ih
    exact inAugPow_add h1 h2

/-- Lifted shift lemma: under the hypotheses of `algHom_word_sub_inAugPow`, `Φ P - P ∈ 𝔪^{q + d}`
    whenever `P ∈ 𝔪^q`. -/
lemma algHom_sub_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m} {d q : ℕ}
    (hXd : InAugPow (d + 1) (Φ (genX K m) - genX K m))
    (hTaud : ∀ j, InAugPow (d + 1) (Φ (genTau K j) - genTau K j))
    {P : FreeAlg K m} (hP : InAugPow q P) : InAugPow (q + d) (Φ P - P) := by
  classical
  have hsum : Φ P - P =
      ∑ w ∈ P.coeff.support,
        (Φ (MonoidAlgebra.single w (P.coeff w)) - MonoidAlgebra.single w (P.coeff w)) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single P]
    rw [map_finsuppSum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine inAugPow_sum _ fun w hw => ?_
  have hwq : q ≤ wordLen w := mem_support_wordLen_ge hP hw
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← mul_sub,
    ← Algebra.smul_def]
  exact inAugPow_smul _ (inAugPow_mono (by omega)
    (algHom_word_sub_inAugPow hXd hTaud w))

lemma algHom_modAugEq_of_gen {q : ℕ} {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : ModAugEq q (Φ₁ (genX K m)) (Φ₂ (genX K m)))
    (hTau : ∀ j : Fin (m + 1), ModAugEq q (Φ₁ (genTau K j)) (Φ₂ (genTau K j)))
    (u : FreeAlg K m) : ModAugEq q (Φ₁ u) (Φ₂ u) := by
  classical
  unfold ModAugEq at *
  have hword : ∀ w : Word m,
      InAugPow q (Φ₁ (MonoidAlgebra.of K (Word m) w) - Φ₂ (MonoidAlgebra.of K (Word m) w)) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      rw [map_one, map_one, map_one, sub_self]
      exact inAugPow_zero_elem q
    | of_mul s ws ih =>
      set os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
      set ows := MonoidAlgebra.of K (Word m) ws
      have hsplit : Φ₁ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) -
          Φ₂ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) =
          (Φ₁ os - Φ₂ os) * Φ₁ ows + Φ₂ os * (Φ₁ ows - Φ₂ ows) := by
        simp only [map_mul, os, ows]
        rw [sub_mul, mul_sub]
        abel
      rw [hsplit]
      have hs : InAugPow q (Φ₁ os - Φ₂ os) := by
        cases s with
        | none => exact hX
        | some j => exact hTau j
      exact inAugPow_add
        (by simpa using inAugPow_mul hs (inAugPow_zero (Φ₁ ows)))
        (by simpa using inAugPow_mul (inAugPow_zero (Φ₂ os)) ih)
  have hsum : Φ₁ u - Φ₂ u =
      ∑ w ∈ u.coeff.support,
        (Φ₁ (MonoidAlgebra.single w (u.coeff w)) - Φ₂ (MonoidAlgebra.single w (u.coeff w))) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u]
    rw [map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine inAugPow_sum _ fun w _ => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    ← mul_sub, ← Algebra.smul_def]
  exact inAugPow_smul _ (hword w)

/-! ### 4. Pure-`τ` Subalgebra Properties & Projection `killXHom` -/

lemma isPureTau_zero : IsPureTau (0 : FreeAlg K m) := by simp [IsPureTau]

lemma isPureTau_single {w : Word m} {c : K} (hw : (none : Sym m) ∉ FreeMonoid.toList w) :
    IsPureTau (MonoidAlgebra.single w c) := by
  classical
  intro u hu
  have heq : u = w := by
    by_contra hne
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hu
    exact hu rfl
  exact heq ▸ hw

lemma isPureTau_algebraMap (c : K) : IsPureTau (algebraMap K (FreeAlg K m) c) :=
  isPureTau_single (by simp)

lemma isPureTau_one : IsPureTau (1 : FreeAlg K m) := by
  rw [MonoidAlgebra.one_def]
  exact isPureTau_single (by simp)

lemma isPureTau_genTau (j : Fin (m + 1)) : IsPureTau (genTau K j) :=
  isPureTau_single (by simp)

lemma isPureTau_add {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A + B) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact hA w h
  · exact hB w h

lemma isPureTau_neg {A : FreeAlg K m} (hA : IsPureTau A) : IsPureTau (-A) := fun w hw =>
  hA w (by simpa using hw)

lemma isPureTau_sub {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A - B) := by
  rw [sub_eq_add_neg]
  exact isPureTau_add hA (isPureTau_neg hB)

lemma isPureTau_smul (c : K) {A : FreeAlg K m} (hA : IsPureTau A) : IsPureTau (c • A) := by
  intro w hw
  have hw' : A.coeff w ≠ 0 := fun h0 => by
    rw [Finsupp.mem_support_iff] at hw
    apply hw
    change c * A.coeff w = 0
    rw [h0, mul_zero]
  exact hA w (Finsupp.mem_support_iff.mpr hw')

lemma isPureTau_sum {ι : Type*} (s : Finset ι) {f : ι → FreeAlg K m}
    (hf : ∀ i ∈ s, IsPureTau (f i)) : IsPureTau (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPureTau_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureTau_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPureTau_mul {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A * B) := by
  classical
  rw [MonoidAlgebra.mul_def, Finsupp.sum]
  refine isPureTau_sum _ fun w₁ hw₁ => ?_
  rw [Finsupp.sum]
  refine isPureTau_sum _ fun w₂ hw₂ => isPureTau_single ?_
  rw [FreeMonoid.toList_mul, List.mem_append, not_or]
  exact ⟨hA w₁ hw₁, hB w₂ hw₂⟩

private lemma algHom_eq_on_isPureTau {A : Type*} [Ring A] [Algebra K A]
    {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] A}
    (hTau : ∀ j : Fin (m + 1), Φ₁ (genTau K j) = Φ₂ (genTau K j))
    {P : FreeAlg K m} (hP : IsPureTau P) : Φ₁ P = Φ₂ P := by
  classical
  have hword : ∀ w : Word m, (none : Sym m) ∉ FreeMonoid.toList w →
      Φ₁ (MonoidAlgebra.of K (Word m) w) = Φ₂ (MonoidAlgebra.of K (Word m) w) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      intro _
      rw [map_one, map_one, map_one]
    | of_mul s ws ih =>
      intro hnw
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, not_or] at hnw
      cases s with
      | none => exact (hnw.1 rfl).elim
      | some j =>
        rw [map_mul, map_mul, map_mul]
        exact congrArg₂ (· * ·) (hTau j) (ih hnw.2)
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  exact congrArg _ (hword w (hP w hw))

lemma algHom_preserves_isPureTau {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hTau : ∀ j : Fin (m + 1), IsPureTau (Φ (genTau K j)))
    {P : FreeAlg K m} (hP : IsPureTau P) : IsPureTau (Φ P) := by
  classical
  have hword : ∀ w : Word m, (none : Sym m) ∉ FreeMonoid.toList w →
      IsPureTau (Φ (MonoidAlgebra.of K (Word m) w)) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      intro _
      rw [map_one, map_one]
      exact isPureTau_one
    | of_mul s ws ih =>
      intro hnw
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, not_or] at hnw
      cases s with
      | none => exact (hnw.1 rfl).elim
      | some j =>
        rw [map_mul, map_mul]
        exact isPureTau_mul (hTau j) (ih hnw.2)
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
  refine isPureTau_sum _ fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← Algebra.smul_def]
  exact isPureTau_smul _ (hword w (hP w hw))

/-- Quotient homomorphism `π_{X=0}` sending `X ↦ 0` and `τ_j ↦ τ_j`. -/
@[expose] def killXHom : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkGenEndo 0 (genTau K)

@[simp] lemma killXHom_genX : killXHom (K := K) (m := m) (genX K m) = 0 := mkGenEndo_genX _ _
@[simp] lemma killXHom_genTau (j : Fin (m + 1)) :
    killXHom (K := K) (m := m) (genTau K j) = genTau K j := mkGenEndo_genTau _ _ j

lemma killXHom_eq_self_of_isPureTau {P : FreeAlg K m} (hP : IsPureTau P) : killXHom P = P :=
  algHom_eq_on_isPureTau (Φ₂ := AlgHom.id K (FreeAlg K m)) (fun j => by simp) hP

end FreeAlgBasics
end Cslib.Catalytic.NoncommPowering

end
