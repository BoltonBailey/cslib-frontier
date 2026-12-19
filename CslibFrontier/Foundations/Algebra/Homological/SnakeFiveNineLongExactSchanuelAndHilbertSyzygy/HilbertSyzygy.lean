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
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.WellFounded

/-!
# Finite Resolutions and Hilbert's Syzygy Theorem via Schreyer's Algorithm

Formalizes finite free and projective resolutions (`FiniteFreeResolution`, `FiniteProjResolution`)
and proves Hilbert's Syzygy Theorem for all finitely generated modules over polynomial rings
`MvPolynomial (Fin n) K` over arbitrary fields `[Field K]` via F.-O. Schreyer's (1980)
variable-eliminating module Gröbner syzygy theorem and degree-`n` complement pruning.

## Main definitions

* `Cslib.Algebra.Homological.FiniteFreeResolution`: finite free resolution of length `r`.
* `Cslib.Algebra.Homological.FiniteProjResolution`: finite projective resolution of length `r`.

## Main results

* `Cslib.Algebra.Homological.hilbert_syzygy_theorem`: every finitely generated
  `MvPolynomial (Fin n) K`-module admits a finite free resolution of length `≤ n` and of length `n`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

open scoped BigOperators

universe u v

public section

/-- A finite free resolution `0 → R^{rk r} → ⋯ → R^{rk 0} → M → 0` of length `r`. -/
structure FiniteFreeResolution (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (r : ℕ) where
  /-- Free rank at each homological degree `0 ≤ k ≤ r`. -/
  rk : Fin (r + 1) → ℕ
  /-- Augmentation surjection `R^{rk 0} →ₗ[R] M`. -/
  aug : (Fin (rk 0) → R) →ₗ[R] M
  /-- Differentials `d_k : R^{rk (k+1)} →ₗ[R] R^{rk k}`. -/
  diff : (k : Fin r) → (Fin (rk k.succ) → R) →ₗ[R] (Fin (rk k.castSucc) → R)
  /-- Surjectivity of `aug`. -/
  aug_surjective : Function.Surjective aug
  /-- Exactness at degree `0` when `r > 0`. -/
  exact_zero : ∀ hr : 0 < r, Function.Exact (diff ⟨0, hr⟩) aug
  /-- Exactness at degrees `1 ≤ k + 1 < r`. -/
  exact_succ : ∀ (k : ℕ) (hk : k + 1 < r),
    Function.Exact (diff ⟨k + 1, hk⟩) (diff ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- Injectivity of the top differential when `r > 0`. -/
  top_injective : ∀ hr : 0 < r, Function.Injective (diff ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  /-- Injectivity of `aug` when `r = 0`. -/
  aug_injective_of_zero : r = 0 → Function.Injective aug

/-- A finite projective resolution `0 → P_r → ⋯ → P_0 → M → 0` of length `r`. -/
structure FiniteProjResolution (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] (r : ℕ) where
  /-- Projective modules `P_k` for `0 ≤ k ≤ r`. -/
  obj : Fin (r + 1) → Type v
  /-- Additive group structure on each `P_k`. -/
  [instAddCommGroup : ∀ k : Fin (r + 1), AddCommGroup (obj k)]
  /-- `R`-module structure on each `P_k`. -/
  [instModule : ∀ k : Fin (r + 1), Module R (obj k)]
  /-- Projectivity of each `P_k`. -/
  [instProj : ∀ k : Fin (r + 1), Module.Projective R (obj k)]
  /-- Augmentation surjection `P_0 →ₗ[R] M`. -/
  aug : obj 0 →ₗ[R] M
  /-- Differentials `d_k : P_{k+1} →ₗ[R] P_k`. -/
  diff : (k : Fin r) → obj k.succ →ₗ[R] obj k.castSucc
  /-- Surjectivity of `aug`. -/
  aug_surjective : Function.Surjective aug
  /-- Exactness at degree `0` when `r > 0`. -/
  exact_zero : ∀ hr : 0 < r, Function.Exact (diff ⟨0, hr⟩) aug
  /-- Exactness at degrees `1 ≤ k + 1 < r`. -/
  exact_succ : ∀ (k : ℕ) (hk : k + 1 < r),
    Function.Exact (diff ⟨k + 1, hk⟩) (diff ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- Injectivity of the top differential when `r > 0`. -/
  top_injective : ∀ hr : 0 < r, Function.Injective (diff ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
  /-- Injectivity of `aug` when `r = 0`. -/
  aug_injective_of_zero : r = 0 → Function.Injective aug

attribute [instance] FiniteProjResolution.instAddCommGroup
  FiniteProjResolution.instModule FiniteProjResolution.instProj

end

section SchreyerSyzygyPrivate

private abbrev Poly (K : Type u) [CommSemiring K] (n : ℕ) : Type u := MvPolynomial (Fin n) K

private abbrev FreeMod (K : Type u) [CommSemiring K] (n m : ℕ) : Type u :=
  Fin m → MvPolynomial (Fin n) K

@[ext]
private structure ModMono (n m : ℕ) where
  exp : Fin n →₀ ℕ
  idx : Fin m
  deriving DecidableEq

private structure AdmissibleModOrder (n m : ℕ) where
  lin : LinearOrder (ModMono n m)
  wf : WellFounded lin.lt
  add_lt : ∀ (γ : Fin n →₀ ℕ) {p q : ModMono n m},
    lin.lt p q → lin.lt ⟨γ + p.exp, p.idx⟩ ⟨γ + q.exp, q.idx⟩
  le_add : ∀ (γ : Fin n →₀ ℕ) (p : ModMono n m), lin.le p ⟨γ + p.exp, p.idx⟩

private theorem AdmissibleModOrder.add_le {n m : ℕ} (ord : AdmissibleModOrder n m)
    (γ : Fin n →₀ ℕ) {p q : ModMono n m} (h : ord.lin.le p q) :
    ord.lin.le ⟨γ + p.exp, p.idx⟩ ⟨γ + q.exp, q.idx⟩ :=
  let _ := ord.lin
  (eq_or_lt_of_le h).elim (fun heq => heq ▸ le_rfl) (fun hlt => le_of_lt (ord.add_lt γ hlt))

private noncomputable def admissibleOfEmb {n m : ℕ} {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (emb : ModMono n m → α) (hemb : Function.Injective emb)
    (hadd : ∀ (γ : Fin n →₀ ℕ) {p q : ModMono n m},
      emb p < emb q → emb ⟨γ + p.exp, p.idx⟩ < emb ⟨γ + q.exp, q.idx⟩)
    (hle : ∀ (γ : Fin n →₀ ℕ) (p : ModMono n m), emb p ≤ emb ⟨γ + p.exp, p.idx⟩) :
    AdmissibleModOrder n m where
  lin := LinearOrder.lift' emb hemb
  wf := InvImage.wf emb (wellFounded_lt (α := α))
  add_lt γ _ _ h := hadd γ h
  le_add γ p := hle γ p

section ModOrders

variable {n m s : ℕ}

private def initialEmb (p : ModMono n m) : Lex (Fin n →₀ ℕ) ×ₗ Fin m :=
  toLex (toLex p.exp, p.idx)

private theorem initialEmb_add_lt (γ : Fin n →₀ ℕ) {p q : ModMono n m}
    (h : initialEmb p < initialEmb q) :
    initialEmb ⟨γ + p.exp, p.idx⟩ < initialEmb ⟨γ + q.exp, q.idx⟩ := by
  simp only [initialEmb, Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with hlt | ⟨heq, hidx⟩
  · left
    rw [Finsupp.Lex.lt_iff] at hlt ⊢
    obtain ⟨j, hpre, hj⟩ := hlt
    exact ⟨j, fun d hd => congrArg (γ d + ·) (hpre d hd), Nat.add_lt_add_left hj (γ j)⟩
  · exact Or.inr ⟨congrArg toLex (congrArg (γ + ·) (toLex.injective heq)), hidx⟩

private theorem toLex_le_of_fst_le {α β : Type*} [LinearOrder α] [Preorder β] {a₁ a₂ : α} {b : β}
    (h : a₁ ≤ a₂) : (toLex (a₁, b) : α ×ₗ β) ≤ toLex (a₂, b) := by
  rw [Prod.Lex.toLex_le_toLex]
  exact (eq_or_lt_of_le h).elim (fun heq => Or.inr ⟨heq, le_rfl⟩) Or.inl

private theorem initialEmb_le_add (γ : Fin n →₀ ℕ) (p : ModMono n m) :
    initialEmb p ≤ initialEmb ⟨γ + p.exp, p.idx⟩ :=
  toLex_le_of_fst_le (Finsupp.toLex_monotone fun j => Nat.le_add_left (p.exp j) (γ j))

private noncomputable def initialModOrder (n m : ℕ) : AdmissibleModOrder n m :=
  let _ : WellFoundedLT (Lex (Fin n →₀ ℕ)) := Finsupp.Lex.wellFoundedLT_of_finite
  admissibleOfEmb (initialEmb (n := n) (m := m))
    (fun _ _ h =>
      let h1 := toLex.injective h
      ModMono.ext (toLex.injective (congrArg Prod.fst h1)) (congrArg Prod.snd h1))
    initialEmb_add_lt initialEmb_le_add

private noncomputable def schreyerEmb (lt_g : Fin s → ModMono n m) (q : ModMono n s) :
    ModMono n m ×ₗ (Fin s)ᵒᵈ :=
  toLex (⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩, OrderDual.toDual q.idx)

private theorem schreyerEmb_injective (lt_g : Fin s → ModMono n m) :
    Function.Injective (schreyerEmb lt_g) := fun p q h => by
  have h1 := toLex.injective h
  have hidx : p.idx = q.idx := OrderDual.toDual.injective (congrArg Prod.snd h1)
  have hexp : p.exp + (lt_g p.idx).exp = q.exp + (lt_g q.idx).exp :=
    congrArg ModMono.exp (congrArg Prod.fst h1)
  rw [hidx] at hexp
  exact ModMono.ext (add_right_cancel hexp) hidx

private theorem schreyerEmb_add_lt (ord : AdmissibleModOrder n m) (lt_g : Fin s → ModMono n m)
    (δ : Fin n →₀ ℕ) {p q : ModMono n s} :
    let _ := ord.lin
    schreyerEmb lt_g p < schreyerEmb lt_g q →
    schreyerEmb lt_g ⟨δ + p.exp, p.idx⟩ < schreyerEmb lt_g ⟨δ + q.exp, q.idx⟩ := by
  dsimp only
  let _ := ord.lin
  intro h
  simp only [schreyerEmb, Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with hlt | ⟨heq, hidx⟩
  · exact Or.inl (by simpa only [add_assoc] using ord.add_lt δ hlt)
  · have hexp : p.exp + (lt_g p.idx).exp = q.exp + (lt_g q.idx).exp := congrArg ModMono.exp heq
    have hi := congrArg ModMono.idx heq
    exact Or.inr ⟨ModMono.ext (by simp only [add_assoc, hexp]) hi, hidx⟩

private theorem schreyerEmb_le_add (ord : AdmissibleModOrder n m) (lt_g : Fin s → ModMono n m)
    (δ : Fin n →₀ ℕ) (p : ModMono n s) :
    let _ := ord.lin
    schreyerEmb lt_g p ≤ schreyerEmb lt_g ⟨δ + p.exp, p.idx⟩ := by
  dsimp only
  let _ := ord.lin
  exact toLex_le_of_fst_le (by
    simpa only [add_assoc] using ord.le_add δ ⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩)

private noncomputable def schreyerOrder (ord : AdmissibleModOrder n m)
    (lt_g : Fin s → ModMono n m) : AdmissibleModOrder n s :=
  let _ : LinearOrder (ModMono n m) := ord.lin
  let _ : WellFoundedLT (ModMono n m) := ord.wf
  admissibleOfEmb (schreyerEmb lt_g) (schreyerEmb_injective lt_g)
    (schreyerEmb_add_lt ord lt_g) (schreyerEmb_le_add ord lt_g)

private theorem schreyerOrder_le_iff (ord : AdmissibleModOrder n m) (lt_g : Fin s → ModMono n m)
    (p q : ModMono n s) :
    (schreyerOrder ord lt_g).lin.le p q ↔
      ord.lin.lt ⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩
          ⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩ ∨
        (⟨p.exp + (lt_g p.idx).exp, (lt_g p.idx).idx⟩ : ModMono n m) =
            ⟨q.exp + (lt_g q.idx).exp, (lt_g q.idx).idx⟩ ∧ q.idx ≤ p.idx :=
  let _ := ord.lin
  Prod.Lex.toLex_le_toLex

end ModOrders

private def linCombMap {S : Type u} [CommRing S] {M : Type*} [AddCommGroup M] [Module S M]
    {s : ℕ} (v : Fin s → M) : (Fin s → S) →ₗ[S] M where
  toFun u := ∑ a : Fin s, u a • v a
  map_add' _ _ := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp_rw [Pi.smul_apply, smul_assoc, Finset.smul_sum]
    rfl

section ModLead

variable {K : Type u} [Field K] {n m : ℕ}

private def modSupport (f : FreeMod K n m) : Finset (ModMono n m) :=
  Finset.univ.biUnion fun i : Fin m =>
    (f i).support.map ⟨fun α => ⟨α, i⟩, fun _ _ h => congrArg ModMono.exp h⟩

@[local simp]
private theorem mem_modSupport (f : FreeMod K n m) (p : ModMono n m) :
    p ∈ modSupport f ↔ (f p.idx).coeff p.exp ≠ 0 := by
  simp only [modSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    MvPolynomial.mem_support_iff]
  exact ⟨fun ⟨_, _, hα, heq⟩ => heq ▸ hα, fun h => ⟨p.idx, p.exp, h, ModMono.ext rfl rfl⟩⟩

private theorem modSupport_nonempty_iff (f : FreeMod K n m) : (modSupport f).Nonempty ↔ f ≠ 0 := by
  refine ⟨fun ⟨p, hp⟩ h0 => (mem_modSupport f p).mp hp (by simp [h0]), fun hne => ?_⟩
  by_contra hemp
  refine hne (funext fun i => MvPolynomial.ext _ _ fun α => ?_)
  by_contra hc
  exact hemp ⟨⟨α, i⟩, by simpa using hc⟩

private theorem modSupport_add_subset (f g : FreeMod K n m) :
    modSupport (f + g) ⊆ modSupport f ∪ modSupport g := fun p hp => by
  simp only [mem_modSupport, Finset.mem_union, Pi.add_apply, AddMonoidAlgebra.coeff_add,
    add_apply] at hp ⊢
  by_contra h
  push Not at h
  exact hp (by rw [h.left, h.right, add_zero])

private theorem modSupport_neg (f : FreeMod K n m) : modSupport (-f) = modSupport f :=
  Finset.ext fun _ => by simp

private theorem modSupport_sub_subset (f g : FreeMod K n m) :
    modSupport (f - g) ⊆ modSupport f ∪ modSupport g := by
  rw [sub_eq_add_neg, ← modSupport_neg g]
  exact modSupport_add_subset f (-g)

private theorem modSupport_single_monomial_subset (a : Fin m) (γ : Fin n →₀ ℕ) (c : K) :
    modSupport (Pi.single a (MvPolynomial.monomial γ c) : FreeMod K n m) ⊆ {⟨γ, a⟩} :=
  fun p hp => by
    simp only [mem_modSupport, Finset.mem_singleton] at hp ⊢
    by_cases ha : p.idx = a
    · subst ha
      rw [Pi.single_eq_same, MvPolynomial.coeff_monomial] at hp
      exact ModMono.ext (by_contra fun hne => hp (ite_eq_right fun h => absurd h hne)) rfl
    · rw [Pi.single_eq_of_ne ha, AddMonoidAlgebra.coeff_zero] at hp
      exact absurd rfl hp

section WithOrder

variable (ord : AdmissibleModOrder n m)

private noncomputable def modLM {f : FreeMod K n m} (hf : f ≠ 0) : ModMono n m :=
  let _ := ord.lin
  (modSupport f).max' ((modSupport_nonempty_iff f).mpr hf)

private noncomputable def modLC {f : FreeMod K n m} (hf : f ≠ 0) : K :=
  (f (modLM ord hf).idx).coeff (modLM ord hf).exp

private theorem modLM_mem_modSupport {f : FreeMod K n m} (hf : f ≠ 0) :
    modLM ord hf ∈ modSupport f :=
  let _ := ord.lin
  Finset.max'_mem (modSupport f) ((modSupport_nonempty_iff f).mpr hf)

private theorem modLC_ne_zero {f : FreeMod K n m} (hf : f ≠ 0) : modLC ord hf ≠ 0 :=
  (mem_modSupport f (modLM ord hf)).mp (modLM_mem_modSupport ord hf)

private theorem le_modLM {f : FreeMod K n m} (hf : f ≠ 0) {p : ModMono n m}
    (hp : p ∈ modSupport f) : ord.lin.le p (modLM ord hf) :=
  let _ := ord.lin
  Finset.le_max' (modSupport f) p hp

private theorem modLM_eq_of_mem_of_le {f : FreeMod K n m} (hf : f ≠ 0) {p : ModMono n m}
    (hmem : p ∈ modSupport f) (hle : ∀ q ∈ modSupport f, ord.lin.le q p) : modLM ord hf = p :=
  let _ := ord.lin
  le_antisymm (hle (modLM ord hf) (modLM_mem_modSupport ord hf)) (le_modLM ord hf hmem)

private theorem modLM_monomial_smul (γ : Fin n →₀ ℕ) {c : K} (hc : c ≠ 0)
    {f : FreeMod K n m} (hf : f ≠ 0) :
    let g := MvPolynomial.monomial γ c • f
    ∃ hg : g ≠ 0,
      modLM ord hg = ⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ ∧
      modLC ord hg = c * modLC ord hf := by
  intro g
  have hmem : (⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ : ModMono n m) ∈ modSupport g := by
    rw [mem_modSupport]
    change (MvPolynomial.monomial γ c * f (modLM ord hf).idx).coeff (γ + (modLM ord hf).exp) ≠ 0
    rw [MvPolynomial.coeff_monomial_mul]
    exact mul_ne_zero hc (modLC_ne_zero ord hf)
  have hg : g ≠ 0 := (modSupport_nonempty_iff g).mp ⟨_, hmem⟩
  have hlm : modLM ord hg = ⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ :=
    modLM_eq_of_mem_of_le ord hg hmem fun q hq => by
      rw [mem_modSupport] at hq
      change (MvPolynomial.monomial γ c * f q.idx).coeff q.exp ≠ 0 at hq
      rw [MvPolynomial.coeff_monomial_mul'] at hq
      split_ifs at hq with hle
      · have hsub_mem : (⟨q.exp - γ, q.idx⟩ : ModMono n m) ∈ modSupport f :=
          (mem_modSupport f _).mpr fun h0 => hq (by rw [h0, mul_zero])
        have hadd : γ + (q.exp - γ) = q.exp := Finsupp.ext fun j => Nat.add_sub_of_le (hle j)
        simpa only [hadd] using ord.add_le γ (le_modLM ord hf hsub_mem)
      · exact absurd rfl hq
  refine ⟨hg, hlm, ?_⟩
  rw [modLC, hlm]
  exact MvPolynomial.coeff_monomial_mul _ _ _ _

private theorem modLM_monomial_smul_monic (γ : Fin n →₀ ℕ) {c : K} (hc : c ≠ 0)
    {f : FreeMod K n m} (hf : f ≠ 0) (hmon : modLC ord hf = 1) :
    let g := MvPolynomial.monomial γ c • f
    ∃ hg : g ≠ 0,
      modLM ord hg = ⟨γ + (modLM ord hf).exp, (modLM ord hf).idx⟩ ∧ modLC ord hg = c := by
  obtain ⟨hg, hlm, hlc⟩ := modLM_monomial_smul ord γ hc hf
  exact ⟨hg, hlm, by rw [hlc, hmon, mul_one]⟩

private theorem modLM_sub_lt_of_eq {f g : FreeMod K n m} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlm : modLM ord hf = modLM ord hg) (hlc : modLC ord hf = modLC ord hg) (hsub : f - g ≠ 0) :
    ord.lin.lt (modLM ord hsub) (modLM ord hf) := by
  let _ := ord.lin
  have hmem := modLM_mem_modSupport ord hsub
  have hle : modLM ord hsub ≤ modLM ord hf :=
    (Finset.mem_union.mp (modSupport_sub_subset f g hmem)).elim
      (le_modLM ord hf) (fun h2 => hlm ▸ le_modLM ord hg h2)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hnz := (mem_modSupport (f - g) (modLM ord hsub)).mp hmem
  rw [heq, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
    show (g (modLM ord hf).idx).coeff (modLM ord hf).exp = modLC ord hg from hlm ▸ rfl, ← hlc]
    at hnz
  exact hnz (sub_self _)

private theorem sum_single_smul {S : Type u} [Semiring S] {M : Type*} [AddCommMonoid M]
    [Module S M] {s : ℕ} (a : Fin s) (t : S) (g : Fin s → M) :
    ∑ b : Fin s, (Pi.single a t : Fin s → S) b • g b = t • g a := by
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · exact fun _ _ hba => by rw [Pi.single_eq_of_ne hba, zero_smul]
  · exact fun h => absurd (Finset.mem_univ a) h

private structure GroebnerBasis (N : Submodule (Poly K n) (FreeMod K n m)) where
  s : ℕ
  g : Fin s → FreeMod K n m
  mem : ∀ a : Fin s, g a ∈ N
  ne_zero : ∀ a : Fin s, g a ≠ 0
  monic : ∀ a : Fin s, modLC ord (ne_zero a) = 1
  divides : ∀ f ∈ N, ∀ hf : f ≠ 0, ∃ a : Fin s,
    (modLM ord (ne_zero a)).idx = (modLM ord hf).idx ∧
    (modLM ord (ne_zero a)).exp ≤ (modLM ord hf).exp

variable (N : Submodule (Poly K n) (FreeMod K n m))

private noncomputable def minimalLeadFinset : Finset (ModMono n m) :=
  Finset.univ.biUnion fun i : Fin m =>
    ((IsAntichain.finite_of_partiallyWellOrderedOn (r := (· ≤ ·))
        (s := {α : Fin n →₀ ℕ |
          Minimal (· ∈ {β | ∃ f ∈ N, ∃ hf : f ≠ 0, modLM ord hf = ModMono.mk β i}) α})
        (fun _ hα _ hβ hne hle => hne (le_antisymm hle (hβ.2 hα.1 hle)))
        (Set.isPWO_of_wellQuasiOrderedLE _)).toFinset).map
      ⟨fun α => ⟨α, i⟩, fun _ _ h => congrArg ModMono.exp h⟩

private theorem exists_monic_of_mem_minimalLead {p : ModMono n m}
    (hp : p ∈ minimalLeadFinset ord N) :
    ∃ g : FreeMod K n m, g ∈ N ∧ ∃ hne : g ≠ 0, modLM ord hne = p ∧ modLC ord hne = 1 := by
  simp only [minimalLeadFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Set.Finite.mem_toFinset] at hp
  obtain ⟨_, _, hα, rfl⟩ := hp
  obtain ⟨f, hfN, hf, hlm⟩ := hα.1
  obtain ⟨hne, hlm', hlc'⟩ := modLM_monomial_smul ord 0 (inv_ne_zero (modLC_ne_zero ord hf)) hf
  exact ⟨_, N.smul_mem _ hfN, hne, by
    rw [hlm', zero_add, hlm]
    rfl,
    by rw [hlc', inv_mul_cancel₀ (modLC_ne_zero ord hf)]⟩

private noncomputable def exists_groebnerBasis : GroebnerBasis ord N :=
  let B := minimalLeadFinset ord N
  let e : Fin B.card ≃ B := B.equivFin.symm
  let ex (a : Fin B.card) := exists_monic_of_mem_minimalLead ord N (e a).property
  { s := B.card
    g := fun a => (ex a).choose
    mem := fun a => (ex a).choose_spec.left
    ne_zero := fun a => (ex a).choose_spec.right.choose
    monic := fun a => (ex a).choose_spec.right.choose_spec.right
    divides := fun f hfN hf => by
      obtain ⟨β, hβ_le, hβ_min⟩ := (Set.isPWO_of_wellQuasiOrderedLE
        {α | ∃ g ∈ N, ∃ hg : g ≠ 0, modLM ord hg = ⟨α, (modLM ord hf).idx⟩}).exists_le_minimal
        ⟨f, hfN, hf, rfl⟩
      have hβ_in : (⟨β, (modLM ord hf).idx⟩ : ModMono n m) ∈ B := by
        simp only [B, minimalLeadFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_map, Set.Finite.mem_toFinset]
        exact ⟨(modLM ord hf).idx, β, hβ_min, rfl⟩
      let a : Fin B.card := e.symm ⟨⟨β, (modLM ord hf).idx⟩, hβ_in⟩
      have ha_lm : modLM ord (ex a).choose_spec.right.choose = ⟨β, (modLM ord hf).idx⟩ :=
        (ex a).choose_spec.right.choose_spec.left.trans
          (congrArg Subtype.val (e.apply_symm_apply _))
      exact ⟨a, ha_lm ▸ rfl, ha_lm ▸ hβ_le⟩ }

end WithOrder

section WithGB

variable {ord : AdmissibleModOrder n m} {N : Submodule (Poly K n) (FreeMod K n m)}

private noncomputable def GroebnerBasis.reindex (G : GroebnerBasis ord N)
    (σ : Equiv.Perm (Fin G.s)) : GroebnerBasis ord N where
  s := G.s
  g a := G.g (σ a)
  mem a := G.mem (σ a)
  ne_zero a := G.ne_zero (σ a)
  monic a := G.monic (σ a)
  divides f hfN hf := by
    obtain ⟨a, hidx, hexp⟩ := G.divides f hfN hf
    exact ⟨σ.symm a, by simpa only [Equiv.apply_symm_apply] using hidx,
      by simpa only [Equiv.apply_symm_apply] using hexp⟩

private theorem groebner_repr (G : GroebnerBasis ord N) :
    ∀ f ∈ N, ∃ q : FreeMod K n G.s,
      (∑ a : Fin G.s, q a • G.g a = f) ∧
      ∀ (a : Fin G.s) (γ : Fin n →₀ ℕ), γ ∈ (q a).support →
        ∃ hf : f ≠ 0,
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩
            (modLM ord hf) := by
  have hmain : ∀ (p : ModMono n m) (f : FreeMod K n m),
      f ∈ N → (hf : f ≠ 0) → modLM ord hf = p →
      ∃ q : FreeMod K n G.s,
        (∑ a : Fin G.s, q a • G.g a = f) ∧
        ∀ (a : Fin G.s) (γ : Fin n →₀ ℕ), γ ∈ (q a).support →
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩ p := by
    intro p
    induction p using ord.wf.induction with
    | h p ih =>
    intro f hfN hf hlm_p
    let _ := ord.lin
    obtain ⟨a₀, hidx, hexp⟩ := G.divides f hfN hf
    let δ : Fin n →₀ ℕ := p.exp - (modLM ord (G.ne_zero a₀)).exp
    have hδ_add : δ + (modLM ord (G.ne_zero a₀)).exp = p.exp :=
      Finsupp.ext fun j => Nat.sub_add_cancel (hlm_p ▸ hexp j)
    let t : Poly K n := MvPolynomial.monomial δ (modLC ord hf)
    obtain ⟨htg_ne, htg_lm, htg_lc⟩ :=
      modLM_monomial_smul_monic ord δ (modLC_ne_zero ord hf) (G.ne_zero a₀) (G.monic a₀)
    have hp_eq : ModMono.mk (δ + (modLM ord (G.ne_zero a₀)).exp)
        (modLM ord (G.ne_zero a₀)).idx = p :=
      ModMono.ext hδ_add (hidx.trans (congrArg ModMono.idx hlm_p))
    have hsingle_le : ∀ {a : Fin G.s} {γ : Fin n →₀ ℕ},
        (⟨γ, a⟩ : ModMono n G.s) ∈ modSupport (Pi.single a₀ t) →
          ord.lin.le ⟨γ + (modLM ord (G.ne_zero a)).exp, (modLM ord (G.ne_zero a)).idx⟩ p := by
      intro a γ hmem
      cases Finset.mem_singleton.mp (modSupport_single_monomial_subset a₀ δ (modLC ord hf) hmem)
      exact hp_eq ▸ le_rfl
    by_cases hf'0 : f - t • G.g a₀ = 0
    · exact ⟨Pi.single a₀ t, (sum_single_smul a₀ t G.g).trans (sub_eq_zero.mp hf'0).symm,
        fun _ _ hγ => hsingle_le (by simpa [MvPolynomial.mem_support_iff] using hγ)⟩
    · have hlt : ord.lin.lt (modLM ord hf'0) p := hlm_p ▸
        modLM_sub_lt_of_eq ord hf htg_ne (hlm_p.trans (htg_lm.trans hp_eq).symm) htg_lc.symm hf'0
      obtain ⟨q', hq'_sum, hq'_bd⟩ :=
        ih (modLM ord hf'0) hlt _ (N.sub_mem hfN (N.smul_mem t (G.mem a₀))) hf'0 rfl
      refine ⟨q' + Pi.single a₀ t, ?_, fun a γ hγ => ?_⟩
      · simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, hq'_sum, sum_single_smul]
        exact sub_add_cancel f (t • G.g a₀)
      · exact (Finset.mem_union.mp (modSupport_add_subset q' (Pi.single a₀ t)
            ((mem_modSupport _ ⟨γ, a⟩).mpr (MvPolynomial.mem_support_iff.mp hγ)))).elim
          (fun h1 => le_of_lt (lt_of_le_of_lt
            (hq'_bd a γ (MvPolynomial.mem_support_iff.mpr ((mem_modSupport q' ⟨γ, a⟩).mp h1))) hlt))
          hsingle_le
  intro f hfN
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0], fun _ _ hγ => by simp at hγ⟩
  · obtain ⟨q, hsum, hbd⟩ := hmain (modLM ord hf0) f hfN hf0 rfl
    exact ⟨q, hsum, fun a γ hγ => ⟨hf0, hbd a γ hγ⟩⟩

private noncomputable def gbEvalMap (G : GroebnerBasis ord N) :
    FreeMod K n G.s →ₗ[Poly K n] FreeMod K n m :=
  linCombMap G.g

private theorem range_gbEvalMap (G : GroebnerBasis ord N) : LinearMap.range (gbEvalMap G) = N :=
  le_antisymm
    (fun _ ⟨u, hu⟩ => hu ▸ show (∑ a : Fin G.s, u a • G.g a) ∈ N from
      Submodule.sum_mem N fun a _ => N.smul_mem _ (G.mem a))
    (fun f hfN =>
      let ⟨q, hsum, _⟩ := groebner_repr G f hfN
      ⟨q, hsum⟩)

private theorem coeff_smul_gb_at_lead (G : GroebnerBasis ord N)
    {u : FreeMod K n G.s} (hu : u ≠ 0) :
    let lt_g : Fin G.s → ModMono n m := fun a => modLM ord (G.ne_zero a)
    let ord' := schreyerOrder ord lt_g
    let a := (modLM ord' hu).idx
    let γ := (modLM ord' hu).exp
    ((u a • G.g a) (lt_g a).idx).coeff (γ + (lt_g a).exp) = modLC ord' hu := by
  intro lt_g ord' a γ
  let _ := ord.lin
  change (u a * G.g a (lt_g a).idx).coeff (γ + (lt_g a).exp) = (u a).coeff γ
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (γ, (lt_g a).exp)]
  · rw [show (G.g a (lt_g a).idx).coeff (lt_g a).exp = 1 from G.monic a, mul_one]
  · rintro ⟨β, β'⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    by_contra hmul
    have hβ_ord : ord.lin.le ⟨β + (lt_g a).exp, (lt_g a).idx⟩ ⟨γ + (lt_g a).exp, (lt_g a).idx⟩ :=
      ((schreyerOrder_le_iff ord lt_g ⟨β, a⟩ ⟨γ, a⟩).mp
        (le_modLM ord' hu (by simpa using left_ne_zero_of_mul hmul))).elim le_of_lt
          (fun h => le_of_eq h.left)
    have hβ'_le : ord.lin.le ⟨β', (lt_g a).idx⟩ ⟨(lt_g a).exp, (lt_g a).idx⟩ :=
      le_modLM ord (G.ne_zero a) (by simpa using right_ne_zero_of_mul hmul)
    have hβ_eq : β = γ := by
      by_contra hβne
      have hlt2 := lt_of_le_of_lt (ord.add_le β hβ'_le)
        (lt_of_le_of_ne hβ_ord fun heq => hβne (add_right_cancel (congrArg ModMono.exp heq)))
      rw [hmem] at hlt2
      exact lt_irrefl _ hlt2
    subst hβ_eq
    exact hne (Prod.ext rfl (add_left_cancel hmem))
  · exact fun h => (h (by rw [Finset.mem_antidiagonal])).elim

private theorem schreyer_syzygy_exists (G : GroebnerBasis ord N) {a b : Fin G.s} (hab : a < b)
    (hi : (modLM ord (G.ne_zero a)).idx = (modLM ord (G.ne_zero b)).idx) :
    let lt_g : Fin G.s → ModMono n m := fun c => modLM ord (G.ne_zero c)
    let ord' := schreyerOrder ord lt_g
    ∃ σ : FreeMod K n G.s,
      σ ∈ LinearMap.ker (gbEvalMap G) ∧
      ∃ hne : σ ≠ 0,
        modLM ord' hne = ⟨((lt_g a).exp ⊔ (lt_g b).exp) - (lt_g a).exp, a⟩ ∧
        modLC ord' hne = 1 := by
  intro lt_g ord'
  let _ := ord.lin
  let μ : Fin n →₀ ℕ := (lt_g a).exp ⊔ (lt_g b).exp
  let δa : Fin n →₀ ℕ := μ - (lt_g a).exp
  let δb : Fin n →₀ ℕ := μ - (lt_g b).exp
  have hδa_add : δa + (lt_g a).exp = μ :=
    Finsupp.ext fun j => Nat.sub_add_cancel (le_sup_left (a := (lt_g a).exp j))
  have hδb_add : δb + (lt_g b).exp = μ :=
    Finsupp.ext fun j => Nat.sub_add_cancel (le_sup_right (b := (lt_g b).exp j))
  let ma : Poly K n := MvPolynomial.monomial δa (1 : K)
  let mb : Poly K n := MvPolynomial.monomial δb (1 : K)
  let h_ab : FreeMod K n m := ma • G.g a - mb • G.g b
  obtain ⟨q, hq_sum, hq_bd⟩ :=
    groebner_repr G h_ab (N.sub_mem (N.smul_mem ma (G.mem a)) (N.smul_mem mb (G.mem b)))
  have hq_strict : ∀ (c : Fin G.s) (γ : Fin n →₀ ℕ), γ ∈ (q c).support →
      ord.lin.lt ⟨γ + (lt_g c).exp, (lt_g c).idx⟩ ⟨μ, (lt_g a).idx⟩ := fun c γ hγ => by
    obtain ⟨hh0, hbd⟩ := hq_bd c γ hγ
    obtain ⟨ha_ne, ha_lm, ha_lc⟩ :=
      modLM_monomial_smul_monic ord δa (one_ne_zero (α := K)) (G.ne_zero a) (G.monic a)
    obtain ⟨hb_ne, hb_lm, hb_lc⟩ :=
      modLM_monomial_smul_monic ord δb (one_ne_zero (α := K)) (G.ne_zero b) (G.monic b)
    have ha_lm' : modLM ord ha_ne = ⟨μ, (lt_g a).idx⟩ := ha_lm.trans (ModMono.ext hδa_add rfl)
    have hb_lm' : modLM ord hb_ne = ⟨μ, (lt_g a).idx⟩ :=
      hb_lm.trans (ModMono.ext hδb_add hi.symm)
    exact lt_of_le_of_lt hbd (ha_lm' ▸ modLM_sub_lt_of_eq ord ha_ne hb_ne
      (ha_lm'.trans hb_lm'.symm) (ha_lc.trans hb_lc.symm) hh0)
  let σ : FreeMod K n G.s := Pi.single a ma - Pi.single b mb - q
  have hσ_ker : σ ∈ LinearMap.ker (gbEvalMap G) := by
    rw [LinearMap.mem_ker]
    change ∑ c : Fin G.s, σ c • G.g c = 0
    simp only [σ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hq_sum, sum_single_smul, h_ab,
      sub_self]
  have hqa0 : (q a).coeff δa = 0 := by_contra fun hnz =>
    lt_irrefl _ (hδa_add ▸ hq_strict a δa (MvPolynomial.mem_support_iff.mpr hnz))
  have hσ_coeff : (σ a).coeff δa = 1 := by
    simp only [σ, ma, Pi.sub_apply, AddMonoidAlgebra.coeff_sub, sub_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hab), MvPolynomial.coeff_monomial,
      ↓reduceIte, sub_zero, hqa0]
  have hmem_lead : (⟨δa, a⟩ : ModMono n G.s) ∈ modSupport σ := by simp [hσ_coeff]
  have hne : σ ≠ 0 := (modSupport_nonempty_iff σ).mp ⟨_, hmem_lead⟩
  have hlm : modLM ord' hne = ⟨δa, a⟩ :=
    modLM_eq_of_mem_of_le ord' hne hmem_lead fun r hr =>
      (Finset.mem_union.mp (modSupport_sub_subset _ q hr)).elim
        (fun h12 => (Finset.mem_union.mp (modSupport_sub_subset _ _ h12)).elim
          (fun h1 => (Finset.mem_singleton.mp (modSupport_single_monomial_subset a δa (1 : K) h1)) ▸
            ord'.lin.le_refl _)
          (fun h2 => (Finset.mem_singleton.mp (modSupport_single_monomial_subset b δb (1 : K) h2)) ▸
            (schreyerOrder_le_iff ord lt_g _ _).mpr
              (Or.inr ⟨ModMono.ext (hδb_add.trans hδa_add.symm) hi.symm, le_of_lt hab⟩)))
        (fun hq_mem => (schreyerOrder_le_iff ord lt_g _ _).mpr (Or.inl (by
          simpa only [hδa_add] using hq_strict r.idx r.exp
            (MvPolynomial.mem_support_iff.mpr ((mem_modSupport q r).mp hq_mem)))))
  exact ⟨σ, hσ_ker, hne, hlm, by simpa only [modLC, hlm] using hσ_coeff⟩

private theorem schreyer_lead_divides (G : GroebnerBasis ord N)
    {u : FreeMod K n G.s} (hu_ker : u ∈ LinearMap.ker (gbEvalMap G)) (hu : u ≠ 0) :
    let lt_g : Fin G.s → ModMono n m := fun c => modLM ord (G.ne_zero c)
    let ord' := schreyerOrder ord lt_g
    let a := (modLM ord' hu).idx
    ∃ b : Fin G.s, a < b ∧ (lt_g a).idx = (lt_g b).idx ∧
      ((lt_g a).exp ⊔ (lt_g b).exp) - (lt_g a).exp ≤ (modLM ord' hu).exp := by
  intro lt_g ord' a
  let _ := ord.lin
  let γ := (modLM ord' hu).exp
  have hsum0 : ∑ c : Fin G.s, u c • G.g c = 0 := LinearMap.mem_ker.mp hu_ker
  have hcoeff0 : ∑ c : Fin G.s, ((u c • G.g c) (lt_g a).idx).coeff (γ + (lt_g a).exp) = 0 := by
    have h1 := congrArg (fun f : FreeMod K n m =>
      MvPolynomial.coeffAddMonoidHom (γ + (lt_g a).exp) (f (lt_g a).idx)) hsum0
    simp only [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at h1
    exact h1
  have hex_b : ∃ b : Fin G.s, b ≠ a ∧
      ((u b • G.g b) (lt_g a).idx).coeff (γ + (lt_g a).exp) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact ((coeff_smul_gb_at_lead G hu).symm ▸ modLC_ne_zero ord' hu)
      ((Finset.sum_eq_single a (fun b _ hba => hnone b hba)
        (fun h => absurd (Finset.mem_univ a) h)).symm.trans hcoeff0)
  obtain ⟨b, hba, hb_nz⟩ := hex_b
  obtain ⟨⟨β, β'⟩, hanti_mem, hprod_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((MvPolynomial.coeff_mul (u b) (G.g b (lt_g a).idx) (γ + (lt_g a).exp)) ▸ hb_nz)
  rw [Finset.mem_antidiagonal] at hanti_mem
  have hle1 : ord'.lin.le ⟨β, b⟩ ⟨γ, a⟩ :=
    le_modLM ord' hu (by simpa using left_ne_zero_of_mul hprod_nz)
  have hle2_add : ord.lin.le ⟨γ + (lt_g a).exp, (lt_g a).idx⟩ ⟨β + (lt_g b).exp, (lt_g b).idx⟩ := by
    simpa only [hanti_mem] using ord.add_le β
      (le_modLM ord (G.ne_zero b)
        ((mem_modSupport (G.g b) ⟨β', (lt_g a).idx⟩).mpr (right_ne_zero_of_mul hprod_nz)))
  rcases (schreyerOrder_le_iff ord lt_g ⟨β, b⟩ ⟨γ, a⟩).mp hle1 with hlt_bad | ⟨heq_key, hba_le⟩
  · exact absurd (lt_of_lt_of_le hlt_bad hle2_add) (lt_irrefl _)
  · have hexp_eq : β + (lt_g b).exp = γ + (lt_g a).exp := congrArg ModMono.exp heq_key
    refine ⟨b, lt_of_le_of_ne hba_le (Ne.symm hba), (congrArg ModMono.idx heq_key).symm,
      fun j => Nat.sub_le_of_le_add (max_le (Nat.le_add_left _ _) (by
        rw [← add_apply, ← hexp_eq, add_apply]
        exact Nat.le_add_left _ _))⟩

private noncomputable def schreyerGroebnerBasis (G : GroebnerBasis ord N) (k : ℕ) (hk : k < n)
    (hvan : ∀ (a : Fin G.s) (j : Fin n), j.val < k → (modLM ord (G.ne_zero a)).exp j = 0)
    (hanti : ∀ a b : Fin G.s, a ≤ b →
      (modLM ord (G.ne_zero b)).exp ⟨k, hk⟩ ≤ (modLM ord (G.ne_zero a)).exp ⟨k, hk⟩) :
    let lt_g : Fin G.s → ModMono n m := fun a => modLM ord (G.ne_zero a)
    let ord' := schreyerOrder ord lt_g
    { G' : GroebnerBasis ord' (LinearMap.ker (gbEvalMap G)) //
      ∀ (c : Fin G'.s) (j : Fin n), j.val < k + 1 → (modLM ord' (G'.ne_zero c)).exp j = 0 } :=
  let lt_g : Fin G.s → ModMono n m := fun a => modLM ord (G.ne_zero a)
  let ord' := schreyerOrder ord lt_g
  let pairs : Finset (Fin G.s × Fin G.s) :=
    Finset.univ.filter fun p => p.fst < p.snd ∧ (lt_g p.fst).idx = (lt_g p.snd).idx
  let e : Fin pairs.card ≃ pairs := pairs.equivFin.symm
  let hp_prop (c : Fin pairs.card) := (Finset.mem_filter.mp (e c).property).right
  let ex (c : Fin pairs.card) := schreyer_syzygy_exists G (hp_prop c).left (hp_prop c).right
  ⟨{ s := pairs.card
     g := fun c => (ex c).choose
     mem := fun c => (ex c).choose_spec.left
     ne_zero := fun c => (ex c).choose_spec.right.choose
     monic := fun c => (ex c).choose_spec.right.choose_spec.right
     divides := fun u hu_ker hu => by
       obtain ⟨b, hab, hi, hle⟩ := schreyer_lead_divides G hu_ker hu
       let a := (modLM ord' hu).idx
       have hp_in : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hi⟩
       let c : Fin pairs.card := e.symm ⟨(a, b), hp_in⟩
       have hlm_c : modLM ord' (ex c).choose_spec.right.choose =
           ⟨((lt_g a).exp ⊔ (lt_g b).exp) - (lt_g a).exp, a⟩ :=
         (ex c).choose_spec.right.choose_spec.left.trans
           (by rw [congrArg Subtype.val (e.apply_symm_apply ⟨(a, b), hp_in⟩)])
       exact ⟨c, hlm_c ▸ rfl, hlm_c ▸ hle⟩ },
   fun c j hj => by
     rw [(ex c).choose_spec.right.choose_spec.left]
     change max ((lt_g (e c).val.fst).exp j) ((lt_g (e c).val.snd).exp j) -
         (lt_g (e c).val.fst).exp j = 0
     rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
     · rw [hvan _ j hlt, hvan _ j hlt, max_self, Nat.sub_self]
     · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
       subst hj_eq
       rw [max_eq_left (hanti _ _ (le_of_lt (hp_prop c).left)), Nat.sub_self]⟩

end WithGB

private theorem reduce_zero_exp_coords {T : Type v} [AddCommGroup T] [Module (Poly K n) T]
    (f : FreeMod K n m →ₗ[Poly K n] T) (ord : AdmissibleModOrder n m)
    (G : GroebnerBasis ord (LinearMap.ker f))
    (hzero : ∀ a : Fin G.s, (modLM ord (G.ne_zero a)).exp = 0) (v : FreeMod K n m) :
    let I : Finset (Fin m) := Finset.univ.image fun a : Fin G.s => (modLM ord (G.ne_zero a)).idx
    ∃ w : FreeMod K n m, (∀ i ∈ I, w i = 0) ∧ v - w ∈ LinearMap.ker f := by
  intro I
  let SI (u : FreeMod K n m) : Finset (ModMono n m) := (modSupport u).filter fun q => q.idx ∈ I
  have hzero_of_empty : ∀ (u : FreeMod K n m), ¬ (SI u).Nonempty → ∀ i ∈ I, u i = 0 :=
    fun u hne i hi => MvPolynomial.ext _ _ fun α => by
      rw [AddMonoidAlgebra.coeff_zero]
      by_contra hnz
      exact hne ⟨⟨α, i⟩, Finset.mem_filter.mpr ⟨by simpa using hnz, hi⟩⟩
  let _ := ord.lin
  have hred : ∀ (p : ModMono n m) (u : FreeMod K n m) (hSI : (SI u).Nonempty),
      (SI u).max' hSI = p → ∃ w : FreeMod K n m, (∀ i ∈ I, w i = 0) ∧ u - w ∈ LinearMap.ker f := by
    intro p
    induction p using ord.wf.induction with
    | h p ih =>
    intro u hSI hmax
    obtain ⟨hp_sup, hp_I⟩ := Finset.mem_filter.mp (hmax ▸ Finset.max'_mem (SI u) hSI)
    obtain ⟨a, _, ha_idx⟩ := Finset.mem_image.mp hp_I
    let t : Poly K n := MvPolynomial.monomial p.exp ((u p.idx).coeff p.exp)
    let u' : FreeMod K n m := u - t • G.g a
    obtain ⟨htg_ne, htg_lm, htg_lc⟩ :=
      modLM_monomial_smul_monic ord p.exp ((mem_modSupport u p).mp hp_sup) (G.ne_zero a) (G.monic a)
    have htg_lm' : modLM ord htg_ne = p := htg_lm.trans (by
      rw [hzero a, add_zero]
      exact ModMono.ext rfl ha_idx)
    have hp_not : p ∉ modSupport u' := by
      rw [mem_modSupport, not_not]
      change (u p.idx - (t • G.g a) p.idx).coeff p.exp = 0
      rw [AddMonoidAlgebra.coeff_sub, sub_apply,
        ← show modLC ord htg_ne = ((t • G.g a) p.idx).coeff p.exp by rw [modLC, htg_lm'],
        htg_lc, sub_self]
    have hu'_lt : ∀ q ∈ modSupport u', q.idx ∈ I → ord.lin.lt q p := fun q hq hqI =>
      lt_of_le_of_ne ((Finset.mem_union.mp (modSupport_sub_subset u (t • G.g a) hq)).elim
        (fun h1 => hmax ▸ Finset.le_max' (SI u) q (Finset.mem_filter.mpr ⟨h1, hqI⟩))
        (fun h2 => htg_lm' ▸ le_modLM ord htg_ne h2))
        (fun h => hp_not (h ▸ hq))
    by_cases hSI' : (SI u').Nonempty
    · have hp'_mem := Finset.mem_filter.mp (Finset.max'_mem (SI u') hSI')
      obtain ⟨w, hwI, huw⟩ :=
        ih ((SI u').max' hSI') (hu'_lt _ hp'_mem.left hp'_mem.right) u' hSI' rfl
      exact ⟨w, hwI, by
        rw [show u - w = (u - t • G.g a - w) + t • G.g a by abel]
        exact Submodule.add_mem _ huw (Submodule.smul_mem _ t (G.mem a))⟩
    · exact ⟨u', hzero_of_empty u' hSI',
        sub_sub_cancel u (t • G.g a) ▸ Submodule.smul_mem _ t (G.mem a)⟩
  exact if hSI : (SI v).Nonempty then hred ((SI v).max' hSI) v hSI rfl
    else ⟨v, hzero_of_empty v hSI, sub_self v ▸ Submodule.zero_mem _⟩

private theorem prune_zero_exp_kernel {T : Type v} [AddCommGroup T] [Module (Poly K n) T]
    (f : FreeMod K n m →ₗ[Poly K n] T) (ord : AdmissibleModOrder n m)
    (G : GroebnerBasis ord (LinearMap.ker f))
    (hzero : ∀ a : Fin G.s, (modLM ord (G.ne_zero a)).exp = 0) :
    ∃ (m' : ℕ) (f' : FreeMod K n m' →ₗ[Poly K n] T),
      Function.Injective f' ∧ LinearMap.range f' = LinearMap.range f := by
  let I : Finset (Fin m) := Finset.univ.image fun a : Fin G.s => (modLM ord (G.ne_zero a)).idx
  let J : Finset (Fin m) := Finset.univ \ I
  let eJ : Fin J.card ≃ J := J.equivFin.symm
  let ι : FreeMod K n J.card →ₗ[Poly K n] FreeMod K n m :=
    { toFun := fun u i => if hi : i ∈ J then u (eJ.symm ⟨i, hi⟩) else 0
      map_add' := fun _ _ => funext fun _ => by
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun _ _ => funext fun _ => by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hι_inj : Function.Injective ι := fun _ _ huv => funext fun k => by
    simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, (eJ k).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply] using congrFun huv (eJ k).val
  refine ⟨J.card, f.comp ι, (injective_iff_map_eq_zero _).mpr fun u hu => ?_,
    le_antisymm (fun _ ⟨u, hu⟩ => ⟨ι u, hu⟩) ?_⟩
  · by_contra hu_ne
    have hιu_ne : ι u ≠ 0 := fun h0 => hu_ne (hι_inj (h0.trans (map_zero ι).symm))
    obtain ⟨a, hidx, _⟩ := G.divides (ι u) (LinearMap.mem_ker.mpr hu) hιu_ne
    have hi_not_J : (modLM ord hιu_ne).idx ∉ J := fun hJ =>
      (Finset.mem_sdiff.mp hJ).right (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hidx⟩)
    have h0 : (ι u) (modLM ord hιu_ne).idx = 0 := dite_eq_right fun h => absurd h hi_not_J
    exact modLC_ne_zero ord hιu_ne (by simp [modLC, h0])
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, hwI, hvw⟩ := reduce_zero_exp_coords f ord G hzero v
    refine ⟨fun k => w (eJ k).val, ?_⟩
    have hιw : ι (fun k => w (eJ k).val) = w := funext fun i => by
      dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hiJ
      · exact congrArg w (congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hiJ⟩))
      · exact (hwI i (not_not.mp fun h => hiJ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩))).symm
    change f (ι (fun k => w (eJ k).val)) = f v
    rw [hιw]
    exact (sub_eq_zero.mp ((map_sub f v w).symm.trans (LinearMap.mem_ker.mp hvw))).symm

end ModLead

private structure SchreyerStepState (K : Type u) [Field K] (n : ℕ) (k : ℕ) where
  m : ℕ
  ord : AdmissibleModOrder n m
  ker : Submodule (Poly K n) (FreeMod K n m)
  gb : GroebnerBasis ord ker
  vanish : ∀ (a : Fin gb.s) (j : Fin n), j.val < k → (modLM ord (gb.ne_zero a)).exp j = 0

private noncomputable def schreyerSortedGB {K : Type u} [Field K] {n k : ℕ}
    (st : SchreyerStepState K n k) (hk : k < n) : GroebnerBasis st.ord st.ker :=
  st.gb.reindex (Tuple.sortDesc fun a : Fin st.gb.s => (modLM st.ord (st.gb.ne_zero a)).exp ⟨k, hk⟩)

private noncomputable def schreyerStepNext {K : Type u} [Field K] {n k : ℕ}
    (st : SchreyerStepState K n k) (hk : k < n) : SchreyerStepState K n (k + 1) :=
  let Gs := schreyerSortedGB st hk
  let next := schreyerGroebnerBasis Gs k hk (fun _ j hj => st.vanish _ j hj)
    (fun _ _ hab => Tuple.antitone_sortDesc
      (fun c : Fin st.gb.s => (modLM st.ord (st.gb.ne_zero c)).exp ⟨k, hk⟩) hab)
  { m := Gs.s
    ord := schreyerOrder st.ord fun a => modLM st.ord (Gs.ne_zero a)
    ker := LinearMap.ker (gbEvalMap Gs)
    gb := next.val
    vanish := next.property }

private noncomputable def schreyerChain {K : Type u} [Field K] {n : ℕ}
    (st0 : SchreyerStepState K n 0) : ∀ k : ℕ, k ≤ n → SchreyerStepState K n k
  | 0, _ => st0
  | k + 1, hk => schreyerStepNext (schreyerChain st0 k (Nat.le_of_succ_le hk)) hk

private def reindexFun {R : Type u} [Semiring R] {a b : ℕ} (h : a = b) :
    (Fin a → R) ≃ₗ[R] (Fin b → R) :=
  LinearEquiv.funCongrLeft R R (finCongr h.symm)

section CompEquiv

variable {R : Type u} [Ring R] {A A' B B' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  (f : A →ₗ[R] B) (eA : A' ≃ₗ[R] A) (eB : B ≃ₗ[R] B')

private theorem range_comp_equiv :
    LinearMap.range (eB.toLinearMap.comp (f.comp eA.toLinearMap)) =
      (LinearMap.range f).map eB.toLinearMap := by
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private theorem ker_comp_equiv :
    LinearMap.ker (eB.toLinearMap.comp (f.comp eA.toLinearMap)) =
      (LinearMap.ker f).map eA.symm.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.mem_map, map_eq_zero_iff _ eB.injective]
  exact ⟨fun h => ⟨eA x, h, eA.symm_apply_apply x⟩,
    fun ⟨y, hy, hyx⟩ => by rw [← hyx, eA.apply_symm_apply, hy]⟩

end CompEquiv

private theorem fgSurjection_surjective {S : Type u} [CommRing S] {M : Type v}
    [AddCommGroup M] [Module S M] (t : Finset M) (ht : Submodule.span S (t : Set M) = ⊤) :
    Function.Surjective (linCombMap (S := S) (fun i : Fin t.card => (t.equivFin.symm i).val)) :=
  fun m => by
    let e : Fin t.card ≃ t := t.equivFin.symm
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp (ht.symm ▸ Submodule.mem_top : m ∈ _)
    refine ⟨fun i => c (e i).val, ?_⟩
    change ∑ i : Fin t.card, c (e i).val • (e i).val = m
    rw [← hc]
    exact Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun x hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩)
      (fun _ _ => rfl)

private noncomputable def fgSurjection {S : Type u} [CommRing S] (M : Type v)
    [AddCommGroup M] [Module S M] [Module.Finite S M] :
    Σ m : ℕ, { f : (Fin m → S) →ₗ[S] M // Function.Surjective f } :=
  let hfg : (⊤ : Submodule S M).FG := Module.Finite.fg_top
  let t : Finset M := Classical.choose hfg
  ⟨t.card, ⟨linCombMap (fun i : Fin t.card => (t.equivFin.symm i).val),
    fgSurjection_surjective t (Classical.choose_spec hfg)⟩⟩

section SchreyerResSucc

variable {K : Type u} [Field K] {r : ℕ} (st0 : SchreyerStepState K (r + 1) 0) (m' : ℕ)

private noncomputable def schreyerChainDiff (j : ℕ) (hj : j < r + 1) :
    FreeMod K (r + 1) (schreyerChain st0 (j + 1) hj).m →ₗ[Poly K (r + 1)]
      FreeMod K (r + 1) (schreyerChain st0 j (Nat.le_of_lt hj)).m :=
  gbEvalMap (schreyerSortedGB (schreyerChain st0 j (Nat.le_of_lt hj)) hj)

private noncomputable def schreyerResRk (k : Fin (r + 2)) : ℕ :=
  if hk : k.val < r + 1 then (schreyerChain st0 k.val (Nat.le_of_lt hk)).m else m'

private noncomputable def schreyerResKeep (k : Fin (r + 2)) (hk : k.val < r + 1) :
    FreeMod K (r + 1) (schreyerResRk st0 m' k) ≃ₗ[Poly K (r + 1)]
      FreeMod K (r + 1) (schreyerChain st0 k.val (Nat.le_of_lt hk)).m :=
  reindexFun (by simp only [schreyerResRk, hk, ↓reduceDIte])

private noncomputable def schreyerResDiff
    (dTop' : FreeMod K (r + 1) m' →ₗ[Poly K (r + 1)]
      FreeMod K (r + 1) (schreyerChain st0 r (Nat.le_succ r)).m) (j : Fin (r + 1)) :
    FreeMod K (r + 1) (schreyerResRk st0 m' j.succ) →ₗ[Poly K (r + 1)]
      FreeMod K (r + 1) (schreyerResRk st0 m' j.castSucc) :=
  if hj : j.val < r then
    (schreyerResKeep st0 m' j.castSucc j.isLt).symm.toLinearMap.comp
      ((schreyerChainDiff st0 j.val j.isLt).comp
        (schreyerResKeep st0 m' j.succ (Nat.succ_lt_succ hj)).toLinearMap)
  else
    have hjr : j.val = r := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj) j.isLt
    let eOut := (reindexFun (R := Poly K (r + 1))
      (congrArg (fun k : {k : ℕ // k ≤ r + 1} => (schreyerChain st0 k.val k.property).m)
        (Subtype.ext hjr.symm :
          (⟨r, Nat.le_succ r⟩ : {k : ℕ // k ≤ r + 1}) = ⟨j.val, Nat.le_of_lt j.isLt⟩))).trans
      (schreyerResKeep st0 m' j.castSucc j.isLt).symm
    let eIn : FreeMod K (r + 1) (schreyerResRk st0 m' j.succ) ≃ₗ[Poly K (r + 1)]
        FreeMod K (r + 1) m' :=
      reindexFun (by simp [schreyerResRk, hjr])
    eOut.toLinearMap.comp (dTop'.comp eIn.toLinearMap)

private theorem schreyerResSucc_exact {M : Type v} [AddCommGroup M] [Module (Poly K (r + 1)) M]
    (aug : FreeMod K (r + 1) st0.m →ₗ[Poly K (r + 1)] M) (hker0 : LinearMap.ker aug = st0.ker)
    (dTop' : FreeMod K (r + 1) m' →ₗ[Poly K (r + 1)]
      FreeMod K (r + 1) (schreyerChain st0 r (Nat.le_succ r)).m)
    (hdTop'_range : LinearMap.range dTop' =
      LinearMap.range (schreyerChainDiff st0 r (Nat.lt_succ_self r))) :
    Function.Exact (schreyerResDiff st0 m' dTop' ⟨0, Nat.succ_pos r⟩)
      (aug.comp (schreyerResKeep st0 m' 0
        (show (0 : Fin (r + 2)).val < r + 1 from Nat.succ_pos r)).toLinearMap) ∧
    ∀ (k : ℕ) (hk : k + 1 < r + 1),
      Function.Exact (schreyerResDiff st0 m' dTop' ⟨k + 1, hk⟩)
        (schreyerResDiff st0 m' dTop' ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have hd_range (j : ℕ) (hj : j < r + 1) :
      LinearMap.range (schreyerChainDiff st0 j hj) =
        (schreyerChain st0 j (Nat.le_of_lt hj)).ker :=
    range_gbEvalMap (schreyerSortedGB (schreyerChain st0 j (Nat.le_of_lt hj)) hj)
  have hrange_diff (j : Fin (r + 1)) :
      LinearMap.range (schreyerResDiff st0 m' dTop' j) =
        (schreyerChain st0 j.val (Nat.le_of_lt j.isLt)).ker.map
          (schreyerResKeep st0 m' j.castSucc j.isLt).symm.toLinearMap := by
    by_cases hj : j.val < r
    · simp only [schreyerResDiff, hj, ↓reduceDIte]
      rw [range_comp_equiv, hd_range]
    · have hjr : j.val = r := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj) j.isLt
      simp only [schreyerResDiff, hj, ↓reduceDIte]
      rw [range_comp_equiv, hdTop'_range, hd_range]
      cases j with | mk jv hjl =>
        dsimp only at hjr
        subst hjr
        rfl
  refine ⟨LinearMap.exact_iff.mpr ?_, fun k hk => ?_⟩
  · have hker := ker_comp_equiv aug
      (schreyerResKeep st0 m' 0 (show (0 : Fin (r + 2)).val < r + 1 from Nat.succ_pos r))
      (LinearEquiv.refl (Poly K (r + 1)) M)
    rw [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, hker0] at hker
    exact hker.trans (hrange_diff ⟨0, Nat.succ_pos r⟩).symm
  · have hk' : k < r := Nat.lt_of_succ_lt_succ hk
    rw [LinearMap.exact_iff, hrange_diff ⟨k + 1, hk⟩]
    simp only [schreyerResDiff, hk', ↓reduceDIte]
    rw [ker_comp_equiv]
    rfl

end SchreyerResSucc

private noncomputable def hilbertSyzygyResolution (K : Type u) [Field K] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module (Poly K n) M] [Module.Finite (Poly K n) M],
      FiniteFreeResolution (Poly K n) M n
  | 0, M, _, _, _ =>
    let fg := fgSurjection (S := Poly K 0) M
    let ord0 := initialModOrder 0 fg.fst
    let gb0 := exists_groebnerBasis ord0 (LinearMap.ker fg.snd.val)
    let hex := prune_zero_exp_kernel fg.snd.val ord0 gb0 (fun _ => Finsupp.ext fun j => j.elim0)
    { rk := fun _ => hex.choose
      aug := hex.choose_spec.choose
      diff := Fin.elim0
      aug_surjective := LinearMap.range_eq_top.mp
        (hex.choose_spec.choose_spec.right.trans (LinearMap.range_eq_top.mpr fg.snd.property))
      exact_zero := fun h => absurd h (Nat.lt_irrefl 0)
      exact_succ := fun _ h => absurd h (Nat.not_lt_zero _)
      top_injective := fun h => absurd h (Nat.lt_irrefl 0)
      aug_injective_of_zero := fun _ => hex.choose_spec.choose_spec.left }
  | r + 1, M, _, _, _ =>
    let fg := fgSurjection (S := Poly K (r + 1)) M
    let ord0 := initialModOrder (r + 1) fg.fst
    let ker0 := LinearMap.ker fg.snd.val
    let st0 : SchreyerStepState K (r + 1) 0 :=
      ⟨fg.fst, ord0, ker0, exists_groebnerBasis ord0 ker0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    let chTop := schreyerChain st0 (r + 1) le_rfl
    let hex := prune_zero_exp_kernel (schreyerChainDiff st0 r (Nat.lt_succ_self r))
      chTop.ord chTop.gb (fun a => Finsupp.ext fun j => chTop.vanish a j j.isLt)
    let m' := hex.choose
    let dTop' := hex.choose_spec.choose
    let hspec := hex.choose_spec.choose_spec
    let eZero := schreyerResKeep st0 m' 0 (show (0 : Fin (r + 2)).val < r + 1 from Nat.succ_pos r)
    let hexact := schreyerResSucc_exact st0 m' fg.snd.val rfl dTop' hspec.right
    { rk := schreyerResRk st0 m'
      aug := fg.snd.val.comp eZero.toLinearMap
      diff := schreyerResDiff st0 m' dTop'
      aug_surjective := fg.snd.property.comp eZero.surjective
      exact_zero := fun _ => hexact.left
      exact_succ := hexact.right
      top_injective := fun _ u v huv => by
        have hnot : ¬ (r + 1 - 1 < r) := by omega
        simp only [schreyerResDiff, hnot, ↓reduceDIte, LinearMap.comp_apply] at huv
        exact LinearEquiv.injective _ (hspec.left (LinearEquiv.injective _ huv))
      aug_injective_of_zero := fun h => absurd h (Nat.succ_ne_zero r) }

end SchreyerSyzygyPrivate

public section

/-- **Hilbert's Syzygy Theorem (D. Hilbert 1890; Gröbner-syzygy proof via F.-O. Schreyer 1980):**
every finitely generated module `M` over `K[X_0, ..., X_{n-1}]` (`[Field K]`) admits a finite free
resolution of length `≤ n` and in particular of length `n`. -/
theorem hilbert_syzygy_theorem (K : Type u) [Field K] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    (∃ r : ℕ, r ≤ n ∧ Nonempty (FiniteFreeResolution (MvPolynomial (Fin n) K) M r)) ∧
    Nonempty (FiniteFreeResolution (MvPolynomial (Fin n) K) M n) :=
  let R := hilbertSyzygyResolution K n M
  ⟨⟨n, le_rfl, ⟨R⟩⟩, ⟨R⟩⟩

end

end Cslib.Algebra.Homological
