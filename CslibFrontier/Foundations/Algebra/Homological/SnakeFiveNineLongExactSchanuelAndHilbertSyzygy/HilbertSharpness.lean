/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.HilbertSyzygy
public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.Koszul

import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.Schanuel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sharpness of Hilbert's Syzygy Theorem

Proves that the bound `n` in Hilbert's Syzygy Theorem is sharp for the residue field
`S ⧸ (X_0, ..., X_{n-1})` over `S = MvPolynomial (Fin n) K`: the Koszul complex supplies a
length-`n` free resolution with Betti numbers `C(n, k)`, `finrank K (H_n(K(0))) = 1`, and no
projective or free resolution of length `r < n` exists (via Long Schanuel invariance and upward
projective splitting).

## Main results

* `Cslib.Algebra.Homological.hilbert_syzygy_sharpness`: Koszul resolution, top homology rank `1`,
  and nonexistence of shorter projective or free resolutions for `S ⧸ (X_0, ..., X_{n-1})`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

open scoped BigOperators

universe u v

section HilbertSharpnessPrivate

private abbrev Poly (K : Type u) [CommSemiring K] (n : ℕ) : Type u := MvPolynomial (Fin n) K

private noncomputable abbrev maxIdeal (K : Type u) [Field K] (n : ℕ) : Ideal (Poly K n) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → Poly K n))

private theorem isWeaklyRegular_ofFn_of {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (h : ∀ (i : Fin n) (r : R),
      x i * r ∈ Ideal.ofList ((List.ofFn x).take i.val) →
        r ∈ Ideal.ofList ((List.ofFn x).take i.val)) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_fin]
  intro ⟨i, hi⟩ a b hab
  have hin : i < n := (List.length_ofFn (f := x)) ▸ hi
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top]
  dsimp only at hab
  rw [show (List.ofFn x)[(⟨i, hi⟩ : Fin _)] = x ⟨i, hin⟩ by simp [List.getElem_ofFn],
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Ideal.smul_eq_mul, Ideal.mul_top, smul_eq_mul, smul_eq_mul, ← mul_sub] at hab
  exact h ⟨i, hin⟩ (a - b) hab

private def emptySimplex (n : ℕ) : KoszulSimplex n 0 := ⟨∅, Finset.card_empty⟩

private theorem simplex_zero_eq {n : ℕ} (S : KoszulSimplex n 0) : S = emptySimplex n :=
  Subtype.ext (Finset.card_eq_zero.mp S.property)

private theorem exact_conj {R : Type u} [Ring R] {A A' B B' C C' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (eA : A' ≃ₗ[R] A) (eB : B' ≃ₗ[R] B) (eC : C' ≃ₗ[R] C) (hex : Function.Exact f g) :
    Function.Exact (eB.symm.toLinearMap.comp (f.comp eA.toLinearMap))
      (eC.symm.toLinearMap.comp (g.comp eB.toLinearMap)) :=
  Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eA.symm) (e₂ := eB.symm) (e₃ := eC.symm)
    (LinearMap.ext fun _ => by simp) (LinearMap.ext fun _ => by simp) hex

private theorem koszulDiff_mem_span {R : Type u} [CommRing R] {n : ℕ} (x : Fin n → R) {k : ℕ}
    (g : KoszulSimplex n (k + 1) → R) (T : KoszulSimplex n k) :
    koszulDiff x k g T ∈ Ideal.span (Set.range x) := by
  dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun i _ => ?_
  split_ifs
  · exact Submodule.zero_mem _
  · rw [mul_assoc]
    exact (Ideal.span (Set.range x)).mul_mem_left _
      ((Ideal.span (Set.range x)).mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩))

section OverField

variable (K : Type u) [Field K]

private theorem isWeaklyRegular_mvPoly_X (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (Poly K n)
      (List.ofFn (MvPolynomial.X : Fin n → Poly K n)) := by
  refine isWeaklyRegular_ofFn_of MvPolynomial.X fun i r hr => ?_
  let J : Ideal (Poly K n) :=
    Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → Poly K n)).take i.val)
  let φ : Poly K n →+* Poly K n :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j : Fin n => if j < i then 0 else MvPolynomial.X j)
  have hJ_le : J ≤ RingHom.ker φ := Ideal.span_le.mpr fun _ hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hy
    have hki : (⟨k, lt_trans (lt_of_lt_of_le hk (min_le_left _ _)) i.isLt⟩ : Fin n) < i :=
      Fin.lt_def.mpr (lt_of_lt_of_le hk (min_le_left _ _))
    simp only [SetLike.mem_coe, RingHom.mem_ker, List.getElem_ofFn, φ, MvPolynomial.eval₂Hom_X',
      hki, ↓reduceIte]
  have hsub_mem : ∀ p : Poly K n, p - φ p ∈ J := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [φ, MvPolynomial.eval₂Hom_C, sub_self, Submodule.zero_mem]
    | add p q hp hq =>
      rw [map_add, ← sub_add_sub_comm]
      exact J.add_mem hp hq
    | mul_X p t hp =>
      rw [map_mul, ← sub_add_sub_cancel (p * MvPolynomial.X t) (φ p * MvPolynomial.X t),
        ← sub_mul, ← mul_sub]
      refine J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ ?_)
      simp only [φ, MvPolynomial.eval₂Hom_X']
      by_cases hti : t < i
      · simp only [hti, ↓reduceIte, sub_zero]
        exact Ideal.subset_span (List.mem_take_iff_getElem.mpr
          ⟨t.val, (List.length_ofFn (f := (MvPolynomial.X : Fin n → Poly K n))).symm ▸
            lt_min hti t.isLt, by simp [List.getElem_ofFn]⟩)
      · simp only [hti, ↓reduceIte, sub_self, Submodule.zero_mem]
  have hφ_prod : MvPolynomial.X i * φ r = 0 := by
    simpa only [map_mul, φ, MvPolynomial.eval₂Hom_X', lt_irrefl, ↓reduceIte] using
      RingHom.mem_ker.mp (hJ_le hr)
  simpa only [(mul_eq_zero.mp hφ_prod).resolve_left (MvPolynomial.X_ne_zero i), sub_zero] using
    hsub_mem r

private noncomputable def koszulAug0 (n : ℕ) :
    (KoszulSimplex n 0 → Poly K n) →ₗ[Poly K n] (Poly K n ⧸ maxIdeal K n) where
  toFun f := Submodule.mkQ _ (f (emptySimplex n))
  map_add' _ _ := map_add (Submodule.mkQ _) _ _
  map_smul' c f := map_smul (Submodule.mkQ (maxIdeal K n)) c (f (emptySimplex n))

private theorem koszul_exact_aug0 (n : ℕ) :
    Function.Exact (koszulDiff MvPolynomial.X 0) (koszulAug0 K n) := fun f => by
  refine ⟨fun hf => ?_, fun ⟨g, hg⟩ => hg ▸
    (Submodule.Quotient.mk_eq_zero _).mpr (koszulDiff_mem_span MvPolynomial.X g (emptySimplex n))⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly K n)).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hf)
  refine ⟨fun S' => ∑ i : Fin n, if S'.val = {i} then c i else 0, funext fun T => ?_⟩
  rw [simplex_zero_eq T, ← hc]
  dsimp only [koszulDiff, emptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, koszulInsertSign,
    Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
  rw [Finset.sum_eq_single i]
  · simp [show insert i (∅ : Finset (Fin n)) = {i} from rfl, mul_comm]
  · exact fun j _ hji => ite_eq_right_iff.mpr fun h =>
      absurd (Finset.singleton_injective h).symm hji
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem koszul_exact_succ (n k : ℕ) :
    Function.Exact (koszulDiff (MvPolynomial.X : Fin n → Poly K n) (k + 1))
      (koszulDiff (MvPolynomial.X : Fin n → Poly K n) k) := fun f =>
  ⟨fun hf =>
    have hacyc := (koszul_acyclic_of_isWeaklyRegular (isWeaklyRegular_mvPoly_X K n)).right
    have hz0 : (Submodule.mkQ _
          (⟨f, hf⟩ : cyclesSubmod (koszulComplex (MvPolynomial.X : Fin n → Poly K n)) (k + 1)) :
        homologyMod (koszulComplex (MvPolynomial.X : Fin n → Poly K n)) (k + 1)) = 0 :=
      @Subsingleton.elim _ (hacyc (k + 1) (Nat.succ_pos k)).left _ _
    Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hz0),
   fun ⟨g, hg⟩ => hg ▸ LinearMap.congr_fun (koszulDiff_comp_koszulDiff MvPolynomial.X k) g⟩

private noncomputable def koszulBasisEquiv (n k : ℕ) :
    (Fin (n.choose k) → Poly K n) ≃ₗ[Poly K n] (KoszulSimplex n k → Poly K n) :=
  LinearEquiv.funCongrLeft _ _ ((Fintype.equivFin (KoszulSimplex n k)).trans
    (finCongr (koszulComplex_rank_and_homology_zero (MvPolynomial.X : Fin n → Poly K n) k).left))

private theorem koszul_top_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective ((koszulBasisEquiv K n (n - 1)).symm.toLinearMap.comp
      ((koszulDiff MvPolynomial.X (n - 1)).comp
        (koszulBasisEquiv K n (n - 1 + 1)).toLinearMap)) :=
  (injective_iff_map_eq_zero _).mpr fun u hu => by
    obtain ⟨g, hg⟩ := (koszul_exact_succ K n (n - 1) _).mp
      ((koszulBasisEquiv K n (n - 1)).symm.injective (hu.trans (map_zero _).symm))
    have hg0 : g = 0 := funext fun S' => by
      have hcard : S'.val.card ≤ n := (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
      have hprop := S'.property
      omega
    rw [hg0, map_zero] at hg
    exact (koszulBasisEquiv K n (n - 1 + 1)).injective (hg.symm.trans (map_zero _).symm)

private theorem koszul_aug_inj_zero :
    Function.Injective ((koszulAug0 K 0).comp (koszulBasisEquiv K 0 0).toLinearMap) := by
  intro u v huv
  have hmax0 : maxIdeal K 0 = ⊥ := eq_bot_iff.mpr (Ideal.span_le.mpr fun _ ⟨i, _⟩ => i.elim0)
  have hsub : (koszulBasisEquiv K 0 0 u) (emptySimplex 0) -
      (koszulBasisEquiv K 0 0 v) (emptySimplex 0) ∈ maxIdeal K 0 :=
    (Submodule.Quotient.eq _).mp huv
  rw [hmax0, Submodule.mem_bot, sub_eq_zero] at hsub
  exact (koszulBasisEquiv K 0 0).injective (funext fun T => (simplex_zero_eq T).symm ▸ hsub)

private noncomputable def koszulFreeResolution (n : ℕ) :
    { R : FiniteFreeResolution (Poly K n) (Poly K n ⧸ maxIdeal K n) n //
      ∀ k : Fin (n + 1), R.rk k = n.choose k.val } :=
  let haug0_surj : Function.Surjective (koszulAug0 K n) := fun q =>
    let ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ q
    ⟨fun _ => r, hr⟩
  ⟨{ rk := fun k => n.choose k.val
     aug := (koszulAug0 K n).comp (koszulBasisEquiv K n 0).toLinearMap
     diff := fun k => (koszulBasisEquiv K n k.val).symm.toLinearMap.comp
       ((koszulDiff MvPolynomial.X k.val).comp
         (koszulBasisEquiv K n (k.val + 1)).toLinearMap)
     aug_surjective := haug0_surj.comp (koszulBasisEquiv K n 0).surjective
     exact_zero := fun _ =>
       exact_conj (koszulBasisEquiv K n 1) (koszulBasisEquiv K n 0)
         (LinearEquiv.refl (Poly K n) _) (koszul_exact_aug0 K n)
     exact_succ := fun k _ =>
       exact_conj (koszulBasisEquiv K n (k + 2)) (koszulBasisEquiv K n (k + 1))
         (koszulBasisEquiv K n k) (koszul_exact_succ K n k)
     top_injective := fun hn => koszul_top_injective K hn
     aug_injective_of_zero := fun hn0 => by
       subst hn0
       exact koszul_aug_inj_zero K },
   fun _ => rfl⟩

private theorem one_notMem_maxId (n : ℕ) : (1 : Poly K n) ∉ maxIdeal K n := fun h1 => by
  let ev : Poly K n →+* K := MvPolynomial.eval (0 : Fin n → K)
  have hle : maxIdeal K n ≤ RingHom.ker ev :=
    Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ MvPolynomial.eval_X i
  exact one_ne_zero ((map_one ev).symm.trans (RingHom.mem_ker.mp (hle h1)))

end OverField

private def castProjObj {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}
    (P : FiniteProjResolution R M r) {a b : Fin (r + 1)} (h : a = b) : P.obj a ≃ₗ[R] P.obj b :=
  match b, h with
  | _, rfl => LinearEquiv.refl R _

private def projResToSyzygyChain {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {r : ℕ} (hr_pos : 0 < r) (P : FiniteProjResolution R M r) :
    FiniteProjSyzygyChain R M r where
  proj i := P.obj i.castSucc
  syzygy := P.obj (Fin.last r)
  aug _ := P.aug
  diff j hj := P.diff ⟨j, Nat.lt_of_succ_lt hj⟩
  inc i hi := (P.diff i).comp (castProjObj P (Fin.ext (by simp [hi]))).toLinearMap
  zeroEquiv h := absurd h (Nat.ne_of_gt hr_pos)
  aug_surjective _ := P.aug_surjective
  exact_zero h1 := P.exact_zero (Nat.lt_trans Nat.zero_lt_one h1)
  exact_mid j hj := P.exact_succ j (Nat.lt_of_succ_lt hj)
  exact_inc_one hk₀ hk := exact_conj (castProjObj P (a := Fin.last r) (Fin.ext (by simp [hk])))
    (LinearEquiv.refl R _) (LinearEquiv.refl R _) (P.exact_zero hk₀)
  exact_inc_succ j hj hk := exact_conj (castProjObj P (a := Fin.last r) (Fin.ext (by simp [hk])))
    (LinearEquiv.refl R _) (LinearEquiv.refl R _) (P.exact_succ j hj)
  inc_injective i hi :=
    have hi_eq : i = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := Fin.ext (show i.val = r - 1 by omega)
    (hi_eq ▸ P.top_injective hr_pos).comp (castProjObj P _).injective

private def freeResPrefixSyzygyChain {S : Type u} [CommRing S] {M : Type u} [AddCommGroup M]
    [Module S M] {n r : ℕ} (hr_pos : 0 < r) (hr : r < n) (R : FiniteFreeResolution S M n) :
    FiniteProjSyzygyChain S M r :=
  let jR : Fin n := ⟨r - 1, by omega⟩
  let Z := LinearMap.range (R.diff jR)
  let reindex {a b : ℕ} (h : a = b) : (Fin a → S) ≃ₗ[S] (Fin b → S) :=
    LinearEquiv.funCongrLeft S S (finCongr h.symm)
  let hex_inc {B : Type u} [AddCommGroup B] [Module S B] (j : Fin n) (h1 : jR = j)
      (g : (Fin (R.rk j.castSucc) → S) →ₗ[S] B) (hex : Function.Exact (R.diff j) g) :
      Function.Exact ((reindex (congrArg (fun t : Fin n => R.rk t.castSucc) h1)).toLinearMap.comp
        Z.subtype) g := by
    subst h1
    intro w
    refine (hex w).trans ?_
    simp only [reindex, Set.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, finCongr_refl]
    exact ⟨fun hw => ⟨⟨w, LinearMap.mem_range.mpr hw⟩, rfl⟩,
      fun ⟨⟨_, hy⟩, h⟩ => LinearMap.mem_range.mp (h ▸ hy)⟩
  let eInc (i : Fin r) (hi : i.val + 1 = r) :
      (Fin (R.rk jR.castSucc) → S) ≃ₗ[S]
        (Fin (R.rk ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt hr)⟩) → S) :=
    reindex (congrArg R.rk (Fin.ext (show r - 1 = i.val by omega)))
  { proj := fun i => Fin (R.rk ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt hr)⟩) → S
    syzygy := Z
    aug := fun _ => R.aug
    diff := fun j hj => R.diff ⟨j, Nat.lt_trans (Nat.lt_of_succ_lt hj) hr⟩
    inc := fun i hi => (eInc i hi).toLinearMap.comp Z.subtype
    zeroEquiv := fun h => absurd h (Nat.ne_of_gt hr_pos)
    aug_surjective := fun _ => R.aug_surjective
    exact_zero := fun _ => R.exact_zero (by omega)
    exact_mid := fun j hj => R.exact_succ j (by omega)
    exact_inc_one := fun _ hk =>
      hex_inc ⟨0, by omega⟩ (Fin.ext (show r - 1 = 0 by omega)) R.aug (R.exact_zero (by omega))
    exact_inc_succ := fun j hj hk =>
      hex_inc ⟨j + 1, by omega⟩ (Fin.ext (show r - 1 = j + 1 by omega))
        (R.diff ⟨j, by omega⟩) (R.exact_succ j (by omega))
    inc_injective := fun i hi _ _ h => Submodule.subtype_injective Z ((eInc i hi).injective h) }

private theorem ker_retraction_of_projective {S : Type u} [Ring S] {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] [Module S A] [Module S B] [Module.Projective S B]
    (q : A →ₗ[S] B) (hq : Function.Surjective q) :
    ∃ p : A →ₗ[S] LinearMap.ker q, p.comp (LinearMap.ker q).subtype = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  exact ⟨(LinearMap.id - s.comp q).codRestrict (LinearMap.ker q) fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      show q (s (q x)) = q x from LinearMap.congr_fun hs (q x), sub_self],
    LinearMap.ext fun ⟨_, hx⟩ => Subtype.ext (by simp [LinearMap.mem_ker.mp hx])⟩

private theorem not_nonempty_finiteProjResolution_zero (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) :
    ¬ Nonempty (FiniteProjResolution (Poly K n) (Poly K n ⧸ maxIdeal K n) 0) := fun ⟨P⟩ => by
  let _ : Module.Projective (Poly K n) (Poly K n ⧸ maxIdeal K n) :=
    Module.Projective.of_equiv (LinearEquiv.ofBijective P.aug
      ⟨P.aug_injective_of_zero rfl, P.aug_surjective⟩)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ (maxIdeal K n)) LinearMap.id
    (Submodule.mkQ_surjective (maxIdeal K n))
  let i0 : Fin n := ⟨0, hn⟩
  have h1 : (MvPolynomial.X i0 : Poly K n) • Submodule.mkQ (maxIdeal K n) (1 : Poly K n) = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span ⟨i0, rfl⟩
  have he0 : s (Submodule.mkQ (maxIdeal K n) 1) = 0 :=
    (mul_eq_zero.mp (by simpa [smul_eq_mul] using congrArg s h1)).resolve_left
      (MvPolynomial.X_ne_zero i0)
  have hmk0 : Submodule.mkQ (maxIdeal K n) (1 : Poly K n) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, he0, map_zero] using
      (LinearMap.congr_fun hs (Submodule.mkQ (maxIdeal K n) (1 : Poly K n))).symm
  exact one_notMem_maxId K n ((Submodule.Quotient.mk_eq_zero _).mp hmk0)

private theorem not_nonempty_finiteProjResolution_of_lt (K : Type u) [Field K] {n r : ℕ}
    (hr : r < n) :
    ¬ Nonempty (FiniteProjResolution (Poly K n) (Poly K n ⧸ maxIdeal K n) r) := fun ⟨P⟩ => by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact not_nonempty_finiteProjResolution_zero K hr ⟨P⟩
  · let R := (koszulFreeResolution K n).val
    let Z (j : Fin n) := LinearMap.range (R.diff j)
    have hZr_proj : Module.Projective (Poly K n) (Z ⟨r - 1, by omega⟩) :=
      (long_schanuel_and_proj_invariance (projResToSyzygyChain hr_pos P)
        (freeResPrefixSyzygyChain hr_pos hr R)).right.mp (P.instProj (Fin.last r))
    have hsplit : ∀ (j : ℕ) (hj : j + 1 < n),
        Module.Projective (Poly K n) (Z ⟨j, Nat.lt_of_succ_lt hj⟩) →
        ∃ p : (Fin (R.rk (⟨j + 1, hj⟩ : Fin n).castSucc) → Poly K n) →ₗ[Poly K n] Z ⟨j + 1, hj⟩,
          p.comp (Z ⟨j + 1, hj⟩).subtype = LinearMap.id := fun j hj hproj => by
      let _ := hproj
      let q := (R.diff ⟨j, Nat.lt_of_succ_lt hj⟩).rangeRestrict
      obtain ⟨p, hp⟩ := ker_retraction_of_projective q (LinearMap.surjective_rangeRestrict _)
      have hker : LinearMap.ker q = Z ⟨j + 1, hj⟩ :=
        (LinearMap.ker_rangeRestrict _).trans (R.exact_succ j hj).linearMap_ker_eq
      exact ⟨(LinearEquiv.ofEq _ _ hker).toLinearMap.comp p, LinearMap.ext fun ⟨x, hx⟩ => by
        have hx' : x ∈ LinearMap.ker q := hker.symm ▸ hx
        exact Subtype.ext (congrArg (Subtype.val : LinearMap.ker q → _)
          (LinearMap.congr_fun hp ⟨x, hx'⟩))⟩
    have hZ_up : ∀ (d : ℕ) (hd : r - 1 + d < n),
        Module.Projective (Poly K n) (Z ⟨r - 1 + d, hd⟩) := fun d => by
      induction d with
      | zero => exact fun _ => hZr_proj
      | succ d ih =>
        intro hd
        obtain ⟨p, hp⟩ := hsplit (r - 1 + d) hd (ih (Nat.lt_of_succ_lt hd))
        exact Module.Projective.of_split (Z ⟨r - 1 + (d + 1), hd⟩).subtype p hp
    let jPrev : Fin n := ⟨n - 2, by omega⟩
    let jTop : Fin n := ⟨n - 2 + 1, by omega⟩
    have hj_eq : (⟨r - 1 + (n - 2 - (r - 1)), by omega⟩ : Fin n) = jPrev :=
      Fin.ext (show r - 1 + (n - 2 - (r - 1)) = n - 2 by omega)
    obtain ⟨pTop, hpTop_left⟩ := hsplit (n - 2) (by omega)
      (hj_eq ▸ hZ_up (n - 2 - (r - 1)) (by omega))
    have htop_inj : Function.Injective (R.diff jTop) :=
      (Fin.ext (show n - 2 + 1 = n - 1 by omega) : jTop = ⟨n - 1, by omega⟩) ▸
        R.top_injective (by omega)
    let ρ : (Fin (R.rk jTop.castSucc) → Poly K n) →ₗ[Poly K n] (Fin (R.rk jTop.succ) → Poly K n) :=
      (LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm.toLinearMap.comp pTop
    have hρ_left : ∀ x, ρ (R.diff jTop x) = x := fun x =>
      (congrArg (LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm
        (LinearMap.congr_fun hpTop_left ⟨R.diff jTop x, ⟨x, rfl⟩⟩)).trans
        ((LinearEquiv.ofInjective (R.diff jTop) htop_inj).symm_apply_apply x)
    have hR_rk_n : R.rk jTop.succ = 1 := by
      have hval : jTop.succ.val = n := show n - 2 + 1 + 1 = n by omega
      rw [(koszulFreeResolution K n).property jTop.succ, hval, Nat.choose_self]
    let x1 : Fin (R.rk jTop.succ) → Poly K n := fun _ => 1
    refine one_notMem_maxId K n ?_
    let idx0 : Fin (R.rk jTop.succ) := ⟨0, by omega⟩
    rw [show (1 : Poly K n) = x1 idx0 from rfl, ← hρ_left x1, pi_eq_sum_univ' (R.diff jTop x1),
      map_sum, Finset.sum_apply]
    refine Submodule.sum_mem (maxIdeal K n) fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact (maxIdeal K n).mul_mem_right _ (koszulDiff_mem_span MvPolynomial.X _ _)

end HilbertSharpnessPrivate

public section

/-- **Sharpness of Hilbert's Syzygy Theorem:** for the residue field `S ⧸ (X_0, ..., X_{n-1})`,
the Koszul complex yields a length-`n` free resolution with Betti numbers `C(n, k)`,
`finrank K (H_n(K(0))) = 1`, and no projective or free resolution of length `r < n` exists. -/
theorem hilbert_syzygy_sharpness (K : Type u) [Field K] (n : ℕ) :
    let S := MvPolynomial (Fin n) K
    let maxId : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
    (∃ R : FiniteFreeResolution S (S ⧸ maxId) n, ∀ k : Fin (n + 1), R.rk k = n.choose k.val) ∧
    Module.finrank K (homologyMod (koszulComplex (0 : Fin n → K)) n) = 1 ∧
    ∀ r : ℕ, r < n →
      ¬ Nonempty (FiniteProjResolution S (S ⧸ maxId) r) ∧
      ¬ Nonempty (FiniteFreeResolution S (S ⧸ maxId) r) := by
  intro S maxId
  refine ⟨⟨(koszulFreeResolution K n).val, (koszulFreeResolution K n).property⟩, ?_, fun r hr => ?_⟩
  · have hdiff0 : ∀ k : ℕ, koszulDiff (0 : Fin n → K) k = 0 := fun k =>
      LinearMap.ext fun _ => funext fun _ => by
        simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
          mul_zero, zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero]
    have hcyc_top : cyclesSubmod (koszulComplex (0 : Fin n → K)) n = ⊤ := by
      cases n with
      | zero => rfl
      | succ m =>
        change LinearMap.ker (koszulDiff (0 : Fin (m + 1) → K) m) = ⊤
        rw [hdiff0 m, LinearMap.ker_zero]
    have hbd_bot : (boundariesSubmod (koszulComplex (0 : Fin n → K)) n).comap
        (cyclesSubmod (koszulComplex (0 : Fin n → K)) n).subtype = ⊥ :=
      eq_bot_iff.mpr fun _ ⟨g, hg⟩ => (Submodule.mem_bot K).mpr
        (Subtype.ext (hg.symm.trans (LinearMap.congr_fun (hdiff0 n) g)))
    have hcard : Fintype.card (KoszulSimplex n n) = 1 :=
      (koszulComplex_rank_and_homology_zero (0 : Fin n → K) n).left.trans (Nat.choose_self n)
    let e : homologyMod (koszulComplex (0 : Fin n → K)) n ≃ₗ[K] K :=
      (Submodule.quotEquivOfEqBot _ hbd_bot).trans
        (((LinearEquiv.ofEq _ _ hcyc_top).trans Submodule.topEquiv).trans
          ((LinearEquiv.funCongrLeft K K
            ((Fintype.equivFin (KoszulSimplex n n)).trans (finCongr hcard)).symm).trans
            (LinearEquiv.funUnique (Fin 1) K K)))
    rw [e.finrank_eq, Module.finrank_self]
  · have hnoP := not_nonempty_finiteProjResolution_of_lt K hr
    exact ⟨hnoP, fun ⟨R⟩ => hnoP ⟨⟨fun k => Fin (R.rk k) → S, R.aug, R.diff, R.aug_surjective,
      R.exact_zero, R.exact_succ, R.top_injective, R.aug_injective_of_zero⟩⟩⟩

end

end Cslib.Algebra.Homological
