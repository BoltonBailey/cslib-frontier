/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.FockSpace
import CslibFrontier.Foundations.Quantum.TableRegister
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Even Condensate Sampling Upper Bound

This module develops intermediate quasi-even condensate sampling machinery for the
second-quantization compressed-oracle engine (`#18368`, Slice 1), formalizing steps after
Section 8 and Theorem 8.1 of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026]: any quantum state
supported on the `(r, o)`-quasi-even condensate subspace `QEC_{(r, o)}` (with `o ≤ v / 4`)
succeeds in guessing `v` distinct elements of the hidden multiset `S` with exponentially small
probability.

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.IsDistinctSample`: predicate stating that `v`
  guesses are pairwise distinct and all belong to the multiset `s`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.succProjAt`: position-basis success projector
  on `Alg` for a fixed multiset `s`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.succProj`: position-basis success projector
  `Π_succ` on `Alg × Sym (BitString n) ℓ` checking `IsDistinctSample`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.card_support_condensate_le`: support-size
  bound `|supp(s)| ≤ r + 1` for an `r`-condensate `s`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_qec_succProj`: intermediate step
  (after [BostanciHaferkampNirkheZhandry2026], Theorem 8.1) bounding the operator norm of the
  momentum-basis success projector restricted to `QEC_{(r, o)}`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, M. Zhandry, *Separating QMA from QCMA with a Classical
  Oracle*][BostanciHaferkampNirkheZhandry2026], Section 8
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Finset Matrix Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.BitString
open scoped BigOperators Kronecker InnerProductSpace

private theorem normBound_of_hermitian_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hinner : ∀ φ : EuclideanSpace ℂ ι,
      0 ≤ (inner ℂ φ (Q.toEuclideanLin φ)).re ∧
      (inner ℂ φ (Q.toEuclideanLin φ)).re ≤ B * ‖φ‖ ^ 2) :
    NormBound Q B := by
  have heig (i : ι) : |hQ.eigenvalues i| ≤ B := by
    let v : EuclideanSpace ℂ ι := hQ.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i
    have hv_eq : (inner ℂ v (Q.toEuclideanLin v)).re = hQ.eigenvalues i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.re_to_complex, v] using
        (hQ.eigenvalues_eq i).symm
    have hbi := hinner v
    rw [hv_eq, hv1, one_pow, mul_one] at hbi
    rw [abs_of_nonneg hbi.1]
    exact hbi.2
  have hcfc := normBound_cfc_of_abs_le hQ hB (f := id) heig
  rwa [cfc_id ℝ Q hQ.isSelfAdjoint] at hcfc

/-! ### Iterated creation/annihilation tuples and position number products -/

section AnnihilateTuple

variable {X : Type*}

/-- Iterated `v`-boson annihilation operator `a_{α₀} ⋯ a_{α_{v-1}}` mapping `m+v` to `m` bosons. -/
private noncomputable def annihilateTuple [Fintype X] [DecidableEq X] (m : ℕ) :
    (v : ℕ) → (Fin v → X) → Matrix (Sym X m) (Sym X (m + v)) ℂ
  | 0, _ => 1
  | v + 1, α => annihilateTuple m v (Fin.init α) * annihilateOp (m + v) (α (Fin.last v))

/-- Iterated `v`-boson creation operator `a†_{α_{v-1}} ⋯ a†_{α₀} = (annihilateTuple m v α)ᴴ`. -/
private noncomputable def createTuple [Fintype X] [DecidableEq X] (m v : ℕ) (α : Fin v → X) :
    Matrix (Sym X (m + v)) (Sym X m) ℂ :=
  (annihilateTuple m v α)ᴴ

private theorem annihilateTuple_succ [Fintype X] [DecidableEq X] (m v : ℕ) (α : Fin (v + 1) → X) :
    annihilateTuple m (v + 1) α =
      annihilateTuple m v (Fin.init α) * annihilateOp (m + v) (α (Fin.last v)) := rfl

private theorem tupleToSym_succ {v : ℕ} (α : Fin (v + 1) → X) :
    (tupleToSym α : Multiset X) = α (Fin.last v) ::ₘ (tupleToSym (Fin.init α) : Multiset X) := by
  have h := tupleToSym_insertNth (Fin.last v) (α (Fin.last v)) (Fin.init α)
  have heq : (Fin.last v).insertNth (α (Fin.last v)) (Fin.init α) = α := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.insertNth_apply_same (α := fun _ => X) (Fin.last v) _ _
    · rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove (α := fun _ => X),
        Fin.succAbove_last]
      rfl
  rw [heq] at h
  rw [h, Sym.coe_cons]

private theorem annihilateTuple_apply_ne_zero [Fintype X] [DecidableEq X] (m : ℕ) :
    ∀ {v : ℕ} (α : Fin v → X) (s' : Sym X m) (w : Sym X (m + v)),
      annihilateTuple m v α s' w ≠ 0 →
        (w : Multiset X) = (s' : Multiset X) + (tupleToSym α : Multiset X)
  | 0, α, s', w, h => by
    have hsw : s' = w := by
      by_contra hne
      rw [annihilateTuple, Matrix.one_apply_ne hne] at h
      exact h rfl
    subst hsw
    have hnil : (tupleToSym α : Multiset X) = 0 := by
      rw [Sym.eq_nil_of_card_zero (tupleToSym α), Sym.coe_nil]
    rw [hnil, Multiset.add_zero]
  | v + 1, α, s', w, h => by
    rw [annihilateTuple_succ, Matrix.mul_apply] at h
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : annihilateTuple m v (Fin.init α) s' u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : annihilateOp (m + v) (α (Fin.last v)) u w ≠ 0 := right_ne_zero_of_mul hu
    have hw : w = α (Fin.last v) ::ₛ u := by
      by_contra hne
      rw [annihilateOp_apply, ite_eq_right hne] at h2
      exact h2 rfl
    have ih := annihilateTuple_apply_ne_zero m (Fin.init α) s' u h1
    rw [hw, Sym.coe_cons, ih, tupleToSym_succ, Multiset.add_cons]

private theorem sum_mul_annihilateOp_eq [Fintype X] [DecidableEq X] {m : ℕ}
    (f : Sym X m → ℂ) (x : X) (w : Sym X (m + 1)) :
    ∑ u' : Sym X m, f u' * annihilateOp m x u' w =
      if hmem : x ∈ w then
        f (w.erase x hmem) * (Real.sqrt ((fockOcc (w.erase x hmem) x + 1 : ℕ) : ℝ) : ℂ)
      else 0 := by
  by_cases hmem : x ∈ w
  · rw [dite_eq_left hmem]
    set u : Sym X m := w.erase x hmem
    rw [Finset.sum_eq_single u]
    · simp [annihilateOp_apply, u, Sym.cons_erase hmem]
    · intro u' _ hu'
      have hne : w ≠ x ::ₛ u' := fun h => hu' (by
        apply Sym.coe_injective
        rw [Sym.coe_erase, h, Sym.coe_cons, Multiset.erase_cons_head])
      simp [annihilateOp_apply, hne]
    · simp
  · rw [dite_eq_right hmem]
    refine Finset.sum_eq_zero fun u' _ => ?_
    have hne : w ≠ x ::ₛ u' := fun h => hmem (h ▸ Sym.mem_cons_self _ _)
    simp [annihilateOp_apply, hne]

private theorem norm_annihilateTuple_apply_le [Fintype X] [DecidableEq X] (m : ℕ) :
    ∀ {v : ℕ} (α : Fin v → X) (s' : Sym X m) (w : Sym X (m + v)),
      ‖annihilateTuple m v α s' w‖ ≤ ∏ i : Fin v, Real.sqrt (fockOcc w (α i) : ℝ)
  | 0, _, s', w => by
    rw [annihilateTuple, Matrix.one_apply, Fin.prod_univ_zero]
    split_ifs <;> simp
  | v + 1, α, s', w => by
    rw [annihilateTuple_succ, Matrix.mul_apply, Fin.prod_univ_castSucc, sum_mul_annihilateOp_eq]
    by_cases hmem : α (Fin.last v) ∈ w
    · rw [dite_eq_left hmem, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      set u : Sym X (m + v) := w.erase (α (Fin.last v)) hmem
      have hf_last : fockOcc u (α (Fin.last v)) + 1 = fockOcc w (α (Fin.last v)) := by
        have hpos := fockOcc_pos_iff_mem.mpr hmem
        rw [fockOcc_erase hmem]; simp; omega
      have hprod_le :
          ∏ i : Fin v, Real.sqrt (fockOcc u (Fin.init α i) : ℝ) ≤
            ∏ i : Fin v, Real.sqrt (fockOcc w (α i.castSucc) : ℝ) := by
        gcongr with i _
        rw [fockOcc_erase hmem]; exact Nat.sub_le _ _
      rw [hf_last]
      exact mul_le_mul_of_nonneg_right
        ((norm_annihilateTuple_apply_le m (Fin.init α) s' u).trans hprod_le)
        (Real.sqrt_nonneg _)
    · rw [dite_eq_right hmem, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem annihilateTuple_apply_of_injective [Fintype X] [DecidableEq X] (m : ℕ) :
    ∀ {v : ℕ} {z : Fin v → X}, Function.Injective z →
      ∀ (s' : Sym X m) (w : Sym X (m + v)),
        annihilateTuple m v z s' w =
          if (w : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X) then
            (∏ i : Fin v, Real.sqrt (fockOcc w (z i) : ℝ) : ℝ)
          else 0
  | 0, z, _, s', w => by
    rw [annihilateTuple, Matrix.one_apply, Fin.prod_univ_zero]
    have hnil : (tupleToSym z : Multiset X) = 0 := by
      rw [Sym.eq_nil_of_card_zero (tupleToSym z), Sym.coe_nil]
    rw [hnil, Multiset.add_zero]
    by_cases hsw : s' = w
    · subst hsw; simp
    · have hne : (w : Multiset X) ≠ (s' : Multiset X) := fun h => hsw (Sym.coe_injective h).symm
      simp [hsw, hne]
  | v + 1, z, hz, s', w => by
    rw [annihilateTuple_succ, Matrix.mul_apply, sum_mul_annihilateOp_eq]
    have hz_init : Function.Injective (Fin.init z) := fun i j hij =>
      Fin.castSucc_inj.mp (hz hij)
    by_cases hmem : z (Fin.last v) ∈ w
    · rw [dite_eq_left hmem]
      set u : Sym X (m + v) := w.erase (z (Fin.last v)) hmem
      rw [annihilateTuple_apply_of_injective m hz_init s' u]
      have hiff : (u : Multiset X) = (s' : Multiset X) + (tupleToSym (Fin.init z) : Multiset X) ↔
          (w : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X) := by
        rw [tupleToSym_succ, Multiset.add_cons]
        constructor
        · intro hu
          have hw : (w : Multiset X) = z (Fin.last v) ::ₘ (u : Multiset X) := by
            rw [← Sym.coe_cons, Sym.cons_erase hmem]
          rw [hw, hu]
        · intro hw
          have hu : (u : Multiset X) = (w : Multiset X).erase (z (Fin.last v)) := Sym.coe_erase hmem
          rw [hu, hw, Multiset.erase_cons_head]
      by_cases hu : (u : Multiset X) = (s' : Multiset X) + (tupleToSym (Fin.init z) : Multiset X)
      · rw [ite_eq_left hu, ite_eq_left (hiff.mp hu), Fin.prod_univ_castSucc, Complex.ofReal_mul]
        congr 1
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : z (Fin.last v) ≠ Fin.init z i := fun h =>
            (Fin.castSucc_ne_last i) (hz h).symm
          rw [fockOcc_erase hmem, ite_eq_right hne, Nat.sub_zero]; rfl
        · have hpos := fockOcc_pos_iff_mem.mpr hmem
          have hf : fockOcc u (z (Fin.last v)) + 1 = fockOcc w (z (Fin.last v)) := by
            rw [fockOcc_erase hmem]; simp; omega
          rw [hf]
      · rw [ite_eq_right hu, Complex.ofReal_zero, zero_mul,
          ite_eq_right (fun hw => hu (hiff.mpr hw)), Complex.ofReal_zero]
    · rw [dite_eq_right hmem]
      have hnc : ¬((w : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X)) := by
        intro hw
        apply hmem
        rw [← Sym.mem_coe, hw, tupleToSym_succ, Multiset.add_cons]
        exact Multiset.mem_cons_self _ _
      rw [ite_eq_right hnc, Complex.ofReal_zero]

private theorem createTuple_mul_annihilateTuple_of_injective [Fintype X] [DecidableEq X] (m : ℕ)
    {v : ℕ} {z : Fin v → X} (hz : Function.Injective z) :
    createTuple m v z * annihilateTuple m v z =
      diagonal fun s : Sym X (m + v) => ∏ i : Fin v, (fockOcc s (z i) : ℂ) := by
  ext t s
  rw [Matrix.mul_apply, diagonal_apply]
  have hterm (s' : Sym X m) :
      createTuple m v z t s' * annihilateTuple m v z s' s =
        if (t : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X) ∧
           (s : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X) then
          (∏ i : Fin v, (fockOcc s (z i) : ℂ))
        else 0 := by
    rw [createTuple, conjTranspose_apply, annihilateTuple_apply_of_injective m hz s' t,
      annihilateTuple_apply_of_injective m hz s' s]
    by_cases ht : (t : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X)
    · by_cases hs : (s : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X)
      · have hts : t = s := Sym.coe_injective (ht.trans hs.symm)
        subst hts
        rw [ite_eq_left ht, ite_eq_left ⟨ht, ht⟩, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      · simp [ht, hs]
    · simp [ht]
  simp_rw [hterm]
  by_cases hts : t = s
  · subst hts
    rw [ite_eq_left rfl]
    by_cases hall : ∀ i : Fin v, z i ∈ t
    · have hle : (tupleToSym z : Multiset X) ≤ (t : Multiset X) := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : ∃ i : Fin v, z i = x
        · obtain ⟨i, rfl⟩ := hx
          have hc : (tupleToSym z : Multiset X).count (z i) = 1 := by
            have hocc := sum_tuple_eq_sum_fockOcc z (fun a => if a = z i then (1 : ℕ) else 0)
            rw [Finset.sum_eq_single (z i)] at hocc
            · rw [Finset.sum_eq_single i] at hocc
              · simpa [fockOcc] using hocc.symm
              · intro j _ hj; simp [hz.ne hj]
              · simp
            · intro a _ ha; simp [ha]
            · simp
          rw [hc]
          exact fockOcc_pos_iff_mem.mpr (hall i)
        · push Not at hx
          have hc : (tupleToSym z : Multiset X).count x = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem
            simp only [tupleToSym, Sym.coe_mk, Multiset.mem_map] at hmem
            obtain ⟨i, _, hi⟩ := hmem
            exact hx i hi
          rw [hc]; exact Nat.zero_le _
      let s₀ : Sym X m := ⟨(t : Multiset X) - (tupleToSym z : Multiset X), by
        rw [Multiset.card_sub hle, Sym.card_coe, Sym.card_coe]; omega⟩
      have hs₀ : (t : Multiset X) = (s₀ : Multiset X) + (tupleToSym z : Multiset X) :=
        (tsub_add_cancel_of_le hle).symm
      rw [Finset.sum_eq_single s₀]
      · simp [hs₀]
      · intro s' _ hs'
        have hne : (t : Multiset X) ≠ (s' : Multiset X) + (tupleToSym z : Multiset X) := by
          intro h
          apply hs'
          apply Sym.coe_injective
          have h1 : (s' : Multiset X) + (tupleToSym z : Multiset X) =
              (s₀ : Multiset X) + (tupleToSym z : Multiset X) := h.symm.trans hs₀
          exact add_right_cancel h1
        simp [hne]
      · simp
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hzero : ∏ j : Fin v, (fockOcc t (z j) : ℂ) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by rw [fockOcc_eq_zero_iff_notMem.mpr hi, Nat.cast_zero])
      rw [hzero]
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hne : (t : Multiset X) ≠ (s' : Multiset X) + (tupleToSym z : Multiset X) := by
        intro h
        apply hi
        rw [← Sym.mem_coe, h, Multiset.mem_add]
        exact Or.inr (Multiset.mem_map_of_mem z (Finset.mem_val.mpr (mem_univ i)))
      simp [hne]
  · rw [ite_eq_right hts]
    refine Finset.sum_eq_zero fun s' _ => ?_
    have hnc : ¬((t : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X) ∧
        (s : Multiset X) = (s' : Multiset X) + (tupleToSym z : Multiset X)) := fun ⟨h1, h2⟩ =>
      hts (Sym.coe_injective (h1.trans h2.symm))
    simp [hnc]

private theorem fockHadamard_mul_annihilateTuple_mul_fockHadamard (n m : ℕ) :
    ∀ {v : ℕ} (z : Fin v → BitString n),
      fockHadamard n m * annihilateTuple m v z * fockHadamard n (m + v) =
        ∑ β : Fin v → BitString n,
          (∏ i : Fin v, hadamardN n (z i) (β i)) • annihilateTuple m v β
  | 0, _ => by
    rw [annihilateTuple, Matrix.mul_one]
    change fockHadamard n m * fockHadamard n m = _
    rw [fockHadamard_mul_self, Fintype.sum_unique]
    simp [annihilateTuple]
  | v + 1, z => by
    rw [annihilateTuple_succ]
    have hsplit :
        fockHadamard n m * (annihilateTuple m v (Fin.init z) *
          annihilateOp (m + v) (z (Fin.last v))) * fockHadamard n (m + (v + 1)) =
        (fockHadamard n m * annihilateTuple m v (Fin.init z) * fockHadamard n (m + v)) *
          (fockHadamard n (m + v) * annihilateOp (m + v) (z (Fin.last v)) *
            fockHadamard n (m + v + 1)) := by
      calc
        fockHadamard n m * (annihilateTuple m v (Fin.init z) *
          annihilateOp (m + v) (z (Fin.last v))) * fockHadamard n (m + (v + 1))
          = fockHadamard n m * annihilateTuple m v (Fin.init z) *
              (1 : Matrix (Sym (BitString n) (m + v)) (Sym (BitString n) (m + v)) ℂ) *
              annihilateOp (m + v) (z (Fin.last v)) * fockHadamard n (m + v + 1) := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]; rfl
        _ = (fockHadamard n m * annihilateTuple m v (Fin.init z) * fockHadamard n (m + v)) *
              (fockHadamard n (m + v) * annihilateOp (m + v) (z (Fin.last v)) *
                fockHadamard n (m + v + 1)) := by
              rw [← fockHadamard_mul_self n (m + v)]; simp only [Matrix.mul_assoc]
    rw [hsplit, fockHadamard_mul_annihilateTuple_mul_fockHadamard n m (Fin.init z),
      fockHadamard_mul_annihilateOp_mul_fockHadamard, Matrix.sum_mul]
    have hprod :
        ∑ β : Fin v → BitString n,
          ((∏ i : Fin v, hadamardN n (Fin.init z i) (β i)) • annihilateTuple m v β) *
            ∑ y : BitString n, hadamardN n (z (Fin.last v)) y • annihilateOp (m + v) y =
        ∑ p : (Fin v → BitString n) × BitString n,
          ((∏ i : Fin v, hadamardN n (z i.castSucc) (p.1 i)) *
            hadamardN n (z (Fin.last v)) p.2) •
            (annihilateTuple m v p.1 * annihilateOp (m + v) p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
    rw [hprod]
    let e : ((Fin v → BitString n) × BitString n) ≃ (Fin (v + 1) → BitString n) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun β => (Fin.init β, β (Fin.last v))
        left_inv := fun ⟨β, y⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun β => Fin.snoc_init_self β }
    refine Fintype.sum_equiv e _ _ fun ⟨β, y⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, annihilateTuple_succ, Fin.init_snoc, Fin.snoc_last,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc]

private noncomputable def posNumProd (n ℓ v : ℕ) (z : Fin v → BitString n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  fockHadamard n ℓ *
    (diagonal fun s : Sym (BitString n) ℓ => ∏ i : Fin v, (fockOcc s (z i) : ℂ)) *
    fockHadamard n ℓ

private theorem posNumProd_isHermitian (n ℓ v : ℕ) (z : Fin v → BitString n) :
    (posNumProd n ℓ v z).IsHermitian := by
  rw [Matrix.IsHermitian, posNumProd, conjTranspose_mul, conjTranspose_mul,
    (fockHadamard_isHermitian n ℓ).eq, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  congr 1
  funext s
  simp only [Pi.star_apply, star_prod, star_natCast]

private theorem posNumProd_eq_zero_of_lt (n ℓ v : ℕ) {z : Fin v → BitString n}
    (hz : Function.Injective z) (hlt : ℓ < v) : posNumProd n ℓ v z = 0 := by
  have hdiag :
      (diagonal fun s : Sym (BitString n) ℓ => ∏ i : Fin v, (fockOcc s (z i) : ℂ)) = 0 := by
    ext t s
    rw [diagonal_apply, Matrix.zero_apply]
    split_ifs with hts
    · subst hts
      have hex : ∃ i : Fin v, fockOcc t (z i) = 0 := by
        by_contra hall
        push Not at hall
        have hsum_ge : v ≤ ∑ i : Fin v, fockOcc t (z i) := by
          calc v = ∑ _i : Fin v, 1 := by simp
            _ ≤ ∑ i : Fin v, fockOcc t (z i) :=
                Finset.sum_le_sum fun i _ => Nat.pos_of_ne_zero (hall i)
        have hsum_le : ∑ i : Fin v, fockOcc t (z i) ≤ ℓ := by
          calc ∑ i : Fin v, fockOcc t (z i)
              = ∑ x ∈ univ.image z, fockOcc t x := (Finset.sum_image fun _ _ _ _ h => hz h).symm
            _ ≤ ∑ x : BitString n, fockOcc t x := Finset.sum_le_sum_of_subset (subset_univ _)
            _ = ℓ := sum_fockOcc t
        omega
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    · rfl
  rw [posNumProd, hdiag, Matrix.mul_zero, Matrix.zero_mul]

private theorem posNumProd_eq_sum_create_annihilate (n m v : ℕ) {z : Fin v → BitString n}
    (hz : Function.Injective z) :
    posNumProd n (m + v) v z =
      ∑ α : Fin v → BitString n, ∑ β : Fin v → BitString n,
        (∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)) •
          (createTuple m v α * annihilateTuple m v β) := by
  rw [posNumProd, ← createTuple_mul_annihilateTuple_of_injective m hz]
  have hsplit :
      fockHadamard n (m + v) * (createTuple m v z * annihilateTuple m v z) *
        fockHadamard n (m + v) =
      (fockHadamard n (m + v) * createTuple m v z * fockHadamard n m) *
        (fockHadamard n m * annihilateTuple m v z * fockHadamard n (m + v)) := by
    calc
      fockHadamard n (m + v) * (createTuple m v z * annihilateTuple m v z) *
        fockHadamard n (m + v)
        = fockHadamard n (m + v) * createTuple m v z *
            (1 : Matrix (Sym (BitString n) m) (Sym (BitString n) m) ℂ) *
            annihilateTuple m v z * fockHadamard n (m + v) := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← fockHadamard_mul_self n m]; simp only [Matrix.mul_assoc]
  have hcreate :
      fockHadamard n (m + v) * createTuple m v z * fockHadamard n m =
        ∑ α : Fin v → BitString n,
          (∏ i : Fin v, hadamardN n (z i) (α i)) • createTuple m v α := by
    have h := congrArg Matrix.conjTranspose
      (fockHadamard_mul_annihilateTuple_mul_fockHadamard n m z)
    rw [conjTranspose_mul, conjTranspose_mul, (fockHadamard_isHermitian n m).eq,
      (fockHadamard_isHermitian n (m + v)).eq, conjTranspose_sum] at h
    rw [Matrix.mul_assoc, createTuple, h]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjTranspose_smul]
    congr 1
    rw [star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hadamardN_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [hsplit, hcreate, fockHadamard_mul_annihilateTuple_mul_fockHadamard, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.prod_mul_distrib]

end AnnihilateTuple

/-! ### `ℓ₁`-distance and Claim 8.1 (entrywise decay bound) -/

section EntryDecay

private def fockHalfDist {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (u w : Sym X ℓ) : ℕ :=
  ∑ x : X, (fockOcc u x - fockOcc w x)

private theorem fockHalfDist_symm {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ} (u w : Sym X ℓ) :
    fockHalfDist u w = fockHalfDist w u := by
  have h1 : ∀ x : X, (fockOcc u x - fockOcc w x) + fockOcc w x =
      (fockOcc w x - fockOcc u x) + fockOcc u x := fun x => by omega
  have hsum : fockHalfDist u w + ∑ x : X, fockOcc w x =
      fockHalfDist w u + ∑ x : X, fockOcc u x := by
    simp only [fockHalfDist, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => h1 x
  rw [sum_fockOcc, sum_fockOcc] at hsum
  omega

private theorem sum_nonZero_abs_diff_ge_fockHalfDist {n ℓ : ℕ} (u w : Sym (BitString n) ℓ) :
    fockHalfDist u w ≤
      ∑ x ∈ univ.erase (0 : BitString n),
        ((fockOcc u x - fockOcc w x) + (fockOcc w x - fockOcc u x)) := by
  have htot :
      ∑ x : BitString n, ((fockOcc u x - fockOcc w x) + (fockOcc w x - fockOcc u x)) =
        2 * fockHalfDist u w := by
    rw [Finset.sum_add_distrib, two_mul]
    exact congrArg (fockHalfDist u w + ·) (fockHalfDist_symm w u)
  have hsplit := Finset.add_sum_erase univ
    (fun x : BitString n => (fockOcc u x - fockOcc w x) + (fockOcc w x - fockOcc u x))
    (mem_univ (0 : BitString n))
  rw [htot] at hsplit
  have hdiff (a b : Sym (BitString n) ℓ) :
      fockOcc a 0 - fockOcc b 0 ≤
        ∑ x ∈ univ.erase (0 : BitString n), (fockOcc b x - fockOcc a x) := by
    have hle : ∑ x ∈ univ.erase (0 : BitString n), fockOcc b x ≤
        ∑ x ∈ univ.erase (0 : BitString n), fockOcc a x +
          ∑ x ∈ univ.erase (0 : BitString n), (fockOcc b x - fockOcc a x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => by omega
    rw [sum_nonZero_fockOcc, sum_nonZero_fockOcc, nonZeroOcc_eq, nonZeroOcc_eq] at hle
    have hle1 := fockOcc_le a 0
    have hle2 := fockOcc_le b 0
    omega
  have h0_le :
      (fockOcc u 0 - fockOcc w 0) + (fockOcc w 0 - fockOcc u 0) ≤
        ∑ x ∈ univ.erase (0 : BitString n),
          ((fockOcc u x - fockOcc w x) + (fockOcc w x - fockOcc u x)) := by
    have hdiff1 := hdiff u w
    have hdiff2 := hdiff w u
    rw [Finset.sum_add_distrib]
    by_cases hcmp : fockOcc u 0 ≤ fockOcc w 0
    · have : fockOcc u 0 - fockOcc w 0 = 0 := Nat.sub_eq_zero_of_le hcmp
      omega
    · have : fockOcc w 0 - fockOcc u 0 = 0 := Nat.sub_eq_zero_of_le (by omega)
      omega
  omega

/-- For an `r`-condensate `s`, the number of occupied modes `x ∈ s` is at most `r + 1`. -/
theorem card_support_condensate_le {n ℓ r : ℕ} {s : Sym (BitString n) ℓ}
    (hs : IsCondensate n ℓ r s) :
    (univ.filter fun x : BitString n => x ∈ s).card ≤ r + 1 := by
  have hsub : (univ.filter fun x : BitString n => x ∈ s) ⊆
      insert (0 : BitString n) (univ.filter fun x : BitString n => x ≠ 0 ∧ x ∈ s) := by
    intro x hx
    by_cases h0 : x = 0
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ x, h0, (mem_filter.mp hx).2⟩))
  have hnz_le : (univ.filter fun x : BitString n => x ≠ 0 ∧ x ∈ s).card ≤ r := by
    calc (univ.filter fun x : BitString n => x ≠ 0 ∧ x ∈ s).card
        = ∑ _x ∈ univ.filter (fun x : BitString n => x ≠ 0 ∧ x ∈ s), 1 := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => x ≠ 0 ∧ x ∈ s), fockOcc s x :=
          Finset.sum_le_sum fun x hx => fockOcc_pos_iff_mem.mpr (mem_filter.mp hx).2.2
      _ ≤ ∑ x ∈ univ.erase (0 : BitString n), fockOcc s x :=
          Finset.sum_le_sum_of_subset fun x hx =>
            mem_erase.mpr ⟨(mem_filter.mp hx).2.1, mem_univ x⟩
      _ = nonZeroOcc n ℓ s := sum_nonZero_fockOcc n ℓ s
      _ ≤ r := hs
  finset_card

private theorem prod_sqrt_fockOcc_condensate_le {n ℓ v r : ℕ} {s : Sym (BitString n) ℓ}
    (hs : IsCondensate n ℓ r s) (γ : Fin v → BitString n) :
    ∏ i : Fin v, Real.sqrt (fockOcc s (γ i) : ℝ) ≤
      (Real.sqrt (r : ℝ)) ^ (univ.filter fun i : Fin v => γ i ≠ 0).card *
        (Real.sqrt (ℓ : ℝ)) ^ (v - (univ.filter fun i : Fin v => γ i ≠ 0).card) := by
  have hocc_le (x : BitString n) (hx : x ≠ 0) : fockOcc s x ≤ r := by
    calc fockOcc s x
        ≤ ∑ y ∈ univ.erase (0 : BitString n), fockOcc s y :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hx, mem_univ x⟩)
      _ = nonZeroOcc n ℓ s := sum_nonZero_fockOcc n ℓ s
      _ ≤ r := hs
  calc ∏ i : Fin v, Real.sqrt (fockOcc s (γ i) : ℝ)
      ≤ ∏ i : Fin v, if γ i ≠ 0 then Real.sqrt (r : ℝ) else Real.sqrt (ℓ : ℝ) := by
        gcongr with i _
        split_ifs with hne
        · exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hocc_le (γ i) hne))
        · exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (fockOcc_le s (γ i)))
    _ = (Real.sqrt (r : ℝ)) ^ (univ.filter fun i : Fin v => γ i ≠ 0).card *
          (Real.sqrt (ℓ : ℝ)) ^ (v - (univ.filter fun i : Fin v => γ i ≠ 0).card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        congr 2
        have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin v)))
          (fun i : Fin v => γ i ≠ 0)
        rw [card_univ, Fintype.card_fin] at hc; omega

private theorem sqrt_ratio_condensate_prod_le {ℓ v r d kα kβ : ℕ}
    (hrℓ : r ≤ ℓ) (hvℓ : v ≤ ℓ) (hdv : d ≤ v)
    (hdk : d ≤ kα + kβ) (hkα : kα ≤ v) (hkβ : kβ ≤ v) :
    (Real.sqrt (r : ℝ)) ^ kα * (Real.sqrt (ℓ : ℝ)) ^ (v - kα) *
        ((Real.sqrt (r : ℝ)) ^ kβ * (Real.sqrt (ℓ : ℝ)) ^ (v - kβ)) ≤
      (ℓ : ℝ) ^ v * (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · have hr0 : r = 0 := by omega
    have hv0 : v = 0 := by omega
    have hkα0 : kα = 0 := by omega
    have hkβ0 : kβ = 0 := by omega
    have hd0 : d = 0 := by omega
    simp [hr0, hv0, hkα0, hkβ0, hd0]
  · have hposR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hpos
    have hsqrt_le : Real.sqrt (r : ℝ) ≤ Real.sqrt (ℓ : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hrℓ)
    have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hposR
    calc (Real.sqrt (r : ℝ)) ^ kα * (Real.sqrt (ℓ : ℝ)) ^ (v - kα) *
          ((Real.sqrt (r : ℝ)) ^ kβ * (Real.sqrt (ℓ : ℝ)) ^ (v - kβ))
        = (Real.sqrt (r : ℝ)) ^ (kα + kβ) * (Real.sqrt (ℓ : ℝ)) ^ (2 * v - (kα + kβ)) := by
          rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
          congr 2
          omega
      _ = (Real.sqrt (r : ℝ)) ^ d *
            ((Real.sqrt (r : ℝ)) ^ (kα + kβ - d) * (Real.sqrt (ℓ : ℝ)) ^ (2 * v - (kα + kβ))) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdk]
      _ ≤ (Real.sqrt (r : ℝ)) ^ d *
            ((Real.sqrt (ℓ : ℝ)) ^ (kα + kβ - d) * (Real.sqrt (ℓ : ℝ)) ^ (2 * v - (kα + kβ))) := by
          gcongr
      _ = (Real.sqrt (r : ℝ)) ^ d * (Real.sqrt (ℓ : ℝ)) ^ (2 * v - d) := by
          rw [← pow_add]
          congr 2
          omega
      _ = (ℓ : ℝ) ^ v * (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d := by
          rw [Real.sqrt_div (Nat.cast_nonneg r), div_pow, mul_div_assoc',
            eq_div_iff (pow_ne_zero _ hsqrt_pos.ne')]
          have h2v : (ℓ : ℝ) ^ v = (Real.sqrt (ℓ : ℝ)) ^ (2 * v) := by
            rw [pow_mul, Real.sq_sqrt hposR.le]
          rw [h2v, mul_right_comm, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), mul_comm]

private theorem norm_createTuple_mul_annihilateTuple_apply_le {n m v r : ℕ}
    {u w : Sym (BitString n) (m + v)} (hu : IsCondensate n (m + v) r u)
    (hw : IsCondensate n (m + v) r w) (hrℓ : r ≤ m + v)
    (α β : Fin v → BitString n) :
    ‖(createTuple m v α * annihilateTuple m v β) u w‖ ≤
      ((m + v : ℕ) : ℝ) ^ v *
        (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w) ∧
      ((createTuple m v α * annihilateTuple m v β) u w ≠ 0 →
        fockHalfDist u w ≤ v ∧
        (∀ i : Fin v, β i ∈ w) ∧
        (u : Multiset (BitString n)) + (tupleToSym β : Multiset (BitString n)) =
          (w : Multiset (BitString n)) + (tupleToSym α : Multiset (BitString n))) := by
  by_cases hnz : (createTuple m v α * annihilateTuple m v β) u w = 0
  · refine ⟨?_, fun h => (h hnz).elim⟩
    rw [hnz, norm_zero]
    positivity
  · rw [Matrix.mul_apply] at hnz
    obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have h1 : annihilateTuple m v α s' u ≠ 0 := fun h0 => left_ne_zero_of_mul hs'
      (by rw [createTuple, conjTranspose_apply, h0, star_zero])
    have hu_eq := annihilateTuple_apply_ne_zero m α s' u h1
    have hw_eq := annihilateTuple_apply_ne_zero m β s' w (right_ne_zero_of_mul hs')
    have hbal : (u : Multiset (BitString n)) + (tupleToSym β : Multiset (BitString n)) =
        (w : Multiset (BitString n)) + (tupleToSym α : Multiset (BitString n)) := by
      rw [hu_eq, hw_eq]
      abel
    have hsum_single :
        (createTuple m v α * annihilateTuple m v β) u w =
          star (annihilateTuple m v α s' u) * annihilateTuple m v β s' w := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s']
      · rfl
      · intro t' _ ht'
        by_contra hmul
        have ht1 : annihilateTuple m v α t' u ≠ 0 := fun h0 => left_ne_zero_of_mul hmul
          (by rw [createTuple, conjTranspose_apply, h0, star_zero])
        exact ht' (Sym.coe_injective (add_right_cancel
          ((annihilateTuple_apply_ne_zero m α t' u ht1).symm.trans hu_eq)))
      · simp
    have hcnt (x : BitString n) :
        fockOcc u x + fockOcc (tupleToSym β) x = fockOcc w x + fockOcc (tupleToSym α) x := by
      simpa only [Multiset.count_add, fockOcc] using congrArg (Multiset.count x) hbal
    have hd_le_v : fockHalfDist u w ≤ v :=
      (Finset.sum_le_sum fun x _ => by
        have := hcnt x
        omega).trans_eq (sum_fockOcc (tupleToSym α))
    have hβmem : ∀ i : Fin v, β i ∈ w := fun i => by
      rw [← Sym.mem_coe, hw_eq, Multiset.mem_add]
      exact Or.inr (Multiset.mem_map_of_mem β (Finset.mem_val.mpr (mem_univ i)))
    have hnz_cnt : fockHalfDist u w ≤
        (univ.filter fun i : Fin v => α i ≠ 0).card +
          (univ.filter fun i : Fin v => β i ≠ 0).card := by
      have hcard_eq (γ : Fin v → BitString n) :
          (univ.filter fun i : Fin v => γ i ≠ 0).card =
            ∑ x ∈ univ.erase (0 : BitString n), fockOcc (tupleToSym γ) x := by
        have hsum := sum_tuple_eq_sum_fockOcc γ (fun x : BitString n =>
          if x ≠ 0 then (1 : ℕ) else 0)
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, hsum,
          ← Finset.add_sum_erase univ _ (mem_univ (0 : BitString n))]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, smul_zero, zero_add]
        exact Finset.sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
      rw [hcard_eq α, hcard_eq β, ← Finset.sum_add_distrib]
      exact (sum_nonZero_abs_diff_ge_fockHalfDist u w).trans
        (Finset.sum_le_sum fun x _ => by
          have := hcnt x
          omega)
    have hnorm :
        ‖(createTuple m v α * annihilateTuple m v β) u w‖ ≤
          ((m + v : ℕ) : ℝ) ^ v *
            (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w) := by
      rw [hsum_single, norm_mul, norm_star]
      have hmul := mul_le_mul
        ((norm_annihilateTuple_apply_le m α s' u).trans (prod_sqrt_fockOcc_condensate_le hu α))
        ((norm_annihilateTuple_apply_le m β s' w).trans (prod_sqrt_fockOcc_condensate_le hw β))
        (norm_nonneg _) (by positivity)
      exact hmul.trans (sqrt_ratio_condensate_prod_le hrℓ (Nat.le_add_left v m) hd_le_v hnz_cnt
        ((Finset.card_filter_le _ _).trans (by simp))
        ((Finset.card_filter_le _ _).trans (by simp)))
    exact ⟨hnorm, fun _ => ⟨hd_le_v, hβmem, hbal⟩⟩

private theorem card_symFiber_le_factorial {X : Type*} [Fintype X] [DecidableEq X] {v : ℕ}
    (s : Sym X v) : (symFiber s).card ≤ Nat.factorial v := by
  obtain ⟨α, hα⟩ := symFiber_nonempty s
  have hsub : symFiber s ⊆ univ.image fun π : Equiv.Perm (Fin v) => α ∘ π := by
    intro β hβ
    have heq : tupleToSym α = tupleToSym β := (mem_symFiber.mp hα).trans (mem_symFiber.mp hβ).symm
    obtain ⟨π, hπ⟩ := (tupleToSym_eq_iff_exists_perm α β).mp heq
    exact mem_image.mpr ⟨π, mem_univ π, hπ⟩
  calc (symFiber s).card
      ≤ (univ.image fun π : Equiv.Perm (Fin v) => α ∘ π).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Equiv.Perm (Fin v))).card := Finset.card_image_le
    _ = Nat.factorial v := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem posNumProd_apply_eq_zero_of_lt {n ℓ v r : ℕ} {z : Fin v → BitString n}
    (hz : Function.Injective z) {u w : Sym (BitString n) ℓ}
    (hu : IsCondensate n ℓ r u) (hw : IsCondensate n ℓ r w) (hrℓ : r ≤ ℓ)
    (hgt : v < fockHalfDist u w) : posNumProd n ℓ v z u w = 0 := by
  by_cases hlt : ℓ < v
  · rw [posNumProd_eq_zero_of_lt n ℓ v hz hlt, Matrix.zero_apply]
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + v := ⟨ℓ - v, by omega⟩
    rw [posNumProd_eq_sum_create_annihilate n m v hz, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    have h0 : (createTuple m v α * annihilateTuple m v β) u w = 0 := by
      by_contra hne
      have hle := ((norm_createTuple_mul_annihilateTuple_apply_le hu hw hrℓ α β).2 hne).1
      omega
    rw [h0, mul_zero]

private theorem norm_prod_hadamardN_pair (n v : ℕ) (z α β : Fin v → BitString n) :
    ‖∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)‖ = ((2 : ℝ) ^ n)⁻¹ ^ v := by
  rw [norm_prod]
  have h1 (i : Fin v) :
      ‖hadamardN n (z i) (α i)‖ * ‖hadamardN n (z i) (β i)‖ = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [hadamardN_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal,
      mul_one, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp_rw [norm_mul, h1, Finset.prod_const, card_univ, Fintype.card_fin]

private theorem norm_posNumProd_apply_le {n ℓ v r : ℕ} {z : Fin v → BitString n}
    (hz : Function.Injective z) {u w : Sym (BitString n) ℓ}
    (hu : IsCondensate n ℓ r u) (hw : IsCondensate n ℓ r w) (hrℓ : r ≤ ℓ) :
    ‖posNumProd n ℓ v z u w‖ ≤
      (Nat.factorial v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v * ((ℓ : ℝ) / (2 : ℝ) ^ n) ^ v *
        (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ (fockHalfDist u w) := by
  by_cases hlt : ℓ < v
  · rw [posNumProd_eq_zero_of_lt n ℓ v hz hlt, Matrix.zero_apply, norm_zero]
    positivity
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + v := ⟨ℓ - v, by omega⟩
    rw [posNumProd_eq_sum_create_annihilate n m v hz, Matrix.sum_apply]
    let S : Finset (BitString n) := univ.filter fun x : BitString n => x ∈ w
    let goodβ : Finset (Fin v → BitString n) := Fintype.piFinset fun _ : Fin v => S
    have hgoodβ_mem (β : Fin v → BitString n) : β ∈ goodβ ↔ ∀ i : Fin v, β i ∈ w := by
      simp [goodβ, S]
    have hgoodβ_card : goodβ.card ≤ (r + 1) ^ v := by
      rw [Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (card_support_condensate_le hw) v
    have hinner (β : Fin v → BitString n) :
        ‖∑ α : Fin v → BitString n,
            (∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)) •
              (createTuple m v α * annihilateTuple m v β) u w‖ ≤
          if β ∈ goodβ then
            (Nat.factorial v : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ v * ((m + v : ℕ) : ℝ) ^ v *
              (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w)
          else 0 := by
      by_cases hβ : β ∈ goodβ
      · rw [ite_eq_left hβ]
        let goodα : Finset (Fin v → BitString n) :=
          univ.filter fun α => (createTuple m v α * annihilateTuple m v β) u w ≠ 0
        have hgoodα_card : goodα.card ≤ Nat.factorial v := by
          rcases goodα.eq_empty_or_nonempty with hempty | ⟨α₀, hα₀⟩
          · rw [hempty, card_empty]
            exact Nat.zero_le _
          · have hbal₀ := ((norm_createTuple_mul_annihilateTuple_apply_le hu hw hrℓ α₀ β).2
              (mem_filter.mp hα₀).2).2.2
            refine (Finset.card_le_card fun α hα => mem_symFiber.mpr ?_).trans
              (card_symFiber_le_factorial (tupleToSym α₀))
            have hbal := ((norm_createTuple_mul_annihilateTuple_apply_le hu hw hrℓ α β).2
              (mem_filter.mp hα).2).2.2
            exact Sym.coe_injective (add_left_cancel (hbal.symm.trans hbal₀))
        have hsum_eq :
            ∑ α : Fin v → BitString n,
              (∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)) •
                (createTuple m v α * annihilateTuple m v β) u w =
            ∑ α ∈ goodα,
              (∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)) •
                (createTuple m v α * annihilateTuple m v β) u w := by
          refine (Finset.sum_subset (subset_univ _) fun α _ hα => ?_).symm
          have h0 : (createTuple m v α * annihilateTuple m v β) u w = 0 :=
            by_contra fun hne => hα (mem_filter.mpr ⟨mem_univ α, hne⟩)
          simp [h0]
        rw [hsum_eq]
        calc ‖∑ α ∈ goodα, _‖
            ≤ ∑ α ∈ goodα, ‖(∏ i : Fin v, hadamardN n (z i) (α i) * hadamardN n (z i) (β i)) •
                (createTuple m v α * annihilateTuple m v β) u w‖ := norm_sum_le _ _
          _ ≤ (goodα.card : ℝ) * (((2 : ℝ) ^ n)⁻¹ ^ v * (((m + v : ℕ) : ℝ) ^ v *
                (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w))) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun α _ => ?_
              rw [norm_smul, norm_prod_hadamardN_pair]
              exact mul_le_mul_of_nonneg_left
                (norm_createTuple_mul_annihilateTuple_apply_le hu hw hrℓ α β).1 (by positivity)
          _ ≤ (Nat.factorial v : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ v * ((m + v : ℕ) : ℝ) ^ v *
                (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w) := by
              have hle : (goodα.card : ℝ) ≤ (Nat.factorial v : ℝ) := Nat.cast_le.mpr hgoodα_card
              have hnn : 0 ≤ ((2 : ℝ) ^ n)⁻¹ ^ v * (((m + v : ℕ) : ℝ) ^ v *
                (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w)) := by positivity
              nlinarith
      · rw [ite_eq_right hβ]
        have hzero : ∀ α : Fin v → BitString n,
            (createTuple m v α * annihilateTuple m v β) u w = 0 := fun α =>
          by_contra fun hne => hβ ((hgoodβ_mem β).mpr
            ((norm_createTuple_mul_annihilateTuple_apply_le hu hw hrℓ α β).2 hne).2.1)
        simp [hzero]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_comm]
    calc ‖∑ β : Fin v → BitString n, _‖
        ≤ ∑ β : Fin v → BitString n, if β ∈ goodβ then
            (Nat.factorial v : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ v * ((m + v : ℕ) : ℝ) ^ v *
              (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w)
          else 0 := (norm_sum_le univ _).trans (Finset.sum_le_sum fun β _ => hinner β)
      _ = (goodβ.card : ℝ) * ((Nat.factorial v : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ v *
            ((m + v : ℕ) : ℝ) ^ v *
            (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.factorial v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
            (((m + v : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ v *
            (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w) := by
          have hle := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hgoodβ_card : (goodβ.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ v)
            (show 0 ≤ (Nat.factorial v : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ v * ((m + v : ℕ) : ℝ) ^ v *
              (Real.sqrt ((r : ℝ) / ((m + v : ℕ) : ℝ))) ^ (fockHalfDist u w) by positivity)
          refine hle.trans_eq ?_
          rw [div_pow, inv_pow]
          ring

end EntryDecay

/-! ### Claim 8.2 (combinatorial QEC counting bound) -/

section QECCounting

private theorem card_supported_sum_eq_le {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (M d : ℕ) (hdM : d ≤ M) :
    (univ.filter fun f : X → Fin (M + 1) =>
      (∀ x, 0 < (f x).val → x ∈ S) ∧ ∑ x : X, (f x).val = d).card ≤
      S.card ^ d := by
  let hist : (Fin d → S) → (X → Fin (M + 1)) := fun g x =>
    ⟨(univ.filter fun i : Fin d => (g i).val = x).card,
      Nat.lt_succ_of_le (((Finset.card_filter_le _ _).trans_eq (by simp)).trans hdM)⟩
  have hsub :
      (univ.filter fun f : X → Fin (M + 1) =>
        (∀ x, 0 < (f x).val → x ∈ S) ∧ ∑ x : X, (f x).val = d) ⊆ univ.image hist := by
    intro f hf
    obtain ⟨_, hsupp, hsum⟩ := mem_filter.mp hf
    let m : Multiset X := ∑ x : X, Multiset.replicate (f x).val x
    have hm_card : m.card = d := by
      simp only [m, Multiset.card_sum, Multiset.card_replicate, hsum]
    have hm_count (x : X) : m.count x = (f x).val := by
      simp only [m, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    obtain ⟨g, hg⟩ := symFiber_nonempty (⟨m, hm_card⟩ : Sym X d)
    have hts : (tupleToSym g : Multiset X) = m := congrArg Subtype.val (mem_symFiber.mp hg)
    have hg_mem (i : Fin d) : g i ∈ S := by
      apply hsupp (g i)
      rw [← hm_count (g i), Multiset.count_pos, ← hts]
      exact Multiset.mem_map_of_mem g (Finset.mem_val.mpr (mem_univ i))
    refine mem_image.mpr ⟨fun i => ⟨g i, hg_mem i⟩, mem_univ _, funext fun x => Fin.ext ?_⟩
    have hc := congrArg (Multiset.count x) hts
    rw [hm_count x] at hc
    have hocc : (tupleToSym g : Multiset X).count x =
        (univ.filter fun i : Fin d => g i = x).card := by
      have h1 := sum_tuple_eq_sum_fockOcc g (fun a => if a = x then (1 : ℕ) else 0)
      rw [Finset.sum_eq_single x] at h1
      · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simpa [fockOcc] using h1.symm
      · intro y _ hy; simp [hy]
      · simp
    simpa only [hist] using hocc.symm.trans hc
  calc (univ.filter fun f : X → Fin (M + 1) =>
          (∀ x, 0 < (f x).val → x ∈ S) ∧ ∑ x : X, (f x).val = d).card
      ≤ (univ.image hist).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin d → S)).card := Finset.card_image_le
    _ = S.card ^ d := by rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private theorem card_odd_diff_le_two_mul {n ℓ o : ℕ} {u w : Sym (BitString n) ℓ}
    (hu : IsQuasiEven n ℓ o u) (hw : IsQuasiEven n ℓ o w) :
    (univ.filter fun x : BitString n => Odd (fockOcc u x + fockOcc w x)).card ≤ 2 * o := by
  let A := univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc u x)
  let B := univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc w x)
  let D := univ.filter fun x : BitString n => x ≠ 0 ∧ Odd (fockOcc u x + fockOcc w x)
  have hD_eq : D = (A \ B) ∪ (B \ A) := by
    ext x
    simp only [D, A, B, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, true_and, Nat.odd_iff]
      omega
  have hD_card : D.card + 2 * (A ∩ B).card = A.card + B.card := by
    finset_card [hD_eq]
  have htot_even :
      Even (univ.filter fun x : BitString n => Odd (fockOcc u x + fockOcc w x)).card := by
    have hsum_even : Even (∑ x : BitString n, (fockOcc u x + fockOcc w x)) := by
      rw [Finset.sum_add_distrib, sum_fockOcc, sum_fockOcc]
      exact ⟨ℓ, rfl⟩
    have hmod : (∑ x : BitString n, (fockOcc u x + fockOcc w x)) % 2 =
        (univ.filter fun x : BitString n => Odd (fockOcc u x + fockOcc w x)).card % 2 := by
      rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Odd (fockOcc u x + fockOcc w x)
      · rw [ite_eq_left h, Nat.odd_iff.mp h]
      · rw [ite_eq_right h, Nat.even_iff.mp (Nat.not_odd_iff_even.mp h), Nat.zero_mod]
    rw [Nat.even_iff] at hsum_even ⊢
    omega
  have hA_le : A.card ≤ o := hu
  have hB_le : B.card ≤ o := hw
  by_cases h0 : Odd (fockOcc u 0 + fockOcc w 0)
  · have hsplit :
        (univ.filter fun x : BitString n => Odd (fockOcc u x + fockOcc w x)) = insert 0 D := by
      ext x
      simp only [D, mem_filter, mem_univ, true_and, mem_insert]
      by_cases hx : x = 0
      · subst hx; simp [h0]
      · simp [hx]
    rw [hsplit, Finset.card_insert_of_notMem (by simp [D])] at htot_even ⊢
    have hD_odd : D.card % 2 = 1 := by rw [Nat.even_iff] at htot_even; omega
    have hAB_odd : (A.card + B.card) % 2 = 1 := by omega
    omega
  · have hsplit :
        (univ.filter fun x : BitString n => Odd (fockOcc u x + fockOcc w x)) = D := by
      ext x
      simp only [D, mem_filter, mem_univ, true_and]
      by_cases hx : x = 0
      · subst hx; simp [h0]
      · simp [hx]
    rw [hsplit]; omega

private theorem card_pair_sum_eq_le (n o d k : ℕ) (hko : k ≤ 2 * o) (hkd : k ≤ d) :
    ((univ.filter fun a : BitString n → Fin (d + 1) => ∑ x, (a x).val = (d - k) / 2) ×ˢ
      (univ.filter fun b : BitString n → Fin (d + 1) => ∑ x, (b x).val = k)).card ≤
      (2 ^ n) ^ (d / 2 + o) := by
  have hcard_univ : (univ : Finset (BitString n)).card = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h1 := card_supported_sum_eq_le (univ : Finset (BitString n)) d ((d - k) / 2) (by omega)
  have h2 := card_supported_sum_eq_le (univ : Finset (BitString n)) d k hkd
  simp only [hcard_univ, mem_univ, implies_true, true_and] at h1 h2
  rw [Finset.card_product]
  exact (Nat.mul_le_mul h1 h2).trans ((pow_add (2 ^ n) ((d - k) / 2) k).symm.trans_le
    (Nat.pow_le_pow_right (Nat.two_pow_pos n) (by omega)))

private theorem card_qec_halfDist_le {n ℓ r o : ℕ} {u : Sym (BitString n) ℓ}
    (hu : IsQEC n ℓ r o u) (d : ℕ) :
    (univ.filter fun w : Sym (BitString n) ℓ => IsQEC n ℓ r o w ∧ fockHalfDist u w = d).card ≤
      (2 * o + 1) * (2 ^ n) ^ (d / 2 + o) * (r + 1) ^ d := by
  let suppU : Finset (BitString n) := univ.filter fun x => x ∈ u
  have hsuppU_le : suppU.card ≤ r + 1 := card_support_condensate_le hu.1
  let Kset : Finset ℕ := (Finset.range (2 * o + 1)).filter fun k => k ≤ d ∧ (d - k) % 2 = 0
  let Pset (k : ℕ) : Finset ((BitString n → Fin (d + 1)) × (BitString n → Fin (d + 1))) :=
    (univ.filter fun a : BitString n → Fin (d + 1) => ∑ x, (a x).val = (d - k) / 2) ×ˢ
      (univ.filter fun b : BitString n → Fin (d + 1) => ∑ x, (b x).val = k)
  let Qset : Finset (BitString n → Fin (d + 1)) :=
    univ.filter fun q : BitString n → Fin (d + 1) =>
      (∀ x, 0 < (q x).val → x ∈ suppU) ∧ ∑ x, (q x).val = d
  let Target := (Kset.biUnion fun k => (Pset k).image fun ab => (k, ab)) ×ˢ Qset
  have hinj :
      (univ.filter fun w : Sym (BitString n) ℓ => IsQEC n ℓ r o w ∧ fockHalfDist u w = d).card ≤
        Target.card := by
    let cap (m : ℕ) : Fin (d + 1) :=
      if h : m ≤ d then ⟨m, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.succ_pos d⟩
    let encode : Sym (BitString n) ℓ →
        (ℕ × ((BitString n → Fin (d + 1)) × (BitString n → Fin (d + 1)))) ×
          (BitString n → Fin (d + 1)) :=
      fun w =>
        let p : BitString n → ℕ := fun x => fockOcc w x - fockOcc u x
        let q : BitString n → ℕ := fun x => fockOcc u x - fockOcc w x
        ((∑ x, p x % 2, (fun x => cap (p x / 2), fun x => cap (p x % 2))), fun x => cap (q x))
    have hle_d (f : BitString n → ℕ) (hf : ∑ y, f y = d) (x : BitString n) : f x ≤ d :=
      (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_eq hf
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro w hw
      obtain ⟨_, hw_qec, hdist⟩ := mem_filter.mp hw
      set p : BitString n → ℕ := fun x => fockOcc w x - fockOcc u x
      set k : ℕ := ∑ x : BitString n, p x % 2
      have hp_sum : ∑ x, p x = d := (fockHalfDist_symm w u).trans hdist
      have hk_le : k ≤ 2 * o := by
        refine (Finset.sum_le_sum fun x _ => ?_ : k ≤
            ∑ x : BitString n, if Odd (fockOcc u x + fockOcc w x) then 1 else 0).trans ?_
        · by_cases hpx : p x % 2 = 1
          · have hodd : Odd (fockOcc u x + fockOcc w x) := by
              rw [Nat.odd_iff]
              simp only [p] at hpx
              omega
            simp [hodd, hpx]
          · rw [show p x % 2 = 0 by omega]
            exact Nat.zero_le _
        · rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          exact card_odd_diff_le_two_mul hu.2 hw_qec.2
      have h2 : 2 * (∑ x, p x / 2) + k = d := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hp_sum]
        exact Finset.sum_congr rfl fun x _ => Nat.div_add_mod (p x) 2
      have hdiv_sum : ∑ x, p x / 2 = (d - k) / 2 := by omega
      have hpx (x : BitString n) : p x ≤ d := hle_d p hp_sum x
      have hqd (x : BitString n) : fockOcc u x - fockOcc w x ≤ d := hle_d _ hdist x
      refine mem_product.mpr ⟨mem_biUnion.mpr ⟨k,
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩,
        mem_image.mpr ⟨(fun x => cap (p x / 2), fun x => cap (p x % 2)),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, rfl⟩⟩,
        mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · simpa only [cap, dite_eq_left ((Nat.div_le_self _ 2).trans (hpx _))] using hdiv_sum
      · simp only [cap, dite_eq_left ((Nat.mod_le _ 2).trans (hpx _))]
        rfl
      · intro x hqx
        simp only [encode, cap, dite_eq_left (hqd x)] at hqx
        exact mem_filter.mpr ⟨mem_univ x, fockOcc_pos_iff_mem.mp (by omega)⟩
      · simp only [encode, cap, dite_eq_left (hqd _)]
        exact hdist
    · intro w₁ hw₁ w₂ hw₂ heq
      have hp1 := hle_d _ ((fockHalfDist_symm w₁ u).trans (mem_filter.mp hw₁).2.2)
      have hp2 := hle_d _ ((fockHalfDist_symm w₂ u).trans (mem_filter.mp hw₂).2.2)
      apply Sym.coe_injective
      rw [Multiset.ext]
      intro x
      change fockOcc w₁ x = fockOcc w₂ x
      have hdv := congrArg (fun z => (z.1.2.1 x).val) heq
      have hmd := congrArg (fun z => (z.1.2.2 x).val) heq
      have hq := congrArg (fun z => (z.2 x).val) heq
      simp only [encode, cap, dite_eq_left ((Nat.div_le_self _ 2).trans (hp1 x)),
        dite_eq_left ((Nat.div_le_self _ 2).trans (hp2 x)),
        dite_eq_left ((Nat.mod_le _ 2).trans (hp1 x)),
        dite_eq_left ((Nat.mod_le _ 2).trans (hp2 x)),
        dite_eq_left (hle_d _ (mem_filter.mp hw₁).2.2 x),
        dite_eq_left (hle_d _ (mem_filter.mp hw₂).2.2 x)] at hdv hmd hq
      have := Nat.div_add_mod (fockOcc w₁ x - fockOcc u x) 2
      have := Nat.div_add_mod (fockOcc w₂ x - fockOcc u x) 2
      omega
  have hQcard : Qset.card ≤ (r + 1) ^ d :=
    (card_supported_sum_eq_le suppU d d le_rfl).trans (Nat.pow_le_pow_left hsuppU_le d)
  refine hinj.trans (by
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ hQcard
    calc (Kset.biUnion fun k => (Pset k).image fun ab => (k, ab)).card
        ≤ ∑ k ∈ Kset, ((Pset k).image fun ab => (k, ab)).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Kset, (2 ^ n) ^ (d / 2 + o) := Finset.sum_le_sum fun k hk => by
          have ⟨hkr, hkd, _⟩ := mem_filter.mp hk
          exact Finset.card_image_le.trans
            (card_pair_sum_eq_le n o d k (by rw [mem_range] at hkr; omega) hkd)
      _ ≤ (2 * o + 1) * (2 ^ n) ^ (d / 2 + o) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))

end QECCounting

/-! ### Lemma 8.1 and Theorem 8.1 (QEC operator norm and sampling bounds) -/

section MainQECBound

private theorem geom_sum_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) (v : ℕ) :
    ∑ d ∈ Finset.range (v + 1), q ^ d ≤ 2 * q ^ v := by
  have hmul : (q - 1) * ∑ d ∈ Finset.range (v + 1), q ^ d = q ^ (v + 1) - 1 := by
    rw [mul_comm, geom_sum_mul]
  have h1 : (q - 1) * ∑ d ∈ Finset.range (v + 1), q ^ d ≤ q * q ^ v := by
    rw [hmul, pow_succ']; linarith
  have h2 : q * q ^ v ≤ (q - 1) * (2 * q ^ v) := by
    nlinarith [pow_nonneg (show 0 ≤ q by linarith) v]
  nlinarith

private theorem qec_row_sum_collapse {n ℓ v r o : ℕ} (hr : 1 ≤ r) (hrℓ : r ≤ ℓ)
    (hv : 1 ≤ v) (ho : 4 * o ≤ v) :
    let N : ℝ := (2 : ℝ) ^ n
    let q : ℝ := ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) * N / (ℓ : ℝ))
    ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
        ((ℓ : ℝ) / N) ^ v * N ^ o) * (2 * q ^ v) ≤
      2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
        Real.sqrt (Real.sqrt N)) ^ v := by
  intro N q
  have hNpos : 0 < N := by positivity
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_le : (Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) ≤ (2 * (v : ℝ)) ^ v := by
    have hnat : Nat.factorial v * (2 * o + 1) ≤ (2 * v) ^ v := by
      have h1 : Nat.factorial v ≤ v ^ v := Nat.factorial_le_pow v
      have h2 : 2 * o + 1 ≤ 2 ^ v := (show 2 * o + 1 ≤ v + 1 by omega).trans Nat.lt_two_pow_self
      calc Nat.factorial v * (2 * o + 1)
          ≤ v ^ v * 2 ^ v := Nat.mul_le_mul h1 h2
        _ = (2 * v) ^ v := by rw [← mul_pow, mul_comm]
    exact_mod_cast hnat
  have hr_le : ((r + 1 : ℕ) : ℝ) ^ v * (((r + 1 : ℕ) : ℝ) ^ v * (Real.sqrt (r : ℝ)) ^ v) ≤
      (((r + 1 : ℕ) : ℝ) ^ 3) ^ v := by
    have hsr : Real.sqrt (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      cast_nlinarith
    calc ((r + 1 : ℕ) : ℝ) ^ v * (((r + 1 : ℕ) : ℝ) ^ v * (Real.sqrt (r : ℝ)) ^ v)
        ≤ ((r + 1 : ℕ) : ℝ) ^ v * (((r + 1 : ℕ) : ℝ) ^ v * ((r + 1 : ℕ) : ℝ) ^ v) := by gcongr
      _ = (((r + 1 : ℕ) : ℝ) ^ 3) ^ v := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hN_pow : N ^ o * (Real.sqrt N) ^ v / N ^ v ≤ (Real.sqrt (Real.sqrt N))⁻¹ ^ v := by
    have hN2 : (Real.sqrt (Real.sqrt N)) ^ 2 = Real.sqrt N :=
      Real.sq_sqrt (Real.sqrt_nonneg N)
    have hN4 : (Real.sqrt (Real.sqrt N)) ^ 4 = N := by
      calc (Real.sqrt (Real.sqrt N)) ^ 4 = ((Real.sqrt (Real.sqrt N)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt N) ^ 2 := by rw [hN2]
        _ = N := Real.sq_sqrt hNpos.le
    have hbase1 : 1 ≤ Real.sqrt (Real.sqrt N) := by
      rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg N), one_pow,
        Real.le_sqrt (by norm_num) hNpos.le, one_pow]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
      exact h2
    have hden : 0 < N ^ v := by positivity
    have hden' : 0 < (Real.sqrt (Real.sqrt N)) ^ v := by positivity
    rw [inv_pow, div_le_iff₀ hden, mul_comm _ (N ^ v), ← div_eq_mul_inv, le_div_iff₀ hden']
    calc N ^ o * (Real.sqrt N) ^ v * (Real.sqrt (Real.sqrt N)) ^ v
        = (Real.sqrt (Real.sqrt N)) ^ (4 * o) * (Real.sqrt (Real.sqrt N)) ^ (2 * v) *
            (Real.sqrt (Real.sqrt N)) ^ v := by rw [pow_mul, hN4, pow_mul, hN2]
      _ = (Real.sqrt (Real.sqrt N)) ^ (4 * o + 2 * v + v) := by rw [← pow_add, ← pow_add]
      _ ≤ (Real.sqrt (Real.sqrt N)) ^ (4 * v) := pow_le_pow_right₀ hbase1 (by omega)
      _ = N ^ v := by rw [pow_mul, hN4]
  have hq_exp : q ^ v = ((r + 1 : ℕ) : ℝ) ^ v * (Real.sqrt (r : ℝ)) ^ v *
      (Real.sqrt N) ^ v / (Real.sqrt (ℓ : ℝ)) ^ v := by
    have hsq : Real.sqrt ((r : ℝ) * N / (ℓ : ℝ)) =
        Real.sqrt (r : ℝ) * Real.sqrt N / Real.sqrt (ℓ : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg r)]
    rw [show q = ((r + 1 : ℕ) : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt N / Real.sqrt (ℓ : ℝ))
      by simp only [q, hsq]]
    rw [mul_pow, div_pow, mul_pow, mul_div_assoc', mul_assoc]
  have hℓ_simp : (ℓ : ℝ) ^ v = (Real.sqrt (ℓ : ℝ)) ^ v * (Real.sqrt (ℓ : ℝ)) ^ v := by
    rw [← mul_pow, Real.mul_self_sqrt hℓpos.le]
  have hLHS_eq :
      ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
        ((ℓ : ℝ) / N) ^ v * N ^ o) * (2 * q ^ v) =
      2 * ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ)) *
        (((r + 1 : ℕ) : ℝ) ^ v * (((r + 1 : ℕ) : ℝ) ^ v * (Real.sqrt (r : ℝ)) ^ v)) *
        (Real.sqrt (ℓ : ℝ)) ^ v * (N ^ o * (Real.sqrt N) ^ v / N ^ v) := by
    rw [hq_exp, div_pow]
    have hne1 : (Real.sqrt (ℓ : ℝ)) ^ v ≠ 0 := pow_ne_zero v (Real.sqrt_pos.mpr hℓpos).ne'
    have hne2 : N ^ v ≠ 0 := pow_ne_zero v hNpos.ne'
    field_simp [hne1, hne2]
    rw [hℓ_simp]
    ring
  have hRHS_eq :
      2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
        Real.sqrt (Real.sqrt N)) ^ v =
      2 * (2 * (v : ℝ)) ^ v * (((r + 1 : ℕ) : ℝ) ^ 3) ^ v *
        (Real.sqrt (ℓ : ℝ)) ^ v * (Real.sqrt (Real.sqrt N))⁻¹ ^ v := by
    simp only [div_eq_mul_inv, mul_pow]; ring
  rw [hLHS_eq, hRHS_eq]
  gcongr

/-- Quasi-even condensate projectors `QEC_{(r, o)}` are Hermitian. -/
theorem qecProj_isHermitian (n ℓ r o : ℕ) : (qecProj n ℓ r o).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [qecProj, diagonal_conjTranspose]
  congr 1; funext s; simp only [Pi.star_apply]; split_ifs <;> simp

private theorem sum_norm_posNumProd_qec_fiber_le {n ℓ v r o : ℕ} {z : Fin v → BitString n}
    (hz : Function.Injective z) (hrℓ : r ≤ ℓ) {u : Sym (BitString n) ℓ}
    (hu : IsQEC n ℓ r o u) (d : ℕ) :
    ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
        ‖posNumProd n ℓ v z u w‖ ≤
      ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
        ((ℓ : ℝ) / (2 : ℝ) ^ n) ^ v * ((2 : ℝ) ^ n) ^ o) *
        (((r + 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) * (2 : ℝ) ^ n / (ℓ : ℝ))) ^ d := by
  set N : ℝ := (2 : ℝ) ^ n
  have hNpos : 0 < N := by positivity
  set q : ℝ := ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) * N / (ℓ : ℝ))
  have hN_half : N ^ (d / 2) ≤ (Real.sqrt N) ^ d := by
    rw [show N ^ (d / 2) = (Real.sqrt N) ^ (2 * (d / 2)) by rw [pow_mul, Real.sq_sqrt hNpos.le]]
    have hsqrt1 : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) hNpos.le, one_pow]
      simp only [N]
      exact_mod_cast Nat.one_le_two_pow (n := n)
    exact pow_le_pow_right₀ hsqrt1 (Nat.mul_div_le d 2)
  have hq_eq : q ^ d = ((r + 1 : ℕ) : ℝ) ^ d * (Real.sqrt N) ^ d *
      (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d := by
    have hsq : Real.sqrt ((r : ℝ) * N / (ℓ : ℝ)) =
        Real.sqrt N * Real.sqrt ((r : ℝ) / (ℓ : ℝ)) := by
      rw [← Real.sqrt_mul hNpos.le]; congr 1; ring
    rw [show q = ((r + 1 : ℕ) : ℝ) * (Real.sqrt N * Real.sqrt ((r : ℝ) / (ℓ : ℝ))) by
      simp only [q, hsq], mul_pow, mul_pow]; ring
  calc ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
          ‖posNumProd n ℓ v z u w‖
      ≤ (((2 * o + 1) * (2 ^ n) ^ (d / 2 + o) * (r + 1) ^ d : ℕ) : ℝ) *
          ((Nat.factorial v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v * ((ℓ : ℝ) / N) ^ v *
            (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d) := by
        have hle_sum :
            ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
              ‖posNumProd n ℓ v z u w‖ ≤
            ∑ _w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
              ((Nat.factorial v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v * ((ℓ : ℝ) / N) ^ v *
                (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d) :=
          Finset.sum_le_sum fun w hw => by
            have ⟨hwq, hd⟩ := (mem_filter.mp hw).2
            rw [← hd]
            exact norm_posNumProd_apply_le hz hu.1 hwq.1 hrℓ
        refine hle_sum.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_qec_halfDist_le hu d))
          (by positivity)
    _ ≤ ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
          ((ℓ : ℝ) / N) ^ v * N ^ o) * q ^ d := by
        have hcast :
            (((2 * o + 1) * (2 ^ n) ^ (d / 2 + o) * (r + 1) ^ d : ℕ) : ℝ) =
              ((2 * o + 1 : ℕ) : ℝ) * (N ^ (d / 2) * N ^ o) * ((r + 1 : ℕ) : ℝ) ^ d := by
          simp only [N]; push_cast [pow_add]; ring
        rw [hcast, hq_eq]
        have hle' := mul_le_mul_of_nonneg_left hN_half
          (show 0 ≤ ((2 * o + 1 : ℕ) : ℝ) * N ^ o * ((r + 1 : ℕ) : ℝ) ^ d *
            ((Nat.factorial v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v * ((ℓ : ℝ) / N) ^ v *
            (Real.sqrt ((r : ℝ) / (ℓ : ℝ))) ^ d) by positivity)
        linarith

private theorem normBound_qec_posNumProd {n ℓ v r o : ℕ} {z : Fin v → BitString n}
    (hz : Function.Injective z) (hr : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓN : 4 * ℓ ≤ 2 ^ n)
    (hv : 1 ≤ v) (ho : 4 * o ≤ v) :
    NormBound (qecProj n ℓ r o * posNumProd n ℓ v z * qecProj n ℓ r o)
      (2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
        Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v) := by
  set M := qecProj n ℓ r o * posNumProd n ℓ v z * qecProj n ℓ r o
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, conjTranspose_mul, (posNumProd_isHermitian n ℓ v z).eq,
      (qecProj_isHermitian n ℓ r o).eq, Matrix.mul_assoc]
  set N : ℝ := (2 : ℝ) ^ n
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  refine normBound_of_hermitian_rowSum_le hH (by positivity) fun u => ?_
  by_cases hu : IsQEC n ℓ r o u
  · have hM_entry (w : Sym (BitString n) ℓ) :
        ‖M u w‖ = if IsQEC n ℓ r o w then ‖posNumProd n ℓ v z u w‖ else 0 := by
      simp only [M, qecProj, diagonal_mul, mul_diagonal, hu, ↓reduceIte, one_mul]
      split_ifs <;> simp
    simp_rw [hM_entry]
    have hfilt :
        ∑ w : Sym (BitString n) ℓ, (if IsQEC n ℓ r o w then ‖posNumProd n ℓ v z u w‖ else 0) =
          ∑ d ∈ Finset.range (v + 1),
            ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
              ‖posNumProd n ℓ v z u w‖ := by
      rw [← Finset.sum_filter]
      have hpart :
          ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w), ‖posNumProd n ℓ v z u w‖ =
          ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w ≤ v),
              ‖posNumProd n ℓ v z u w‖ :=
        (Finset.sum_subset (fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.1⟩)
          fun w hw hnot => by
            have hwq := (mem_filter.mp hw).2
            have hgt : v < fockHalfDist u w :=
              by_contra fun hle => hnot (mem_filter.mpr ⟨mem_univ w, hwq, Nat.le_of_not_lt hle⟩)
            rw [posNumProd_apply_eq_zero_of_lt hz hu.1 hwq.1 hrℓ hgt, norm_zero]).symm
      rw [hpart, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (v + 1)) (g := fockHalfDist u)
        (fun w hw => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2.2))]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr ?_ fun _ _ => rfl
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2 ▸ Nat.lt_succ_iff.mp (mem_range.mp hd)⟩, h.2⟩⟩
    rw [hfilt]
    set q : ℝ := ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) * N / (ℓ : ℝ))
    have hq_ge : 2 ≤ q := by
      have hN4 : (4 : ℝ) * (ℓ : ℝ) ≤ N := by
        simp only [N]
        exact_mod_cast hℓN
      have h2 : (1 : ℝ) ≤ Real.sqrt ((r : ℝ) * N / (ℓ : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ hℓpos]
        cast_nlinarith [hr, hN4]
      dsimp only [q]
      cast_nlinarith [hr, h2]
    calc ∑ d ∈ Finset.range (v + 1),
            ∑ w ∈ univ.filter (fun w => IsQEC n ℓ r o w ∧ fockHalfDist u w = d),
              ‖posNumProd n ℓ v z u w‖
        ≤ ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
            ((ℓ : ℝ) / N) ^ v * N ^ o) * ∑ d ∈ Finset.range (v + 1), q ^ d := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun d _ => sum_norm_posNumProd_qec_fiber_le hz hrℓ hu d
      _ ≤ ((Nat.factorial v : ℝ) * ((2 * o + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ v *
            ((ℓ : ℝ) / N) ^ v * N ^ o) * (2 * q ^ v) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_two_mul_pow hq_ge v) (by positivity)
      _ ≤ _ := qec_row_sum_collapse hr hrℓ hv ho
  · have hzero : ∑ w : Sym (BitString n) ℓ, ‖M u w‖ = 0 :=
      Finset.sum_eq_zero fun w _ => by simp [M, qecProj, diagonal_mul, mul_diagonal, hu]
    rw [hzero]
    positivity

/-- Predicate stating that `v` guesses `g : Fin v → BitString n` are pairwise distinct and all
belong to the `ℓ`-boson multiset `s`. -/
@[expose] def IsDistinctSample {n ℓ v : ℕ} (s : Sym (BitString n) ℓ)
    (g : Fin v → BitString n) : Prop :=
  Function.Injective g ∧ ∀ i : Fin v, g i ∈ s

instance instDecidableIsDistinctSample {n ℓ v : ℕ} (s : Sym (BitString n) ℓ)
    (g : Fin v → BitString n) : Decidable (IsDistinctSample s g) :=
  inferInstanceAs (Decidable (Function.Injective g ∧ ∀ i : Fin v, g i ∈ s))

/-- Position-basis success projector on `Alg` for a fixed multiset `s : Sym (BitString n) ℓ`. -/
@[expose] def succProjAt {Alg : Type*} [DecidableEq Alg] {n ℓ v : ℕ}
    (s : Sym (BitString n) ℓ) (guesses : Alg → Fin v → BitString n) :
    Matrix Alg Alg ℂ :=
  diagonal fun a => if IsDistinctSample s (guesses a) then 1 else 0

/-- Position-basis success projector `Π_succ` on `Alg × Sym (BitString n) ℓ` checking that the
`v` extracted guesses `guesses a` are distinct and all belong to the multiset `s`
([BostanciHaferkampNirkheZhandry2026], Eq. (2227)). -/
def succProj {Alg : Type*} [DecidableEq Alg] (n ℓ v : ℕ)
    (guesses : Alg → Fin v → BitString n) :
    Matrix (Alg × Sym (BitString n) ℓ) (Alg × Sym (BitString n) ℓ) ℂ :=
  controlled fun a => diagonal fun s => succProjAt s guesses a a

/-- Definitional formula for `succProj`. -/
theorem succProj_eq {Alg : Type*} [DecidableEq Alg] (n ℓ v : ℕ)
    (guesses : Alg → Fin v → BitString n) :
    succProj n ℓ v guesses =
      controlled fun a => diagonal fun s => succProjAt s guesses a a := by rfl

private theorem re_inner_qec_posNumProd_eq (n ℓ v r o : ℕ) (z : Fin v → BitString n)
    (φ : EuclideanSpace ℂ (Sym (BitString n) ℓ)) :
    (inner ℂ φ
      ((qecProj n ℓ r o * posNumProd n ℓ v z * qecProj n ℓ r o).toEuclideanLin φ)).re =
      ∑ s : Sym (BitString n) ℓ, (∏ i : Fin v, (fockOcc s (z i) : ℝ)) *
        ‖((fockHadamard n ℓ * qecProj n ℓ r o).toEuclideanLin φ).ofLp s‖ ^ 2 := by
  set ψ := (fockHadamard n ℓ * qecProj n ℓ r o).toEuclideanLin φ
  have hstep : inner ℂ φ
      ((qecProj n ℓ r o * posNumProd n ℓ v z * qecProj n ℓ r o).toEuclideanLin φ) =
      inner ℂ ψ ((diagonal fun s : Sym (BitString n) ℓ =>
        ∏ i : Fin v, (fockOcc s (z i) : ℂ)).toEuclideanLin ψ) := by
    have hR_eq : qecProj n ℓ r o * posNumProd n ℓ v z * qecProj n ℓ r o =
        (fockHadamard n ℓ * qecProj n ℓ r o)ᴴ *
          ((diagonal fun s : Sym (BitString n) ℓ => ∏ i : Fin v, (fockOcc s (z i) : ℂ)) *
            (fockHadamard n ℓ * qecProj n ℓ r o)) := by
      simp only [posNumProd, conjTranspose_mul, (qecProj_isHermitian n ℓ r o).eq,
        (fockHadamard_isHermitian n ℓ).eq, Matrix.mul_assoc]
    rw [hR_eq, toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left,
      toEuclideanLin_mul_apply (diagonal _)]
  rw [hstep, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, Pi.star_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : (∏ i : Fin v, (fockOcc s (z i) : ℂ)) =
      ((∏ i : Fin v, (fockOcc s (z i) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp
  rw [hprod, mul_assoc, Complex.star_def, Complex.mul_conj', Complex.re_ofReal_mul,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Theorem 8.1): sampling
probability upper bound for any state supported on the `(r, o)`-quasi-even condensate subspace
(`o ≤ v / 4`), expressed via `NormBound` on the momentum-basis sandwiched success projector. -/
theorem normBound_qec_succProj {Alg : Type*} [Fintype Alg] [DecidableEq Alg]
    {n ℓ v r o : ℕ} (guesses : Alg → Fin v → BitString n)
    (hr : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓN : 4 * ℓ ≤ 2 ^ n) (hv : 1 ≤ v) (ho : 4 * o ≤ v) :
    NormBound
      (((1 : Matrix Alg Alg ℂ) ⊗ₖ qecProj n ℓ r o) *
        (((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * succProj n ℓ v guesses *
          ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ)) *
        ((1 : Matrix Alg Alg ℂ) ⊗ₖ qecProj n ℓ r o))
      (2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
        Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v) := by
  set B : ℝ := 2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
    Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v
  have hctrl :
      ((1 : Matrix Alg Alg ℂ) ⊗ₖ qecProj n ℓ r o) *
        (((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * succProj n ℓ v guesses *
          ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ)) *
        ((1 : Matrix Alg Alg ℂ) ⊗ₖ qecProj n ℓ r o) =
      controlled fun a =>
        qecProj n ℓ r o *
          (fockHadamard n ℓ *
            (diagonal fun s : Sym (BitString n) ℓ =>
              if Function.Injective (guesses a) ∧ ∀ i : Fin v, guesses a i ∈ s then 1 else 0) *
            fockHadamard n ℓ) *
          qecProj n ℓ r o := by
    simp only [succProj, succProjAt, diagonal_apply_eq, one_kronecker_eq_controlled,
      controlled_mul_controlled]
    congr 1
  rw [hctrl]
  refine normBound_controlled fun a => ?_
  set P := diagonal fun s : Sym (BitString n) ℓ =>
    if Function.Injective (guesses a) ∧ ∀ i : Fin v, guesses a i ∈ s then (1 : ℂ) else 0
  by_cases hinj : Function.Injective (guesses a)
  · set Q := qecProj n ℓ r o * (fockHadamard n ℓ * P * fockHadamard n ℓ) * qecProj n ℓ r o
    set R := qecProj n ℓ r o * posNumProd n ℓ v (guesses a) * qecProj n ℓ r o
    have hR : NormBound R B := normBound_qec_posNumProd hinj hr hrℓ hℓN hv ho
    have hP_idem : P * P = P := by
      simp only [P, diagonal_mul_diagonal]
      congr 1
      funext s
      split_ifs <;> simp
    have hP_herm : Pᴴ = P := by
      simp only [P, diagonal_conjTranspose]
      congr 1
      funext s
      simp only [Pi.star_apply]
      split_ifs <;> simp
    have hqec_h : (qecProj n ℓ r o)ᴴ = qecProj n ℓ r o := (qecProj_isHermitian n ℓ r o).eq
    have hQ_herm : Q.IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [Q, conjTranspose_mul, (fockHadamard_isHermitian n ℓ).eq, hP_herm, hqec_h,
        Matrix.mul_assoc]
    refine normBound_of_hermitian_inner_le hQ_herm (by positivity) fun φ => ?_
    set ψ := (fockHadamard n ℓ * qecProj n ℓ r o).toEuclideanLin φ
    have hQ_inner : (inner ℂ φ (Q.toEuclideanLin φ)).re = ‖P.toEuclideanLin ψ‖ ^ 2 := by
      have h1 : inner ℂ φ (Q.toEuclideanLin φ) =
          inner ℂ (P.toEuclideanLin ψ) (P.toEuclideanLin ψ) := by
        have hP2 : P = Pᴴ * P := by rw [hP_herm, hP_idem]
        have hQ_eq : Q = (P * (fockHadamard n ℓ * qecProj n ℓ r o))ᴴ *
            (P * (fockHadamard n ℓ * qecProj n ℓ r o)) := by
          simp only [Q, conjTranspose_mul, hqec_h, (fockHadamard_isHermitian n ℓ).eq,
            Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Pᴴ, ← hP2]
        rw [hQ_eq, toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left, toEuclideanLin_mul_apply]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hP_le_R : ‖P.toEuclideanLin ψ‖ ^ 2 ≤ (inner ℂ φ (R.toEuclideanLin φ)).re := by
      rw [re_inner_qec_posNumProd_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [P, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
      by_cases hall : ∀ i : Fin v, guesses a i ∈ s
      · rw [ite_eq_left ⟨hinj, hall⟩, one_mul]
        have hge1 : (1 : ℝ) ≤ ∏ i : Fin v, (fockOcc s (guesses a i) : ℝ) := by
          exact_mod_cast Finset.one_le_prod fun i _ => fockOcc_pos_iff_mem.mpr (hall i)
        simp only [ψ, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        nlinarith [sq_nonneg ‖((fockHadamard n ℓ * qecProj n ℓ r o) *ᵥ φ.ofLp) s‖]
      · rw [ite_eq_right (fun h => hall h.2), zero_mul, norm_zero, zero_pow two_ne_zero]
        positivity
    refine ⟨by rw [hQ_inner]; exact sq_nonneg _, ?_⟩
    rw [hQ_inner]
    calc ‖P.toEuclideanLin ψ‖ ^ 2
        ≤ (inner ℂ φ (R.toEuclideanLin φ)).re := hP_le_R
      _ ≤ ‖inner ℂ φ (R.toEuclideanLin φ)‖ := Complex.re_le_norm _
      _ ≤ ‖φ‖ * ‖R.toEuclideanLin φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ‖ * (B * ‖φ‖) := mul_le_mul_of_nonneg_left (hR φ) (norm_nonneg _)
      _ = B * ‖φ‖ ^ 2 := by ring
  · have hP0 : P = 0 := by
      ext t s
      simp [P, hinj]
    rw [hP0, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
    exact normBound_zero (by positivity)

end MainQECBound

/-- Concrete non-vacuity and non-triviality check for `normBound_qec_succProj`: at
`n = 36, ℓ = 1, v = 4, r = 1, o = 1`, all hypotheses hold and the upper bound evaluates to
`1 / 2048 < 1`. -/
private example :
    let guesses : Unit → Fin 4 → BitString 36 := fun _ i j => decide (j.val = i.val)
    let B : ℝ := 2 * (2 * (4 : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (1 : ℝ) /
      Real.sqrt (Real.sqrt ((2 : ℝ) ^ 36))) ^ 4
    NormBound
      (((1 : Matrix Unit Unit ℂ) ⊗ₖ qecProj 36 1 1 1) *
        (((1 : Matrix Unit Unit ℂ) ⊗ₖ fockHadamard 36 1) * succProj 36 1 4 guesses *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ fockHadamard 36 1)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ qecProj 36 1 1 1)) B ∧ B < 1 := by
  constructor
  · simpa using normBound_qec_succProj (n := 36) (ℓ := 1) (v := 4) (r := 1) (o := 1)
      (fun (_ : Unit) (i : Fin 4) (j : Fin 36) => decide (j.val = i.val))
      (by omega) (by omega) (by norm_num) (by omega) (by omega)
  · have h1 : Real.sqrt ((2 : ℝ) ^ 36) = (2 : ℝ) ^ 18 := by
      rw [show (2 : ℝ) ^ 36 = ((2 : ℝ) ^ 18) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (Real.sqrt ((2 : ℝ) ^ 36)) = (2 : ℝ) ^ 9 := by
      rw [h1, show (2 : ℝ) ^ 18 = ((2 : ℝ) ^ 9) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [h2]
    norm_num

end Cslib.Quantum.CompressedOracle.SecondQuantization
