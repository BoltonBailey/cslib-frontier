/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests and concrete witnesses for Buchberger Gröbner bases and Hilbert polynomials

Exercises Dickson's unique minimal monomial basis and upper-set ACC, `grevlex` vs. `degLex`
separation in `n = 3`, Gröbner bases and canonical normal forms (`groebnerNormalFormLinearMap` and
basis-independence `groebnerNormalForm_congr`), Buchberger's `S`-polynomial criterion and
non-vacuous (`1 ≤ steps`) completion on a 2-generator non-Gröbner basis, unique reduced Gröbner
bases, lexicographic elimination, Macaulay's quotient basis and zero-dimensional `finrank`,
computable `hilbertBasisFunc`, stars-and-bars `hilbertMonoFunc_empty`, monomial and
homogeneous-ideal Hilbert polynomial theorems (using `Ideal.IsHomogeneous`), and the projective
twisted cubic `3 * d + 1` across `ℚ`, `ZMod 2`, and `ZMod 5`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.RingTheory.BuchbergerGroebner

open Cslib.RingTheory.BuchbergerGroebner
open scoped MonomialOrder

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Gordan–Dickson unique minimal basis and upper-set ACC -/

example :
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let β : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let M : Set (Fin 2 →₀ ℕ) := (upperClosure ({α, β} : Set (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ))
    ∀ B : Finset (Fin 2 →₀ ℕ),
      (B : Set (Fin 2 →₀ ℕ)) ⊆ M →
      (∀ u ∈ B, ∀ v ∈ B, u ≤ v → u = v) →
      upperClosure (B : Set (Fin 2 →₀ ℕ)) = upperClosure M →
      B = ({α, β} : Finset (Fin 2 →₀ ℕ)) := by
  intro α β M B hBM hanti hgen
  obtain ⟨B₀, _, huniq⟩ := dickson_existsUnique_minimal_basis M
  have hB : B = B₀ := huniq B ⟨hBM, hanti, hgen⟩
  have hpair : ({α, β} : Finset (Fin 2 →₀ ℕ)) = B₀ := by
    refine huniq ({α, β} : Finset (Fin 2 →₀ ℕ)) ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨α, Set.mem_insert α _, le_rfl⟩
      · rw [Finset.mem_singleton.mp hx']
        exact ⟨β, Set.mem_insert_of_mem α (Set.mem_singleton β), le_rfl⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · rfl
      · rw [Finset.mem_singleton.mp hv'] at huv
        have h0 := huv 0
        simp only [α, β, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        omega
      · rw [Finset.mem_singleton.mp hu'] at huv
        have h1 := huv 1
        simp only [α, β, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
        omega
      · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']
    · apply SetLike.ext
      intro γ
      simp only [mem_upperClosure, Finset.mem_coe]
      constructor
      · rintro ⟨x, hx, hxγ⟩
        have hx' : x ∈ ({α, β} : Set (Fin 2 →₀ ℕ)) := by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Set.mem_insert _ _
          · rw [Finset.mem_singleton.mp hx1]
            exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        exact ⟨x, ⟨x, hx', le_rfl⟩, hxγ⟩
      · rintro ⟨y, ⟨x, hx, hxy⟩, hyγ⟩
        have hx' : x ∈ ({α, β} : Finset (Fin 2 →₀ ℕ)) := by
          rcases hx with rfl | hx1
          · exact Finset.mem_insert_self _ _
          · rw [Set.mem_singleton_iff.mp hx1]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact ⟨x, hx', hxy.trans hyγ⟩
  exact hB.trans hpair.symm

example : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ({α : Fin 2 →₀ ℕ | 3 - k ≤ α 0} : Set (Fin 2 →₀ ℕ)) =
      {α : Fin 2 →₀ ℕ | 3 - N ≤ α 0} :=
  dickson_monoideal_acc (fun k => {α : Fin 2 →₀ ℕ | 3 - k ≤ α 0})
    (fun _ _ _ hle h => le_trans h (hle 0))
    (fun k _ h => le_trans (Nat.sub_le_sub_left (Nat.le_succ k) 3) h)

/-! ### 2. `grevlex` characterization and `n = 3` separation from `MonomialOrder.degLex` -/

example :
    let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let β : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
    α ≺[MonomialOrder.degLex] β ∧ β ≺[grevlex 3] α ∧ β ≼[grevlex 3] α := by
  intro α β
  have h := degLex_separates_grevlex_fin3
  exact ⟨h.left, h.right, le_of_lt h.right⟩

example : Finsupp.single (1 : Fin 2) 1 ≺[grevlex 2] Finsupp.single 0 1 := by
  rw [grevlex_lt_iff]
  refine Or.inr ⟨by simp only [Finsupp.degree_single], 1, fun j hj => ?_, ?_⟩
  · exfalso
    have h1 : 1 < j.val := hj
    have h2 : j.val < 2 := j.isLt
    omega
  · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    omega

/-! ### 3. Gröbner bases, normal forms, Buchberger criterion & completion, reduced GB, lex elim -/

example :
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 5)) :=
      Ideal.span ({MvPolynomial.X 0 - MvPolynomial.X 1} : Set _)
    IsUpperSet (leadMonoideal MonomialOrder.lex I) ∧
      ∃ G : Finset (MvPolynomial (Fin 2) (ZMod 5)),
        IsGroebnerBasis MonomialOrder.lex I G ∧
          Ideal.span (G : Set (MvPolynomial (Fin 2) (ZMod 5))) = I := by
  intro I
  obtain ⟨⟨G, hG⟩, hspan⟩ := exists_isGroebnerBasis_and_span MonomialOrder.lex I
  exact ⟨isUpperSet_leadMonoideal MonomialOrder.lex I, G, hG, hspan G hG⟩

example :
    let X : MvPolynomial (Fin 2) (ZMod 5) := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) (ZMod 5) := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 5)) := Ideal.span ({X - Y} : Set _)
    ∃ G : Finset (MvPolynomial (Fin 2) (ZMod 5)), ∃ hG : IsGroebnerBasis MonomialOrder.lex I G,
      groebnerNormalForm MonomialOrder.lex hG (X - Y) = 0 ∧
      groebnerNormalFormLinearMap MonomialOrder.lex hG ((2 : ZMod 5) • X + Y) =
        (2 : ZMod 5) • groebnerNormalForm MonomialOrder.lex hG X +
          groebnerNormalForm MonomialOrder.lex hG Y := by
  intro X Y I
  obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span MonomialOrder.lex I).left
  have hmem : X - Y ∈ I := Ideal.subset_span (Set.mem_singleton (X - Y))
  refine ⟨G, hG, (mem_ideal_iff_groebnerNormalForm_eq_zero MonomialOrder.lex hG (X - Y)).mp hmem,
    ?_⟩
  rw [map_add, map_smul, groebnerNormalFormLinearMap_apply, groebnerNormalFormLinearMap_apply]

example :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({X - Y} : Set _)
    ∀ (G₁ G₂ : Finset (MvPolynomial (Fin 2) ℚ))
      (hG₁ : IsGroebnerBasis MonomialOrder.lex I G₁)
      (hG₂ : IsGroebnerBasis MonomialOrder.lex I G₂),
      groebnerNormalForm MonomialOrder.lex hG₁ X =
        groebnerNormalForm MonomialOrder.lex hG₂ X :=
  fun _ _ hG₁ hG₂ => groebnerNormalForm_congr MonomialOrder.lex hG₁ hG₂ (MvPolynomial.X 0)

example :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({X - Y} : Set _)
    ∃ G : Finset (MvPolynomial (Fin 2) ℚ), IsGroebnerBasis MonomialOrder.lex I G ∧
      ∀ r : MvPolynomial (Fin 2) ℚ,
        (X - Y) - r ∈ I → IsNormalRem MonomialOrder.lex G r → r = 0 := by
  intro X Y I
  obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span MonomialOrder.lex I).left
  obtain ⟨r₀, _, huniq⟩ := existsUnique_groebnerNormalForm MonomialOrder.lex hG (X - Y)
  have h0 : (X - Y) - 0 ∈ I ∧ IsNormalRem MonomialOrder.lex G 0 :=
    ⟨by rw [sub_zero]; exact Ideal.subset_span (Set.mem_singleton _), fun α hα =>
      False.elim (by rw [MvPolynomial.support_zero] at hα; exact Finset.notMem_empty α hα)⟩
  exact ⟨G, hG, fun r hrI hrem => (huniq r ⟨hrI, hrem⟩).trans (huniq 0 h0).symm⟩

example :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := ⊥
    ∀ R : Finset (MvPolynomial (Fin 2) ℚ),
      IsReducedGroebnerBasis MonomialOrder.lex I R → R = ∅ := by
  intro I R hR
  obtain ⟨R₀, _, huniq⟩ := existsUnique_reducedGroebnerBasis MonomialOrder.lex I
  have hEmpty : IsReducedGroebnerBasis MonomialOrder.lex I ∅ :=
    ⟨⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun f hf hf0 => False.elim (hf0 (Ideal.mem_bot.mp hf))⟩,
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  exact (huniq R hR).trans (huniq ∅ hEmpty).symm

example :
    let I : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := ⊤
    ∀ R : Finset (MvPolynomial (Fin 2) (ZMod 2)),
      IsReducedGroebnerBasis MonomialOrder.degLex I R → R = {1} := by
  intro I R hR
  obtain ⟨R₀, _, huniq⟩ := existsUnique_reducedGroebnerBasis MonomialOrder.degLex I
  have hTop : IsReducedGroebnerBasis MonomialOrder.degLex I {1} := by
    refine ⟨⟨fun _ _ => Submodule.mem_top, fun g hg => ?_, fun f _ _ => ?_⟩, fun g hg => ?_,
      fun g hg h hh hne => ?_⟩
    · rw [Finset.mem_singleton.mp hg]; exact one_ne_zero
    · refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
      rw [MonomialOrder.degree_one]
      exact zero_le
    · rw [Finset.mem_singleton.mp hg]; exact MonomialOrder.monic_one
    · rw [Finset.mem_singleton.mp hg, Finset.mem_singleton.mp hh] at hne
      exact False.elim (hne rfl)
  exact (huniq R hR).trans (huniq {1} hTop).symm

/-- Non-vacuous Buchberger completion witness (`1 ≤ steps` forced):
`G₀ = {X * Y - 1, X - Y}` over `ℚ` under `MonomialOrder.lex` is provably not a Gröbner basis
(`Y ^ 2 - 1 ∈ Ideal.span G₀` has leading monomial `Y ^ 2`, indivisible by `X Y` or `X`), so
`buchberger_completion_correct` executes at least one genuine non-self `S`-polynomial reduction
step with explicit division decomposition and multidegree bounds. -/
example :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let G₀ : Finset (MvPolynomial (Fin 2) ℚ) := {X * Y - 1, X - Y}
    ∃ (steps : ℕ) (chain : Fin (steps + 1) → Finset (MvPolynomial (Fin 2) ℚ)),
      1 ≤ steps ∧
      chain 0 = G₀ ∧
      (∃ g₁ ∈ G₀, ∃ g₂ ∈ G₀,
        ∃ (q : MvPolynomial (Fin 2) ℚ → MvPolynomial (Fin 2) ℚ) (r : MvPolynomial (Fin 2) ℚ),
          g₁ ≠ g₂ ∧
          ¬ HasZeroRem MonomialOrder.lex G₀ (MonomialOrder.lex.sPolynomial g₁ g₂) ∧
          r ≠ 0 ∧
          MonomialOrder.lex.sPolynomial g₁ g₂ = (∑ g ∈ G₀, q g * g) + r ∧
          IsNormalRem MonomialOrder.lex G₀ r ∧
          (∀ g ∈ G₀, q g * g ≠ 0 →
            MonomialOrder.lex.degree (q g * g) ≼[MonomialOrder.lex]
              MonomialOrder.lex.degree (MonomialOrder.lex.sPolynomial g₁ g₂)) ∧
          MonomialOrder.lex.degree r ≼[MonomialOrder.lex]
            MonomialOrder.lex.degree (MonomialOrder.lex.sPolynomial g₁ g₂)) ∧
      IsGroebnerBasis MonomialOrder.lex
        (Ideal.span (G₀ : Set (MvPolynomial (Fin 2) ℚ))) (chain (Fin.last steps)) := by
  intro X Y G₀
  have hdegX : MonomialOrder.lex.degree X = Finsupp.single 0 1 := MonomialOrder.degree_X
  have hdegY : MonomialOrder.lex.degree Y = Finsupp.single 1 1 := MonomialOrder.degree_X
  have hdegXY : MonomialOrder.lex.degree (X * Y) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [MonomialOrder.degree_mul (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1), hdegX,
      hdegY]
  have hlt1 : MonomialOrder.lex.degree (1 : MvPolynomial (Fin 2) ℚ) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X * Y) := by
    rw [MonomialOrder.degree_one, hdegXY, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj => False.elim (Nat.not_lt_zero j.val hj), ?_⟩
    change (0 : Fin 2 →₀ ℕ) 0 <
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0
    simp only [FunLike.coe_zero, Pi.zero_apply, FunLike.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    omega
  have hdeg_g1 :
      MonomialOrder.lex.degree (X * Y - 1) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [MonomialOrder.degree_sub_of_lt hlt1, hdegXY]
  have hlt2 : MonomialOrder.lex.degree Y ≺[MonomialOrder.lex] MonomialOrder.lex.degree X := by
    rw [hdegX, hdegY, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj => False.elim (Nat.not_lt_zero j.val hj), ?_⟩
    change Finsupp.single (1 : Fin 2) 1 0 < Finsupp.single (0 : Fin 2) 1 0
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    omega
  have hdeg_g2 : MonomialOrder.lex.degree (X - Y) = Finsupp.single 0 1 := by
    rw [MonomialOrder.degree_sub_of_lt hlt2, hdegX]
  have hg1_ne : X * Y - 1 ≠ 0 := by
    intro h0
    have hd : MonomialOrder.lex.degree (X * Y - 1) = 0 := by rw [h0, MonomialOrder.degree_zero]
    rw [hdeg_g1] at hd
    have h0' := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0'
    omega
  have hg2_ne : X - Y ≠ 0 := by
    intro h0
    have hd : MonomialOrder.lex.degree (X - Y) = 0 := by rw [h0, MonomialOrder.degree_zero]
    rw [hdeg_g2] at hd
    have h0' := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
    simp only [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at h0'
    omega
  have hG₀ : ∀ g ∈ G₀, g ≠ 0 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact hg1_ne
    · rw [Finset.mem_singleton.mp hg']; exact hg2_ne
  have hnotgb : ¬ IsGroebnerBasis MonomialOrder.lex (Ideal.span (G₀ : Set _)) G₀ := by
    intro hgb
    have hf_mem : Y ^ 2 - 1 ∈ Ideal.span (G₀ : Set (MvPolynomial (Fin 2) ℚ)) := by
      have heq : Y ^ 2 - 1 = (X * Y - 1) - Y * (X - Y) := by ring
      rw [heq]
      exact (Ideal.span _).sub_mem
        (Ideal.subset_span (Finset.mem_insert_self _ _))
        ((Ideal.span _).mul_mem_left Y
          (Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hdegY2 : MonomialOrder.lex.degree (Y ^ 2) = Finsupp.single 1 2 := by
      rw [MonomialOrder.degree_pow, hdegY, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hltY2 : MonomialOrder.lex.degree (1 : MvPolynomial (Fin 2) ℚ) ≺[MonomialOrder.lex]
        MonomialOrder.lex.degree (Y ^ 2) := by
      rw [MonomialOrder.degree_one, hdegY2, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
      refine ⟨1, fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := Fin.ext (by change j.val = 0; have : j.val < 1 := hj; omega)
        subst hj0
        change (0 : Fin 2 →₀ ℕ) 0 = Finsupp.single (1 : Fin 2) 2 0
        simp only [FunLike.coe_zero, Pi.zero_apply,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · change (0 : Fin 2 →₀ ℕ) 1 < Finsupp.single (1 : Fin 2) 2 1
        simp only [FunLike.coe_zero, Pi.zero_apply, Finsupp.single_eq_same]
        omega
    have hdeg_f : MonomialOrder.lex.degree (Y ^ 2 - 1) = Finsupp.single 1 2 := by
      rw [MonomialOrder.degree_sub_of_lt hltY2, hdegY2]
    have hf_ne : Y ^ 2 - 1 ≠ 0 := by
      intro h0
      have hd : MonomialOrder.lex.degree (Y ^ 2 - 1) = 0 := by rw [h0, MonomialOrder.degree_zero]
      rw [hdeg_f] at hd
      have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hd
      simp only [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at h1'
      omega
    obtain ⟨g, hgG, hle⟩ := hgb.right.right (Y ^ 2 - 1) hf_mem hf_ne
    rw [hdeg_f] at hle
    have h0 := hle 0
    rcases Finset.mem_insert.mp hgG with rfl | hg'
    · rw [hdeg_g1] at h0
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
      omega
    · rw [Finset.mem_singleton.mp hg', hdeg_g2] at h0
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
      omega
  obtain ⟨steps, chain, h0, hstep, _, hgb⟩ :=
    buchberger_completion_correct MonomialOrder.lex G₀ hG₀
  have hpos : 0 < steps := by
    by_contra hnot
    have hs0 : steps = 0 := by omega
    subst hs0
    have hlast : chain (Fin.last 0) = G₀ := h0
    rw [hlast] at hgb
    exact hnotgb hgb
  obtain ⟨g₁, hg₁, g₂, hg₂, q, r, hnoz, hr0, hdec, hrem, hq_le, hr_le, _⟩ :=
    hstep ⟨0, hpos⟩
  have hcast : chain (⟨0, hpos⟩ : Fin steps).castSucc = G₀ := h0
  rw [hcast] at hg₁ hg₂ hnoz hdec hrem hq_le
  have hg_ne : g₁ ≠ g₂ := by
    rintro rfl
    apply hnoz
    rw [MonomialOrder.sPolynomial_self]
    exact ⟨fun _ => 0, by simp only [zero_mul, Finset.sum_const_zero],
      fun g _ h => False.elim (h (zero_mul g))⟩
  exact ⟨steps, chain, hpos, h0,
    ⟨g₁, hg₁, g₂, hg₂, q, r, hg_ne, hnoz, hr0, hdec, hrem, hq_le, hr_le⟩, hgb⟩

example :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let G : Finset (MvPolynomial (Fin 2) ℚ) := {X}
    IsGroebnerBasis MonomialOrder.lex (Ideal.span (G : Set (MvPolynomial (Fin 2) ℚ))) G := by
  intro X G
  have hG0 : ∀ g ∈ G, g ≠ 0 := fun g hg => by
    rw [Finset.mem_singleton.mp hg]
    exact MvPolynomial.X_ne_zero 0
  refine (buchberger_sPoly_criterion_iff MonomialOrder.lex hG0).mpr fun g₁ hg₁ g₂ hg₂ => ?_
  rw [Finset.mem_singleton.mp hg₁, Finset.mem_singleton.mp hg₂, MonomialOrder.sPolynomial_self]
  exact ⟨fun _ => 0, by simp only [zero_mul, Finset.sum_const_zero],
    fun g _ h => False.elim (h (zero_mul g))⟩

example :
    let X : MvPolynomial (Fin (1 + 1)) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin (1 + 1)) ℚ := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin (1 + 1)) ℚ) := Ideal.span ({X - Y, Y ^ 2 - 1} : Set _)
    let emb : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1)) ℚ :=
      MvPolynomial.rename (Fin.natAdd 1)
    ∃ G_elim : Finset (MvPolynomial (Fin 1) ℚ),
      IsReducedGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim := by
  intro X Y I emb
  obtain ⟨R, hR, _⟩ := existsUnique_reducedGroebnerBasis MonomialOrder.lex I
  obtain ⟨G_elim, _, _, _, hred⟩ := lex_elimination_groebnerBasis (k := 1) (m := 1) I hR.left
  exact ⟨G_elim, hred hR⟩

/-! ### 4. Macaulay quotient basis, zero-dim `finrank`, Hilbert polynomials, & twisted cubic -/

example :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({X ^ 2, Y ^ 2} : Set _)
    FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) ∧
      Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) = 4 := by
  intro X Y I
  let ord : MonomialOrder (Fin 2) := MonomialOrder.lex
  have hX2_eq : X ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) :=
    MvPolynomial.X_pow_eq_monomial
  have hY2_eq : Y ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) :=
    MvPolynomial.X_pow_eq_monomial
  have hdegX2 : ord.degree (X ^ 2) = Finsupp.single 0 2 := by
    classical
    rw [hX2_eq, ord.degree_monomial, ite_eq_right one_ne_zero]
  have hdegY2 : ord.degree (Y ^ 2) = Finsupp.single 1 2 := by
    classical
    rw [hY2_eq, ord.degree_monomial, ite_eq_right one_ne_zero]
  have hX2_ne : X ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
  have hY2_ne : Y ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
  have hGgb : IsGroebnerBasis ord I ({X ^ 2, Y ^ 2} : Finset _) := by
    have hspan_eq : Ideal.span (({X ^ 2, Y ^ 2} : Finset _) : Set _) = I := by
      dsimp only [I]
      simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [← hspan_eq]
    have hG0 : ∀ g ∈ ({X ^ 2, Y ^ 2} : Finset (MvPolynomial (Fin 2) ℚ)), g ≠ 0 := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact hX2_ne
      · rw [Finset.mem_singleton.mp hg']; exact hY2_ne
    have hsp_mon : ∀ α β : Fin 2 →₀ ℕ,
        ord.sPolynomial (MvPolynomial.monomial α (1 : ℚ)) (MvPolynomial.monomial β 1) = 0 := by
      intro α β
      classical
      unfold MonomialOrder.sPolynomial
      rw [ord.degree_monomial, ord.degree_monomial, ite_eq_right one_ne_zero,
        ite_eq_right one_ne_zero, ord.leadingCoeff_monomial, ord.leadingCoeff_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hsum : β - α + α = α - β + β := by
        ext i
        simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        omega
      rw [hsum, sub_self]
    refine (buchberger_sPoly_criterion_iff ord hG0).mpr fun g₁ hg₁ g₂ hg₂ => ?_
    have hsp0 : ord.sPolynomial g₁ g₂ = 0 := by
      have h1 : g₁ = X ^ 2 ∨ g₁ = Y ^ 2 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hg₁
      have h2 : g₂ = X ^ 2 ∨ g₂ = Y ^ 2 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hg₂
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact ord.sPolynomial_self _
      · rw [hX2_eq, hY2_eq]; exact hsp_mon _ _
      · rw [hX2_eq, hY2_eq]; exact hsp_mon _ _
      · exact ord.sPolynomial_self _
    rw [hsp0]
    exact ⟨fun _ => 0, by simp only [zero_mul, Finset.sum_const_zero],
      fun g _ h => False.elim (h (zero_mul g))⟩
  have hmac := macaulay_basis_and_finiteDimensional_iff ord I
  have _ : ∀ α : stdMonoms ord I,
      macaulayQuotientBasis ord I α = Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : ℚ)) :=
    macaulayQuotientBasis_apply ord I
  have hfd : FiniteDimensional ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) := by
    refine hmac.left.mpr fun i => ?_
    fin_cases i
    · exact ⟨2, X ^ 2, Ideal.subset_span (Set.mem_insert _ _), hX2_ne, hdegX2⟩
    · exact ⟨2, Y ^ 2, Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        hY2_ne, hdegY2⟩
  refine ⟨hfd, ?_⟩
  rw [hmac.right hfd, stdMonoms_eq_of_isGroebnerBasis ord hGgb]
  let box : Finset (Fin 2 → ℕ) := Fintype.piFinset fun _ : Fin 2 => Finset.range 2
  have hset : {α : Fin 2 →₀ ℕ | ∀ g ∈ ({X ^ 2, Y ^ 2} : Finset _), ¬ ord.degree g ≤ α} =
      Finsupp.equivFunOnFinite.symm '' (box : Set (Fin 2 → ℕ)) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, box, Fintype.mem_piFinset,
      Finset.mem_range]
    constructor
    · intro hall
      refine ⟨Finsupp.equivFunOnFinite α, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
      fin_cases i
      · have h0 := hall (X ^ 2) (Finset.mem_insert_self _ _)
        rw [hdegX2] at h0
        by_contra hge
        apply h0
        intro j
        by_cases hj : j = 0
        · subst hj
          rw [Finsupp.single_eq_same]
          have : ¬ α 0 < 2 := hge
          omega
        · rw [Finsupp.single_eq_of_ne hj]
          exact Nat.zero_le _
      · have h1 := hall (Y ^ 2) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [hdegY2] at h1
        by_contra hge
        apply h1
        intro j
        by_cases hj : j = 1
        · subst hj
          rw [Finsupp.single_eq_same]
          have : ¬ α 1 < 2 := hge
          omega
        · rw [Finsupp.single_eq_of_ne hj]
          exact Nat.zero_le _
    · rintro ⟨f, hlt, rfl⟩ g hg hle
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · rw [hdegX2] at hle
        have h0 := hle 0
        have hb := hlt 0
        simp only [Finsupp.single_eq_same, Finsupp.coe_equivFunOnFinite_symm] at h0
        omega
      · rw [Finset.mem_singleton.mp hg', hdegY2] at hle
        have h1 := hle 1
        have hb := hlt 1
        simp only [Finsupp.single_eq_same, Finsupp.coe_equivFunOnFinite_symm] at h1
        omega
  rw [hset, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
    Set.ncard_coe_finset]
  decide

example :
    let b1 : Fin 4 →₀ ℕ :=
      ⟨{1}, fun i => if i = 1 then 2 else 0, by intro a; fin_cases a <;> decide⟩
    let b2 : Fin 4 →₀ ℕ :=
      ⟨{2}, fun i => if i = 2 then 2 else 0, by intro a; fin_cases a <;> decide⟩
    let b3 : Fin 4 →₀ ℕ :=
      ⟨{1, 2}, fun i => if i = 1 ∨ i = 2 then 1 else 0, by intro a; fin_cases a <;> decide⟩
    let B : Finset (Fin 4 →₀ ℕ) := {b1, b2, b3}
    hilbertBasisFunc B 0 = 1 ∧
    hilbertBasisFunc B 1 = 4 ∧
    hilbertBasisFunc B 2 = 7 ∧
    hilbertBasisFunc B 3 = 10 := by
  decide

example :
    let M : Set (Fin 3 →₀ ℕ) := {α | 2 ≤ α 0}
    let B : Finset (Fin 3 →₀ ℕ) := {Finsupp.single 0 2}
    (∃! P : Polynomial ℚ,
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) ∧
    (∀ (P : Polynomial ℚ) (D₀ : ℕ),
      (∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) →
        P = 0 ∨ P.natDegree < 3) ∧
    hilbertMonoFunc (upperClosure (B : Set (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)) 4 =
      hilbertBasisFunc B 4 := by
  intro M B
  have h := hilbert_monoideal_polynomial_existsUnique (n := 3) (M := M)
    (fun _ _ hle hα => le_trans hα (hle 0))
  exact ⟨h.left, h.right, hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc B 4⟩

example :
    hilbertMonoFunc (∅ : Set (Fin 4 →₀ ℕ)) 2 = 10 ∧
    hilbertMonoFunc (∅ : Set (Fin 0 →₀ ℕ)) 0 = 1 ∧
    hilbertMonoFunc (∅ : Set (Fin 0 →₀ ℕ)) 2 = 0 ∧
    hilbertMonoFunc (Set.univ : Set (Fin 3 →₀ ℕ)) 2 = 0 := by
  refine ⟨by rw [hilbertMonoFunc_empty 3 2]; decide, ?_, ?_, ?_⟩
  · unfold hilbertMonoFunc
    have hsing : {α : Fin 0 →₀ ℕ | α.degree = 0 ∧ α ∉ (∅ : Set _)} = {0} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, not_false_eq_true, and_true,
        Set.mem_singleton_iff, Finsupp.degree_eq_zero_iff]
    rw [hsing, Set.ncard_singleton]
  · unfold hilbertMonoFunc
    have hempty : {α : Fin 0 →₀ ℕ | α.degree = 2 ∧ α ∉ (∅ : Set _)} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, not_false_eq_true, and_true, iff_false]
      rw [Finsupp.degree_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
      decide
    rw [hempty, Set.ncard_empty]
  · unfold hilbertMonoFunc
    have hempty : {α : Fin 3 →₀ ℕ | α.degree = 2 ∧ α ∉ (Set.univ : Set _)} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_univ, not_true_eq_false, and_false,
        Set.mem_empty_iff_false]
    rw [hempty, Set.ncard_empty]

example :
    let X : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 1
    let Z : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 2
    let W : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 3
    let I : Ideal (MvPolynomial (Fin 4) (ZMod 2)) :=
      Ideal.span ({X * Z - Y ^ 2, Y * W - Z ^ 2, X * W - Y * Z} : Set _)
    Module.finrank (ZMod 2) (homogQuotPiece I 0) = 1 ∧
    Module.finrank (ZMod 2) (homogQuotPiece I 3) = 10 ∧
    Module.finrank (ZMod 2) (homogQuotPiece I 5) = 16 :=
  ⟨finrank_homogQuotPiece_twistedCubic (ZMod 2) 0,
    finrank_homogQuotPiece_twistedCubic (ZMod 2) 3,
    finrank_homogQuotPiece_twistedCubic (ZMod 2) 5⟩

example :
    let X : MvPolynomial (Fin 4) (ZMod 5) := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 4) (ZMod 5) := MvPolynomial.X 1
    let Z : MvPolynomial (Fin 4) (ZMod 5) := MvPolynomial.X 2
    let W : MvPolynomial (Fin 4) (ZMod 5) := MvPolynomial.X 3
    let I : Ideal (MvPolynomial (Fin 4) (ZMod 5)) :=
      Ideal.span ({X * Z - Y ^ 2, Y * W - Z ^ 2, X * W - Y * Z} : Set _)
    Module.finrank (ZMod 5) (homogQuotPiece I 4) = 13 :=
  finrank_homogQuotPiece_twistedCubic (ZMod 5) 4

example :
    let X : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 1
    let Z : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 2
    let W : MvPolynomial (Fin 4) ℚ := MvPolynomial.X 3
    let I : Ideal (MvPolynomial (Fin 4) ℚ) :=
      Ideal.span ({X * Z - Y ^ 2, Y * W - Z ^ 2, X * W - Y * Z} : Set _)
    Module.finrank ℚ (homogQuotPiece I 6) = 19 :=
  finrank_homogQuotPiece_twistedCubic ℚ 6

example :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span ({MvPolynomial.X 0} : Set _)
    (∀ d : ℕ, Module.finrank ℚ (homogQuotPiece I d) =
        hilbertMonoFunc (leadMonoideal MonomialOrder.lex I) d) ∧
    (∀ d : ℕ, Module.finrank ℚ (homogQuotPiece I d) =
        hilbertMonoFunc (leadMonoideal (grevlex 2) I) d) ∧
    ∃! P : Polynomial ℚ,
      (P = 0 ∨ P.natDegree < 2) ∧
        ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
          ((Module.finrank ℚ (homogQuotPiece I d) : ℕ) : ℚ) = P.eval (d : ℚ) := by
  intro I
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  have hhom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ fun g hg =>
      ⟨1, (Set.mem_singleton_iff.mp hg) ▸ MvPolynomial.isHomogeneous_X ℚ 0⟩
  have h := hilbert_homogeneous_ideal_polynomial I hhom
  exact ⟨h.left MonomialOrder.lex, h.left (grevlex 2), h.right⟩

end CslibFrontierTests.RingTheory.BuchbergerGroebner
