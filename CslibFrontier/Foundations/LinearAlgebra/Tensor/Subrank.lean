/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: subrank and asymptotic subrank)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.AsymptoticRank
import CslibFrontier.Foundations.Analysis.Supermultiplicative
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power

/-!
# Subrank and asymptotic subrank of a tensor

The *subrank* `Q(T)` of a tensor `T` (`Cslib.Tensor.subrank`) is the largest `n` such that the
unit tensor `unit n`, `n` independent scalar multiplications, is a restriction of `T`. It is at
most the rank, since `unit n` restricts to the `n × 1` by `1 × 1` matrix product, whose rank is at
least `n` by the flattening bound `Cslib.Tensor.mul_le_of_rank_mm`. It is supermultiplicative on
tensor powers, because the tensor product of two unit tensors is a unit tensor.

The *asymptotic subrank* (`Cslib.Tensor.asymptoticSubrank`) is
`Q̃(T) = sup_{n ≥ 1} Q(T^{⊗ n}) ^ (1 / n)`. These are the notions of [Strassen][Strassen1988],
in the form of Section 2 of [Singh][Singh2026WRate]. By supermultiplicativity and Fekete's lemma
(`Cslib.ForMathlib.tendsto_rpow_inv_csSup_of_supermultiplicative`), the supremum is also the
limit of the roots over every field (`Cslib.Tensor.tendsto_subrank_tpow`), and it is at most the
asymptotic rank.

## Main definitions

* `Cslib.Tensor.subrank`, `Cslib.Tensor.asymptoticSubrank`.

## Main results

* `Cslib.Tensor.isRestriction_unit_iff_le_subrank`: `unit n` is a restriction of `T` exactly when
  `n ≤ subrank T`.
* `Cslib.Tensor.subrank_le_rank`, `Cslib.Tensor.one_le_subrank`: bounds.
* `Cslib.Tensor.subrank_mul_le_subrank_tpow_add`, `Cslib.Tensor.subrank_tpow_pow_le`:
  supermultiplicativity on tensor powers.
* `Cslib.Tensor.tendsto_subrank_tpow`: the roots `Q(T^{⊗ n}) ^ (1 / n)` converge to `Q̃(T)`.
* `Cslib.Tensor.asymptoticSubrank_le_asymptoticRank`: `Q̃(T) ≤ R̃(T)`.

## References

* [V. Strassen, *The asymptotic spectrum of tensors*][Strassen1988]
* [D. P. Singh, *The rate of conversion of W-tensors into matrix multiplication*]
  [Singh2026WRate], Section 2
-/

public section

namespace Cslib.Tensor

open Filter Topology

section Semiring

variable {R X Y Z : Type*} [CommSemiring R] [Nontrivial R] [Fintype X] [Fintype Y] [Fintype Z]

/-- If `unit n` is a restriction of `T`, then `n ≤ rank T`: `unit n` restricts to `mm n 1 1`,
whose rank is at least `n`. -/
private theorem le_rank_of_isRestriction_unit {n : ℕ} {T : Tensor R X Y Z}
    (h : IsRestriction (unit n : Tensor R _ _ _) T) : n ≤ rank T := by
  classical
  have hmm : IsRestriction (mm n 1 1 : Tensor R _ _ _) (unit n) := by
    refine ⟨incl Prod.fst, Matrix.of fun _ _ => 1, Matrix.of fun z k => if z.1 = k then 1 else 0,
      ?_⟩
    funext x y z
    rw [restrict_unit]
    simp [incl_apply, mm_apply, Subsingleton.elim x.2 y.1, Subsingleton.elim y.2 z.2]
  simpa only [mul_one] using mul_le_of_rank_mm one_pos ((hmm.trans h).trans (rank_spec T))

private theorem bddAbove_subrank_set (T : Tensor R X Y Z) :
    BddAbove {n | IsRestriction (unit n : Tensor R _ _ _) T} :=
  ⟨rank T, fun _ h => le_rank_of_isRestriction_unit h⟩

/-- The **subrank** `Q(T)`: the largest `n` such that the unit tensor `unit n` is a restriction
of `T` ([Strassen][Strassen1988]; [Singh][Singh2026WRate], Section 2). -/
noncomputable def subrank (T : Tensor R X Y Z) : ℕ :=
  sSup {n | IsRestriction (unit n : Tensor R _ _ _) T}

theorem isRestriction_unit_subrank (T : Tensor R X Y Z) :
    IsRestriction (unit (subrank T) : Tensor R _ _ _) T :=
  Nat.sSup_mem (s := {n | IsRestriction (unit n : Tensor R _ _ _) T})
    ⟨0, 0, 0, 0, funext fun x => x.elim0⟩ (bddAbove_subrank_set T)

/-- `unit n` is a restriction of `T` exactly when `n ≤ subrank T`. -/
theorem isRestriction_unit_iff_le_subrank {T : Tensor R X Y Z} {n : ℕ} :
    IsRestriction (unit n : Tensor R _ _ _) T ↔ n ≤ subrank T :=
  ⟨fun h => le_csSup (bddAbove_subrank_set T) h,
    fun h => (isRestriction_unit_of_le h).trans (isRestriction_unit_subrank T)⟩

/-- The subrank is at most the rank. -/
theorem subrank_le_rank (T : Tensor R X Y Z) : subrank T ≤ rank T :=
  le_rank_of_isRestriction_unit (isRestriction_unit_subrank T)

/-- The zero tensor has subrank `0`. -/
private theorem subrank_zero : subrank (0 : Tensor R X Y Z) = 0 := by
  by_contra h
  obtain ⟨α, β, γ, hαβγ⟩ :=
    (isRestriction_unit_iff_le_subrank (T := (0 : Tensor R X Y Z))).2
      (Nat.one_le_iff_ne_zero.2 h)
  have h0 := congrFun (congrFun (congrFun hαβγ 0) 0) 0
  simp [restrict] at h0

/-- The tensor power `tpow 0 T`, a single entry `1`, has subrank at least `1`. -/
private theorem one_le_subrank_tpow_zero (T : Tensor R X Y Z) : 1 ≤ subrank (tpow 0 T) := by
  refine isRestriction_unit_iff_le_subrank.1
    ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1, ?_⟩
  funext i j k
  simp [restrict, Fin.fin_one_eq_zero]

/-- **Supermultiplicativity**: `Q(T^{⊗ m}) Q(T^{⊗ n}) ≤ Q(T^{⊗ (m + n)})`, since the tensor
product of `unit a` and `unit b` is a reindexing of `unit (a * b)`. -/
theorem subrank_mul_le_subrank_tpow_add (T : Tensor R X Y Z) (m n : ℕ) :
    subrank (tpow m T) * subrank (tpow n T) ≤ subrank (tpow (m + n) T) := by
  rw [← isRestriction_unit_iff_le_subrank, tpow_add]
  have h := (isRestriction_unit_subrank (tpow m T)).tprod (isRestriction_unit_subrank (tpow n T))
  rw [tprod_unit_unit] at h
  exact ((isRestriction_of_reindex _ _ _ _).trans h).reindex_source _ _ _

/-- `Q(T^{⊗ n}) ^ k ≤ Q(T^{⊗ (n k)})`. -/
theorem subrank_tpow_pow_le (T : Tensor R X Y Z) (n k : ℕ) :
    subrank (tpow n T) ^ k ≤ subrank (tpow (n * k) T) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact one_le_subrank_tpow_zero T
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (subrank_mul_le_subrank_tpow_add T (n * k) n)

/-- The roots `Q(T^{⊗ n}) ^ (1 / n)` are at most `rank T`. -/
private theorem bddAbove_subrank_tpow (T : Tensor R X Y Z) :
    BddAbove ((fun n : ℕ => (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  refine ⟨rank T, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : n ≠ 0 := by simp only [Set.mem_Ici] at hn; omega
  have h : (subrank (tpow n T) : ℝ) ≤ (rank T : ℝ) ^ n := by
    exact_mod_cast (subrank_le_rank _).trans (rank_le_iff.mpr ((rank_spec T).tpow n))
  calc (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹ ≤ ((rank T : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = rank T := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn0

/-- The **asymptotic subrank** `Q̃(T) = sup_{n ≥ 1} Q(T^{⊗ n}) ^ (1 / n)`
([Strassen][Strassen1988]; [Singh][Singh2026WRate], Section 2). Over a field it is also the limit
of the roots (`Cslib.Tensor.tendsto_subrank_tpow`). -/
noncomputable def asymptoticSubrank (T : Tensor R X Y Z) : ℝ :=
  sSup ((fun n : ℕ => (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

theorem subrank_tpow_rpow_le_asymptoticSubrank (T : Tensor R X Y Z) {n : ℕ} (hn : 1 ≤ n) :
    (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹ ≤ asymptoticSubrank T :=
  le_csSup (bddAbove_subrank_tpow T) ⟨n, hn, rfl⟩

omit [Nontrivial R] in
theorem asymptoticSubrank_le {T : Tensor R X Y Z} {c : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹ ≤ c) :
    asymptoticSubrank T ≤ c :=
  csSup_le ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ fun _ ⟨n, hn, hx⟩ => hx ▸ h n hn

theorem asymptoticSubrank_nonneg (T : Tensor R X Y Z) : 0 ≤ asymptoticSubrank T :=
  (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (subrank_tpow_rpow_le_asymptoticSubrank T le_rfl)

end Semiring

section Field

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

/-- A nonzero tensor over a field has subrank at least `1`: scaling one nonzero entry to `1`
restricts it to `unit 1`. -/
theorem one_le_subrank {T : Tensor K X Y Z} (hT : T ≠ 0) : 1 ≤ subrank T := by
  classical
  obtain ⟨x, y, z, hxyz⟩ : ∃ x y z, T x y z ≠ 0 := by
    by_contra! h
    exact hT (funext fun x => funext fun y => funext fun z => h x y z)
  refine isRestriction_unit_iff_le_subrank.1 ⟨incl fun _ => x, incl fun _ => y,
    Matrix.of fun _ z' => if z' = z then (T x y z)⁻¹ else 0, ?_⟩
  funext i j k
  simp [restrict, incl_apply, Fin.fin_one_eq_zero, hxyz]

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- The tensor powers of a nonzero tensor over a field are nonzero. -/
private theorem tpow_ne_zero {T : Tensor K X Y Z} (hT : T ≠ 0) (n : ℕ) : tpow n T ≠ 0 := by
  obtain ⟨x, y, z, hxyz⟩ : ∃ x y z, T x y z ≠ 0 := by
    by_contra! h
    exact hT (funext fun x => funext fun y => funext fun z => h x y z)
  intro h0
  have h := congrFun (congrFun (congrFun h0 fun _ => x) fun _ => y) fun _ => z
  simp [tpow_apply, hxyz] at h

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- The positive tensor powers of the zero tensor are zero. -/
private theorem tpow_zero_left {n : ℕ} (hn : n ≠ 0) : tpow n (0 : Tensor K X Y Z) = 0 :=
  funext fun _ => funext fun _ => funext fun _ => by
    rw [tpow_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) rfl

/-- **Fekete's lemma for the subrank**: the roots `Q(T^{⊗ n}) ^ (1 / n)` converge to the
asymptotic subrank. -/
theorem tendsto_subrank_tpow (T : Tensor K X Y Z) :
    Tendsto (fun n : ℕ => (subrank (tpow n T) : ℝ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (asymptoticSubrank T)) := by
  by_cases hT : T = 0
  · subst hT
    have hev : ∀ᶠ n : ℕ in atTop,
        (subrank (tpow n (0 : Tensor K X Y Z)) : ℝ) ^ (n : ℝ)⁻¹ = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [tpow_zero_left (by omega), subrank_zero, Nat.cast_zero,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))]
    have hQ : asymptoticSubrank (0 : Tensor K X Y Z) = 0 := by
      refine le_antisymm (asymptoticSubrank_le fun n hn => ?_) (asymptoticSubrank_nonneg _)
      rw [tpow_zero_left (by omega), subrank_zero, Nat.cast_zero,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))]
    rw [hQ]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · exact Cslib.ForMathlib.tendsto_rpow_inv_csSup_of_supermultiplicative
      (fun n => by exact_mod_cast one_le_subrank (tpow_ne_zero hT n))
      (fun m n => by exact_mod_cast subrank_mul_le_subrank_tpow_add T m n)
      (bddAbove_subrank_tpow T)

/-- The asymptotic subrank is at most the asymptotic rank. -/
theorem asymptoticSubrank_le_asymptoticRank (T : Tensor K X Y Z) :
    asymptoticSubrank T ≤ asymptoticRank T :=
  le_of_tendsto_of_tendsto' (tendsto_subrank_tpow T) (tendsto_rank_tpow T) fun n =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast subrank_le_rank _) (by positivity)

end Field

end Cslib.Tensor
