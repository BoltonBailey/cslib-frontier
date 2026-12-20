/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Caterpillar
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Integer coefficient budgets and nonnegative majorization for caterpillar decompositions

Differentiating an integer set-multilinear circuit `C : SMCircuit ℤ d t` can move folded scalar
constants across factors, so individual factors need not obey `2 ^ (|S| * β * (Δ + 1))`. This
module establishes two complementary global bounds:

1. An inductive gatewise budget predicate `SMCircuit.HasBudget`, initialized to
   `stdBudget C β i = 2 ^ (|B(i)| * β * (depthAt i + 1)) ≤ 2 ^ (d * β * (Δ + 1))` when `β ≥ 1`
   and all constants satisfy `|c| ≤ 2 ^ β`. Formal differentiation `diffAt` preserves the **exact
   same** gatewise budget (`hasBudget_diffAt`), bounding all folded constants (including
   unreachable gates) and all monomial coefficients across every factor of `caterpillarDecomp`.
2. Nonnegative majorization (`SMCircuit.absCircuit` and `SMCircuit.DomBy`): replacing every scalar
   constant `c` by `|c| ≥ 0` keeps pivot selection identical, so `caterpillarDecomp` produces
   factor-by-factor dominating nonnegative circuits with identical block partitions
   (`caterpillarDecomp_domBy`) to bound intermediate contraction
   tensors and the sum of absolute pairwise inner products.

## Main definitions

* `Cslib.Circuits.Arithmetic.SetMultilinearPIT.SMCircuit.HasConstBound`: gate constant cap `2 ^ β`.
* `SMCircuit.HasBudget`, `SMCircuit.stdBudget`: differentiation-invariant gatewise magnitude budget.
* `SMCircuit.DomGate`, `SMCircuit.DomBy`, `SMCircuit.absCircuit`: nonnegative circuit majorization.

## Main results

* `SMCircuit.hasBudget_stdBudget`, `SMCircuit.stdBudget_le`: initial budget for `β ≥ 1`.
* `SMCircuit.const_natAbs_le_of_hasBudget`, `SMCircuit.coeff_polyAt_natAbs_le_of_hasBudget`:
  all gate constants (including dead gates) and monomial coefficients obey the budget.
* `SMCircuit.hasBudget_diffAt`, `SMCircuit.hasBudget_caterpillarDecomp`: budget invariance across
  every differentiation step and output factor.
* `SMCircuit.coeff_poly_abs_le_of_domBy`, `SMCircuit.caterpillarDecomp_domBy`: coefficientwise and
  factor-by-factor domination by `C.absCircuit`.
-/

public section

namespace Cslib.Circuits.Arithmetic.SetMultilinearPIT

open Finset

namespace SMCircuit

variable {d t : ℕ}

/-! ### Integer coefficient budgets and nonnegative majorizing circuit -/

/-- Every leaf/scaling constant in an integer circuit `C` has magnitude at most `2 ^ β`. -/
@[expose] def HasConstBound (C : SMCircuit ℤ d t) (β : ℕ) : Prop :=
  ∀ i : Fin C.size, match C.gates i with
    | .var _ _ c => c.natAbs ≤ 2 ^ β
    | .scale _ c => c.natAbs ≤ 2 ^ β
    | _ => True

/-- Inductive multiplicative-additive magnitude budget preserved verbatim by `diffAt`, bounding
every scalar constant (including unreachable folded constants) and every monomial coefficient. -/
@[expose] def HasBudget (C : SMCircuit ℤ d t) (budget : Fin C.size → ℕ) : Prop :=
  (∀ i, 1 ≤ budget i) ∧
  ∀ i : Fin C.size, match C.gates i with
    | .var _ _ c => c.natAbs ≤ budget i
    | .zero _ => True
    | .scale g c => c.natAbs * budget (liftChild g) ≤ budget i
    | .add g₁ g₂ => budget (liftChild g₁) + budget (liftChild g₂) ≤ budget i
    | .mul g₁ g₂ => budget (liftChild g₁) * budget (liftChild g₂) ≤ budget i

/-- Standard bit-length budget `2 ^ (|B(i)| * β * (depthAt i + 1))`. -/
@[expose] def stdBudget (C : SMCircuit ℤ d t) (β : ℕ) (i : Fin C.size) : ℕ :=
  2 ^ ((C.blocks i).card * β * (C.depthAt i + 1))

/-- Gatewise upper bound `C.stdBudget β i ≤ 2 ^ (d * β * (C.depth + 1))`. -/
theorem stdBudget_le (C : SMCircuit ℤ d t) (β : ℕ) (i : Fin C.size) :
    C.stdBudget β i ≤ 2 ^ (d * β * (C.depth + 1)) :=
  Nat.pow_le_pow_right (by norm_num) <|
    Nat.mul_le_mul (Nat.mul_le_mul_right β ((Finset.card_le_univ _).trans_eq (Finset.card_fin d)))
      (Nat.succ_le_succ (C.depthAt_le_depth i))

/-- Every integer circuit with constant bound `2 ^ β` (`β ≥ 1`) and no degree-zero multiplication
gates satisfies `HasBudget (stdBudget C β)`. -/
theorem hasBudget_stdBudget (C : SMCircuit ℤ d t) {β : ℕ} (hβ : 1 ≤ β)
    (hcb : C.HasConstBound β) : C.HasBudget (C.stdBudget β) := by
  refine ⟨fun i => Nat.one_le_pow _ 2 (by norm_num), fun i => ?_⟩
  have ht := C.typed i
  have hc := hcb i
  have hd_unfold := C.depthAt_eq i
  cases hg : C.gates i with
  | var j v c =>
    rw [hg] at hc ht hd_unfold
    simpa [stdBudget, ht, hd_unfold] using hc
  | zero _ => trivial
  | scale g c =>
    rw [hg] at hc ht hd_unfold
    refine ((Nat.mul_le_mul_right _ hc).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [ht, hd_unfold]; dsimp only
    have := Nat.le_mul_of_pos_left β (Finset.card_pos.mpr (C.blocks_nonempty (liftChild g)))
    rw [mul_add ((C.blocks (liftChild g)).card * β) (C.depthAt (liftChild g) + 1) 1, mul_one]
    omega
  | add g₁ g₂ =>
    rw [hg] at ht hd_unfold
    set m := max (C.depthAt (liftChild g₁)) (C.depthAt (liftChild g₂))
    have hle {g : Fin i.val} (hb : C.blocks i = C.blocks (liftChild g))
        (hm : C.depthAt (liftChild g) ≤ m) :
        C.stdBudget β (liftChild g) ≤ 2 ^ ((C.blocks i).card * β * (m + 1)) :=
      hb ▸ Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))
    refine ((Nat.add_le_add (hle ht.1 (le_max_left _ _))
      (hle (ht.1.trans ht.2) (le_max_right _ _))).trans_eq
        ((two_mul _).symm.trans (pow_succ' 2 _).symm)).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)
    have hBβ := Nat.mul_pos (Finset.card_pos.mpr (C.blocks_nonempty i)) hβ
    rw [hd_unfold]
    dsimp only
    rw [mul_add ((C.blocks i).card * β) (m + 1) 1, mul_one]
    omega
  | mul g₁ g₂ =>
    rw [hg] at ht hd_unfold
    refine (pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [ht.2, Finset.card_union_of_disjoint ht.1, hd_unfold]; dsimp only
    refine (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left _ (C.depthAt (liftChild g₂))) 1))
      (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (le_max_right (C.depthAt (liftChild g₁)) _) 1))).trans ?_
    rw [← add_mul, ← add_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Every scalar constant in a budgeted circuit (including unreachable gates) obeys
`|c| ≤ budget i`.
-/
theorem const_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (i : Fin C.size) :
    match C.gates i with
    | .var _ _ c => c.natAbs ≤ budget i
    | .scale _ c => c.natAbs ≤ budget i
    | _ => True := by
  have hi := hb.2 i
  cases hg : C.gates i <;> rw [hg] at hi <;>
    first | trivial | exact (Nat.le_mul_of_pos_right _ (hb.1 _)).trans hi

/-- Every formal scalar derivative produced by `scalarDeriv` satisfies `|κ(i)| ≤ budget i`. -/
theorem scalarDeriv_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    (C.scalarDeriv killed u i).natAbs ≤ budget i := by
  rw [scalarDeriv_eq]
  split_ifs <;> try exact Nat.zero_le _
  · exact hb.1 i
  · have hi := hb.2 i
    cases hg : C.gates i <;> rw [hg] at hi <;> try exact Nat.zero_le _
    · rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul_left _ (scalarDeriv_natAbs_le_of_hasBudget hb killed u _)).trans hi
    · exact (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add
        (scalarDeriv_natAbs_le_of_hasBudget hb killed u _)
        (scalarDeriv_natAbs_le_of_hasBudget hb killed u _)).trans hi
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- `diffAt` preserves `HasBudget` with the exact same gatewise budget function (including all
folded scalar constants on unreachable gates). -/
theorem hasBudget_diffAt {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (killed : Finset (Fin C.size)) (u : Fin C.size) :
    (C.diffAt killed u).HasBudget budget := by
  refine ⟨hb.1, fun i => ?_⟩
  have hi := hb.2 i
  dsimp only [diffAt]
  split_ifs <;> try trivial
  · cases hg : C.gates i <;> rw [hg] at hi <;> try trivial
    dsimp only
    split_ifs <;> try trivial
    · exact (Nat.mul_le_mul_right _ (scalarDeriv_natAbs_le_of_hasBudget hb killed u _)).trans hi
    · dsimp only at hi
      exact (Nat.mul_le_mul_right _ (scalarDeriv_natAbs_le_of_hasBudget hb killed u _)).trans
        (by rwa [mul_comm])
  · cases hg : C.gates i <;> rw [hg] at hi <;> exact hi

/-- Every monomial coefficient of gate `i` in a budgeted circuit satisfies
`|[x^m] polyAt i| ≤ budget i`.
-/
theorem coeff_polyAt_natAbs_le_of_hasBudget {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (i : Fin C.size) (m : (Fin d × Fin t) →₀ ℕ) :
    ((C.polyAt i).coeff m).natAbs ≤ budget i := by
  have hi := hb.2 i
  have ht := C.typed i
  rw [polyAt_eq]
  cases hg : C.gates i <;> rw [hg] at hi ht
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp [hi]
  · simp
  · rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]
    exact (Nat.mul_le_mul_left _ (coeff_polyAt_natAbs_le_of_hasBudget hb _ m)).trans hi
  · rw [AddMonoidAlgebra.coeff_add]
    exact (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add
      (coeff_polyAt_natAbs_le_of_hasBudget hb _ m)
      (coeff_polyAt_natAbs_le_of_hasBudget hb _ m)).trans hi
  · rcases coeff_mul_eq_zero_or_split ht.1 (C.isSetMultilinear_polyAt _)
      (C.isSetMultilinear_polyAt _) m with h0 | ⟨m₁, m₂, hsp⟩
    · simp [h0]
    · rw [hsp, Int.natAbs_mul]
      exact (Nat.mul_le_mul (coeff_polyAt_natAbs_le_of_hasBudget hb _ m₁)
        (coeff_polyAt_natAbs_le_of_hasBudget hb _ m₂)).trans hi
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Every factor circuit produced by `caterpillarDecomp C D` inherits the exact gatewise `budget`
of `C` (combining with `hasBudget_stdBudget`, `stdBudget_le`, `const_natAbs_le_of_hasBudget`, and
`coeff_polyAt_natAbs_le_of_hasBudget` yields `2 ^ (d * β * (C.depth + 1))`). -/
theorem hasBudget_caterpillarDecomp {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) (D : ℕ) :
    ∀ term ∈ C.caterpillarDecomp D, ∀ F ∈ term,
      ∃ hsz : F.size = C.size, F.HasBudget (fun i => budget ⟨i.val, hsz ▸ i.isLt⟩) := by
  rw [caterpillarDecomp_eq]
  intro term hterm F hF
  split_ifs at hterm with hcond
  · obtain ⟨⟨⟨killed, u⟩, _⟩, _, hterm'⟩ := List.mem_flatMap.mp hterm
    dsimp only at hterm'
    split_ifs at hterm' with hss
    · obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hterm'
      rcases List.mem_cons.mp hF with rfl | hFr
      · refine ⟨rfl, hb.1, fun i => ?_⟩
        have hi := hb.2 i
        cases hg : C.gates i <;> rw [hg] at hi <;> exact hi
      · exact hasBudget_caterpillarDecomp (hasBudget_diffAt hb killed u) D rest hrest F hFr
    · cases hterm'
  · obtain rfl := List.mem_singleton.mp hterm
    obtain rfl := List.mem_singleton.mp hF
    exact ⟨rfl, hb⟩
termination_by (C.blocks C.root).card
decreasing_by
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]; rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

/-- Gatewise domination `|c| ≤ c⁺` with `0 ≤ c⁺` and identical gate structure. -/
@[expose] def DomGate {i : ℕ} : SMGate ℤ d t i → SMGate ℤ d t i → Prop
  | .var j₁ v₁ c₁, .var j₂ v₂ c₂ => j₁ = j₂ ∧ v₁ = v₂ ∧ |c₁| ≤ c₂
  | .zero B₁, .zero B₂ => B₁ = B₂
  | .scale g₁ c₁, .scale g₂ c₂ => g₁ = g₂ ∧ |c₁| ≤ c₂
  | .add a₁ b₁, .add a₂ b₂ => a₁ = a₂ ∧ b₁ = b₂
  | .mul a₁ b₁, .mul a₂ b₂ => a₁ = a₂ ∧ b₁ = b₂
  | _, _ => False

/-- Circuit domination: `Cpos` has the same size, root, block types, and gate topology as `C`,
with nonnegative constants satisfying `|c| ≤ c⁺` at every gate. -/
structure DomBy (C Cpos : SMCircuit ℤ d t) : Prop where
  /-- Identical gate count. -/
  hsize : C.size = Cpos.size
  /-- Identical root index. -/
  hroot : C.root.val = Cpos.root.val
  /-- Identical block-set annotation at every index. -/
  hblocks : ∀ i : Fin C.size, C.blocks i = Cpos.blocks ⟨i.val, hsize ▸ i.isLt⟩
  /-- Identical gate shape with `|c| ≤ c⁺` on every leaf and scalar gate. -/
  hgates : ∀ i : Fin C.size, DomGate (C.gates i) (Cpos.gates ⟨i.val, hsize ▸ i.isLt⟩)

/-- Replace every scalar constant `c` of an integer circuit `C` by `|c| ≥ 0`. -/
@[expose] def absCircuit (C : SMCircuit ℤ d t) : SMCircuit ℤ d t :=
  C.mapConsts abs

theorem domBy_absCircuit (C : SMCircuit ℤ d t) : DomBy C C.absCircuit where
  hsize := rfl
  hroot := rfl
  hblocks _ := rfl
  hgates i := by cases h : C.gates i <;> simp [absCircuit, mapConsts, mapGate, h, DomGate]

theorem hasBudget_absCircuit {C : SMCircuit ℤ d t} {budget : Fin C.size → ℕ}
    (hb : C.HasBudget budget) : C.absCircuit.HasBudget budget :=
  ⟨hb.1, fun i => by
    have hi := hb.2 i
    cases h : C.gates i <;> rw [h] at hi <;>
      simp_all [absCircuit, mapConsts, mapGate, Int.natAbs_abs]⟩

/-- Monomial coefficients of `C` are bounded in absolute value by those of a dominating `Cpos`. -/
theorem coeff_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (i : Fin C.size) (m : (Fin d × Fin t) →₀ ℕ) :
    |(C.polyAt i).coeff m| ≤ (Cpos.polyAt ⟨i.val, hd.hsize ▸ i.isLt⟩).coeff m := by
  have hg := hd.hgates i
  rw [polyAt_eq C i, polyAt_eq Cpos ⟨i.val, hd.hsize ▸ i.isLt⟩]
  cases h1 : C.gates i <;> cases h2 : Cpos.gates ⟨i.val, hd.hsize ▸ i.isLt⟩ <;>
    rw [h1, h2] at hg <;> try exact False.elim hg
  · rcases hg with ⟨rfl, rfl, hc⟩
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs <;> simp [hc]
  · simp
  · rcases hg with ⟨rfl, hc⟩
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, abs_mul]
    exact mul_le_mul hc (coeff_abs_le_of_domBy hd _ m) (abs_nonneg _) ((abs_nonneg _).trans hc)
  · rcases hg with ⟨rfl, rfl⟩
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    exact (abs_add_le _ _).trans
      (add_le_add (coeff_abs_le_of_domBy hd _ m) (coeff_abs_le_of_domBy hd _ m))
  · rcases hg with ⟨rfl, rfl⟩
    rename_i g₁ g₂
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    have ih1 := coeff_abs_le_of_domBy hd (liftChild g₁) p.1
    exact mul_le_mul ih1 (coeff_abs_le_of_domBy hd (liftChild g₂) p.2)
      (abs_nonneg _) ((abs_nonneg _).trans ih1)
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Root coefficientwise absolute-value bound under `DomBy`. -/
theorem coeff_poly_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (m : (Fin d × Fin t) →₀ ℕ) :
    |C.poly.coeff m| ≤ Cpos.poly.coeff m := by
  have h := coeff_abs_le_of_domBy hd C.root m
  rwa [show (⟨C.root.val, hd.hsize ▸ C.root.isLt⟩ : Fin Cpos.size) = Cpos.root from
    Fin.ext hd.hroot] at h

private theorem scalarDeriv_abs_le_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (killed : Finset (Fin C.size)) (u i : Fin C.size) :
    |C.scalarDeriv killed u i| ≤
      Cpos.scalarDeriv (killed.image fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩)
        ⟨u.val, hd.hsize ▸ u.isLt⟩ ⟨i.val, hd.hsize ▸ i.isLt⟩ := by
  have hfinj :
      Function.Injective (fun k : Fin C.size => (⟨k.val, hd.hsize ▸ k.isLt⟩ : Fin Cpos.size)) :=
    Fin.cast_injective hd.hsize
  rw [scalarDeriv_eq C, scalarDeriv_eq Cpos]
  simp only [hfinj.mem_finset_image, hfinj.eq_iff, ← hd.hblocks i, ← hd.hblocks u]
  split_ifs <;> try (first | exact abs_zero.le | exact abs_one.le)
  have hg := hd.hgates i
  cases h1 : C.gates i <;> cases h2 : Cpos.gates ⟨i.val, hd.hsize ▸ i.isLt⟩ <;>
    rw [h1, h2] at hg <;> try (first | exact False.elim hg | exact abs_zero.le)
  · rcases hg with ⟨rfl, hc⟩
    rw [abs_mul]
    exact mul_le_mul hc (scalarDeriv_abs_le_of_domBy hd killed u _)
      (abs_nonneg _) ((abs_nonneg _).trans hc)
  · rcases hg with ⟨rfl, rfl⟩
    exact (abs_add_le _ _).trans (add_le_add
      (scalarDeriv_abs_le_of_domBy hd killed u _)
      (scalarDeriv_abs_le_of_domBy hd killed u _))
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

private theorem domBy_diffAt {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos)
    (killed : Finset (Fin C.size)) (u : Fin C.size) :
    DomBy (C.diffAt killed u)
      (Cpos.diffAt (killed.image fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩)
        ⟨u.val, hd.hsize ▸ u.isLt⟩) := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hfinj : Function.Injective f := Fin.cast_injective hd.hsize
  refine ⟨hd.hsize, hd.hroot,
    fun i => by dsimp only [diffAt]; rw [← hd.hblocks u, ← hd.hblocks i], fun i0 => ?_⟩
  let i : Fin C.size := i0
  change DomGate ((C.diffAt killed u).gates i) ((Cpos.diffAt (killed.image f) (f u)).gates (f i))
  rw [diffAt_gates C, diffAt_gates Cpos]
  simp only [f, ← hd.hblocks u, ← hd.hblocks i, hfinj.mem_finset_image]
  split_ifs <;> try (first | rfl | exact hd.hgates i)
  have hg := hd.hgates i
  cases h1 : C.gates i <;> cases h2 : Cpos.gates (f i) <;>
    rw [h1, h2] at hg <;> try (first | exact False.elim hg | rfl | exact hg)
  rcases hg with ⟨rfl, rfl⟩
  have hbl (g : Fin i.val) : Cpos.blocks (liftChild (i := f i) g) = C.blocks (liftChild g) :=
    (hd.hblocks (liftChild g)).symm
  dsimp only
  simp only [hbl]
  split_ifs <;> (first | rfl | exact ⟨rfl, rfl⟩ |
    exact ⟨rfl, scalarDeriv_abs_le_of_domBy hd killed u _⟩)

private theorem pivotList_map_of_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos) (D : ℕ) :
    Cpos.pivotList D = (C.pivotList D).map fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩ := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hrange : List.finRange Cpos.size = (List.finRange C.size).map f :=
    List.ext_getElem (by simp [hd.hsize]) fun _ _ _ => Fin.ext (by simp [f])
  rw [pivotList, pivotList, hrange, List.filter_map]
  refine congrArg (List.map f) (List.filter_congr fun i _ => ?_)
  have hroot_eq : Cpos.blocks Cpos.root = C.blocks C.root := by
    rw [← show f C.root = Cpos.root from Fin.ext hd.hroot, ← hd.hblocks C.root]
  change Cpos.isPivotGate D (f i) = C.isPivotGate D i
  unfold isPivotGate
  have hg : DomGate (C.gates i) (Cpos.gates (f i)) := hd.hgates i
  generalize C.gates i = g₁ at hg ⊢
  generalize Cpos.gates (f i) = g₂ at hg ⊢
  cases g₁ <;> cases g₂
  all_goals try exact False.elim hg
  · rcases hg with ⟨rfl, rfl, _⟩
    split_ifs <;> simp [hroot_eq]
  · rfl
  · rfl
  · rfl
  · rcases hg with ⟨rfl, rfl⟩
    have hbl (g : Fin i.val) : Cpos.blocks (liftChild (i := f i) g) = C.blocks (liftChild g) :=
      (hd.hblocks (liftChild g)).symm
    split_ifs
    · simp only [f, hroot_eq, ← hd.hblocks i, hbl]
    · rfl

private theorem scanKilled_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (acc : Finset α) (l : List α) :
    scanKilled (acc.image f) (l.map f) =
      (scanKilled acc l).map fun p => (p.1.image f, f p.2) := by
  induction l generalizing acc with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, scanKilled, ← Finset.image_insert]
    exact congrArg _ (ih (insert u acc))

/-- Running `caterpillarDecomp` on `C` and any dominating nonnegative circuit `Cpos` (in
particular `C.absCircuit`) produces factor-by-factor dominating decompositions with identical
shapes and block partitions. -/
theorem caterpillarDecomp_domBy {C Cpos : SMCircuit ℤ d t} (hd : DomBy C Cpos) (D : ℕ) :
    List.Forall₂ (List.Forall₂ DomBy) (C.caterpillarDecomp D) (Cpos.caterpillarDecomp D) := by
  let f : Fin C.size → Fin Cpos.size := fun k => ⟨k.val, hd.hsize ▸ k.isLt⟩
  have hroot_eq : Cpos.blocks Cpos.root = C.blocks C.root := by
    rw [← show f C.root = Cpos.root from Fin.ext hd.hroot, ← hd.hblocks C.root]
  rw [caterpillarDecomp_eq C, caterpillarDecomp_eq Cpos, hroot_eq]
  split_ifs with hcond
  · have hscan : scanKilled ∅ (Cpos.pivotList D) =
        (scanKilled ∅ (C.pivotList D)).map fun p => (p.1.image f, f p.2) := by
      rw [pivotList_map_of_domBy hd D, ← Finset.image_empty (f := f)]
      exact scanKilled_map f ∅ (C.pivotList D)
    refine List.rel_flatMap (R := fun a b => b.val = (a.val.1.image f, f a.val.2))
      (List.forall₂_iff_get.mpr ⟨by simp [hscan], fun _ _ _ => by simp [hscan]⟩) fun {a b} heq => ?_
    rcases a with ⟨⟨killed, u⟩, _⟩
    rcases b with ⟨⟨killed', u'⟩, _⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only
    rw [← hd.hblocks u]
    split_ifs with hss
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact (caterpillarDecomp_domBy (domBy_diffAt hd killed u) D).imp fun _ _ hr =>
        .cons ⟨hd.hsize, rfl, hd.hblocks, hd.hgates⟩ hr
    · exact .nil
  · exact .cons (.cons hd .nil) .nil
termination_by (C.blocks C.root).card
decreasing_by
  change ((C.diffAt killed u).blocks C.root).card < (C.blocks C.root).card
  dsimp only [diffAt]; rw [ite_eq_left hss]
  exact Finset.card_lt_card (Finset.sdiff_ssubset hss.subset (C.blocks_nonempty u))

end SMCircuit

end Cslib.Circuits.Arithmetic.SetMultilinearPIT
