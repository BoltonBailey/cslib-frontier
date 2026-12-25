/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
public import CslibFrontier.Logics.Propositional.Algebraic.CNF
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Basic.Real.Basic

/-!
# Succinct polynomials in dual variables

A succinct polynomial in the dual variables `x_v` and `x̄_v` of a finite set of Boolean variables is
a multilinear polynomial none of whose monomials contains both `x_v` and `x̄_v`. Each monomial of
such a polynomial is determined by the partial assignment that makes it equal to `1`, so this module
represents a succinct polynomial over `R` by a function on partial assignments
(`Cslib.BitString.PartialAssignment`, the *cubes*), namely its table of coefficients. In the twin
variables `Literal V` of `Cslib.Logic.PL.Clause.toPoly`, the variable `x_v` is `X (v, true)` and
`x̄_v` is `X (v, false)`; a variable `X (v, b)` is `1` exactly when `v` has the value `b`.

The module provides the operations used to split a polynomial along one variable (the parts
`P_{v,*}`, `P_{v,0}`, `P_{v,1}` of [Braulov, Filmus, Smal, §3][BraulovFilmusSmal2026]), their
effect on sparsity, and the two evaluations: the polynomial in `MvPolynomial (Literal V) R`, and its
value at the valid assignments, those with `x̄_v = 1 - x_v`.

## Main definitions

* `Cslib.Logic.PL.Hitting.cubePoly`: the monomial of a partial assignment.
* `Cslib.Logic.PL.Hitting.toPoly`: the polynomial of a table of coefficients.
* `Cslib.Logic.PL.Hitting.val`: its value at a valid assignment.
* `Cslib.Logic.PL.Hitting.sparsity`: the number of nonzero coefficients.
* `Cslib.Logic.PL.Hitting.part`, `Cslib.Logic.PL.Hitting.ext`: the parts of a polynomial along a
  variable, and the multiplication of a polynomial free of the variable by `x_v` or `x̄_v`.

## Main results

* `Cslib.Logic.PL.Hitting.eq_part_add_ext`: a polynomial is the sum of its three parts along a
  variable.
* `Cslib.Logic.PL.Hitting.val_update`: the value at a valid assignment with `v` set to `b` is the
  value of two parts.
* `Cslib.Logic.PL.Hitting.exists_card_pos`: a nonzero table that vanishes at every valid assignment
  has a nonzero coefficient on a cube that fixes a variable.
* `Cslib.Logic.PL.Hitting.toPoly_ext`: multiplying a table free of `k` by `x_k` or `x̄_k` multiplies
  its polynomial.
* `Cslib.Logic.PL.Hitting.eval_toPoly`: the polynomial of a table evaluates to its value.
* `Cslib.Logic.PL.Hitting.sparsity_part_sum`: the sparsities of the three parts add up to the
  sparsity.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*, arXiv:2612.37676,
  Section 3][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Function Cslib.BitString

section Plain

variable {V : Type*}

/-- A table is free of `k` when no cube with a nonzero coefficient fixes `k`. -/
def Free {R : Type*} [Zero R] (k : V) (Q : PartialAssignment V → R) : Prop := ∀ c, Q c ≠ 0
    → c k = none

/-- A table is supported on `S` when every cube with a nonzero coefficient fixes only
variables of `S`. -/
def Supp {R : Type*} [Zero R] (S : Finset V) (P : PartialAssignment V → R) : Prop :=
  ∀ c, P c ≠ 0 → ∀ v, v ∉ S → c v = none

end Plain

section Decidable

variable {V : Type*} [DecidableEq V]

/-- The part of a table along the variable `k`: the cubes that leave `k` free, with the cubes
fixing `k` to `o` read through the substitution `k ↦ o`. For `o = none` this is the part of the
polynomial not involving `k`, and for `o = some b` it is the coefficient of the variable `X (k, b)`
(the parts `P_{k,*}`, `P_{k,0}`, `P_{k,1}` of the source). -/
def part {R : Type*} [Zero R] (P : PartialAssignment V → R) (k : V) (o : Option Bool)
    : PartialAssignment V → R :=
  fun c => if c k = none then P (update c k o) else 0

/-- Multiplication of a table by `X (k, b)`, for a table free of `k`. -/
def ext {R : Type*} [Zero R] (k : V) (b : Bool) (Q : PartialAssignment V → R) : PartialAssignment V
    → R :=
  fun c => if c k = some b then Q (update c k none) else 0

variable {R : Type*}

theorem part_none [Zero R] (P : PartialAssignment V → R) (k : V) (c : PartialAssignment V)
    (h : c k = none) :
    part P k none c = P c := by
  simp [part, h, (show update c k _ = c from Function.update_eq_self_iff.2 h.symm)]

theorem free_part [Zero R] (P : PartialAssignment V → R) (k : V) (o : Option Bool) :
    Free k (part P k o) := by
  intro c hc
  by_contra h
  exact hc (by simp [part, h])

/-- A table is the sum of its three parts along a variable. -/
theorem eq_part_add_ext [AddCommMonoid R] (P : PartialAssignment V → R) (k : V) :
    P = part P k none + ext k false (part P k (some false)) +
      ext k true (part P k (some true)) := by
  funext c
  simp only [Pi.add_apply, part, ext]
  rcases h : c k with _ | b
  · simp [(show update c k _ = c from Function.update_eq_self_iff.2 h.symm)]
  · cases b
    · simp [update_idem, (show update c k _ = c from Function.update_eq_self_iff.2 h.symm)]
    · simp [update_idem, (show update c k _ = c from Function.update_eq_self_iff.2 h.symm)]

private theorem agrees_update_of_eq_none {c : PartialAssignment V} {σ : V → Bool} {k : V}
    (h : c k = none) (b : Bool) : c.Agrees (update σ k b) ↔ c.Agrees σ := by
  unfold PartialAssignment.Agrees
  refine forall_congr' fun v => forall_congr' fun b' => ?_
  by_cases hv : v = k
  · subst hv; simp [h]
  · simp [update_of_ne hv]

private theorem agrees_update_some {c : PartialAssignment V} {σ : V → Bool} {k : V}
    (h : c k = none) (b b' : Bool) :
    PartialAssignment.Agrees (update c k (some b')) (update σ k b) ↔ b' = b ∧ c.Agrees σ := by
  rw [PartialAssignment.agrees_update_iff_of_eq_none h, agrees_update_of_eq_none h, update_self]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩

theorem ext_add [AddZeroClass R] (k : V) (b : Bool) (P Q : PartialAssignment V → R) :
    ext k b (P + Q) = ext k b P + ext k b Q := by
  funext c; simp only [ext, Pi.add_apply]; split_ifs <;> simp

theorem ext_neg [SubtractionMonoid R] (k : V) (b : Bool) (P : PartialAssignment V → R) :
    ext k b (-P) = -ext k b P := by
  funext c; simp only [ext, Pi.neg_apply]; split_ifs <;> simp

theorem ext_sub [AddGroup R] (k : V) (b : Bool) (P Q : PartialAssignment V → R) :
    ext k b (P - Q) = ext k b P - ext k b Q := by
  funext c; simp only [ext, Pi.sub_apply]; split_ifs <;> simp

theorem ext_zero [Zero R] (k : V) (b : Bool) : ext k b (0 : PartialAssignment V → R) = 0 := by
  funext c; simp [ext]

theorem ext_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι) (k : V) (b : Bool)
    (Q : ι → PartialAssignment V → R) : ext k b (∑ i ∈ s, Q i) = ∑ i ∈ s, ext k b (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ext_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ext_add, ih]

end Decidable

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The monomial of a partial assignment: the product of `x_v` for `v` fixed to `true` and `x̄_v`
for `v` fixed to `false`, as the variable `X (v, b)` of `Literal V`. -/
noncomputable def cubePoly (R : Type*) [CommSemiring R] (c : PartialAssignment V) :
    MvPolynomial (Literal V) R :=
  ∏ v, (c v).elim 1 fun b => X (v, b)

private theorem cubePoly_update_none (R : Type*) [CommSemiring R] (c : PartialAssignment V)
    (k : V) (h : c k = none) (b : Bool) :
    cubePoly R (update c k (some b)) = X (k, b) * cubePoly R c := by
  unfold cubePoly
  have key : ∀ d : PartialAssignment V,
      (∏ v, (d v).elim (1 : MvPolynomial (Literal V) R) fun b => X (v, b)) =
      (d k).elim 1 (fun b => X (k, b)) *
        ∏ v ∈ Finset.univ.erase k, (d v).elim 1 fun b => X (v, b) :=
    fun d => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [key, key c, update_self, h]
  simp only [Option.elim_some, Option.elim_none, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hv)]

omit [DecidableEq V] in
private theorem eval_cubePoly (R : Type*) [CommSemiring R] (c : PartialAssignment V)
    (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (cubePoly R c) =
      if c.Agrees σ then 1 else 0 := by
  unfold cubePoly
  rw [map_prod (MvPolynomial.eval (Literal.toPolyAssignment R σ))]
  by_cases h : c.Agrees σ
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun v _ => ?_
    rcases hv : c v with _ | b
    · simp
    · simp [Literal.toPolyAssignment, Literal.eval, h v b hv]
  · simp only [h, ↓reduceIte]
    unfold PartialAssignment.Agrees at h
    push Not at h
    obtain ⟨v, b, hv, hb⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp [hv, Literal.toPolyAssignment, Literal.eval, hb]

variable {R : Type*}

open scoped Classical in
/-- The sparsity of a table of coefficients: the number of nonzero coefficients. -/
noncomputable def sparsity [Zero R] (P : PartialAssignment V → R) : ℕ :=
  (Finset.univ.filter fun c => P c ≠ 0).card

/-- The polynomial in the twin variables `Literal V` with the given coefficients. -/
noncomputable def toPoly [CommSemiring R] (P : PartialAssignment V → R) : MvPolynomial
    (Literal V) R :=
  ∑ c, C (P c) * cubePoly R c

/-- The value of a table of coefficients at the valid assignment of `σ`, where `x_v = σ v` and
`x̄_v = 1 - σ v`. -/
def val [AddCommMonoid R] (P : PartialAssignment V → R) (σ : V → Bool) : R :=
  ∑ c, if c.Agrees σ then P c else 0

/-- A table vanishes when its value is `0` at every valid assignment. -/
def Vanishes [AddCommMonoid R] (P : PartialAssignment V → R) : Prop := ∀ σ, val P σ = 0

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- The cubes fixing `k` to `b` are in bijection with the cubes leaving `k` free. -/
private theorem sum_ite_some (g : PartialAssignment V → M) (k : V) (b : Bool) :
    ∑ c, (if c k = some b then g c else 0) =
      ∑ c, if c k = none then g (update c k (some b)) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => update c k none) (fun c => update c k (some b))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp
  · intro c hc; simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [update_idem, ← hc, update_eq_self]

/-- A sum over all cubes is the sum over the cubes leaving `k` free of the values at the cube and
at its two extensions fixing `k`. -/
private theorem sum_split (g : PartialAssignment V → M) (k : V) :
    ∑ c, g c = (∑ c, if c k = none then g c else 0) +
      (∑ c, if c k = none then g (update c k (some false)) else 0) +
      ∑ c, if c k = none then g (update c k (some true)) else 0 := by
  rw [← sum_ite_some g k false, ← sum_ite_some g k true, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases h : c k with _ | b
  · simp
  · cases b <;> simp

private theorem sum_comp_part [Zero R] (G : R → M) (hG : G 0 = 0) (P : PartialAssignment V → R)
    (k : V) :
    ∑ c, G (P c) = ∑ c, G (part P k none c) + ∑ c, G (part P k (some false) c) +
      ∑ c, G (part P k (some true) c) := by
  have e : ∀ o, ∑ c, G (part P k o c) = ∑ c, if c k = none then G (P (update c k o)) else 0 :=
    fun o => Finset.sum_congr rfl fun c _ => by unfold part; split_ifs <;> simp [hG]
  rw [e, e, e, sum_split (fun c => G (P c)) k]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [(show update c k _ = c from Function.update_eq_self_iff.2 h.symm)]
  · rfl

end Sums

open scoped Classical in
theorem sparsity_part_sum [Zero R] (P : PartialAssignment V → R) (k : V) :
    sparsity (part P k none) + sparsity (part P k (some false)) +
      sparsity (part P k (some true)) = sparsity P := by
  unfold sparsity
  simp only [Finset.card_filter]
  exact (sum_comp_part (fun x : R => if x ≠ 0 then 1 else 0) (by simp) P k).symm

open scoped Classical in
theorem sparsity_part_none [Zero R] (P : PartialAssignment V → R) (k : V) :
    sparsity (part P k none) = (Finset.univ.filter fun c => P c ≠ 0 ∧ c k = none).card := by
  unfold sparsity
  congr 1
  ext c
  by_cases h : c k = none
  · simp [part_none P k c h, h]
  · simp [part, h]

open scoped Classical in
theorem sparsity_add_le [AddCommMonoid R] (P Q : PartialAssignment V → R) :
    sparsity (P + Q) ≤ sparsity P + sparsity Q := by
  unfold sparsity
  refine le_trans (Finset.card_le_card fun c hc => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hc ⊢
  by_contra h
  push Not at h
  exact hc (by rw [h.1, h.2, add_zero])

open scoped Classical in
theorem sparsity_neg [AddGroup R] (P : PartialAssignment V → R) : sparsity (-P) = sparsity P := by
  simp [sparsity]

open scoped Classical in
theorem sparsity_sub_le [AddCommGroup R] (P Q : PartialAssignment V → R) :
    sparsity (P - Q) ≤ sparsity P + sparsity Q := by
  rw [sub_eq_add_neg]
  exact (sparsity_add_le _ _).trans (by rw [sparsity_neg])

open scoped Classical in
theorem sparsity_ext_le [Zero R] (k : V) (b : Bool) (Q : PartialAssignment V → R) :
    sparsity (ext k b Q) ≤ sparsity Q := by
  unfold sparsity
  refine Finset.card_le_card_of_injOn (fun c => update c k none) (fun c hc => ?_) ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    by_contra h
    exact hc (by simp [ext, h])
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have e1 : c k = some b := by by_contra h'; exact hc (by simp [ext, h'])
    have e2 : c' k = some b := by by_contra h'; exact hc' (by simp [ext, h'])
    have := congrArg (fun x => update x k (some b)) h
    simpa [update_idem, (show update c k _ = c from Function.update_eq_self_iff.2 e1.symm),
      (show update c' k _ = c' from Function.update_eq_self_iff.2 e2.symm)] using this

/-- The sum of the norms, in a seminorm `ν`, of the coefficients. -/
def l1 [AddCommGroup R] (ν : AddGroupSeminorm R) (P : PartialAssignment V → R) : ℝ := ∑ c, ν (P c)

theorem l1_part_sum [AddCommGroup R] (ν : AddGroupSeminorm R) (P : PartialAssignment V → R) (k : V)
    :
    l1 ν (part P k none) + l1 ν (part P k (some false)) + l1 ν (part P k (some true)) =
      l1 ν P :=
  (sum_comp_part (fun x : R => ν x) (map_zero ν) P k).symm

theorem l1_nonneg [AddCommGroup R] (ν : AddGroupSeminorm R) (P : PartialAssignment V → R)
    : 0 ≤ l1 ν P :=
  Finset.sum_nonneg fun _ _ => apply_nonneg ν _

theorem le_l1 [AddCommGroup R] (ν : AddGroupSeminorm R) (P : PartialAssignment V → R)
    (c : PartialAssignment V) :
    ν (P c) ≤ l1 ν P :=
  Finset.single_le_sum (f := fun c => ν (P c)) (fun _ _ => apply_nonneg ν _) (Finset.mem_univ c)

theorem l1_add_le [AddCommGroup R] (ν : AddGroupSeminorm R) (P Q : PartialAssignment V → R) :
    l1 ν (P + Q) ≤ l1 ν P + l1 ν Q := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => map_add_le_add ν _ _

theorem l1_sub_le [AddCommGroup R] (ν : AddGroupSeminorm R) (P Q : PartialAssignment V → R) :
    l1 ν (P - Q) ≤ l1 ν P + l1 ν Q := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => map_sub_le_add ν _ _

theorem toPoly_add [CommSemiring R] (P Q : PartialAssignment V → R) :
    toPoly (P + Q) = toPoly P + toPoly Q := by
  simp [toPoly, add_mul, Finset.sum_add_distrib]

private theorem toPoly_zero [CommSemiring R] : toPoly (0 : PartialAssignment V → R) = 0 := by simp
    [toPoly]

private theorem toPoly_neg [CommRing R] (P : PartialAssignment V → R) : toPoly (-P) = -toPoly P
    := by
  simp [toPoly, Finset.sum_neg_distrib]

theorem toPoly_sub [CommRing R] (P Q : PartialAssignment V → R) : toPoly
    (P - Q) = toPoly P - toPoly Q := by
  rw [sub_eq_add_neg, toPoly_add, toPoly_neg, ← sub_eq_add_neg]

theorem toPoly_sum [CommSemiring R] {ι : Type*} (s : Finset ι) (Q : ι → PartialAssignment V → R) :
    toPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, toPoly (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toPoly_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, toPoly_add, ih]

/-- Multiplying a table free of `k` by `x_k` (`b = true`) or `x̄_k` (`b = false`) multiplies its
polynomial. -/
theorem toPoly_ext [CommSemiring R] {k : V} {b : Bool} {Q : PartialAssignment V → R}
    (hQ : Free k Q) : toPoly (ext k b Q) = X (k, b) * toPoly Q := by
  unfold toPoly
  have h1 : ∀ c : PartialAssignment V, C (ext k b Q c) * cubePoly R c =
      if c k = some b then C (Q (update c k none)) * cubePoly R c else 0 := by
    intro c; unfold ext; split_ifs <;> simp
  simp only [h1]
  rw [sum_ite_some (fun c => C (Q (update c k none)) * cubePoly R c) k b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c k = none
  · have hu : update c k none = c := Function.update_eq_self_iff.2 hc.symm
    simp only [hc, ↓reduceIte, update_idem, hu, cubePoly_update_none R c k hc b]
    ring
  · have : Q c = 0 := by by_contra h; exact hc (hQ c h)
    simp [hc, this]

theorem val_add [AddCommMonoid R] (P Q : PartialAssignment V → R) (σ : V → Bool) :
    val (P + Q) σ = val P σ + val Q σ := by
  simp only [val, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

private theorem val_neg [AddCommGroup R] (P : PartialAssignment V → R) (σ : V → Bool) :
    val (-P) σ = -val P σ := by
  simp only [val, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

theorem val_sub [AddCommGroup R] (P Q : PartialAssignment V → R) (σ : V → Bool) :
    val (P - Q) σ = val P σ - val Q σ := by
  rw [sub_eq_add_neg, val_add, val_neg, ← sub_eq_add_neg]

/-- The polynomial of a table evaluates at the valid assignment of `σ` to its value. -/
theorem eval_toPoly [CommSemiring R] (P : PartialAssignment V → R) (σ : V → Bool) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) (toPoly P) = val P σ := by
  simp only [toPoly, map_sum, map_mul, eval_C, eval_cubePoly, val]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- Setting the variable `k` to `b` in the valid assignment: the value is that of the part not
involving `k`, plus that of the coefficient of `X (k, b)`. -/
theorem val_update [AddCommMonoid R] (P : PartialAssignment V → R) (σ : V → Bool) (k : V)
    (b : Bool) :
    val P (update σ k b) = val (part P k none) σ + val (part P k (some b)) σ := by
  unfold val
  rw [sum_split (fun c => if c.Agrees (update σ k b) then P c else 0) k]
  have h1 : ∀ c : PartialAssignment V, c k = none →
      (if c.Agrees (update σ k b) then P c else 0) =
        if c.Agrees σ then part P k none c else 0 := by
    intro c hc
    simp [agrees_update_of_eq_none hc, part_none P k c hc]
  have h2 : ∀ (c : PartialAssignment V) (b' : Bool), c k = none →
      (if PartialAssignment.Agrees (update c k (some b')) (update σ k b) then
          P (update c k (some b')) else 0) =
        if b' = b then (if c.Agrees σ then part P k (some b') c else 0) else 0 := by
    intro c b' hc
    by_cases hb : b' = b
    · subst hb; simp [agrees_update_some hc, part, hc]
    · simp [agrees_update_some hc, hb]
  have e1 : ∑ c : PartialAssignment V, (if c k = none then
      (if c.Agrees (update σ k b) then P c else 0) else 0) =
        ∑ c : PartialAssignment V, if c.Agrees σ then part P k none c else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c k = none
    · simp only [hc, ite_true, h1 c hc]
    · simp [hc, part]
  have e2 : ∀ b' : Bool, ∑ c : PartialAssignment V, (if c k = none then
      (if PartialAssignment.Agrees (update c k (some b')) (update σ k b) then
          P (update c k (some b')) else 0)
        else 0) = if b' = b then
          ∑ c : PartialAssignment V, (if c.Agrees σ then part P k (some b') c else 0) else 0 := by
    intro b'
    by_cases hb : b' = b
    · simp only [hb, ite_true]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c k = none
      · simp [hc, h2 c b hc]
      · simp [hc, part]
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c k = none
      · simp [hc, h2 c b' hc, hb]
      · simp [hc]
  rw [e1, e2 false, e2 true]
  cases b <;> simp

omit [DecidableEq V] in
private theorem card_support_eq_zero {c : PartialAssignment V} (h : c.support.card = 0) :
    c = PartialAssignment.empty := by
  funext v
  by_contra hv
  have : v ∈ c.support := by simpa [Option.isSome_iff_ne_none] using hv
  simp [Finset.card_eq_zero.1 h] at this

/-- A nonzero table that vanishes at every valid assignment has a nonzero coefficient on a cube
that fixes a variable: a table supported on the empty cube is its value at any assignment. -/
theorem exists_card_pos [AddCommMonoid R] {P : PartialAssignment V → R} (hv : Vanishes P)
    (hP : P ≠ 0) : ∃ c, P c ≠ 0 ∧ 0 < c.support.card := by
  by_contra hcon
  push Not at hcon
  refine hP (funext fun c => ?_)
  by_contra hc
  have hc0 := card_support_eq_zero (Nat.le_zero.1 (hcon c hc))
  have h1 := hv fun _ => false
  unfold val at h1
  rw [Finset.sum_eq_single c] at h1
  · have hH : c.Agrees fun _ => false := by
      rw [hc0]
      exact PartialAssignment.agrees_empty _
    simp only [hH, ↓reduceIte] at h1
    exact hc h1
  · intro c' _ hne
    by_cases hP' : P c' = 0
    · simp [hP']
    · exact absurd ((card_support_eq_zero (Nat.le_zero.1 (hcon c' hP'))).trans hc0.symm) hne
  · intro hcu
    exact absurd (Finset.mem_univ c) hcu

omit [DecidableEq V] in
/-- Counting the incidences between a set `T` of cubes and a set `S` of variables that contains
the support of every cube of `T`: by variable, or by cube. -/
theorem sum_card_filter_ne_none {S : Finset V} {T : Finset (PartialAssignment V)}
    (hT : ∀ c ∈ T, ∀ v, v ∉ S → c v = none) :
    ∑ k ∈ S, (T.filter fun c => c k ≠ none).card = ∑ c ∈ T, c.support.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, PartialAssignment.mem_support, Option.isSome_iff_ne_none]
  exact ⟨fun h => h.2, fun h => ⟨by_contra fun hv => h (hT c hc v hv), h⟩⟩

end Finite

end Cslib.Logic.PL.Hitting
