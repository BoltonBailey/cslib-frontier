/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Int

/-!
# Completeness of cutting planes

Every system `Γ` of integer linear inequalities (`Cslib.Logic.PL.Ineq`) without a 0/1 solution has
a cutting planes refutation
(`Cslib.Logic.PL.CuttingPlanes.exists_refutableInSize_of_not_exists_holds`). With soundness, `Γ` is
refutable iff it has no 0/1 solution
(`Cslib.Logic.PL.CuttingPlanes.exists_refutableInSize_iff_not_exists_holds`). The system may be
infinite and over any type of variables; the refutations may be exponentially long.

Completeness of cutting planes over nonempty bounded polyhedra goes back to
[Chvátal][Chvatal1973]. The proof here is this module's own route, specific to 0/1 solutions:
compactness reduces to a finite system, a clause excluding each assignment is derived from an
inequality that the assignment falsifies, and a decision tree eliminates the variables. Its merge
steps are resolution steps, carried out by addition and division by `2` as in the simulation of
resolution by cutting planes
([Cook, Coullard and Turán, Section 3, pp. 34–35][CookCoullardTuran1987]).

1. **Compactness.** The 0/1 solutions of an inequality form a closed subset of the compact space
   `V → Bool`, since an inequality mentions finitely many variables. So some finite subsystem of
   `Γ` has no 0/1 solution, and it suffices to refute a finite `Γ`.
2. **The clause excluding `σ`.** Let `S` be the finite set of variables with a nonzero coefficient
   in `Γ`, and `σ` an assignment. Some `I = (∑ᵥ aᵥ xᵥ ≥ b) ∈ Γ` fails under `σ`, by
   `d = b - ∑ᵥ aᵥ σ(v) ≥ 1`. For each `v ∈ S` let `ℓᵥ` be the literal on `v` that is false under
   `σ`, with inequality `ℓᵥ ≥ 0` (`Cslib.Logic.PL.Literal.toIneq`) of coefficient `eᵥ = ±1`. With
   `M = ∑_{v ∈ S} |aᵥ| + d`, adding `(M - aᵥ eᵥ) • (ℓᵥ ≥ 0)` to `I` for every `v ∈ S` gives an
   inequality with the coefficients of `M • ∑_{v ∈ S} ℓᵥ`. Every axiom added is tight at `σ`, so
   the slack at `σ` is still `-d`, and rounded division by `M ≥ d` gives exactly the inequality
   `∑_{v ∈ S} ℓᵥ ≥ 1` of the clause `⋁_{v ∈ S} ℓᵥ` (`Cslib.Logic.PL.Clause.toIneq`). This uses
   only the axioms for literals false under `σ`: the literals true under `σ` are weakened away
   implicitly, since their coefficients are brought to the right multiple of `M` directly.
3. **Elimination.** If the line `I + ∑_{v ∈ W} (ℓᵥ ≥ 0)`, with `ℓᵥ` the literal on `v` false
   under `τ`, is derivable for every assignment `τ`, then so is `I`. Two siblings `L + (x ≥ 0)` and
   `L + (¬x ≥ 0)`, with `L = I + ∑_{v ∈ T} ℓᵥ`, add up to `2 • L - (0 ≥ 1)`, and division by `2`
   gives `L`; eliminating the variables of `W` one at a time leaves `I`. With `I = (0 ≥ 1)` and
   `W = S`, the leaves are the clauses of step 2, and this refutes `Γ`.

**Implicational completeness.** Over a nonempty type of variables, every inequality
`I = (A ≥ b)` satisfied by all 0/1 solutions of `Γ` is derivable from `Γ`
(`Cslib.Logic.PL.CuttingPlanes.exists_derivableInSize_of_forall_holds`), so `I` is derivable iff
`Γ` implies it over 0/1 assignments
(`Cslib.Logic.PL.CuttingPlanes.exists_derivableInSize_iff_forall_holds`). Over 0/1 assignments
the axioms `xᵥ ≥ 0` and `-xᵥ ≥ -1` bound the solutions, the setting of
[Chvátal][Chvatal1973]'s completeness theorem for nonempty bounded polyhedra; with a variable they
also derive `0 ≥ -1`, so the theorem holds as well for a `Γ` with no 0/1 solution.
[Cook, Coullard and Turán, Section 1, pp. 26–27][CookCoullardTuran1987] work with indirect proofs
of an inequality: refutations of the system together with its negation. Here such a refutation
is used only in step 1, to find finitely many hypotheses; the rest is a direct derivation of the
exact line `I`, with no weakening rule, by a decision tree as in refutation completeness.

1. **Compactness.** `Γ` with `¬I = (-A ≥ 1 - b)` has no 0/1 solution, so it has a refutation, and
   the finitely many hypotheses `Γ₀ ⊆ Γ` among its lines already imply `I`. Let `W` be the
   variables of `Γ₀` and `A`.
2. **Base.** `A ≥ c₀` is a sum of multiples of literal axioms, plus `0 ≥ -1`.
3. **Step `A ≥ c` to `A ≥ c + 1` for `c < b`**, by eliminating the variables of `W` from the
   lines `A + ∑_{v ∈ W} ℓᵥ ≥ c + 1` at the leaves `τ`, as in step 3 of refutation completeness.
   If `τ` falsifies some `J ∈ Γ₀`, add `A ≥ c` to the clause excluding `τ`, derived from `J` as
   in step 2; otherwise `A(τ) ≥ b > c`, and with `d = ∑_{v ∈ W} |aᵥ| + A(τ) - c + 1`, adding
   `(d + aᵥ eᵥ) • (ℓᵥ ≥ 0)` to `(d - 1) • (A ≥ c)` and dividing by `d` gives the line.
4. **Iteration.** Start from `min c₀ b`, lowering `c₀` by multiples of `0 ≥ -1`, and step up to
   `b`.

The axiom `0 ≥ -1 = (xᵥ ≥ 0) + (-xᵥ ≥ -1)` needs a variable. Over an empty type of variables every
line is `0 ≥ b`, and the empty system implies `0 ≥ 0` but derives nothing, so the hypothesis
`Nonempty V` cannot be dropped.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.exists_refutableInSize_of_not_exists_holds`: refutation
  completeness.
* `Cslib.Logic.PL.CuttingPlanes.exists_refutableInSize_iff_not_exists_holds`: a system is
  refutable iff it has no 0/1 solution.
* `Cslib.Logic.PL.CuttingPlanes.exists_derivableInSize_of_forall_holds`: implicational
  completeness.
* `Cslib.Logic.PL.CuttingPlanes.exists_derivableInSize_iff_forall_holds`: an inequality is
  derivable iff it holds at every 0/1 solution of the system.

## References

* [V. Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*][Chvatal1973]
* [W. Cook, C. R. Coullard, Gy. Turán, *On the complexity of cutting-plane
  proofs*][CookCoullardTuran1987]
-/

public section

namespace Cslib.Logic.PL.CuttingPlanes

open Finset Ineq

variable {V : Type*} {Γ : Set (Ineq V)}

/-! ### The clause excluding an assignment -/

/-- The literal on `v` that is false under `σ`. -/
private def falseLit (σ : V → Bool) (v : V) : Literal V := (v, !σ v)

/-- The coefficient `±1` of `v` in the inequality of `falseLit σ v`. -/
private def sgn (σ : V → Bool) (v : V) : ℤ := bif σ v then -1 else 1

private theorem coeff_falseLit (σ : V → Bool) (v : V) :
    (falseLit σ v).toIneq.coeff = Finsupp.single v (sgn σ v) := by
  cases h : σ v <;> simp [falseLit, sgn, h, Literal.toIneq]

private theorem sgn_mul_self (σ : V → Bool) (v : V) : sgn σ v * sgn σ v = 1 := by
  cases h : σ v <;> simp [sgn, h]

/-- The inequality of a literal false under `σ` is tight at `σ`. -/
private theorem lhs_falseLit (σ : V → Bool) (v : V) :
    (falseLit σ v).toIneq.lhs σ = (falseLit σ v).toIneq.bound := by
  cases h : σ v <;>
    simp [falseLit, h, Literal.toIneq, Ineq.nonneg, Ineq.leOne, -Finsupp.single_neg]

/-- Adding positive multiples of `(falseLit σ v).toIneq` for `v ∈ S` to `I₀` and dividing by `M`
yields `L + ∑_{v ∈ S} (falseLit σ v).toIneq`, whenever the coefficients match modulo `S` and the
tight-slack difference lies in `(-M, 0]`. -/
private theorem derivableInSize_div_falseLit {I₀ L : Ineq V} {S : Finset V} {σ : V → Bool}
    {M s : ℕ} (hI₀ : DerivableInSize Γ I₀ s)
    (hS : ∀ w ∉ S, (M : ℤ) * L.coeff w = I₀.coeff w)
    (hpos : ∀ w ∈ S, 0 < (M : ℤ) + ((M : ℤ) * L.coeff w - I₀.coeff w) * sgn σ w)
    (hlo : -(M : ℤ) < (I₀.bound - I₀.lhs σ) - M * (L.bound - L.lhs σ))
    (hhi : (I₀.bound - I₀.lhs σ) - M * (L.bound - L.lhs σ) ≤ 0) :
    DerivableInSize Γ (L + ∑ v ∈ S, (falseLit σ v).toIneq) (s + #S * 3 + 1) := by
  classical
  set k : V → ℕ := fun v => ((M : ℤ) + (M * L.coeff v - I₀.coeff v) * sgn σ v).toNat
  have hk (v : V) (hv : v ∈ S) : (k v : ℤ) = M + (M * L.coeff v - I₀.coeff v) * sgn σ v :=
    Int.toNat_of_nonneg (by have := hpos v hv; omega)
  set K : Ineq V := L + ∑ v ∈ S, (falseLit σ v).toIneq
  set J : Ineq V := I₀ + ∑ v ∈ S, k v • (falseLit σ v).toIneq
  have hJ : DerivableInSize Γ J (s + #S * 3) :=
    hI₀.add_sum S fun v hv =>
      (DerivableInSize.literal _).smul _ (by have := hpos v hv; have := hk v hv; omega)
  have hcoeff : J.coeff = (M : ℤ) • K.coeff := by
    ext w
    simp only [J, K, coeff_add, coeff_sum, coeff_nsmul, coeff_falseLit, add_apply, sum_apply,
      smul_apply, Finsupp.single_apply, smul_eq_mul, nsmul_eq_mul, Finsupp.smul_single, sum_ite_eq]
    by_cases hw : w ∈ S
    · simp only [hw, ite_true, hk w hw]
      rw [add_mul, mul_assoc, sgn_mul_self, mul_one, mul_add]
      omega
    · simp [hw, hS w hw]
  have hJK : J.lhs σ = M * K.lhs σ := lhs_of_coeff_eq_smul σ hcoeff
  have hslackJ : J.bound - J.lhs σ = I₀.bound - I₀.lhs σ := by
    simp only [J, bound_add, bound_sum, bound_nsmul, lhs_add, lhs_sum, lhs_nsmul, lhs_falseLit,
      nsmul_eq_mul]
    omega
  have hMK : (M : ℤ) * K.bound - M * K.lhs σ = M * (L.bound - L.lhs σ) := by
    rw [← mul_sub]
    congr 1
    simp only [K, bound_add, bound_sum, lhs_add, lhs_sum, lhs_falseLit]
    omega
  have hdiv : J.div M = K := div_eq_of hcoeff (by rw [mul_sub, mul_one]; omega) (by omega)
  exact hdiv ▸ hJ.div M (by omega) fun v => ⟨K.coeff v, by simp [hcoeff]⟩

/-- **The clause excluding `σ`**: from an inequality `I` that fails under `σ` and whose variables
lie in `S`, the inequality `∑_{v ∈ S} ℓᵥ ≥ 1` of the literals `ℓᵥ` false under `σ` is derivable,
by adding multiples of their axioms and one rounded division. -/
private theorem derivableInSize_excl {I : Ineq V} {S : Finset V} (hS : I.coeff.support ⊆ S)
    {σ : V → Bool} (hσ : ¬ I.Holds σ) {s : ℕ} (hI : DerivableInSize Γ I s) :
    DerivableInSize Γ (contra + ∑ v ∈ S, (falseLit σ v).toIneq) (s + #S * 3 + 1) := by
  classical
  have hd : 0 < I.bound - I.lhs σ := by rw [Holds, not_le] at hσ; omega
  have hA : 0 ≤ ∑ v ∈ S, |I.coeff v| := sum_nonneg fun _ _ => abs_nonneg _
  set M : ℕ := ((∑ v ∈ S, |I.coeff v|) + (I.bound - I.lhs σ)).toNat
  have hM : (M : ℤ) = (∑ v ∈ S, |I.coeff v|) + (I.bound - I.lhs σ) :=
    Int.toNat_of_nonneg (by omega)
  refine derivableInSize_div_falseLit (M := M) hI (fun w hw => ?_) (fun w hw => ?_) ?_ ?_
  · simp [Finsupp.notMem_support_iff.1 fun h => hw (hS h)]
  · have hle : |I.coeff w * sgn σ w| ≤ ∑ v ∈ S, |I.coeff v| := by
      cases h : σ w <;>
        simpa [sgn, h] using single_le_sum (f := fun v => |I.coeff v|) (fun _ _ => abs_nonneg _) hw
    have := abs_le.1 hle
    simp only [coeff_contra, FunLike.coe_zero, Pi.zero_apply, mul_zero, zero_sub, neg_mul]
    omega
  · simp only [bound_contra, lhs_contra, sub_zero, mul_one]; omega
  · simp only [bound_contra, lhs_contra, sub_zero, mul_one]; omega

/-! ### Eliminating variables by a decision tree -/

/-- **Merging two siblings** of the decision tree on `x`: the lines `L + (x ≥ 0)` and
`L + (¬x ≥ 0)`, with `L = I + ∑_{v ∈ T} ℓᵥ`, add up to `2 • L - (0 ≥ 1)`, and rounded division
by `2` gives `L`. -/
private theorem exists_derivableInSize_merge [DecidableEq V] {I : Ineq V} {T : Finset V}
    {x : V} (hx : x ∉ T) {τ : V → Bool}
    (h : ∀ τ' : V → Bool,
      ∃ t, DerivableInSize Γ (I + ∑ v ∈ insert x T, (falseLit τ' v).toIneq) t) :
    ∃ t, DerivableInSize Γ (I + ∑ v ∈ T, (falseLit τ v).toIneq) t := by
  set τ' := Function.update τ x (!τ x)
  set L : Ineq V := I + ∑ v ∈ T, (falseLit τ v).toIneq
  have hT : ∑ v ∈ T, (falseLit τ' v).toIneq = ∑ v ∈ T, (falseLit τ v).toIneq :=
    sum_congr rfl fun v hv => by simp [falseLit, τ', ne_of_mem_of_not_mem hv hx]
  have hx' : (falseLit τ x).toIneq + (falseLit τ' x).toIneq = -contra := by
    rw [← nonneg_add_leOne x]
    cases hτ : τ x <;> simp [τ', falseLit, hτ, add_comm]
  obtain ⟨t, ht⟩ := h τ
  obtain ⟨t', ht'⟩ := h τ'
  have hsum : (I + ∑ v ∈ insert x T, (falseLit τ v).toIneq) +
      (I + ∑ v ∈ insert x T, (falseLit τ' v).toIneq) = 2 • L - contra := by
    rw [sum_insert hx, sum_insert hx, hT, two_nsmul, sub_eq_add_neg, ← hx',
      add_left_comm I, add_left_comm I, add_add_add_comm, add_comm]
  have hdiv : (2 • L - contra).div 2 = L :=
    div_eq_of (by simp [two_smul])
      (by simp only [bound_sub, bound_nsmul, bound_contra, nsmul_eq_mul]; omega) (by simp)
  exact ⟨_, hdiv ▸ hsum ▸ (ht.add ht').div 2 two_pos fun v =>
    ⟨L.coeff v, by simp only [hsum, coeff_sub, coeff_nsmul, coeff_contra, sub_zero, smul_apply,
      nsmul_eq_mul]⟩⟩

/-- **Eliminating the variables of `W`**: if `I + ∑_{v ∈ W} ℓᵥ` is derivable for every
assignment `τ`, where `ℓᵥ` is the literal on `v` false under `τ`, then `I` is derivable, by
merging siblings (`exists_derivableInSize_merge`) one variable at a time. -/
private theorem exists_derivableInSize_of_forall_falseLit {I : Ineq V} (W : Finset V)
    (hleaf : ∀ τ : V → Bool, ∃ t, DerivableInSize Γ (I + ∑ v ∈ W, (falseLit τ v).toIneq) t) :
    ∃ t, DerivableInSize Γ I t := by
  classical
  induction W using Finset.induction_on with
  | empty => simpa using hleaf fun _ => false
  | @insert x W hx ih => exact ih fun _ => exists_derivableInSize_merge hx hleaf

/-! ### Completeness -/

/-- Refutation completeness for a finite system: at every assignment `τ` some inequality of `Γ`
fails, which gives the clause excluding `τ`, and eliminating the variables of `Γ` leaves
`0 ≥ 1`. -/
private theorem exists_refutableInSize_of_finite (hΓ : Γ.Finite)
    (h : ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ) : ∃ s, RefutableInSize Γ s := by
  classical
  refine exists_derivableInSize_of_forall_falseLit (hΓ.toFinset.biUnion (·.coeff.support))
    fun τ => ?_
  have ⟨I, hI, hIτ⟩ : ∃ I ∈ Γ, ¬ I.Holds τ := by push Not at h; exact h τ
  exact ⟨_, derivableInSize_excl
    (subset_biUnion_of_mem (·.coeff.support) (hΓ.mem_toFinset.2 hI)) hIτ (.hyp hI)⟩

/-- The 0/1 solutions of an inequality form a closed set of assignments. -/
private theorem isClosed_setOf_holds (I : Ineq V) : IsClosed {σ : V → Bool | I.Holds σ} :=
  isClosed_le continuous_const <| by
    simpa only [lhs_eq_finsuppSum, Finsupp.sum, Function.comp_def] using
      continuous_finsetSum _ fun v _ =>
        (continuous_of_discreteTopology (f := fun b : Bool => I.coeff v * b.toInt)).comp
          (continuous_apply v)

/-- **Refutation completeness of cutting planes**: every system of integer linear inequalities
with no 0/1 solution has a cutting planes refutation. The system may be infinite: by compactness
a finite subsystem has no 0/1 solution. -/
theorem exists_refutableInSize_of_not_exists_holds (h : ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ) :
    ∃ s, RefutableInSize Γ s := by
  classical
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed
    (fun I : Γ => {σ : V → Bool | I.val.Holds σ}) (fun I => isClosed_setOf_holds I.val)
    (Set.disjoint_left.2 fun σ _ hσ => h ⟨σ, fun I hI => Set.mem_iInter.1 hσ ⟨I, hI⟩⟩)
  obtain ⟨s, ls, hls, hc, hlen⟩ := exists_refutableInSize_of_finite
    (u.image Subtype.val).finite_toSet fun ⟨σ, hσ⟩ =>
      Set.disjoint_left.1 hu (Set.mem_univ σ)
        (Set.mem_iInter₂.2 fun I hI => hσ I.val (mem_coe.2 (mem_image_of_mem _ hI)))
  exact ⟨s, ls,
    hls.mono fun _ hI => (mem_image.1 hI).elim fun J hJ => hJ.2 ▸ J.property,
    hc, hlen⟩

/-- **Cutting planes refute exactly the systems with no 0/1 solution.** -/
theorem exists_refutableInSize_iff_not_exists_holds :
    (∃ s, RefutableInSize Γ s) ↔ ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ :=
  ⟨fun ⟨_, h⟩ => h.not_exists_holds, exists_refutableInSize_of_not_exists_holds⟩

/-! ### Implicational completeness -/

/-- The left-hand side depends only on the coefficients. -/
private theorem lhs_congr {I J : Ineq V} (h : I.coeff = J.coeff) (σ : V → Bool) :
    I.lhs σ = J.lhs σ := by
  rw [lhs_eq_finsuppSum, lhs_eq_finsuppSum, h]

/-- The line `A + ∑_{v ∈ S} ℓᵥ ≥ c + 1` at a leaf `τ` of the decision tree on `S`, when
`A(τ) > c`: adding `(d + aᵥ eᵥ) • (ℓᵥ ≥ 0)` for `v ∈ S` to `(d - 1) • (A ≥ c)` gives the
coefficients of `d • (A + ∑_{v ∈ S} ℓᵥ)`, and rounded division by `d` gives the line. -/
private theorem exists_derivableInSize_leaf {A : V →₀ ℤ} {c : ℤ} {S : Finset V}
    (hS : A.support ⊆ S) {τ : V → Bool} (hτ : c < (⟨A, c⟩ : Ineq V).lhs τ) {s : ℕ}
    (hI : DerivableInSize Γ ⟨A, c⟩ s) :
    ∃ t, DerivableInSize Γ (⟨A, c + 1⟩ + ∑ v ∈ S, (falseLit τ v).toIneq) t := by
  classical
  set X : ℤ := (⟨A, c⟩ : Ineq V).lhs τ with hX_def
  have hB : 0 ≤ ∑ v ∈ S, |A v| := sum_nonneg fun _ _ => abs_nonneg _
  set d : ℕ := ((∑ v ∈ S, |A v|) + (X - c) + 1).toNat
  have hd : (d : ℤ) = (∑ v ∈ S, |A v|) + (X - c) + 1 := Int.toNat_of_nonneg (by omega)
  have hd1 : ((d - 1 : ℕ) : ℤ) = d - 1 := by omega
  have hX : (⟨A, c + 1⟩ : Ineq V).lhs τ = X := lhs_congr (I := ⟨A, c + 1⟩) (J := ⟨A, c⟩) rfl τ
  have hr : (((d - 1) • (⟨A, c⟩ : Ineq V)).bound - ((d - 1) • (⟨A, c⟩ : Ineq V)).lhs τ) -
      d * ((⟨A, c + 1⟩ : Ineq V).bound - (⟨A, c + 1⟩ : Ineq V).lhs τ) = (X - c) - d := by
    simp only [bound_nsmul, lhs_nsmul, nsmul_eq_mul, hd1, hX, ← hX_def]
    rw [← mul_sub, sub_mul, one_mul, show c + 1 - X = c - X + 1 by omega, mul_add_one]
    omega
  refine ⟨_, derivableInSize_div_falseLit (M := d) (hI.smul (d - 1) (by omega))
    (fun w hw => ?_) (fun w hw => ?_) (by rw [hr]; omega) (by rw [hr]; omega)⟩
  · simp [Finsupp.notMem_support_iff.1 fun h => hw (hS h)]
  · have hle : |A w * sgn τ w| ≤ ∑ v ∈ S, |A v| := by
      cases h : τ w <;>
        simpa [sgn, h] using single_le_sum (f := fun v => |A v|) (fun _ _ => abs_nonneg _) hw
    have := abs_le.1 hle
    simp only [coeff_nsmul, smul_apply, nsmul_eq_mul, hd1, sub_mul, one_mul, sub_sub_cancel]
    omega

/-- **The inductive step** `A ≥ c ⟹ A ≥ c + 1` for `c` below every value of `A` at the 0/1
solutions of a finite `Γ₀ ⊆ Γ`, by the decision tree over the variables `W` of `Γ₀` and `A`. -/
private theorem exists_derivableInSize_succ {Γ₀ : Finset (Ineq V)} (hΓ₀ : ↑Γ₀ ⊆ Γ)
    {A : V →₀ ℤ} {c : ℤ}
    (himp : ∀ τ : V → Bool, (∀ J ∈ Γ₀, J.Holds τ) → c < (⟨A, c⟩ : Ineq V).lhs τ) {s : ℕ}
    (hI : DerivableInSize Γ ⟨A, c⟩ s) : ∃ t, DerivableInSize Γ ⟨A, c + 1⟩ t := by
  classical
  set W : Finset V := A.support ∪ Γ₀.biUnion (·.coeff.support)
  refine exists_derivableInSize_of_forall_falseLit W fun τ => ?_
  by_cases hτ : ∃ J ∈ Γ₀, ¬ J.Holds τ
  · obtain ⟨J, hJ, hJτ⟩ := hτ
    have hsub : J.coeff.support ⊆ W :=
      subset_union_right.trans' (subset_biUnion_of_mem (·.coeff.support) hJ)
    have e : (⟨A, c⟩ : Ineq V) + (contra + ∑ v ∈ W, (falseLit τ v).toIneq) =
        ⟨A, c + 1⟩ + ∑ v ∈ W, (falseLit τ v).toIneq := by ext <;> simp [add_assoc]
    exact ⟨_, e ▸ hI.add (derivableInSize_excl hsub hJτ (.hyp (hΓ₀ hJ)))⟩
  · push Not at hτ
    exact exists_derivableInSize_leaf subset_union_left (himp τ hτ) hI

/-- **Implicational completeness of cutting planes**: over a nonempty type of variables, every
inequality satisfied by all 0/1 solutions of `Γ` is derivable from `Γ`. -/
theorem exists_derivableInSize_of_forall_holds [Nonempty V] {I : Ineq V}
    (h : ∀ σ : V → Bool, (∀ J ∈ Γ, J.Holds σ) → I.Holds σ) : ∃ s, DerivableInSize Γ I s := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- Compactness: a refutation of `Γ` with `¬ I` uses finitely many hypotheses `Γ₀` of `Γ`.
  set N : Ineq V := ⟨-I.coeff, 1 - I.bound⟩
  have hN (σ : V → Bool) : N.Holds σ ↔ ¬ I.Holds σ := by
    have hl : N.lhs σ = -1 * I.lhs σ := lhs_of_coeff_eq_smul σ (by simp [N])
    simp only [Holds, hl, N]
    omega
  obtain ⟨-, ls, hls, hc, -⟩ := exists_refutableInSize_of_not_exists_holds
    (Γ := insert N Γ) fun ⟨σ, hσ⟩ => (hN σ).1 (hσ N (Set.mem_insert _ _))
      (h σ fun J hJ => hσ J (Set.mem_insert_of_mem _ hJ))
  set Γ₀ : Finset (Ineq V) := ls.toFinset.filter (· ∈ Γ)
  have himp (σ : V → Bool) (hσ : ∀ J ∈ Γ₀, J.Holds σ) : I.Holds σ :=
    of_not_not fun hI => not_holds_contra σ (hls.restrict.holds (fun J ⟨hJ, hJls⟩ =>
      (Set.mem_insert_iff.1 hJ).elim (fun e => e ▸ (hN σ).2 hI)
        fun hJ => hσ J (mem_filter.2 ⟨List.mem_toFinset.2 hJls, hJ⟩)) hc)
  -- The base `A ≥ c₀` with `c₀ ≤ b`, from literal axioms plus a positive multiple of `0 ≥ -1`.
  set τ₀ : V → Bool := fun v => decide (I.coeff v < 0)
  set S₀ : Ineq V := ∑ v ∈ I.coeff.support, (I.coeff v).natAbs • (falseLit τ₀ v).toIneq
  set m : ℕ := max 1 (S₀.bound - I.bound).toNat
  set J₀ : Ineq V := m • (nonneg v₀ + leOne v₀) + S₀
  have hJ₀ : ∃ s, DerivableInSize Γ ⟨I.coeff, J₀.bound⟩ s := by
    have e : J₀ = ⟨I.coeff, J₀.bound⟩ := Ineq.ext (by
      simp only [J₀, S₀, coeff_add, coeff_sum, coeff_nsmul, coeff_falseLit, nonneg_add_leOne,
        coeff_neg, coeff_contra, neg_zero, smul_zero, zero_add, Finsupp.smul_single, nsmul_eq_mul]
      conv_rhs => rw [← Finsupp.sum_single I.coeff, Finsupp.sum]
      exact sum_congr rfl fun v _ => congrArg (Finsupp.single v) (by
        by_cases hlt : I.coeff v < 0 <;>
          simp only [sgn, τ₀, hlt, decide_true, decide_false, Bool.cond_true,
            Bool.cond_false] <;> omega)) rfl
    rw [← e]
    exact ⟨_, (((DerivableInSize.nonneg v₀).add (.leOne v₀)).smul m (by omega)).add_sum
      I.coeff.support fun v hv => (DerivableInSize.literal (falseLit τ₀ v)).smul (I.coeff v).natAbs
        (Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hv))⟩
  -- Iterate the step from `c₀` up to `b`.
  have hle : J₀.bound ≤ I.bound := by
    simp only [J₀, bound_add, bound_nsmul, nonneg_add_leOne, bound_neg, bound_contra, nsmul_eq_mul]
    omega
  suffices ∀ n : ℕ, J₀.bound + n ≤ I.bound → ∃ s, DerivableInSize Γ ⟨I.coeff, J₀.bound + n⟩ s by
    have e : (⟨I.coeff, J₀.bound + (I.bound - J₀.bound).toNat⟩ : Ineq V) = I :=
      Ineq.ext rfl (by dsimp; omega)
    exact e ▸ this (I.bound - J₀.bound).toNat (by omega)
  intro n
  induction n with
  | zero => exact fun _ => by simpa using hJ₀
  | succ n ih =>
    intro hn
    obtain ⟨_, hs⟩ := ih (by omega)
    simpa [add_assoc] using exists_derivableInSize_succ (fun _ hJ => (mem_filter.1 hJ).2)
      (fun τ hτ => by
        rw [lhs_congr (I := ⟨I.coeff, J₀.bound + n⟩) (J := I) rfl]
        have : I.bound ≤ I.lhs τ := himp τ hτ
        omega) hs

/-- **Cutting planes derive exactly the implied inequalities**: over a nonempty type of variables,
`I` is derivable from `Γ` iff every 0/1 solution of `Γ` satisfies `I`. Over an empty type of
variables the forward direction holds but not the converse: `0 ≥ 0` is implied by the empty
system, which derives nothing. -/
theorem exists_derivableInSize_iff_forall_holds [Nonempty V] {I : Ineq V} :
    (∃ s, DerivableInSize Γ I s) ↔ ∀ σ : V → Bool, (∀ J ∈ Γ, J.Holds σ) → I.Holds σ :=
  ⟨fun ⟨_, h⟩ _ hσ => h.holds hσ, exists_derivableInSize_of_forall_holds⟩

end Cslib.Logic.PL.CuttingPlanes
