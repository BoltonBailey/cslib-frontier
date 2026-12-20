/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.Pigeonhole
public import CslibFrontier.Logics.Propositional.CuttingPlanes.Separation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith

/-!
# Coefficient-size and bit-size measures for cutting planes

The core `CslibFrontier.Logics.Propositional.CuttingPlanes` module measures proof size purely by
line count. Standard Cook–Reckhow and bounded-coefficient complexity (`CP*`) also charge for the
magnitude and binary encoding length of the integer coefficients and right-hand-side bounds
([Cook, Coullard and Turán][CookCoullardTuran1987]; [Buss and Clote][BussClote1996];
[Krajíček][Krajicek1997]).

This module introduces canonical magnitude and bit-length measures on integer linear inequalities
and cutting planes proofs, proves their basic algebraic properties, and upgrades the polynomial
`PHP^m_n` refutation and superpolynomial separation from resolution to the coefficient bit measure.

The coefficient cost omits variable identifiers and field boundaries. Distinct one-variable
inequalities can all cost four units. For finite variable types, `CuttingPlanes.encIneq` uses
positions in a fixed table to distinguish the variables. The framed length bound
`CuttingPlanes.length_encList_encIneq_le` converts any coefficient budget, including the
pigeonhole and division-by-two bounds, to a polynomial in that budget and the variable count.

## Main definitions

* `Cslib.Logic.PL.Ineq.l1Norm`: the `ℓ₁` coefficient norm `∑ᵥ |aᵥ|` of an inequality.
* `Cslib.Logic.PL.Ineq.maxCoeff`: the `ℓ∞` coefficient magnitude `maxᵥ |aᵥ|`.
* `Cslib.Logic.PL.Ineq.maxWeight`: the maximum magnitude `max (maxCoeff I) |b|` across all
  coefficients and the bound.
* `Cslib.Logic.PL.Ineq.coefficientBits`: signed coefficient cost
  `(Nat.log 2 |b| + 2) + ∑_{aᵥ ≠ 0} (Nat.log 2 |aᵥ| + 2)` of an inequality.
* `Cslib.Logic.PL.CuttingPlanes.maxWeight`, `Cslib.Logic.PL.CuttingPlanes.maxSupport`,
  `Cslib.Logic.PL.CuttingPlanes.bitSize`: proof-level maximum weight, maximum support size, and
  total coefficient bit cost.
* `Cslib.Logic.PL.CuttingPlanes.DerivableInSizeAndWeight`,
  `Cslib.Logic.PL.CuttingPlanes.RefutableInSizeAndWeight`,
  `Cslib.Logic.PL.CuttingPlanes.DerivableInBitSize`,
  `Cslib.Logic.PL.CuttingPlanes.RefutableInBitSize`: weight-bounded and bit-size-bounded
  derivability and refutability.

## Main results

* `Cslib.Logic.PL.Clause.maxCoeff_toIneq_le`, `Cslib.Logic.PL.Clause.maxWeight_toIneq_le`:
  every translated clause has coefficients in `{-1, 0, 1}` and weight at most `c.width + 1`.
* `Cslib.Logic.PL.CuttingPlanes.bitSize_le`: `bitSize ls` is bounded by
  `ls.length * ((maxSupport ls + 1) * (Nat.log 2 (maxWeight ls) + 2))`.
* `Cslib.Logic.PL.CuttingPlanes.refutableInSizeAndWeight_pigeonhole`,
  `Cslib.Logic.PL.CuttingPlanes.refutableInBitSize_pigeonhole`: `PHP^m_n` (`m > n`) has cutting
  planes refutations with at most `(n + 1) * (m + 1)²` lines, weights at most `2 * m`, and
  polynomial coefficient bit cost.
* `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_refutableInBitSize_pigeonhole`:
  resolution does not polynomially simulate cutting planes even under the coefficient bit measure.

## References

* [S. R. Buss, P. Clote, *Cutting planes, connectivity, and threshold logic*][BussClote1996].
* [W. Cook, C. R. Coullard, Gy. Turán, *On the complexity of cutting-plane
  proofs*][CookCoullardTuran1987].
* [A. Haken, *The intractability of resolution*][Haken1985].
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997].
-/

public section

open Finset

namespace Cslib.Logic.PL

noncomputable section

namespace Ineq

variable {V W : Type*}

/-! ## Inequality norm, weight, and bit-length measures -/

/-- The `ℓ₁` coefficient norm `∑ᵥ |aᵥ|` of `I`. -/
@[expose] def l1Norm (I : Ineq V) : ℕ := I.coeff.sum fun _ a => a.natAbs

/-- The `ℓ∞` coefficient magnitude `maxᵥ |aᵥ|` of `I`. -/
@[expose] def maxCoeff (I : Ineq V) : ℕ := I.coeff.support.sup fun v => (I.coeff v).natAbs

/-- The maximum magnitude `max (maxCoeff I) |b|` of all coefficients and the bound of `I`. -/
@[expose] def maxWeight (I : Ineq V) : ℕ := max I.maxCoeff I.bound.natAbs

/-- Signed coefficient cost of `I`: `Nat.log 2 |n| + 2` bits (sign bit plus binary digits)
for the bound and for each nonzero coefficient. Excludes identifiers and framing. -/
@[expose] def coefficientBits (I : Ineq V) : ℕ :=
  (Nat.log 2 I.bound.natAbs + 2) + I.coeff.sum fun _ a => Nat.log 2 a.natAbs + 2

theorem natAbs_coeff_le_maxCoeff (I : Ineq V) (v : V) : (I.coeff v).natAbs ≤ I.maxCoeff := by
  by_cases hv : v ∈ I.coeff.support
  · exact Finset.le_sup (f := fun v => (I.coeff v).natAbs) hv
  · simp [Finsupp.notMem_support_iff.1 hv]

theorem maxCoeff_le_iff {I : Ineq V} {M : ℕ} :
    I.maxCoeff ≤ M ↔ ∀ v, (I.coeff v).natAbs ≤ M :=
  ⟨fun h v => (I.natAbs_coeff_le_maxCoeff v).trans h, fun h => Finset.sup_le fun v _ => h v⟩

theorem maxCoeff_le_maxWeight (I : Ineq V) : I.maxCoeff ≤ I.maxWeight := le_max_left _ _

theorem natAbs_bound_le_maxWeight (I : Ineq V) : I.bound.natAbs ≤ I.maxWeight := le_max_right _ _

theorem natAbs_coeff_le_maxWeight (I : Ineq V) (v : V) : (I.coeff v).natAbs ≤ I.maxWeight :=
  (I.natAbs_coeff_le_maxCoeff v).trans I.maxCoeff_le_maxWeight

theorem maxWeight_le_iff {I : Ineq V} {M : ℕ} :
    I.maxWeight ≤ M ↔ (∀ v, (I.coeff v).natAbs ≤ M) ∧ I.bound.natAbs ≤ M := by
  rw [maxWeight, max_le_iff, maxCoeff_le_iff]

theorem l1Norm_eq_sum (I : Ineq V) : I.l1Norm = ∑ v ∈ I.coeff.support, (I.coeff v).natAbs := rfl

theorem card_support_le_l1Norm (I : Ineq V) : I.coeff.support.card ≤ I.l1Norm := by
  simpa [l1Norm_eq_sum] using Finset.card_nsmul_le_sum I.coeff.support
    (fun v => (I.coeff v).natAbs) 1 fun v hv => Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hv)

theorem maxCoeff_le_l1Norm (I : Ineq V) : I.maxCoeff ≤ I.l1Norm :=
  Finset.sup_le fun _ hv =>
    Finset.single_le_sum (f := fun v => (I.coeff v).natAbs) (fun _ _ => Nat.zero_le _) hv

theorem l1Norm_le_card_support_mul_maxCoeff (I : Ineq V) :
    I.l1Norm ≤ I.coeff.support.card * I.maxCoeff :=
  Finset.sum_le_card_nsmul I.coeff.support _ _ fun v _ => I.natAbs_coeff_le_maxCoeff v

theorem l1Norm_le_card_support_mul_maxWeight (I : Ineq V) :
    I.l1Norm ≤ I.coeff.support.card * I.maxWeight :=
  I.l1Norm_le_card_support_mul_maxCoeff.trans
    (Nat.mul_le_mul_left _ I.maxCoeff_le_maxWeight)

theorem two_le_coefficientBits (I : Ineq V) : 2 ≤ I.coefficientBits :=
  (Nat.le_add_left 2 _).trans (Nat.le_add_right _ _)

theorem one_le_coefficientBits (I : Ineq V) : 1 ≤ I.coefficientBits :=
  le_trans (by decide) I.two_le_coefficientBits

theorem card_support_le_coefficientBits (I : Ineq V) :
    I.coeff.support.card ≤ I.coefficientBits := by
  have h := Finset.card_nsmul_le_sum I.coeff.support
    (fun v => Nat.log 2 (I.coeff v).natAbs + 2) 1 fun _ _ => by omega
  simpa [coefficientBits, Finsupp.sum] using h.trans (Nat.le_add_left _ _)

theorem log_maxWeight_add_two_le_coefficientBits (I : Ineq V) :
    Nat.log 2 I.maxWeight + 2 ≤ I.coefficientBits := by
  rcases max_choice I.maxCoeff I.bound.natAbs with h | h
  · rw [maxWeight, h]
    rcases I.coeff.support.eq_empty_or_nonempty with hemp | hne
    · rw [show I.maxCoeff = 0 by simp [maxCoeff, hemp]]
      exact I.two_le_coefficientBits
    · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup I.coeff.support hne
        (fun v => (I.coeff v).natAbs)
      have hs := Finset.single_le_sum (f := fun u => Nat.log 2 (I.coeff u).natAbs + 2)
        (fun _ _ => Nat.zero_le _) hv
      rw [maxCoeff, hmax]
      exact hs.trans (Nat.le_add_left _ _)
  · rw [maxWeight, h]
    exact Nat.le_add_right _ _

theorem coefficientBits_le (I : Ineq V) :
    I.coefficientBits ≤ (I.coeff.support.card + 1) * (Nat.log 2 I.maxWeight + 2) := by
  have hsum := Finset.sum_le_card_nsmul I.coeff.support
    (fun v => Nat.log 2 (I.coeff v).natAbs + 2) (Nat.log 2 I.maxWeight + 2) fun v _ =>
      Nat.add_le_add_right (Nat.log_mono_right (I.natAbs_coeff_le_maxWeight v)) 2
  have hbd := Nat.log_mono_right (b := 2) I.natAbs_bound_le_maxWeight
  rw [coefficientBits, Finsupp.sum, Nat.add_mul, Nat.one_mul]
  simp only [smul_eq_mul] at hsum
  omega

/-! ## Values on axioms, arithmetic operations, and divisions -/

@[simp] theorem l1Norm_zero : (0 : Ineq V).l1Norm = 0 := by simp [l1Norm]
@[simp] theorem maxCoeff_zero : (0 : Ineq V).maxCoeff = 0 := by simp [maxCoeff]
@[simp] theorem maxWeight_zero : (0 : Ineq V).maxWeight = 0 := by simp [maxWeight]

@[simp] theorem l1Norm_contra : (contra : Ineq V).l1Norm = 0 := by simp [l1Norm]
@[simp] theorem maxCoeff_contra : (contra : Ineq V).maxCoeff = 0 := by simp [maxCoeff]
@[simp] theorem maxWeight_contra : (contra : Ineq V).maxWeight = 1 := by simp [maxWeight]
@[simp] theorem coefficientBits_contra : (contra : Ineq V).coefficientBits = 2 := by
  simp [coefficientBits, contra]

@[simp] theorem l1Norm_nonneg (v : V) : (nonneg v).l1Norm = 1 := by
  simp [l1Norm, nonneg]

@[simp] theorem maxCoeff_nonneg (v : V) : (nonneg v).maxCoeff = 1 := by
  simp [maxCoeff, nonneg]

@[simp] theorem maxWeight_nonneg (v : V) : (nonneg v).maxWeight = 1 := by
  simp [maxWeight]

@[simp] theorem coefficientBits_nonneg (v : V) : (nonneg v).coefficientBits = 4 := by
  simp [coefficientBits, nonneg, Finsupp.sum]

@[simp] theorem l1Norm_leOne (v : V) : (leOne v).l1Norm = 1 := by
  simp [l1Norm, leOne, Finsupp.sum]

@[simp] theorem maxCoeff_leOne (v : V) : (leOne v).maxCoeff = 1 := by
  simp [maxCoeff, leOne]

@[simp] theorem maxWeight_leOne (v : V) : (leOne v).maxWeight = 1 := by
  simp [maxWeight]

@[simp] theorem coefficientBits_leOne (v : V) : (leOne v).coefficientBits = 4 := by
  simp [coefficientBits, leOne, Finsupp.sum]

theorem l1Norm_add_le (I J : Ineq V) : (I + J).l1Norm ≤ I.l1Norm + J.l1Norm := by
  classical
  rw [l1Norm, coeff_add, Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    l1Norm, Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp),
    l1Norm, Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _

theorem maxCoeff_add_le (I J : Ineq V) : (I + J).maxCoeff ≤ I.maxCoeff + J.maxCoeff :=
  maxCoeff_le_iff.2 fun v =>
    (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (I.natAbs_coeff_le_maxCoeff v) (J.natAbs_coeff_le_maxCoeff v))

theorem maxWeight_add_le (I J : Ineq V) : (I + J).maxWeight ≤ I.maxWeight + J.maxWeight :=
  max_le
    ((I.maxCoeff_add_le J).trans (Nat.add_le_add I.maxCoeff_le_maxWeight J.maxCoeff_le_maxWeight))
    ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add I.natAbs_bound_le_maxWeight J.natAbs_bound_le_maxWeight))

theorem l1Norm_nsmul (c : ℕ) (I : Ineq V) : (c • I).l1Norm = c * I.l1Norm := by
  rw [l1Norm, coeff_nsmul,
    Finsupp.sum_of_support_subset _ (Finsupp.support_smul (b := c)) _ (by simp),
    l1Norm_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp [Int.natAbs_mul]

theorem maxCoeff_nsmul (c : ℕ) (I : Ineq V) : (c • I).maxCoeff = c * I.maxCoeff := by
  refine le_antisymm (maxCoeff_le_iff.2 fun v => by
      simpa [Int.natAbs_mul] using Nat.mul_le_mul_left c (I.natAbs_coeff_le_maxCoeff v)) ?_
  rcases I.coeff.support.eq_empty_or_nonempty with hemp | hne
  · simp [maxCoeff, hemp]
  · obtain ⟨v, _, hmax⟩ := Finset.exists_mem_eq_sup I.coeff.support hne
      (fun v => (I.coeff v).natAbs)
    rw [maxCoeff, hmax]
    simpa [Int.natAbs_mul] using (c • I).natAbs_coeff_le_maxCoeff v

theorem maxWeight_nsmul (c : ℕ) (I : Ineq V) : (c • I).maxWeight = c * I.maxWeight := by
  simp only [maxWeight, maxCoeff_nsmul, bound_nsmul, nsmul_eq_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Nat.mul_max_mul_left]

theorem maxCoeff_div_le (I : Ineq V) (c : ℕ) : (I.div c).maxCoeff ≤ I.maxCoeff :=
  maxCoeff_le_iff.2 fun v =>
    (Int.natAbs_ediv_le_natAbs (I.coeff v) c).trans (I.natAbs_coeff_le_maxCoeff v)

theorem maxWeight_div_le (I : Ineq V) {c : ℕ} (hc : 0 < c) : (I.div c).maxWeight ≤ I.maxWeight := by
  refine max_le ((I.maxCoeff_div_le c).trans I.maxCoeff_le_maxWeight) ?_
  have hhi : (I.div c).bound ≤ I.bound.natAbs :=
    (bound_div_le_iff hc).2 (by nlinarith [show I.bound ≤ I.bound.natAbs by omega])
  have hlo : -(I.bound.natAbs : ℤ) ≤ (I.div c).bound := by
    by_contra hlt
    have := (bound_div_le_iff hc).1 (show (I.div c).bound ≤ -I.bound.natAbs - 1 by omega)
    nlinarith [show -(I.bound.natAbs : ℤ) ≤ I.bound by omega]
  have := I.natAbs_bound_le_maxWeight
  omega

theorem support_div_subset (I : Ineq V) (c : ℕ) : (I.div c).coeff.support ⊆ I.coeff.support :=
  Finsupp.support_mapRange (f := (· / (c : ℤ))) (hf := Int.zero_ediv _) (g := I.coeff)

theorem support_add_subset [DecidableEq V] (I J : Ineq V) :
    (I + J).coeff.support ⊆ I.coeff.support ∪ J.coeff.support :=
  Finsupp.support_add

theorem support_nsmul_subset (c : ℕ) (I : Ineq V) :
    (c • I).coeff.support ⊆ I.coeff.support :=
  Finsupp.support_smul

theorem maxWeight_relabel_of_injective {f : V → W} (hf : f.Injective) (I : Ineq V) :
    (I.relabel f).maxWeight = I.maxWeight := by
  classical
  have hmc : (I.relabel f).maxCoeff = I.maxCoeff := by
    rw [maxCoeff, maxCoeff, coeff_relabel, Finsupp.mapDomain_support_of_injective hf,
      Finset.sup_image]
    simp [Function.comp_def, Finsupp.mapDomain_apply_of_injective hf]
  simp [maxWeight, hmc]

theorem coefficientBits_relabel_of_injective {f : V → W} (hf : f.Injective) (I : Ineq V) :
    (I.relabel f).coefficientBits = I.coefficientBits := by
  unfold coefficientBits
  rw [bound_relabel, coeff_relabel, Finsupp.sum_mapDomain_index_inj hf]

end Ineq

/-! ## Literal and clause weight bounds -/

open Ineq

variable {V : Type*}

@[simp] theorem Literal.maxCoeff_toIneq (l : Literal V) : l.toIneq.maxCoeff = 1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Literal.toIneq]

@[simp] theorem Literal.maxWeight_toIneq (l : Literal V) : l.toIneq.maxWeight = 1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Literal.toIneq]

@[simp] theorem Literal.l1Norm_toIneq (l : Literal V) : l.toIneq.l1Norm = 1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Literal.toIneq]

@[simp] theorem Literal.coefficientBits_toIneq (l : Literal V) : l.toIneq.coefficientBits = 4 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [Literal.toIneq]

/-- Every coefficient of a translated clause `c.toIneq` lies in `{-1, 0, 1}`. -/
theorem Clause.maxCoeff_toIneq_le [DecidableEq V] (c : Clause V) : c.toIneq.maxCoeff ≤ 1 := by
  refine maxCoeff_le_iff.2 fun v => ?_
  rw [Clause.toIneq, coeff_add, coeff_contra, zero_add, coeff_sum, sum_apply]
  have hval (l : Literal V) : l.toIneq.coeff v =
      (if l = (v, true) then (1 : ℤ) else 0) + (if l = (v, false) then (-1 : ℤ) else 0) := by
    rcases l with ⟨w, _ | _⟩ <;> by_cases hwv : w = v <;> simp [Literal.toIneq, hwv]
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq']
  split_ifs <;> decide

theorem Clause.natAbs_bound_toIneq_le [DecidableEq V] (c : Clause V) :
    c.toIneq.bound.natAbs ≤ c.width + 1 := by
  rw [Clause.toIneq, bound_add, bound_contra, bound_sum]
  have hlo : -(c.width : ℤ) ≤ ∑ l ∈ c.toFinset, l.toIneq.bound := by
    simpa [Clause.width] using Finset.card_nsmul_le_sum c.toFinset (fun l => l.toIneq.bound)
      (-1) fun ⟨_, b⟩ _ => by cases b <;> simp [Literal.toIneq]
  have hhi : ∑ l ∈ c.toFinset, l.toIneq.bound ≤ 0 :=
    Finset.sum_nonpos fun ⟨_, b⟩ _ => by cases b <;> simp [Literal.toIneq]
  omega

theorem Clause.maxWeight_toIneq_le [DecidableEq V] (c : Clause V) :
    c.toIneq.maxWeight ≤ c.width + 1 :=
  max_le (c.maxCoeff_toIneq_le.trans (Nat.le_add_left 1 _)) c.natAbs_bound_toIneq_le

theorem Clause.l1Norm_toIneq_le [DecidableEq V] (c : Clause V) :
    c.toIneq.l1Norm ≤ c.width := by
  rw [Clause.toIneq]
  refine (l1Norm_add_le _ _).trans ?_
  rw [l1Norm_contra, zero_add, Clause.width]
  induction c.toFinset using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    refine (l1Norm_add_le _ _).trans ?_
    rw [Literal.l1Norm_toIneq]
    omega

theorem Clause.card_support_toIneq_le [DecidableEq V] (c : Clause V) :
    c.toIneq.coeff.support.card ≤ c.width :=
  c.toIneq.card_support_le_l1Norm.trans c.l1Norm_toIneq_le

/-! ## Proof-level weight, support, and bit-size measures -/

namespace CuttingPlanes

/-- Maximum weight (`maxCoeff` and `|bound|`) across all lines of a proof. -/
@[expose] def maxWeight (ls : List (Ineq V)) : ℕ :=
  (ls.map Ineq.maxWeight).foldr max 0

/-- Maximum support size (`|I.coeff.support|`) across all lines of a proof. -/
@[expose] def maxSupport (ls : List (Ineq V)) : ℕ :=
  (ls.map fun I => I.coeff.support.card).foldr max 0

/-- Total coefficient bit cost `∑_{I ∈ ls} I.coefficientBits` of a proof. -/
@[expose] def bitSize (ls : List (Ineq V)) : ℕ :=
  (ls.map Ineq.coefficientBits).sum

/-- `I` has a cutting planes derivation from `Γ` of at most `s` lines and maximum weight at most
`W`. -/
@[expose] def DerivableInSizeAndWeight (Γ : Set (Ineq V)) (I : Ineq V) (s W : ℕ) : Prop :=
  ∃ ls, IsProof Γ ls ∧ I ∈ ls ∧ ls.length ≤ s ∧ maxWeight ls ≤ W

/-- `Γ` has a cutting planes refutation of at most `s` lines and maximum weight at most `W`. -/
@[expose] def RefutableInSizeAndWeight (Γ : Set (Ineq V)) (s W : ℕ) : Prop :=
  DerivableInSizeAndWeight Γ contra s W

/-- `I` has a cutting planes derivation from `Γ` of total coefficient bit cost at most `B`. -/
@[expose] def DerivableInBitSize (Γ : Set (Ineq V)) (I : Ineq V) (B : ℕ) : Prop :=
  ∃ ls, IsProof Γ ls ∧ I ∈ ls ∧ bitSize ls ≤ B

/-- `Γ` has a cutting planes refutation of total coefficient bit cost at most `B`. -/
@[expose] def RefutableInBitSize (Γ : Set (Ineq V)) (B : ℕ) : Prop :=
  DerivableInBitSize Γ contra B

variable {Γ Δ : Set (Ineq V)} {ls ls' : List (Ineq V)} {I J : Ineq V} {s t W W' B B' : ℕ}

@[simp] theorem maxWeight_nil : maxWeight ([] : List (Ineq V)) = 0 := rfl
@[simp] theorem maxWeight_cons (I : Ineq V) (ls : List (Ineq V)) :
    maxWeight (I :: ls) = max I.maxWeight (maxWeight ls) := rfl

theorem maxWeight_le_iff : maxWeight ls ≤ W ↔ ∀ I ∈ ls, I.maxWeight ≤ W := by
  induction ls with
  | nil => simp
  | cons I ls ih => simp [ih]

theorem maxWeight_append (ls₁ ls₂ : List (Ineq V)) :
    maxWeight (ls₁ ++ ls₂) = max (maxWeight ls₁) (maxWeight ls₂) := by
  induction ls₁ with
  | nil => simp
  | cons I ls₁ ih => simp [ih, max_assoc]

theorem maxWeight_le_of_sublist (h : ls.Sublist ls') : maxWeight ls ≤ maxWeight ls' :=
  maxWeight_le_iff.2 fun I hI => maxWeight_le_iff.1 le_rfl I (h.subset hI)

@[simp] theorem maxSupport_nil : maxSupport ([] : List (Ineq V)) = 0 := rfl
@[simp] theorem maxSupport_cons (I : Ineq V) (ls : List (Ineq V)) :
    maxSupport (I :: ls) = max I.coeff.support.card (maxSupport ls) := rfl

theorem maxSupport_le_iff {n : ℕ} :
    maxSupport ls ≤ n ↔ ∀ I ∈ ls, I.coeff.support.card ≤ n := by
  induction ls with
  | nil => simp
  | cons I ls ih => simp [ih]

theorem maxSupport_append (ls₁ ls₂ : List (Ineq V)) :
    maxSupport (ls₁ ++ ls₂) = max (maxSupport ls₁) (maxSupport ls₂) := by
  induction ls₁ with
  | nil => simp
  | cons I ls₁ ih => simp [ih, max_assoc]

theorem maxSupport_le_of_sublist (h : ls.Sublist ls') : maxSupport ls ≤ maxSupport ls' :=
  maxSupport_le_iff.2 fun I hI => maxSupport_le_iff.1 le_rfl I (h.subset hI)

@[simp] theorem bitSize_nil : bitSize ([] : List (Ineq V)) = 0 := rfl
@[simp] theorem bitSize_cons (I : Ineq V) (ls : List (Ineq V)) :
    bitSize (I :: ls) = I.coefficientBits + bitSize ls := rfl
@[simp] theorem bitSize_append (ls₁ ls₂ : List (Ineq V)) :
    bitSize (ls₁ ++ ls₂) = bitSize ls₁ + bitSize ls₂ := by
  simp [bitSize]

theorem bitSize_le_of_sublist (h : ls.Sublist ls') : bitSize ls ≤ bitSize ls' :=
  (h.map Ineq.coefficientBits).sum_le_sum fun _ _ => Nat.zero_le _

theorem length_le_bitSize (ls : List (Ineq V)) : ls.length ≤ bitSize ls := by
  simpa [bitSize] using List.length_le_sum_of_one_le (ls.map Ineq.coefficientBits) fun _ hx =>
    let ⟨I, _, h⟩ := List.mem_map.1 hx
    h ▸ I.one_le_coefficientBits

theorem coefficientBits_le_bitSize_of_mem (hI : I ∈ ls) : I.coefficientBits ≤ bitSize ls :=
  List.le_sum_of_mem (List.mem_map_of_mem hI)

theorem maxSupport_le_bitSize (ls : List (Ineq V)) : maxSupport ls ≤ bitSize ls :=
  maxSupport_le_iff.2 fun I hI =>
    I.card_support_le_coefficientBits.trans (coefficientBits_le_bitSize_of_mem hI)

theorem log_maxWeight_le_bitSize (ls : List (Ineq V)) :
    Nat.log 2 (maxWeight ls) ≤ bitSize ls := by
  induction ls with
  | nil => simp
  | cons I ls ih =>
    have := I.log_maxWeight_add_two_le_coefficientBits
    rw [maxWeight_cons, bitSize_cons, Monotone.map_max fun _ _ h => Nat.log_mono_right h]
    omega

theorem bitSize_le (ls : List (Ineq V)) :
    bitSize ls ≤ ls.length * ((maxSupport ls + 1) * (Nat.log 2 (maxWeight ls) + 2)) := by
  simpa [bitSize] using List.sum_le_length_nsmul (ls.map Ineq.coefficientBits)
    ((maxSupport ls + 1) * (Nat.log 2 (maxWeight ls) + 2)) fun _ hx =>
      let ⟨I, hI, h⟩ := List.mem_map.1 hx
      h ▸ I.coefficientBits_le.trans (Nat.mul_le_mul
        (Nat.add_le_add_right (maxSupport_le_iff.1 le_rfl I hI) 1)
        (Nat.add_le_add_right (Nat.log_mono_right (maxWeight_le_iff.1 le_rfl I hI)) 2))

theorem bitSize_le_of_bounds {n : ℕ} (hn : maxSupport ls ≤ n) (hW : maxWeight ls ≤ W) :
    bitSize ls ≤ ls.length * ((n + 1) * (Nat.log 2 W + 2)) :=
  (bitSize_le ls).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.add_le_add_right (Nat.log_mono_right hW) 2)))

theorem maxSupport_le_fintype [Fintype V] (ls : List (Ineq V)) :
    maxSupport ls ≤ Fintype.card V :=
  maxSupport_le_iff.2 fun _ _ => Finset.card_le_univ _

namespace DerivableInSizeAndWeight

theorem mono (h : DerivableInSizeAndWeight Γ I s W) (hs : s ≤ t) (hW : W ≤ W') :
    DerivableInSizeAndWeight Γ I t W' :=
  let ⟨ls, hp, hI, hlen, hw⟩ := h
  ⟨ls, hp, hI, hlen.trans hs, hw.trans hW⟩

theorem toDerivableInSize (h : DerivableInSizeAndWeight Γ I s W) : DerivableInSize Γ I s :=
  let ⟨ls, hp, hI, hlen, _⟩ := h
  ⟨ls, hp, hI, hlen⟩

theorem hyp (hI : I ∈ Γ) : DerivableInSizeAndWeight Γ I 1 I.maxWeight :=
  ⟨[I], IsProof.nil.hyp hI, List.mem_cons_self, le_rfl, by simp⟩

theorem nonneg (v : V) : DerivableInSizeAndWeight Γ (Ineq.nonneg v) 1 1 :=
  ⟨[Ineq.nonneg v], IsProof.nil.nonneg v, List.mem_cons_self, le_rfl, by simp⟩

theorem leOne (v : V) : DerivableInSizeAndWeight Γ (Ineq.leOne v) 1 1 :=
  ⟨[Ineq.leOne v], IsProof.nil.leOne v, List.mem_cons_self, le_rfl, by simp⟩

theorem add (hI : DerivableInSizeAndWeight Γ I s W) (hJ : DerivableInSizeAndWeight Γ J t W') :
    DerivableInSizeAndWeight Γ (I + J) (s + t + 1) (max (max W W') (I + J).maxWeight) := by
  obtain ⟨ls₁, hp₁, hmem₁, hlen₁, hw₁⟩ := hI
  obtain ⟨ls₂, hp₂, hmem₂, hlen₂, hw₂⟩ := hJ
  refine ⟨(I + J) :: (ls₁ ++ ls₂),
    (hp₁.append hp₂).add (List.mem_append_left _ hmem₁) (List.mem_append_right _ hmem₂),
    List.mem_cons_self, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append]
    omega
  · rw [maxWeight_cons, maxWeight_append]
    omega

theorem smul (hI : DerivableInSizeAndWeight Γ I s W) (c : ℕ) (hc : 0 < c) :
    DerivableInSizeAndWeight Γ (c • I) (s + 1) (max W (c * I.maxWeight)) := by
  obtain ⟨ls, hp, hmem, hlen, hw⟩ := hI
  refine ⟨(c • I) :: ls, hp.smul c hc hmem, List.mem_cons_self, by simpa using hlen, ?_⟩
  rw [maxWeight_cons, Ineq.maxWeight_nsmul]
  omega

theorem div (hI : DerivableInSizeAndWeight Γ I s W) (c : ℕ) (hc : 0 < c)
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) :
    DerivableInSizeAndWeight Γ (I.div c) (s + 1) W := by
  obtain ⟨ls, hp, hmem, hlen, hw⟩ := hI
  refine ⟨I.div c :: ls, hp.div c hc hdvd hmem, List.mem_cons_self, by simpa using hlen, ?_⟩
  rw [maxWeight_cons]
  exact max_le ((I.maxWeight_div_le hc).trans (maxWeight_le_iff.1 hw I hmem)) hw

end DerivableInSizeAndWeight

theorem RefutableInBitSize.toRefutableInSize (h : RefutableInBitSize Γ B) :
    RefutableInSize Γ B :=
  let ⟨ls, hp, hmem, hb⟩ := h
  ⟨ls, hp, hmem, (length_le_bitSize ls).trans hb⟩

theorem RefutableInBitSize.mono (h : RefutableInBitSize Γ B) (hB : B ≤ B') :
    RefutableInBitSize Γ B' :=
  let ⟨ls, hp, hmem, hb⟩ := h
  ⟨ls, hp, hmem, hb.trans hB⟩

theorem RefutableInBitSize.not_exists_holds (h : RefutableInBitSize Γ B) :
    ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ :=
  h.toRefutableInSize.not_exists_holds

theorem RefutableInBitSize.not_satisfiable [DecidableEq V] {φ : CNF V}
    (h : RefutableInBitSize φ.toIneqs B) : ¬ φ.Satisfiable :=
  h.toRefutableInSize.not_satisfiable

theorem RefutableInSizeAndWeight.toRefutableInBitSize [Fintype V]
    (h : RefutableInSizeAndWeight Γ s W) :
    RefutableInBitSize Γ (s * ((Fintype.card V + 1) * (Nat.log 2 W + 2))) := by
  obtain ⟨ls, hp, hmem, hlen, hw⟩ := h
  refine ⟨ls, hp, hmem, (bitSize_le_of_bounds (maxSupport_le_fintype ls) hw).trans ?_⟩
  exact Nat.mul_le_mul_right _ hlen

/-! ## Weight-bounded and bit-size polynomial refutation of `PHP^m_n` -/

open CNF

private theorem maxWeight_holeSum {m n : ℕ} (P : Finset (Fin m)) (j : Fin n) :
    (holeSum P j).maxWeight ≤ 1 := by
  refine Ineq.maxWeight_le_iff.2 ⟨fun ⟨k, j'⟩ => ?_, by simp [holeSum]⟩
  have h : (holeSum P j).coeff (k, j') = if k ∈ P ∧ j = j' then -1 else 0 := by
    by_cases hj : j = j' <;> simp [holeSum, sum_apply, Finsupp.single_apply, hj, apply_ite Neg.neg]
  rw [h]
  split_ifs <;> decide

private theorem add_sum_weight {ι : Type*} {Γ : Set (Ineq V)} {f : ι → Ineq V}
    {I : Ineq V} {s r W : ℕ} (u : Finset ι)
    (hI : DerivableInSizeAndWeight Γ I s W)
    (hf : ∀ i ∈ u, DerivableInSizeAndWeight Γ (f i) r W)
    (hpart : ∀ t ⊆ u, (I + ∑ i ∈ t, f i).maxWeight ≤ W) :
    DerivableInSizeAndWeight Γ (I + ∑ i ∈ u, f i) (s + u.card * (r + 1)) W := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hI
  | @insert a u ha ih =>
    have hcomb := (ih (fun i hi => hf i (mem_insert_of_mem hi))
      (fun t ht => hpart t (ht.trans (Finset.subset_insert a u)))).add
      (hf a (mem_insert_self a u))
    have heq : I + ∑ i ∈ u, f i + f a = I + ∑ i ∈ insert a u, f i := by
      rw [Finset.sum_insert ha, ← add_assoc, add_right_comm I]
    rw [heq] at hcomb
    refine hcomb.mono ?_ (max_le (max_le le_rfl le_rfl) (hpart _ Finset.Subset.rfl))
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    omega

private theorem sum_weight {ι : Type*} {Γ : Set (Ineq V)} {f : ι → Ineq V}
    {r W : ℕ} {u : Finset ι} (hu : u.Nonempty)
    (hf : ∀ i ∈ u, DerivableInSizeAndWeight Γ (f i) r W)
    (hpart : ∀ t ⊆ u, (∑ i ∈ t, f i).maxWeight ≤ W) :
    DerivableInSizeAndWeight Γ (∑ i ∈ u, f i) (u.card * (r + 1)) W := by
  classical
  obtain ⟨a, ha⟩ := hu
  have hsub := add_sum_weight (u.erase a) (hf a ha)
    (fun i hi => hf i (mem_of_mem_erase hi))
    fun t ht => by
      have hat : a ∉ t := fun h => (mem_erase.1 (ht h)).1 rfl
      rw [← Finset.sum_insert hat]
      exact hpart _ (insert_subset ha (ht.trans (erase_subset _ _)))
  rw [Finset.add_sum_erase _ _ ha] at hsub
  refine hsub.mono ?_ le_rfl
  rw [← Finset.card_erase_add_one ha, Nat.add_mul, Nat.one_mul]
  omega

/-- Weight-bounded derivation of `-∑_{i ∈ P} x_{ij} ≥ -1` from `PHP^m_n` with at most
`#P (#P + 3)` lines and all weights at most `2 #P + 1`. -/
private theorem derivableInSizeAndWeight_holeSum {m n : ℕ} {P : Finset (Fin m)} (hP : P.Nonempty)
    (j : Fin n) :
    DerivableInSizeAndWeight (pigeonhole m n).toIneqs (holeSum P j)
      (P.card * (P.card + 3)) (2 * P.card + 1) := by
  induction hP using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : holeSum {a} j = leOne (a, j) := by ext <;> simp [holeSum]
    exact heq ▸ (DerivableInSizeAndWeight.leOne _).mono (by simp) (by simp)
  | cons a P ha hP ih =>
    let W := 2 * (P.card + 1) + 1
    have hsmul := (ih.smul P.card hP.card_pos).mono (W' := W) le_rfl (max_le (by omega)
      ((Nat.mul_le_mul_left P.card (maxWeight_holeSum P j)).trans (by omega)))
    have hhole (i : Fin m) (hi : i ∈ P) : DerivableInSizeAndWeight (pigeonhole m n).toIneqs
        (contra + (leOne (i, j) + leOne (a, j))) 1 W :=
      (DerivableInSizeAndWeight.hyp
        (mem_toIneqs_pigeonhole (ne_of_mem_of_not_mem hi ha) j)).mono le_rfl
        ((maxWeight_add_le _ _).trans <| (Nat.add_le_add_left (maxWeight_add_le _ _) _).trans <| by
          simp only [maxWeight_contra, maxWeight_leOne, W]
          omega)
    have hpart (t : Finset (Fin m)) (ht : t ⊆ P) :
        (P.card • holeSum P j + ∑ i ∈ t, (contra + (leOne (i, j) + leOne (a, j)))).maxWeight ≤
          2 * P.card + 1 := by
      have htc : t.card ≤ P.card := Finset.card_le_card ht
      have hsum_c : (∑ i ∈ t, (contra + (leOne (i, j) + leOne (a, j)))).coeff =
          (holeSum t j + t.card • leOne (a, j)).coeff := by
        simp [holeSum, Finset.sum_add_distrib]
      have h1 : (P.card • holeSum P j).maxCoeff ≤ P.card := by
        rw [maxCoeff_nsmul]
        exact (Nat.mul_le_mul_left _ ((holeSum P j).maxCoeff_le_maxWeight.trans
          (maxWeight_holeSum P j))).trans_eq (mul_one _)
      have h2 : (∑ i ∈ t, (contra + (leOne (i, j) + leOne (a, j)))).maxCoeff ≤ t.card + 1 := by
        rw [maxCoeff, hsum_c]
        refine (maxCoeff_add_le _ _).trans ?_
        have := (holeSum t j).maxCoeff_le_maxWeight.trans (maxWeight_holeSum t j)
        rw [maxCoeff_nsmul, maxCoeff_leOne, mul_one]
        omega
      refine max_le ((maxCoeff_add_le _ _).trans (by omega)) ?_
      simp only [holeSum, bound_add, bound_nsmul, bound_sum, bound_contra, bound_leOne,
        nsmul_eq_mul, Finset.sum_const]
      omega
    have hdiv := (((add_sum_weight P hsmul hhole fun t ht => (hpart t ht).trans (by omega)).add
        ((DerivableInSizeAndWeight.leOne _).mono le_rfl (by omega))).mono le_rfl
        (max_le (max_le le_rfl le_rfl) ((maxWeight_add_le _ _).trans <|
          (Nat.add_le_add_right (hpart P Finset.Subset.rfl) _).trans <| by
            simp only [maxWeight_leOne, W]
            omega))).div
      (P.card + 1) (Nat.succ_pos _) fun v => by
        rw [coeff_holeSum_step ha j, smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
    rw [div_holeSum_step ha j] at hdiv
    refine hdiv.mono ?_ (by rw [Finset.card_cons])
    simp only [Finset.card_cons]
    nlinarith

/-- **Weight-bounded polynomial cutting planes refutation of `PHP^m_n`**
[Cook, Coullard and Turán][CookCoullardTuran1987]: for `m > n`, `PHP^m_n` has a cutting planes
refutation with at most `(n + 1) * (m + 1)²` lines and every coefficient and bound at most
`2 * m + 1` in absolute value. -/
theorem refutableInSizeAndWeight_pigeonhole {m n : ℕ} (h : n < m) :
    RefutableInSizeAndWeight (pigeonhole m n).toIneqs ((n + 1) * (m + 1) ^ 2) (2 * m + 1) := by
  have hm : (univ : Finset (Fin m)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
  let W := 2 * m + 1
  have hsum_snd (i k : Fin m) (j' : Fin n) :
      (∑ j : Fin n, (Finsupp.single (i, j) (1 : ℤ)) (k, j')) = if i = k then 1 else 0 := by
    by_cases hik : i = k <;> simp [Finsupp.single_apply, hik]
  have hp_part (t : Finset (Fin m)) :
      (∑ i ∈ t, (contra + ∑ j : Fin n, nonneg (i, j))).maxWeight ≤ m :=
    Ineq.maxWeight_le_iff.2 ⟨fun ⟨k, j'⟩ => by
      simp only [coeff_sum, coeff_add, coeff_contra, zero_add, coeff_nonneg,
        sum_apply, hsum_snd, Finset.sum_ite_eq']
      split_ifs <;> omega, by
      simp only [bound_sum, bound_add, bound_contra, bound_nonneg, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : t.card ≤ m := by simpa using Finset.card_le_univ t
      omega⟩
  have hp_single (i : Fin m) : DerivableInSizeAndWeight (pigeonhole m n).toIneqs
      (contra + ∑ j : Fin n, nonneg (i, j)) 1 W :=
    (DerivableInSizeAndWeight.hyp
      (toIneq_pigeonClause i ▸ toIneq_mem_toIneqs (mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩)))).mono
      le_rfl (le_trans (b := m) (by simpa using hp_part {i}) (by omega))
  have hhole_sum (t : Finset (Fin n)) :
      (∑ j ∈ t, holeSum (univ : Finset (Fin m)) j).maxWeight ≤ t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      exact (maxWeight_add_le _ _).trans
        ((Nat.add_le_add (maxWeight_holeSum _ _) ih).trans_eq (Nat.add_comm _ _))
  have hh_part (t : Finset (Fin n)) (_ : t ⊆ univ) :
      (∑ i : Fin m, (contra + ∑ j : Fin n, nonneg (i, j)) +
        ∑ j ∈ t, holeSum (univ : Finset (Fin m)) j).maxWeight ≤ W :=
    (maxWeight_add_le _ _).trans <| (Nat.add_le_add (hp_part univ) (hhole_sum t)).trans <| by
      have : t.card ≤ n := by simpa using Finset.card_le_univ t
      omega
  have hh := add_sum_weight (univ : Finset (Fin n))
    (sum_weight hm (fun i _ => hp_single i) fun t _ => (hp_part t).trans (by omega))
    (fun j _ => by simpa [Fintype.card_fin] using derivableInSizeAndWeight_holeSum hm j) hh_part
  have hd := hh.div (m - n) (by omega) fun v => by
    rw [coeff_pigeonhole_sum]
    exact dvd_zero _
  rw [div_pigeonhole_sum h] at hd
  refine hd.mono ?_ le_rfl
  simp only [Finset.card_univ, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left m h.le]

/-- **Bit-size polynomial cutting planes refutation of `PHP^m_n`**: for `m > n`, `PHP^m_n` has a
cutting planes refutation of total coefficient bit cost at most
`(n + 1) * (m + 1)² * ((m * n + 1) * (Nat.log 2 (2 * m + 1) + 2))`. -/
theorem refutableInBitSize_pigeonhole {m n : ℕ} (h : n < m) :
    RefutableInBitSize (pigeonhole m n).toIneqs
      ((n + 1) * (m + 1) ^ 2 * ((m * n + 1) * (Nat.log 2 (2 * m + 1) + 2))) := by
  simpa [Fintype.card_prod, Fintype.card_fin] using
    (refutableInSizeAndWeight_pigeonhole h).toRefutableInBitSize

/-- **Bit-size polynomial cutting planes refutation of `PHP^{n+1}_n`**. -/
theorem refutableInBitSize_pigeonhole_succ (n : ℕ) :
    RefutableInBitSize (pigeonhole (n + 1) n).toIneqs
      ((n + 1) * (n + 2) ^ 2 * (((n + 1) * n + 1) * (Nat.log 2 (2 * (n + 1) + 1) + 2))) :=
  refutableInBitSize_pigeonhole n.lt_succ_self

/-- **Superpolynomial separation of cutting planes from resolution under coefficient bit cost**
[Cook, Coullard and Turán][CookCoullardTuran1987] [Haken][Haken1985]: no polynomially bounded `f`
turns every cutting planes refutation of `PHP^{n+1}_n` of bit-size at most `B` into a resolution
refutation of at most `f B` lines. The explicit bounds behind it are `2 ^ (n / 24)` resolution lines
(`CNF.two_pow_le_of_refutableInSize_pigeonhole`) and the polynomial of
`refutableInBitSize_pigeonhole_succ`. -/
theorem not_exists_polynomiallyBounded_refutableInBitSize_pigeonhole :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n B,
      RefutableInBitSize (pigeonhole (n + 1) n).toIneqs B →
        (pigeonhole (n + 1) n).RefutableInSize (f B) := by
  rintro ⟨f, hf, hsim⟩
  let g : ℕ → ℕ := fun k =>
    f ((24 * k + 1) * (24 * k + 2) ^ 2 *
      (((24 * k + 1) * (24 * k) + 1) * (Nat.log 2 (2 * (24 * k + 1) + 1) + 2)))
  have hg : PolynomiallyBounded g := hf.comp (by fun_prop)
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  have hlb := two_pow_le_of_refutableInSize_pigeonhole
    (hsim (24 * k) _ (refutableInBitSize_pigeonhole_succ (24 * k)))
  rw [show 24 * k / 24 = k by omega] at hlb
  exact absurd hk (not_lt.2 hlb)

section DenseEncoding

open Turing.MultiTapeTM

variable {ι : Type} [Fintype ι]

/-- Encode an inequality as a framed table of signed binary integers. The fixed enumeration
of `Option ι` assigns a position to the bound (`none`) and to each coefficient (`some i`),
including zero coefficients. -/
@[expose] def encIneq : Ineq ι ↪ List Bool where
  toFun I := encPi encIntBin (fun i : Option ι => i.elim I.bound I.coeff)
  inj' := by
    intro I J h
    have heq := (encPi (Index := Option ι) encIntBin).injective h
    exact Ineq.ext (Finsupp.ext fun i => congrFun heq (some i)) (congrFun heq none)

/-- A coefficient budget controls the length of the full framed list when the variable
alphabet is finite. This encodes all inequality lines, with no extra proof annotations. -/
theorem length_encList_encIneq_le {lines : List (Ineq ι)} {budget : ℕ}
    (h : bitSize lines ≤ budget) :
    (encList encIneq lines).length ≤
      budget * (2 * (Fintype.card (Option ι) * (2 * budget + 1)) + 1) := by
  refine (length_encList_le encIneq lines
      (b := Fintype.card (Option ι) * (2 * budget + 1)) fun I hI => ?_).trans
    (Nat.mul_le_mul_right _ ((length_le_bitSize lines).trans h))
  have hlog := I.log_maxWeight_add_two_le_coefficientBits.trans
    ((coefficientBits_le_bitSize_of_mem hI).trans h)
  refine length_encPi_le (bound := budget) encIntBin
    (fun i : Option ι => i.elim I.bound I.coeff) fun i => ?_
  have hcoeff : (i.elim I.bound I.coeff).natAbs ≤ I.maxWeight :=
    i.rec I.natAbs_bound_le_maxWeight I.natAbs_coeff_le_maxWeight
  have hsize := Nat.size_le.mpr
    (hcoeff.trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two I.maxWeight))
  rw [length_encIntBin]
  omega

end DenseEncoding

end CuttingPlanes

end

end Cslib.Logic.PL
