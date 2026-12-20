/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
import CslibFrontier.Logics.Propositional.CuttingPlanes.Completeness
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith

/-!
# Cutting planes with division by 2 (Buss–Clote 1996)

[Buss and Clote][BussClote1996] showed that restricting cutting planes so that rounded division is
allowed **only by `2`** (and positive scalar multiplication is eliminated in favor of addition)
yields a proof system `CP₂` (`Cslib.Logic.PL.CuttingPlanesDiv2`) that polynomially simulates full
cutting planes (`Cslib.Logic.PL.CuttingPlanes`) in total coefficient bit cost (`O(B⁵)` lines and
bit-size; in line count alone, simulating a line of support `≤ n` and weight `≤ W` takes at most
`divStepBound n W` lines (`2 * n * (Nat.log 2 (W + 1) + 2)` plus
`(Nat.log 2 ((n + 1) * W + 1) + 1) * (3 * Nat.log 2 (W + 1) + 7) + 6`), so unrestricted
doubly-exponential weights can blow up line count exponentially).

## Proof outline

1. **Binary doubling (`smul`):** any positive multiple `c • I` is derived from `I` using at most
   `2 * Nat.log 2 c` additions, with intermediate weights at most `c * I.maxWeight`.
2. **Arbitrary rounded division (`div c`) by binary halving:**
   * If `I.coeff = 0`, repeated division by `2` reduces `0 ≥ b` to `0 ≥ ±1`, and binary doubling
     produces `0 ≥ ⌈b / c⌉` without introducing any variables (working even over an empty variable
     type `V`).
   * If `I.coeff ≠ 0` and `c ≥ 2`, choose `k = Nat.clog 2 c` so `2^(k - 1) < c ≤ 2^k` and
     `r = 2^k - c < 2^(k - 1)`. When `r = 0`, `k` divisions by `2` finish immediately. Otherwise
     we derive a base inequality `J₀` with the target coefficients `(I.div c).coeff` from the box
     axioms `xᵥ ≥ 0` and `-xᵥ ≥ -1`. If `(I.div c).bound ≤ J₀.bound`, weakening by `0 ≥ -1`
     finishes. Otherwise we maintain `H` with `H.coeff = (I.div c).coeff` and gap
     `d = (I.div c).bound - H.bound ≥ 1`: forming `S = I + r • H` (coefficients `2^k • J.coeff`)
     and dividing by `2` `k` times produces `H'` with `0 ≤ (I.div c).bound - H'.bound ≤ d / 2`,
     reaching `I.div c` in `≤ Nat.log 2 d₀ + 1` rounds while keeping every intermediate weight
     at most `2 * (n + 1) * W² + W + 1` and support within `I.coeff.support`.
3. **Polynomial equivalence in coefficient costs:** replaying a cutting planes proof of
   coefficient cost `B` yields a `CP₂` proof of cost `O(B⁵)` (and conversely every `CP₂` proof
   is already a `CP` proof with identical lines and bit-size).
4. **Direct bit-size simulation of resolution and `PHP^m_n` separation:** Cook–Coullard–Turán's
   resolution step uses only literal axioms, additions, and division by `2`, so resolution
   simulates directly into `CP₂` (and `CP`) with line `maxWeight ≤ 4 * w + 2` and support at
   most `2 * w` (`IsProof.cuttingPlanesDiv2_weight`); combined with
   `refutableInBitSize_pigeonhole`, `CP₂` refutes `PHP^{n+1}_n` in polynomial bit-size, whereas
   resolution needs `2 ^ (n / 24)` lines (`CNF.two_pow_le_of_refutableInSize_pigeonhole`).

## Main definitions

* `Cslib.Logic.PL.CuttingPlanesDiv2.IsProof`, `Cslib.Logic.PL.CuttingPlanesDiv2.rules`: cutting
  planes derivations with addition and rounded division by `2` only.
* `Cslib.Logic.PL.CuttingPlanesDiv2.DerivableInSize`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.RefutableInSize`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.DerivableInSizeAndWeight`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.RefutableInSizeAndWeight`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.DerivableInBitSize`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.RefutableInBitSize`: size, weight, and bit-size measures.

## Main results

* `Cslib.Logic.PL.CuttingPlanesDiv2.IsProof.toCuttingPlanes`: every `CP₂` proof is a `CP` proof.
* `Cslib.Logic.PL.CuttingPlanes.IsProof.toDivTwo`: **Buss–Clote simulation** of arbitrary `CP`
  proofs by `CP₂` with explicit line, weight, and support bounds.
* `Cslib.Logic.PL.CuttingPlanes.RefutableInBitSize.toDivTwo`: polynomial coefficient cost bound
  from CP to CP₂ (`bitSize ≤ 3840 * (B + 1) ^ 5`).
* `Cslib.Logic.PL.CuttingPlanesDiv2.exists_refutableInSize_iff_not_exists_holds`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.exists_refutableInSize_iff_not_satisfiable`: soundness and
  completeness of `CP₂`.
* `Cslib.Logic.PL.CNF.IsProof.cuttingPlanesDiv2_weight`,
  `Cslib.Logic.PL.CNF.RefutableInSize.cuttingPlanesDiv2_bitSize`,
  `Cslib.Logic.PL.CNF.RefutableInSize.cuttingPlanes_bitSize`: weight- and bit-size-bounded
  simulation of resolution by `CP₂` and `CP`.
* `Cslib.Logic.PL.CuttingPlanesDiv2.refutableInBitSize_pigeonhole`,
  `Cslib.Logic.PL.CuttingPlanesDiv2.not_exists_polynomiallyBounded_refutableInBitSize_pigeonhole`:
  polynomial bit-size `CP₂` refutations of `PHP^m_n` and superpolynomial separation from
  resolution.

## References

* [S. R. Buss, P. Clote, *Cutting planes, connectivity, and threshold logic*][BussClote1996].
* [W. Cook, C. R. Coullard, Gy. Turán, *On the complexity of cutting-plane
  proofs*][CookCoullardTuran1987].
* [A. Haken, *The intractability of resolution*][Haken1985].
-/

public section

open Finset

namespace Cslib.Logic.PL

noncomputable section

open Ineq

/-! ## Cutting planes with division by 2 only (`CP₂`) -/

namespace CuttingPlanesDiv2

variable {V W : Type*}

/-- The axioms and inference rules of `CP₂` as `Cslib.Logic.PL.LineRule`s. -/
@[expose] def rules (V : Type*) : Set (LineRule (Ineq V)) :=
  {r | (∃ v, r = ⟨[], Ineq.nonneg v⟩) ∨ (∃ v, r = ⟨[], Ineq.leOne v⟩) ∨
    (∃ I J, r = ⟨[I, J], I + J⟩) ∨
    ∃ (I : Ineq V), (∀ v, (2 : ℤ) ∣ I.coeff v) ∧ r = ⟨[I], I.div 2⟩}

/-- A **division-by-2 cutting planes proof** (`CP₂`) from the inequalities `Γ`
[Buss and Clote][BussClote1996], listed from its last line to its first: every line is in `Γ`, an
axiom `xᵥ ≥ 0` or `-xᵥ ≥ -1`, the sum of two earlier lines, or an earlier line divided with
rounding by `2` when every coefficient is even. -/
abbrev IsProof (Γ : Set (Ineq V)) : List (Ineq V) → Prop :=
  LineProof (rules V) Γ

/-- `I` has a `CP₂` derivation from `Γ` with at most `s` lines. -/
@[expose] def DerivableInSize (Γ : Set (Ineq V)) (I : Ineq V) (s : ℕ) : Prop :=
  ∃ ls, IsProof Γ ls ∧ I ∈ ls ∧ ls.length ≤ s

/-- `Γ` has a `CP₂` refutation with at most `s` lines. -/
@[expose] def RefutableInSize (Γ : Set (Ineq V)) (s : ℕ) : Prop := DerivableInSize Γ contra s

/-- `I` has a `CP₂` derivation from `Γ` with at most `s` lines and maximum weight at most `M`. -/
@[expose] def DerivableInSizeAndWeight (Γ : Set (Ineq V)) (I : Ineq V) (s M : ℕ) : Prop :=
  ∃ ls, IsProof Γ ls ∧ I ∈ ls ∧ ls.length ≤ s ∧ CuttingPlanes.maxWeight ls ≤ M

/-- `Γ` has a `CP₂` refutation with at most `s` lines and maximum weight at most `M`. -/
@[expose] def RefutableInSizeAndWeight (Γ : Set (Ineq V)) (s M : ℕ) : Prop :=
  DerivableInSizeAndWeight Γ contra s M

/-- `I` has a `CP₂` derivation from `Γ` of total coefficient bit cost at most `B`. -/
@[expose] def DerivableInBitSize (Γ : Set (Ineq V)) (I : Ineq V) (B : ℕ) : Prop :=
  ∃ ls, IsProof Γ ls ∧ I ∈ ls ∧ CuttingPlanes.bitSize ls ≤ B

/-- `Γ` has a `CP₂` refutation of total coefficient bit cost at most `B`. -/
@[expose] def RefutableInBitSize (Γ : Set (Ineq V)) (B : ℕ) : Prop :=
  DerivableInBitSize Γ contra B

variable {Γ : Set (Ineq V)} {ls : List (Ineq V)} {I J : Ineq V} {s M B B' : ℕ}

/-- Every `CP₂` rule is a cutting planes rule. -/
theorem rules_subset_cuttingPlanes : rules V ⊆ CuttingPlanes.rules V := by
  intro r hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨I, J, rfl⟩ | ⟨I, hdvd, rfl⟩
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨v, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨I, J, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨I, 2, Nat.two_pos, hdvd, rfl⟩)))

namespace IsProof

/-- The axiom `xᵥ ≥ 0`. -/
theorem nonneg (h : IsProof Γ ls) (v : V) : IsProof Γ (Ineq.nonneg v :: ls) :=
  h.step (r := ⟨[], Ineq.nonneg v⟩) (Or.inl ⟨v, rfl⟩) (by simp)

/-- The axiom `-xᵥ ≥ -1`. -/
theorem leOne (h : IsProof Γ ls) (v : V) : IsProof Γ (Ineq.leOne v :: ls) :=
  h.step (r := ⟨[], Ineq.leOne v⟩) (Or.inr (Or.inl ⟨v, rfl⟩)) (by simp)

/-- The sum of two earlier lines. -/
theorem add (h : IsProof Γ ls) (hI : I ∈ ls) (hJ : J ∈ ls) : IsProof Γ ((I + J) :: ls) :=
  h.step (r := ⟨[I, J], I + J⟩) (Or.inr (Or.inr (Or.inl ⟨I, J, rfl⟩))) (by simp [hI, hJ])

/-- An earlier line divided with rounding by `2`. -/
theorem divTwo (h : IsProof Γ ls) (hdvd : ∀ v, (2 : ℤ) ∣ I.coeff v) (hI : I ∈ ls) :
    IsProof Γ (I.div 2 :: ls) :=
  h.step (r := ⟨[I], I.div 2⟩) (Or.inr (Or.inr (Or.inr ⟨I, hdvd, rfl⟩))) (by simp [hI])

/-- Every `CP₂` proof is a cutting planes proof with the exact same lines. -/
theorem toCuttingPlanes (h : IsProof Γ ls) : CuttingPlanes.IsProof Γ ls :=
  CuttingPlanes.isProof_iff_lineProof.2 (h.mono_rules rules_subset_cuttingPlanes)

theorem holds (h : IsProof Γ ls) {σ : V → Bool} (hσ : ∀ I ∈ Γ, I.Holds σ) (hI : I ∈ ls) :
    I.Holds σ :=
  h.toCuttingPlanes.holds hσ hI

theorem relabel (f : V → W) (h : IsProof Γ ls) :
    IsProof (Ineq.relabel f '' Γ) (ls.map (Ineq.relabel f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih => exact ih.hyp ⟨_, hI, rfl⟩
  | step _ hr hp ih =>
    rcases hr with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨I, J, rfl⟩ | ⟨I, hdvd, rfl⟩
    · simpa only [List.map_cons, relabel_nonneg] using ih.nonneg (f v)
    · simpa only [List.map_cons, relabel_leOne] using ih.leOne (f v)
    · simpa only [List.map_cons, relabel_add] using
        ih.add (List.mem_map_of_mem (hp I (by simp))) (List.mem_map_of_mem (hp J (by simp)))
    · simpa only [List.map_cons, relabel_div_of_dvd f hdvd] using
        ih.divTwo (dvd_coeff_relabel f hdvd) (List.mem_map_of_mem (hp I (by simp)))

end IsProof

theorem DerivableInSize.toCuttingPlanes (h : DerivableInSize Γ I s) :
    CuttingPlanes.DerivableInSize Γ I s :=
  let ⟨ls, hp, hI, hlen⟩ := h
  ⟨ls, hp.toCuttingPlanes, hI, hlen⟩

theorem RefutableInSize.toCuttingPlanes (h : RefutableInSize Γ s) :
    CuttingPlanes.RefutableInSize Γ s :=
  DerivableInSize.toCuttingPlanes h

theorem DerivableInSizeAndWeight.toCuttingPlanes (h : DerivableInSizeAndWeight Γ I s M) :
    CuttingPlanes.DerivableInSizeAndWeight Γ I s M :=
  let ⟨ls, hp, hI, hlen, hw⟩ := h
  ⟨ls, hp.toCuttingPlanes, hI, hlen, hw⟩

theorem RefutableInSizeAndWeight.toCuttingPlanes (h : RefutableInSizeAndWeight Γ s M) :
    CuttingPlanes.RefutableInSizeAndWeight Γ s M :=
  DerivableInSizeAndWeight.toCuttingPlanes h

theorem DerivableInBitSize.toCuttingPlanes (h : DerivableInBitSize Γ I B) :
    CuttingPlanes.DerivableInBitSize Γ I B :=
  let ⟨ls, hp, hI, hb⟩ := h
  ⟨ls, hp.toCuttingPlanes, hI, hb⟩

theorem RefutableInBitSize.toCuttingPlanes (h : RefutableInBitSize Γ B) :
    CuttingPlanes.RefutableInBitSize Γ B :=
  DerivableInBitSize.toCuttingPlanes h

theorem RefutableInSize.not_exists_holds (h : RefutableInSize Γ s) :
    ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ :=
  h.toCuttingPlanes.not_exists_holds

theorem RefutableInSize.not_satisfiable [DecidableEq V] {φ : CNF V}
    (h : RefutableInSize φ.toIneqs s) : ¬ φ.Satisfiable :=
  h.toCuttingPlanes.not_satisfiable

theorem RefutableInBitSize.toRefutableInSize (h : RefutableInBitSize Γ B) :
    RefutableInSize Γ B :=
  let ⟨ls, hp, hI, hb⟩ := h
  ⟨ls, hp, hI, (CuttingPlanes.length_le_bitSize ls).trans hb⟩

theorem RefutableInBitSize.mono (h : RefutableInBitSize Γ B) (hB : B ≤ B') :
    RefutableInBitSize Γ B' :=
  let ⟨ls, hp, hI, hb⟩ := h
  ⟨ls, hp, hI, hb.trans hB⟩

theorem RefutableInBitSize.not_exists_holds (h : RefutableInBitSize Γ B) :
    ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ :=
  h.toRefutableInSize.not_exists_holds

theorem RefutableInBitSize.not_satisfiable [DecidableEq V] {φ : CNF V}
    (h : RefutableInBitSize φ.toIneqs B) : ¬ φ.Satisfiable :=
  h.toRefutableInSize.not_satisfiable

/-! ## Bounded prefix extensions in `CP₂` -/

/-- Prepending at most `k` lines to a `CP₂` derivation while keeping every prepended line's weight
at most `M` and support contained in `S`. -/
private abbrev Extends (Γ : Set (Ineq V)) (M : ℕ) (S : Finset V) (ls ls' : List (Ineq V))
    (k : ℕ) : Prop :=
  LineProof.GrowsWith (rules V) Γ (fun K => K.maxWeight ≤ M ∧ K.coeff.support ⊆ S) ls ls' k

private theorem Extends.nonneg {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (v : V)
    (hM : 1 ≤ M) (hv : v ∈ S) : Extends Γ M S ls (Ineq.nonneg v :: ls) 1 :=
  LineProof.GrowsWith.step (r := ⟨[], Ineq.nonneg v⟩) h (Or.inl ⟨v, rfl⟩) (by simp)
    ⟨by simpa using hM,
      by rw [coeff_nonneg]; exact Finsupp.support_single_subset.trans (by simp [hv])⟩

private theorem Extends.leOne {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (v : V)
    (hM : 1 ≤ M) (hv : v ∈ S) : Extends Γ M S ls (Ineq.leOne v :: ls) 1 :=
  LineProof.GrowsWith.step (r := ⟨[], Ineq.leOne v⟩) h (Or.inr (Or.inl ⟨v, rfl⟩)) (by simp)
    ⟨by simpa using hM,
      by rw [coeff_leOne]; exact Finsupp.support_single_subset.trans (by simp [hv])⟩

private theorem Extends.add {M : ℕ} {S : Finset V} (h : IsProof Γ ls)
    (hI : I ∈ ls) (hJ : J ∈ ls) (hM : (I + J).maxWeight ≤ M)
    (hSI : I.coeff.support ⊆ S) (hSJ : J.coeff.support ⊆ S) :
    Extends Γ M S ls ((I + J) :: ls) 1 := by
  classical
  exact LineProof.GrowsWith.step (r := ⟨[I, J], I + J⟩) h (Or.inr (Or.inr (Or.inl ⟨I, J, rfl⟩)))
    (by simp [hI, hJ]) ⟨hM, (support_add_subset I J).trans (Finset.union_subset hSI hSJ)⟩

private theorem Extends.divTwo {M : ℕ} {S : Finset V} (h : IsProof Γ ls)
    (hdvd : ∀ v, (2 : ℤ) ∣ I.coeff v) (hI : I ∈ ls) (hM : I.maxWeight ≤ M)
    (hSI : I.coeff.support ⊆ S) : Extends Γ M S ls (I.div 2 :: ls) 1 :=
  LineProof.GrowsWith.step (r := ⟨[I], I.div 2⟩) h (Or.inr (Or.inr (Or.inr ⟨I, hdvd, rfl⟩)))
    (by simp [hI]) ⟨(I.maxWeight_div_le Nat.two_pos).trans hM, (support_div_subset I 2).trans hSI⟩

private theorem support_literal_toIneq_subset {S : Finset V} {l : Literal V} (hl : l.1 ∈ S) :
    l.toIneq.coeff.support ⊆ S := by
  rcases l with ⟨v, _ | _⟩ <;>
    exact Finsupp.support_single_subset.trans (by simpa using hl)

private theorem Extends.literal {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (l : Literal V)
    (hM : 1 ≤ M) (hl : l.1 ∈ S) : Extends Γ M S ls (l.toIneq :: ls) 1 := by
  rcases l with ⟨v, _ | _⟩
  · exact Extends.leOne h v hM hl
  · exact Extends.nonneg h v hM hl

/-! ## Binary doubling and iterated division by 2 -/

/-- **Binary doubling in `CP₂`:** given `I ∈ ls`, derives `c • I` (`c ≥ 1`) in at most
`2 * Nat.log 2 c` additions, keeping all weights at most `c * I.maxWeight` and supports within
`I.coeff.support`. -/
private theorem extends_nsmul {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (hI : I ∈ ls)
    {c : ℕ} (hc : 0 < c) (hM : c * I.maxWeight ≤ M) (hS : I.coeff.support ⊆ S) :
    ∃ ls', Extends Γ M S ls ls' (2 * Nat.log 2 c) ∧ c • I ∈ ls' := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases hc1 : c = 1
    · exact ⟨ls, (LineProof.GrowsWith.refl h).mono (Nat.zero_le _), by simpa [hc1] using hI⟩
    · obtain ⟨ls₁, hext₁, hmem₁⟩ := ih (c / 2) (by omega) (by omega)
        ((Nat.mul_le_mul_right _ (by omega)).trans hM)
      have hsup (k : ℕ) : (k • I).coeff.support ⊆ S := (support_nsmul_subset k I).trans hS
      have hdbl : (c / 2) • I + (c / 2) • I = (2 * (c / 2)) • I := by
        rw [← two_nsmul, smul_smul]
      have hstep1 : Extends Γ M S ls₁ ((2 * (c / 2)) • I :: ls₁) 1 :=
        hdbl ▸ Extends.add hext₁.lineProof hmem₁ hmem₁ (by
          rw [hdbl, maxWeight_nsmul]
          exact (Nat.mul_le_mul_right _ (by omega)).trans hM) (hsup _) (hsup _)
      have hlog : Nat.log 2 c = Nat.log 2 (c / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide) (by omega)
      by_cases hmod : c % 2 = 0
      · have hceq : 2 * (c / 2) = c := by omega
        exact ⟨_, hceq ▸ (hext₁.trans hstep1).mono (by omega), List.mem_cons_self⟩
      · have hadd : (2 * (c / 2)) • I + I = c • I := by
          rw [← succ_nsmul, show 2 * (c / 2) + 1 = c by omega]
        have hstep2 := Extends.add (M := M) hstep1.lineProof List.mem_cons_self
          (List.mem_cons_of_mem _ (hext₁.subset hI)) (by
            rw [hadd, maxWeight_nsmul]
            exact hM) (hsup _) hS
        exact ⟨_, hadd ▸ ((hext₁.trans hstep1).trans hstep2).mono (by omega), List.mem_cons_self⟩

private theorem div_one_eq (I : Ineq V) : I.div 1 = I := by
  ext v <;> simp [Ineq.div]

/-- Iterating `divTwo` `k` times yields `I.div (2 ^ k)` in `k` lines. -/
private theorem extends_divPowTwo {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (hI : I ∈ ls)
    (k : ℕ) (hdvd : ∀ v, ((2 ^ k : ℕ) : ℤ) ∣ I.coeff v) (hM : I.maxWeight ≤ M)
    (hS : I.coeff.support ⊆ S) :
    ∃ ls', Extends Γ M S ls ls' k ∧ I.div (2 ^ k) ∈ ls' := by
  induction k with
  | zero => exact ⟨ls, LineProof.GrowsWith.refl h, by simpa [div_one_eq] using hI⟩
  | succ k ih =>
    obtain ⟨ls₁, hext₁, hmem₁⟩ := ih fun v => dvd_trans (by simp [pow_succ]) (hdvd v)
    have h2_dvd (v : V) : (2 : ℤ) ∣ (I.div (2 ^ k)).coeff v := by
      obtain ⟨q, hq⟩ := hdvd v
      refine ⟨q, ?_⟩
      rw [coeff_div, hq, pow_succ, Nat.cast_mul, mul_assoc,
        Int.mul_ediv_cancel_left _ (by positivity), Nat.cast_ofNat]
    have hstep := Extends.divTwo hext₁.lineProof h2_dvd hmem₁
      ((I.maxWeight_div_le (by positivity)).trans hM) ((support_div_subset I (2 ^ k)).trans hS)
    have heq : (I.div (2 ^ k)).div 2 = I.div (2 ^ (k + 1)) := by
      ext v <;> simp [Ineq.div, pow_succ, Int.ediv_ediv_of_nonneg]
    exact ⟨_, heq ▸ hext₁.trans hstep, List.mem_cons_self⟩

/-! ## Case 1 of Buss–Clote: zero-coefficient inequalities (`0 ≥ b`) -/

private theorem extends_zero_to_sign {M : ℕ} {S : Finset V} (h : IsProof Γ ls)
    {b : ℤ} (hb : b ≠ 0) (hmem : (⟨0, b⟩ : Ineq V) ∈ ls) (hM : b.natAbs ≤ M) :
    ∃ ls', Extends Γ M S ls ls' (Nat.clog 2 b.natAbs) ∧ (⟨0, b.sign⟩ : Ineq V) ∈ ls' := by
  induction hn : b.natAbs using Nat.strong_induction_on generalizing b ls with
  | ind n ih =>
    by_cases hn1 : n = 1
    · have hsb : b.sign = b := by
        rcases lt_or_gt_of_ne hb with h | h <;>
          simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h] <;> omega
      exact ⟨ls, (LineProof.GrowsWith.refl h).mono (Nat.zero_le _), hsb.symm ▸ hmem⟩
    · have hstep := Extends.divTwo (M := M) (S := S) h (fun _ => dvd_zero _) hmem
        (by simpa [maxWeight, maxCoeff] using hM) (by simp)
      let b' : ℤ := -(-b / 2)
      have hdiv : (⟨0, b⟩ : Ineq V).div 2 = ⟨0, b'⟩ := by ext v <;> simp [Ineq.div, b']
      rw [hdiv] at hstep
      have hsign : b'.sign = b.sign := by
        rcases lt_or_gt_of_ne hb with hlt | hgt
        · rw [Int.sign_eq_neg_one_of_neg hlt, Int.sign_eq_neg_one_of_neg (by omega)]
        · rw [Int.sign_eq_one_of_pos hgt, Int.sign_eq_one_of_pos (by omega)]
      obtain ⟨ls₁, hext₁, hc₁⟩ := ih b'.natAbs (by omega) hstep.lineProof (by omega)
        List.mem_cons_self (by omega) rfl
      have hclog : Nat.clog 2 b'.natAbs + 1 ≤ Nat.clog 2 n := by
        conv_rhs => rw [Nat.clog_of_one_lt (by decide) (by omega)]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      exact ⟨ls₁, (hstep.trans hext₁).mono (by omega), hsign ▸ hc₁⟩

/-- Simulating `I.div c` when `I.coeff = 0` in at most `3 * Nat.log 2 (I.maxWeight + 1) + 2` lines,
using zero variables (`support = ∅`) and weight at most `I.maxWeight`. -/
private theorem extends_zeroCoeff_div {M : ℕ} {S : Finset V} (h : IsProof Γ ls) (hI : I ∈ ls)
    (h0 : I.coeff = 0) {c : ℕ} (hc : 0 < c) (hM : I.maxWeight ≤ M) :
    ∃ ls', Extends Γ M S ls ls' (3 * Nat.log 2 (I.maxWeight + 1) + 2) ∧ I.div c ∈ ls' := by
  have hW_eq : I.maxWeight = I.bound.natAbs := by simp [maxWeight, maxCoeff, h0]
  have hJ_coeff : (I.div c).coeff = 0 := Finsupp.ext fun v => by simp [h0]
  have hJ_le : (I.div c).bound.natAbs ≤ I.bound.natAbs := by
    simpa [bound_div] using Int.natAbs_ediv_le_natAbs (-I.bound) c
  by_cases hb0 : I.bound = 0
  · have hJeq : I.div c = I := by ext v <;> simp [h0, hb0]
    exact ⟨ls, (LineProof.GrowsWith.refl h).mono (Nat.zero_le _), hJeq.symm ▸ hI⟩
  · have hIeq : I = ⟨0, I.bound⟩ := Ineq.ext h0 rfl
    obtain ⟨ls₁, hext₁, hunit⟩ := extends_zero_to_sign (M := M) (S := S) h hb0
      (hIeq ▸ hI) (by omega)
    have hclog : Nat.clog 2 I.bound.natAbs ≤ Nat.log 2 (I.maxWeight + 1) + 1 := by nat_log
    have hunitW : (⟨0, I.bound.sign⟩ : Ineq V).maxWeight = 1 := by
      rcases lt_or_gt_of_ne hb0 with h | h <;>
        simp [maxWeight, maxCoeff, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
    have hpos_iff : 0 < (I.div c).bound ↔ 0 < I.bound := by
      rw [← not_le, ← not_le, bound_div_le_iff hc, mul_zero]
    by_cases hJ0 : (I.div c).bound = 0
    · have hJeq : (⟨0, I.bound.sign⟩ : Ineq V).div 2 = I.div c := by
        refine Ineq.ext (Finsupp.ext fun v => by simp [h0]) ?_
        rw [hJ0, bound_div, Int.sign_eq_neg_one_of_neg (by omega)]
        norm_num
      have hstep := Extends.divTwo (M := M) (S := S) hext₁.lineProof (fun _ => dvd_zero _) hunit
        (by omega) (by simp)
      exact ⟨_, hJeq ▸ (hext₁.trans hstep).mono (by omega), List.mem_cons_self⟩
    · let m := (I.div c).bound.natAbs
      have hsign_mul : (m : ℤ) * I.bound.sign = (I.div c).bound := by
        rcases lt_or_gt_of_ne hb0 with hlt | hgt
        · rw [Int.sign_eq_neg_one_of_neg hlt]
          omega
        · rw [Int.sign_eq_one_of_pos hgt]
          omega
      obtain ⟨ls₂, hext₂, hmem₂⟩ := extends_nsmul (M := M) (S := S) (c := m) hext₁.lineProof hunit
        (by omega) (by simpa [hunitW] using show m ≤ M by omega) (by simp)
      have hJeq : m • (⟨0, I.bound.sign⟩ : Ineq V) = I.div c :=
        Ineq.ext (Finsupp.ext fun v => by simp [hJ_coeff]) (by simpa [bound_nsmul] using hsign_mul)
      have hlog_m : Nat.log 2 m ≤ Nat.log 2 (I.maxWeight + 1) := Nat.log_mono_right (by omega)
      exact ⟨ls₂, (hext₁.trans hext₂).mono (by omega), hJeq ▸ hmem₂⟩

/-! ## Case 2 of Buss–Clote: nonzero-coefficient inequalities via binary halving -/

/-- Build a base inequality `J₀` with `J₀.coeff = ∑_{v ∈ u} single v (J.coeff v)`, `J₀.bound ≤ 0`,
and `J₀.bound.natAbs ≤ ∑_{v ∈ u} |J.coeff v|` from box axioms and binary doubling. -/
private theorem extends_base_of_subset {M : ℕ} {S : Finset V} (h : IsProof Γ ls)
    (J : Ineq V) (u : Finset V) (hu : u.Nonempty) (huS : u ⊆ S)
    (hunz : ∀ v ∈ u, J.coeff v ≠ 0) (hsumM : ∑ v ∈ u, (J.coeff v).natAbs ≤ M) :
    ∃ (J₀ : Ineq V) (ls' : List (Ineq V)),
      Extends Γ M S ls ls' (u.card * (2 * Nat.log 2 (J.maxCoeff + 1) + 2)) ∧
      J₀ ∈ ls' ∧
      J₀.coeff = ∑ v ∈ u, Finsupp.single v (J.coeff v) ∧
      J₀.bound ≤ 0 ∧
      J₀.bound.natAbs ≤ ∑ v ∈ u, (J.coeff v).natAbs := by
  classical
  have hsum_apply (t : Finset V) (x : V) :
      (∑ v ∈ t, Finsupp.single v (J.coeff v)) x = if x ∈ t then J.coeff x else 0 := by
    rw [sum_apply]
    simp [Finsupp.single_apply]
  have hsingle (v : V) (hvS : v ∈ S) (hvnz : J.coeff v ≠ 0) (hvM : (J.coeff v).natAbs ≤ M)
      (ls₀ : List (Ineq V)) (h₀ : IsProof Γ ls₀) :
      ∃ (K : Ineq V) (ls₁ : List (Ineq V)),
        Extends Γ M S ls₀ ls₁ (2 * Nat.log 2 (J.maxCoeff + 1) + 1) ∧
        K ∈ ls₁ ∧ K.coeff = Finsupp.single v (J.coeff v) ∧
        K.bound ≤ 0 ∧ K.bound.natAbs ≤ (J.coeff v).natAbs := by
    let l : Literal V := (v, decide (0 ≤ J.coeff v))
    have hpos : 1 ≤ (J.coeff v).natAbs := by omega
    have hlog : Nat.log 2 (J.coeff v).natAbs ≤ Nat.log 2 (J.maxCoeff + 1) :=
      Nat.log_mono_right (Nat.le_succ_of_le (J.natAbs_coeff_le_maxCoeff v))
    have s1 := Extends.literal h₀ l (le_trans hpos hvM) hvS
    obtain ⟨ls₂, s2, hmem₂⟩ := extends_nsmul (M := M) (S := S) s1.lineProof List.mem_cons_self
      hpos (by simpa using hvM) (support_literal_toIneq_subset hvS)
    refine ⟨(J.coeff v).natAbs • l.toIneq, ls₂, (s1.trans s2).mono (by omega), hmem₂, ?_, ?_, ?_⟩
    · ext w
      have hlc : l.toIneq.coeff = Finsupp.single v (if 0 ≤ J.coeff v then 1 else -1) := by
        by_cases hsign : 0 ≤ J.coeff v <;> simp [l, hsign]
      simp only [coeff_nsmul, hlc, smul_apply, nsmul_eq_mul, Finsupp.single_apply]
      split_ifs <;> omega
    · by_cases hsign : 0 ≤ J.coeff v <;> simp [l, hsign]
    · by_cases hsign : 0 ≤ J.coeff v <;> simp [l, hsign, Int.natAbs_abs]
  induction hu using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨K, ls₁, hext, hmem, hc, hb0, hba⟩ := hsingle a (huS (mem_singleton_self a))
      (hunz a (mem_singleton_self a)) (by simpa using hsumM) ls h
    exact ⟨K, ls₁, hext.mono (by simp), hmem, by simpa using hc, hb0, by simpa using hba⟩
  | cons a u ha hu ih =>
    have hsum' : (J.coeff a).natAbs + ∑ v ∈ u, (J.coeff v).natAbs ≤ M := by
      simpa only [Finset.sum_cons] using hsumM
    obtain ⟨J₁, ls₁, hext₁, hmem₁, hc₁, hb₁, hba₁⟩ :=
      ih (fun v hv => huS (mem_cons_of_mem hv)) (fun v hv => hunz v (mem_cons_of_mem hv)) (by omega)
    obtain ⟨K, ls₂, hext₂, hmem₂, hcK, hbK, hbaK⟩ := hsingle a
      (huS (mem_cons_self a u)) (hunz a (mem_cons_self a u)) (by omega) ls₁ hext₁.lineProof
    have hsupK : K.coeff.support ⊆ S :=
      hcK ▸ Finsupp.support_single_subset.trans (by simp [huS (mem_cons_self a u)])
    have hsupJ₁ : J₁.coeff.support ⊆ S := fun x hx => by
      rw [hc₁, Finsupp.mem_support_iff, hsum_apply] at hx
      split_ifs at hx with hxu
      · exact huS (mem_cons_of_mem hxu)
      · exact absurd rfl hx
    have hadd_coeff : (K + J₁).coeff = ∑ v ∈ cons a u ha, Finsupp.single v (J.coeff v) := by
      rw [coeff_add, hcK, hc₁, Finset.sum_cons]
    have hadd_ba : (K + J₁).bound.natAbs ≤ ∑ v ∈ cons a u ha, (J.coeff v).natAbs := by
      rw [bound_add, Finset.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hbaK hba₁)
    have hadd_mc : (K + J₁).maxCoeff ≤ M := Ineq.maxCoeff_le_iff.2 fun x => by
      rw [hadd_coeff, hsum_apply]
      split_ifs with hx
      · exact (Finset.single_le_sum (f := fun v => (J.coeff v).natAbs)
          (fun _ _ => Nat.zero_le _) hx).trans hsumM
      · exact Nat.zero_le _
    have hstep := Extends.add hext₂.lineProof hmem₂ (hext₂.subset hmem₁)
      (max_le hadd_mc (hadd_ba.trans hsumM)) hsupK hsupJ₁
    refine ⟨K + J₁, (K + J₁) :: ls₂, ((hext₁.trans hext₂).trans hstep).mono ?_,
      List.mem_cons_self, hadd_coeff, add_nonpos hbK hb₁, hadd_ba⟩
    rw [Finset.card_cons, Nat.succ_mul]
    linarith

/-- **Buss–Clote binary-halving loop:** starting from `H ∈ ls` with `H.coeff = (I.div c).coeff`
and `H.bound + d = (I.div c).bound`, derives `I.div c` in at most `(Nat.log 2 d + 1) * (3 * k + 1)`
lines of `CP₂`. -/
private theorem extends_halve_loop {M : ℕ} {S : Finset V}
    {I : Ineq V} {c k r : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) < c) (hhi : c ≤ 2 ^ k)
    (hr_def : r = 2 ^ k - c) (hr_pos : 1 ≤ r) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v)
    (hSI : I.coeff.support ⊆ S)
    {B0 : ℕ} (hB0_bound : ∀ H : Ineq V, H.coeff = (I.div c).coeff →
      H.bound ≤ (I.div c).bound → (I.div c).bound - H.bound ≤ (B0 : ℤ) →
      r * H.maxWeight + I.maxWeight ≤ M) :
    ∀ (d : ℕ) (H : Ineq V) (ls : List (Ineq V)),
      IsProof Γ ls → I ∈ ls → H ∈ ls →
      H.coeff = (I.div c).coeff →
      H.bound + (d : ℤ) = (I.div c).bound →
      d ≤ B0 →
      ∃ ls', Extends Γ M S ls ls' ((Nat.log 2 d + 1) * (3 * k + 1)) ∧ I.div c ∈ ls' := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H ls hp hI hH hHc hHb hdB0
    set J := I.div c
    have hc_pos : 0 < c := lt_of_le_of_lt (Nat.zero_le _) hlo
    by_cases hd0 : d = 0
    · exact ⟨ls, (LineProof.GrowsWith.refl hp).mono (Nat.zero_le _),
        Ineq.ext hHc (by omega) ▸ hH⟩
    · have hHM := hB0_bound H hHc (by omega) (by omega)
      have hSH : H.coeff.support ⊆ S := hHc ▸ (support_div_subset I c).trans hSI
      obtain ⟨ls₁, hext₁, hrH⟩ :=
        extends_nsmul hp hH hr_pos (Nat.le_trans (Nat.le_add_right _ _) hHM) hSH
      set S_ineq := I + r • H
      have hS_weight : S_ineq.maxWeight ≤ M :=
        (maxWeight_add_le I (r • H)).trans (by simpa [maxWeight_nsmul] using by omega)
      have hS_step := Extends.add hext₁.lineProof (hext₁.subset hI) hrH hS_weight hSI
        ((support_nsmul_subset r H).trans hSH)
      have hrc_z : (c : ℤ) + (r : ℤ) = (2 ^ k : ℕ) := by exact_mod_cast (by omega : c + r = 2 ^ k)
      have hS_coeff : S_ineq.coeff = ((2 ^ k : ℕ) : ℤ) • J.coeff := by
        rw [coeff_add, coeff_nsmul, hHc, ← smul_coeff_div hdvd, ← Nat.cast_smul_eq_nsmul ℤ,
          ← add_smul, hrc_z]
      obtain ⟨ls₂, hext₂, hH'⟩ := extends_divPowTwo hS_step.lineProof List.mem_cons_self k
        (fun v => ⟨J.coeff v, by rw [hS_coeff, smul_apply, smul_eq_mul]⟩) hS_weight
        (hS_coeff ▸ Finsupp.support_smul.trans ((support_div_subset I c).trans hSI))
      set H' := S_ineq.div (2 ^ k)
      have hH'c : H'.coeff = J.coeff := by
        ext v
        rw [coeff_div, hS_coeff, smul_apply, smul_eq_mul,
          Int.mul_ediv_cancel_left _ (by positivity)]
      have hIb_le : I.bound ≤ (c : ℤ) * J.bound := (bound_div_le_iff hc_pos).1 le_rfl
      have hIb_gt : (c : ℤ) * (J.bound - 1) < I.bound := by
        rw [← not_le, ← bound_div_le_iff hc_pos]
        dsimp only [J]
        omega
      have hH'_le : H'.bound ≤ J.bound := by
        rw [bound_div_le_iff (by positivity)]
        simp only [S_ineq, bound_add, bound_nsmul, nsmul_eq_mul]
        rw [← hrc_z]
        nlinarith only [hIb_le, hHb, Int.natCast_nonneg r, Int.natCast_nonneg d]
      have hH'_ge : J.bound - ((d / 2 : ℕ) : ℤ) ≤ H'.bound := by
        by_contra hlt
        have hSb_le := (bound_div_le_iff (by positivity)).1
          (by omega : H'.bound ≤ J.bound - ((d / 2 : ℕ) : ℤ) - 1)
        simp only [S_ineq, bound_add, bound_nsmul, nsmul_eq_mul] at hSb_le
        have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * (2 ^ (k - 1) : ℕ) := by
          exact_mod_cast (show 2 ^ k = 2 * 2 ^ (k - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm])
        have hlo' : ((2 ^ (k - 1) : ℕ) : ℤ) < c := by exact_mod_cast hlo
        have hr_eq : (r : ℤ) = 2 * (2 ^ (k - 1) : ℕ) - c := by linarith only [hrc_z, h2k]
        rw [show H.bound = J.bound - d by omega, h2k, hr_eq] at hSb_le
        have hmul1 : 0 ≤ ((c : ℤ) - (2 ^ (k - 1) : ℕ) - 1) * ((d : ℤ) - 1) :=
          mul_nonneg (by omega) (by omega)
        have hmul2 : 0 ≤ ((2 ^ (k - 1) : ℕ) : ℤ) * (2 * (((d / 2 : ℕ) : ℤ) + 1) - d - 1) :=
          mul_nonneg (Int.natCast_nonneg _) (by omega)
        linarith only [hIb_gt, hSb_le, hmul1, hmul2, show (1 : ℤ) ≤ d by omega]
      let d' := (J.bound - H'.bound).toNat
      have hlog_r : Nat.log 2 r ≤ k := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
      have hround := (hext₁.trans hS_step).trans hext₂
      by_cases hd'0 : d' = 0
      · exact ⟨ls₂, hround.mono (by nlinarith only [hlog_r]), Ineq.ext hH'c (by omega) ▸ hH'⟩
      · obtain ⟨ls₃, hext₃, hJ₃⟩ :=
          ih d' (by omega) H' ls₂ hround.lineProof (hround.subset hI) hH' hH'c (by omega) (by omega)
        have hlog_drop : Nat.log 2 d' + 1 ≤ Nat.log 2 d := by
          conv_rhs => rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
          exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
        refine ⟨ls₃, (hround.trans hext₃).mono ?_, hJ₃⟩
        nlinarith only [hlog_r, hlog_drop]

/-- Unified per-step line budget for simulating `I.div c` in `CP₂` given support size `≤ n` and
weight `≤ W`. -/
@[expose] def divStepBound (n W : ℕ) : ℕ :=
  2 * n * (Nat.log 2 (W + 1) + 2) +
    (Nat.log 2 ((n + 1) * W + 1) + 1) * (3 * Nat.log 2 (W + 1) + 7) + 6

/-- Unified intermediate weight bound for simulating `I.div c` in `CP₂` given support size `≤ n`
and weight `≤ W`. -/
@[expose] def divWeightBound (n W : ℕ) : ℕ :=
  2 * (n + 1) * W ^ 2 + W + 1

/-- Weakens the RHS bound of `J₀ ∈ ls` to any `J` with `J.coeff = J₀.coeff` and `J.bound ≤ J₀.bound`
in `CP₂` by adding `t • (0 ≥ -1)` (`t = (J₀.bound - J.bound).toNat`), using at most
`2 * Nat.log 2 t + 4` lines. -/
private theorem extends_weaken_bound {M : ℕ} {S : Finset V} (h : IsProof Γ ls) {J₀ J : Ineq V}
    (hJ₀ : J₀ ∈ ls) (v₀ : V) (hv₀ : v₀ ∈ S) (hM1 : 1 ≤ M) (hJM : J.maxWeight ≤ M)
    (hcoeff : J₀.coeff = J.coeff) (hsup : J.coeff.support ⊆ S) (hle : J.bound ≤ J₀.bound)
    (htM : (J₀.bound - J.bound).toNat ≤ M) :
    ∃ ls', Extends Γ M S ls ls' (2 * Nat.log 2 (J₀.bound - J.bound).toNat + 4) ∧ J ∈ ls' := by
  let t := (J₀.bound - J.bound).toNat
  by_cases ht0 : t = 0
  · exact ⟨ls, (LineProof.GrowsWith.refl h).mono (Nat.zero_le _),
      Ineq.ext hcoeff (by omega) ▸ hJ₀⟩
  · have s1 := Extends.nonneg h v₀ hM1 hv₀
    have s2 := Extends.leOne s1.lineProof v₀ hM1 hv₀
    have hnegW : (-contra : Ineq V).maxWeight = 1 := by simp [maxWeight, maxCoeff, contra]
    have s3 : Extends Γ M S (leOne v₀ :: nonneg v₀ :: ls)
        ((-contra : Ineq V) :: leOne v₀ :: nonneg v₀ :: ls) 1 :=
      nonneg_add_leOne v₀ ▸ Extends.add s2.lineProof (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self (by simpa [nonneg_add_leOne, hnegW] using hM1)
        (support_literal_toIneq_subset (l := (v₀, true)) hv₀)
        (support_literal_toIneq_subset (l := (v₀, false)) hv₀)
    obtain ⟨ls₂, s4, htmem⟩ := extends_nsmul (M := M) (S := S) (c := t) s3.lineProof
      List.mem_cons_self (by omega) (by
        rw [hnegW, mul_one]
        exact htM) (by simp)
    have hJ_sum_eq : J₀ + t • (-contra : Ineq V) = J := by
      refine Ineq.ext (by simp [hcoeff]) ?_
      simp only [bound_add, bound_nsmul, bound_neg, bound_contra, nsmul_eq_mul, t]
      omega
    have s5 := Extends.add s4.lineProof (s4.subset (s3.subset (s2.subset (s1.subset hJ₀))))
      htmem (hJ_sum_eq.symm ▸ hJM) (hcoeff ▸ hsup) (by simp)
    refine ⟨_, hJ_sum_eq ▸ ((((s1.trans s2).trans s3).trans s4).trans s5).mono ?_,
      List.mem_cons_self⟩
    dsimp only [t]
    omega

/-- **Buss–Clote single-step division simulation:** given `I ∈ ls` with `|I.coeff.support| ≤ n`,
`I.maxWeight ≤ W`, and `∀ v, (c : ℤ) ∣ I.coeff v` (`c > 0`), derives `I.div c` in `CP₂` using
at most `divStepBound n W` lines, keeping every new line's weight at most `divWeightBound n W` and
support within `I.coeff.support`. -/
private theorem extends_div_of_dvd {n W : ℕ} (h : IsProof Γ ls) (hI : I ∈ ls)
    (hn : I.coeff.support.card ≤ n) (hW : I.maxWeight ≤ W)
    {c : ℕ} (hc : 0 < c) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) :
    ∃ ls', Extends Γ (divWeightBound n W) I.coeff.support ls ls' (divStepBound n W) ∧
      I.div c ∈ ls' := by
  let M := divWeightBound n W
  have hM_ge_W : W ≤ M := (Nat.le_add_left W _).trans (Nat.le_add_right _ 1)
  have hterm : 3 * Nat.log 2 (W + 1) + 7 ≤
      (Nat.log 2 ((n + 1) * W + 1) + 1) * (3 * Nat.log 2 (W + 1) + 7) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  by_cases hc1 : c = 1
  · exact ⟨ls, (LineProof.GrowsWith.refl h).mono (Nat.zero_le _),
      by simpa [hc1, div_one_eq] using hI⟩
  by_cases h0 : I.coeff = 0
  · obtain ⟨ls', hext, hmem⟩ :=
      extends_zeroCoeff_div (M := M) (S := I.coeff.support) h hI h0 hc (hW.trans hM_ge_W)
    have := Nat.log_mono_right (b := 2) (show I.maxWeight + 1 ≤ W + 1 by omega)
    refine ⟨ls', hext.mono ?_, hmem⟩
    dsimp only [divStepBound]
    omega
  · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.2 h0
    have hc_le_W : c ≤ W :=
      (Nat.le_of_dvd (Int.natAbs_pos.2 (Finsupp.mem_support_iff.1 hv₀))
        (Int.natCast_dvd.1 (hdvd v₀))).trans ((I.natAbs_coeff_le_maxWeight v₀).trans hW)
    set k := Nat.clog 2 c
    have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
    have hlo : 2 ^ (k - 1) < c := by nat_log
    have hhi : c ≤ 2 ^ k := Nat.le_pow_clog (by decide) c
    have hk_le : k ≤ Nat.log 2 (W + 1) + 1 := by nat_log
    set r := 2 ^ k - c
    by_cases hr0 : r = 0
    · have hceq : c = 2 ^ k := by omega
      obtain ⟨ls', hext, hmem⟩ := extends_divPowTwo (M := M) (S := I.coeff.support)
        h hI k (hceq ▸ hdvd) (hW.trans hM_ge_W) Finset.Subset.rfl
      refine ⟨ls', hext.mono ?_, hceq.symm ▸ hmem⟩
      dsimp only [divStepBound]
      omega
    · have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
      have hr_lt_c : r < c := by omega
      set J := I.div c
      have hJ_sup : J.coeff.support = I.coeff.support :=
        (smul_coeff_div hdvd ▸ Finsupp.support_smul_eq (Int.natCast_ne_zero.2 hc.ne')).symm
      have hJ_W : J.maxWeight ≤ W := (I.maxWeight_div_le hc).trans hW
      have hJ_l1 : ∑ v ∈ J.coeff.support, (J.coeff v).natAbs ≤ n * W :=
        J.l1Norm_le_card_support_mul_maxWeight.trans (Nat.mul_le_mul (hJ_sup ▸ hn) hJ_W)
      have hnW_le_M : (n + 1) * W ≤ M := by
        dsimp only [M, divWeightBound]
        nlinarith only [Nat.le_self_pow (by decide : 2 ≠ 0) W]
      obtain ⟨J₀, ls₁, hext₁, hJ₀_mem, hJ₀_coeff_sum, hJ₀_nonpos, hJ₀_ba⟩ :=
        extends_base_of_subset (M := M) (S := I.coeff.support) h J J.coeff.support
          ⟨v₀, hJ_sup ▸ hv₀⟩ (hJ_sup ▸ Finset.Subset.rfl)
          (fun _ hv => Finsupp.mem_support_iff.1 hv)
          (hJ_l1.trans ((Nat.mul_le_mul_right W (Nat.le_succ n)).trans hnW_le_M))
      have hJ₀_coeff : J₀.coeff = J.coeff := hJ₀_coeff_sum.trans (Finsupp.sum_single J.coeff)
      have hbase_len : J.coeff.support.card * (2 * Nat.log 2 (J.maxCoeff + 1) + 2) ≤
          2 * n * (Nat.log 2 (W + 1) + 2) := by
        have := J.maxCoeff_le_maxWeight
        have hlog := Nat.log_mono_right (b := 2) (show J.maxCoeff + 1 ≤ W + 1 by omega)
        nlinarith only [hJ_sup ▸ hn, hlog]
      have hJb_W : J.bound.natAbs ≤ W := J.natAbs_bound_le_maxWeight.trans hJ_W
      have hJ₀_nW : J₀.bound.natAbs ≤ n * W := hJ₀_ba.trans hJ_l1
      have hnp1 : (n + 1) * W = n * W + W := Nat.add_one_mul n W
      by_cases hweak : J.bound ≤ J₀.bound
      · have ht_le : (J₀.bound - J.bound).toNat ≤ (n + 1) * W := by omega
        obtain ⟨ls₂, hext₂, hJ_mem⟩ := extends_weaken_bound (M := M) hext₁.lineProof hJ₀_mem v₀ hv₀
          (Nat.le_add_left 1 _) (hJ_W.trans hM_ge_W) hJ₀_coeff (by rw [hJ_sup]) hweak
          (ht_le.trans hnW_le_M)
        have hlog := Nat.log_mono_right (b := 2) (Nat.le_succ_of_le ht_le)
        refine ⟨ls₂, (hext₁.trans hext₂).mono ?_, hJ_mem⟩
        simp only [divStepBound]
        nlinarith only [hbase_len, hlog]
      · set d₀ := (J.bound - J₀.bound).toNat
        have hB0_bound (H : Ineq V) (hHc : H.coeff = J.coeff) (hHle : H.bound ≤ J.bound)
            (hHgap : J.bound - H.bound ≤ (d₀ : ℤ)) : r * H.maxWeight + I.maxWeight ≤ M := by
          have hH_mc : H.maxCoeff ≤ W := by
            rw [maxCoeff, hHc]
            exact J.maxCoeff_le_maxWeight.trans hJ_W
          have hH_W : H.maxWeight ≤ (n + 1) * W :=
            max_le (hH_mc.trans (Nat.le_mul_of_pos_left W (Nat.succ_pos n))) (by omega)
          dsimp only [M, divWeightBound]
          nlinarith only [hH_W, hW, hc_le_W, hr_lt_c]
        obtain ⟨ls₂, hext₂, hJ_mem⟩ := extends_halve_loop (Γ := Γ) (M := M) (S := I.coeff.support)
          hk1 hlo hhi rfl (by omega) hdvd Finset.Subset.rfl hB0_bound
          d₀ J₀ ls₁ hext₁.lineProof (hext₁.subset hI) hJ₀_mem hJ₀_coeff
          (show J₀.bound + (d₀ : ℤ) = J.bound by omega) le_rfl
        have hlog := Nat.log_mono_right (b := 2) (show d₀ ≤ (n + 1) * W + 1 by omega)
        refine ⟨ls₂, (hext₁.trans hext₂).mono ?_, hJ_mem⟩
        simp only [divStepBound]
        nlinarith only [hbase_len, hlog, hk_le]

end CuttingPlanesDiv2

/-! ## Full Buss–Clote simulation of cutting planes by `CP₂` -/

namespace CuttingPlanes

variable {V : Type*} {Γ : Set (Ineq V)} {ls : List (Ineq V)}

/-- **Buss–Clote simulation of cutting planes by `CP₂`** [Buss and Clote][BussClote1996]:
every cutting planes proof `ls` with maximum support `n = maxSupport ls` and maximum weight
`W = maxWeight ls` translates to a `CP₂` proof `ls'` containing every line of `ls`, with:
* at most `ls.length * divStepBound n W` lines,
* maximum weight at most `divWeightBound n W = 2 * (n + 1) * W² + W + 1`, and
* maximum support at most `n`. -/
theorem IsProof.toDivTwo (h : IsProof Γ ls) :
    ∃ ls', CuttingPlanesDiv2.IsProof Γ ls' ∧ (∀ I ∈ ls, I ∈ ls') ∧
      ls'.length ≤ ls.length * CuttingPlanesDiv2.divStepBound (maxSupport ls) (maxWeight ls) ∧
      maxWeight ls' ≤ CuttingPlanesDiv2.divWeightBound (maxSupport ls) (maxWeight ls) ∧
      maxSupport ls' ≤ maxSupport ls := by
  let n := maxSupport ls
  let W := maxWeight ls
  let K := CuttingPlanesDiv2.divStepBound n W
  let M := CuttingPlanesDiv2.divWeightBound n W
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hW_M : W ≤ M := (Nat.le_add_left W _).trans (Nat.le_add_right _ 1)
  have hline {I : Ineq V} (hI : I ∈ ls) : I.maxWeight ≤ M ∧ I.coeff.support.card ≤ n :=
    ⟨(maxWeight_le_iff.1 le_rfl I hI).trans hW_M, maxSupport_le_iff.1 le_rfl I hI⟩
  obtain ⟨ls', g, hmem⟩ := LineProof.GrowsWith.simulate
    (R₂ := CuttingPlanesDiv2.rules V) (Γ₂ := Γ)
    (P := fun K => K.maxWeight ≤ M ∧ K.coeff.support.card ≤ n) id K
    (CuttingPlanes.isProof_iff_lineProof.1 h) .nil
    (fun h' I hI hIls => ⟨I :: _, (LineProof.GrowsWith.hyp h' hI (hline hIls)).mono hK1,
      List.mem_cons_self⟩)
    fun h' r hr hrc hp => by
      by_cases hr2 : r ∈ CuttingPlanesDiv2.rules V
      · exact ⟨_, (LineProof.GrowsWith.step h' hr2
          (fun p hp' => (hp p hp').2) (hline hrc)).mono hK1, List.mem_cons_self⟩
      rcases hr with hr' | hr' | hr' | ⟨I, c, hc, rfl⟩ | ⟨I, c, hc, hdvd, rfl⟩
      · exact absurd (Or.inl hr') hr2
      · exact absurd (Or.inr (Or.inl hr')) hr2
      · exact absurd (Or.inr (Or.inr (Or.inl hr'))) hr2
      · obtain ⟨hIls, hIls'⟩ := hp I (by simp)
        have hcI_W : (c • I).maxWeight ≤ W := maxWeight_le_iff.1 le_rfl _ hrc
        have hI_sup : I.coeff.support.card ≤ n := maxSupport_le_iff.1 le_rfl I hIls
        by_cases hIW0 : I.maxWeight = 0
        · have hI0 : I = 0 := Ineq.ext
            (Finsupp.ext fun v =>
              Int.natAbs_eq_zero.1 (Nat.le_zero.1 (hIW0 ▸ I.natAbs_coeff_le_maxWeight v)))
            (Int.natAbs_eq_zero.1 (Nat.le_zero.1 (hIW0 ▸ I.natAbs_bound_le_maxWeight)))
          exact ⟨_, (LineProof.GrowsWith.refl h').mono (Nat.zero_le _), by simpa [hI0] using hIls'⟩
        · have hc_le_W : c ≤ W := (Nat.le_mul_of_pos_right c (by omega)).trans
            (Ineq.maxWeight_nsmul c I ▸ hcI_W)
          obtain ⟨ls₂, hext, hmem₂⟩ := CuttingPlanesDiv2.extends_nsmul (M := M)
            (S := I.coeff.support) h' hIls' hc
            (Ineq.maxWeight_nsmul c I ▸ hcI_W.trans hW_M) Finset.Subset.rfl
          have hlog_c : 2 * Nat.log 2 c ≤ K := by
            have := Nat.log_mono_right (b := 2) (show c ≤ W + 1 by omega)
            have : 3 * Nat.log 2 (W + 1) + 7 ≤
                (Nat.log 2 ((n + 1) * W + 1) + 1) * (3 * Nat.log 2 (W + 1) + 7) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            simp only [K, CuttingPlanesDiv2.divStepBound]
            omega
          exact ⟨ls₂, (hext.mono hlog_c).mono_pred fun _ hb =>
            ⟨hb.1, (Finset.card_le_card hb.2).trans hI_sup⟩, hmem₂⟩
      · obtain ⟨hIls, hIls'⟩ := hp I (by simp)
        have hI_sup : I.coeff.support.card ≤ n := maxSupport_le_iff.1 le_rfl I hIls
        obtain ⟨ls₂, hext, hmem₂⟩ := CuttingPlanesDiv2.extends_div_of_dvd h' hIls' hI_sup
          (maxWeight_le_iff.1 le_rfl I hIls) hc hdvd
        exact ⟨ls₂, hext.mono_pred fun _ hb =>
          ⟨hb.1, (Finset.card_le_card hb.2).trans hI_sup⟩, hmem₂⟩
  have hP := g.forall_mem (by simp)
  exact ⟨ls', g.lineProof, hmem, (Nat.mul_comm ls.length K) ▸ g.length_of_nil,
    maxWeight_le_iff.2 fun I hI => (hP I hI).1, maxSupport_le_iff.2 fun I hI => (hP I hI).2⟩

/-- **Buss–Clote refutation simulation by size and weight:** any cutting planes refutation over a
finite variable type of at most `s` lines and weight at most `W` becomes a `CP₂` refutation of at
most `s * divStepBound (Fintype.card V) W` lines and weight at most
`divWeightBound (Fintype.card V) W`. -/
theorem RefutableInSizeAndWeight.toDivTwo [Fintype V] {s W : ℕ}
    (h : RefutableInSizeAndWeight Γ s W) :
    CuttingPlanesDiv2.RefutableInSizeAndWeight Γ
      (s * CuttingPlanesDiv2.divStepBound (Fintype.card V) W)
      (CuttingPlanesDiv2.divWeightBound (Fintype.card V) W) := by
  obtain ⟨ls, hp, hcontra, hlen, hW⟩ := h
  obtain ⟨ls', hp', hmem', hlen', hW', _⟩ := hp.toDivTwo
  have hn : maxSupport ls ≤ Fintype.card V := maxSupport_le_fintype ls
  have hK_mono : CuttingPlanesDiv2.divStepBound (maxSupport ls) (maxWeight ls) ≤
      CuttingPlanesDiv2.divStepBound (Fintype.card V) W := by
    have h1 := Nat.log_mono_right (b := 2) (show maxWeight ls + 1 ≤ W + 1 by omega)
    have h2 := Nat.log_mono_right (b := 2)
      (show (maxSupport ls + 1) * maxWeight ls + 1 ≤ (Fintype.card V + 1) * W + 1 by nlinarith)
    simp only [CuttingPlanesDiv2.divStepBound]
    nlinarith
  have hM_mono : CuttingPlanesDiv2.divWeightBound (maxSupport ls) (maxWeight ls) ≤
      CuttingPlanesDiv2.divWeightBound (Fintype.card V) W := by
    simp only [CuttingPlanesDiv2.divWeightBound]
    nlinarith [Nat.pow_le_pow_left hW 2]
  exact ⟨ls', hp', hmem' _ hcontra, hlen'.trans (Nat.mul_le_mul hlen hK_mono), hW'.trans hM_mono⟩

/-- **Buss–Clote polynomial coefficient cost bound** [Buss and Clote][BussClote1996]:
every cutting planes derivation of total coefficient bit cost at most `B` translates to a `CP₂`
derivation of the same line with total coefficient bit cost at most `3840 * (B + 1) ^ 5`. -/
theorem DerivableInBitSize.toDivTwo {I : Ineq V} {B : ℕ} (h : DerivableInBitSize Γ I B) :
    CuttingPlanesDiv2.DerivableInBitSize Γ I (3840 * (B + 1) ^ 5) := by
  obtain ⟨ls, hp, hI, hB⟩ := h
  obtain ⟨ls', hp', hmem', hlen', hW', hn'⟩ := hp.toDivTwo
  let n := maxSupport ls
  let W := maxWeight ls
  have hlen_B : ls.length ≤ B := (length_le_bitSize ls).trans hB
  have hn_B : n ≤ B := (maxSupport_le_bitSize ls).trans hB
  have hlogW_B : Nat.log 2 W ≤ B := (log_maxWeight_le_bitSize ls).trans hB
  have hlogW1 : Nat.log 2 (W + 1) ≤ B + 1 := by nat_log
  have hlogn1 : Nat.log 2 (n + 1) ≤ B + 1 := by nat_log
  have hlognW : Nat.log 2 ((n + 1) * W + 1) ≤ 2 * B + 4 := by nat_log
  have hK_le : CuttingPlanesDiv2.divStepBound n W ≤ 60 * (B + 1) ^ 2 := by
    simp only [CuttingPlanesDiv2.divStepBound]
    nlinarith
  have hlogM : Nat.log 2 (CuttingPlanesDiv2.divWeightBound n W) ≤ 4 * B + 8 := by
    simp only [CuttingPlanesDiv2.divWeightBound]
    have hbound : 2 * (n + 1) * W ^ 2 + W + 1 ≤ 4 * (n + 1) * (W + 1) ^ 2 := by nlinarith
    nat_log
  have h1 := bitSize_le_of_bounds (ls := ls') hn' hW'
  have h2 : ls'.length ≤ 60 * (B + 1) ^ 3 := by nlinarith
  have h3 :
      (n + 1) * (Nat.log 2 (CuttingPlanesDiv2.divWeightBound n W) + 2) ≤ 64 * (B + 1) ^ 2 := by
    nlinarith
  exact ⟨ls', hp', hmem' I hI, h1.trans (by nlinarith)⟩

/-- **Buss–Clote polynomial coefficient cost for refutations.** -/
theorem RefutableInBitSize.toDivTwo {B : ℕ} (h : RefutableInBitSize Γ B) :
    CuttingPlanesDiv2.RefutableInBitSize Γ (3840 * (B + 1) ^ 5) :=
  DerivableInBitSize.toDivTwo h

end CuttingPlanes

/-! ## Completeness of `CP₂` and polynomial bit-size `PHP^m_n` separation -/

namespace CuttingPlanesDiv2

variable {V : Type*} {Γ : Set (Ineq V)}

/-- **Refutation completeness of `CP₂`:** a system of inequalities has a `CP₂` refutation iff it
has no 0/1 solution. -/
theorem exists_refutableInSize_iff_not_exists_holds :
    (∃ s, RefutableInSize Γ s) ↔ ¬ ∃ σ : V → Bool, ∀ I ∈ Γ, I.Holds σ := by
  rw [← CuttingPlanes.exists_refutableInSize_iff_not_exists_holds]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, hs.toCuttingPlanes⟩
  · rintro ⟨s, ls, hp, hcontra, _⟩
    obtain ⟨ls', hp', hmem', _, _, _⟩ := hp.toDivTwo
    exact ⟨ls'.length, ls', hp', hmem' _ hcontra, le_rfl⟩

/-- **`CP₂` refutes exactly the unsatisfiable CNFs.** -/
theorem exists_refutableInSize_iff_not_satisfiable [DecidableEq V] {φ : CNF V} :
    (∃ s, RefutableInSize φ.toIneqs s) ↔ ¬ φ.Satisfiable := by
  rw [exists_refutableInSize_iff_not_exists_holds]
  simp only [CNF.Satisfiable, CNF.holds_toIneqs_iff]

/-- **Polynomial bit-size `CP₂` refutation of `PHP^m_n`** [Buss and Clote][BussClote1996]:
for `m > n`, even cutting planes restricted to division by `2` only refute `PHP^m_n` in
polynomial coefficient bit cost. -/
theorem refutableInBitSize_pigeonhole {m n : ℕ} (h : n < m) :
    RefutableInBitSize (CNF.pigeonhole m n).toIneqs
      (3840 * ((n + 1) * (m + 1) ^ 2 *
        ((m * n + 1) * (Nat.log 2 (2 * m + 1) + 2)) + 1) ^ 5) :=
  (CuttingPlanes.refutableInBitSize_pigeonhole h).toDivTwo

/-- **Superpolynomial bit-size separation of `CP₂` from resolution on `PHP^{n+1}_n`**:
no polynomially bounded `f` turns every `CP₂` refutation of `PHP^{n+1}_n` of bit-size at most `B`
into a resolution refutation of at most `f B` lines. The explicit bounds behind it are
`2 ^ (n / 24)` resolution lines (`CNF.two_pow_le_of_refutableInSize_pigeonhole`) and the polynomial
of `refutableInBitSize_pigeonhole`. -/
theorem not_exists_polynomiallyBounded_refutableInBitSize_pigeonhole :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n B,
      RefutableInBitSize (CNF.pigeonhole (n + 1) n).toIneqs B →
        (CNF.pigeonhole (n + 1) n).RefutableInSize (f B) := by
  rintro ⟨f, hf, hsim⟩
  let g : ℕ → ℕ := fun k =>
    f (3840 * ((24 * k + 1) * (24 * k + 2) ^ 2 *
      (((24 * k + 1) * (24 * k) + 1) * (Nat.log 2 (2 * (24 * k + 1) + 1) + 2)) + 1) ^ 5)
  have hg : PolynomiallyBounded g := hf.comp (by fun_prop)
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  have hlb := CNF.two_pow_le_of_refutableInSize_pigeonhole
    (hsim (24 * k) _ (refutableInBitSize_pigeonhole (24 * k).lt_succ_self))
  rw [show 24 * k / 24 = k by omega] at hlb
  exact absurd hk (not_lt.2 hlb)

/-! ## Direct weight- and bit-size-bounded simulation of resolution by `CP₂` and `CP` -/

private theorem maxWeight_sum_literals (s : Finset (Literal V)) :
    (∑ l ∈ s, l.toIneq).maxWeight ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    exact (maxWeight_add_le _ _).trans (by simp only [Literal.maxWeight_toIneq]; omega)

private theorem support_sum_literals_subset {S : Finset V} (u : Finset (Literal V))
    (hu : ∀ l ∈ u, l.1 ∈ S) : (∑ l ∈ u, l.toIneq).coeff.support ⊆ S := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert y u' hy ih =>
    rw [Finset.sum_insert hy]
    exact (support_add_subset _ _).trans (Finset.union_subset
      (support_literal_toIneq_subset (hu y (Finset.mem_insert_self _ _)))
      (ih fun z hz => hu z (Finset.mem_insert_of_mem hz)))

private theorem extends_add_sum_literals {ls : List (Ineq V)} {I : Ineq V}
    {M : ℕ} {S : Finset V}
    (h : IsProof Γ ls) (hI : I ∈ ls) (u : Finset (Literal V))
    (hM1 : 1 ≤ M) (huS : ∀ l ∈ u, l.1 ∈ S) (hSI : I.coeff.support ⊆ S)
    (hpart : ∀ t ⊆ u, (I + ∑ l ∈ t, l.toIneq).maxWeight ≤ M) :
    ∃ ls', Extends Γ M S ls ls' (2 * u.card) ∧ I + ∑ l ∈ u, l.toIneq ∈ ls' := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨ls, LineProof.GrowsWith.refl h, by simpa using hI⟩
  | @insert l u hl ih =>
    obtain ⟨ls₁, hext₁, hmem₁⟩ := ih (fun x hx => huS x (Finset.mem_insert_of_mem hx))
      (fun t ht => hpart t (ht.trans (Finset.subset_insert l u)))
    have hext₂ := Extends.literal hext₁.lineProof l hM1 (huS l (Finset.mem_insert_self _ _))
    have hsum_sup : (I + ∑ x ∈ u, x.toIneq).coeff.support ⊆ S :=
      (support_add_subset _ _).trans (Finset.union_subset hSI
        (support_sum_literals_subset u fun x hx => huS x (Finset.mem_insert_of_mem hx)))
    have heq : (I + ∑ x ∈ u, x.toIneq) + l.toIneq = I + ∑ x ∈ insert l u, x.toIneq := by
      rw [Finset.sum_insert hl, ← add_assoc, add_right_comm I]
    have hadd_step := Extends.add hext₂.lineProof (hext₂.subset hmem₁) List.mem_cons_self
      (heq ▸ hpart (insert l u) Finset.Subset.rfl) hsum_sup
      (support_literal_toIneq_subset (huS l (Finset.mem_insert_self _ _)))
    refine ⟨_, heq ▸ ((hext₁.trans hext₂).trans hadd_step).mono ?_, List.mem_cons_self⟩
    rw [Finset.card_insert_of_notMem hl]
    omega

/-- One resolution step directly in `CP₂` with tight weight `≤ 2 * (c₁.width + c₂.width) + 2`.
Cook–Coullard–Turán's simulation uses only literal axioms, additions, and a division by `2`. -/
private theorem extends_resolvent [DecidableEq V] {ls : List (Ineq V)} {c₁ c₂ : Clause V} {v : V}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
    (h : IsProof Γ ls) (hc₁ : c₁.toIneq ∈ ls) (hc₂ : c₂.toIneq ∈ ls) :
    let S := (c₁.toFinset ∪ c₂.toFinset).image Prod.fst
    let M := 2 * (c₁.width + c₂.width) + 2
    ∃ ls', Extends Γ M S ls ls' (2 * c₁.width + 2 * c₂.width) ∧
      (c₁.resolvent c₂ v).toIneq ∈ ls' := by
  intro S M
  set A := c₁.toFinset.erase (v, true)
  set B := c₂.toFinset.erase (v, false)
  set D := (A ∪ B) \ (A ∩ B)
  have heq := toIneq_add_toIneq_add_symmDiff hv₁ hv₂
  have hSc {c : Clause V} (hsub : c.toFinset ⊆ c₁.toFinset ∪ c₂.toFinset) :
      c.toIneq.coeff.support ⊆ S := by
    rw [Clause.toIneq, coeff_add, coeff_contra, zero_add]
    exact support_sum_literals_subset c.toFinset fun l hl => Finset.mem_image.2 ⟨l, hsub hl, rfl⟩
  have hSc₁ : c₁.toIneq.coeff.support ⊆ S := hSc Finset.subset_union_left
  have hSc₂ : c₂.toIneq.coeff.support ⊆ S := hSc Finset.subset_union_right
  have hDS : ∀ l ∈ D, l.1 ∈ S := fun l hl =>
    Finset.mem_image.2 ⟨l, (Finset.union_subset_union (erase_subset _ _) (erase_subset _ _))
      (Finset.mem_sdiff.1 hl).1, rfl⟩
  have hA : #A + 1 = c₁.width := card_erase_add_one (List.mem_toFinset.2 hv₁)
  have hB : #B + 1 = c₂.width := card_erase_add_one (List.mem_toFinset.2 hv₂)
  have hD_le : #D ≤ #A + #B := (card_le_card sdiff_subset).trans (card_union_le A B)
  have hpart (t : Finset (Literal V)) (ht : t ⊆ D) :
      ((c₁.toIneq + c₂.toIneq) + ∑ l ∈ t, l.toIneq).maxWeight ≤ M := by
    have h1 := (maxWeight_add_le c₁.toIneq c₂.toIneq).trans
      (Nat.add_le_add c₁.maxWeight_toIneq_le c₂.maxWeight_toIneq_le)
    have h2 := (maxWeight_sum_literals t).trans ((Finset.card_le_card ht).trans hD_le)
    have h3 := maxWeight_add_le (c₁.toIneq + c₂.toIneq) (∑ l ∈ t, l.toIneq)
    simp only [M]
    omega
  have hstep1 := Extends.add h hc₁ hc₂ (by simpa using hpart ∅ (Finset.empty_subset D)) hSc₁ hSc₂
  have h12_sup : (c₁.toIneq + c₂.toIneq).coeff.support ⊆ S :=
    (support_add_subset _ _).trans (Finset.union_subset hSc₁ hSc₂)
  obtain ⟨ls₂, hext₂, hmem₂⟩ := extends_add_sum_literals hstep1.lineProof List.mem_cons_self D
    (by omega) hDS h12_sup hpart
  have hdvd2 (w : V) : (2 : ℤ) ∣ (contra + 2 • ∑ l ∈ A ∪ B, l.toIneq).coeff w :=
    ⟨(∑ l ∈ A ∪ B, l.toIneq).coeff w, by simp [coeff_nsmul]⟩
  have hstep3 := Extends.divTwo hext₂.lineProof hdvd2 (heq ▸ hmem₂)
    (heq ▸ hpart D Finset.Subset.rfl)
    (heq ▸ (support_add_subset _ _).trans
      (Finset.union_subset h12_sup (support_sum_literals_subset D hDS)))
  rw [div_two_contra_add_two_nsmul, ← toFinset_resolvent, ← Clause.toIneq] at hstep3
  exact ⟨_, ((hstep1.trans hext₂).trans hstep3).mono (by omega), List.mem_cons_self⟩

end CuttingPlanesDiv2

/-! ## Weight- and bit-size-bounded resolution simulations -/

namespace CNF

variable {V : Type*} [DecidableEq V]

/-- **Weight- and support-bounded simulation of resolution by `CP₂`**
[Cook, Coullard and Turán][CookCoullardTuran1987] [Buss and Clote][BussClote1996]:
every resolution proof `ls` from `φ` of lines of width at most `w` translates directly into a
`CP₂` proof `ls'` with at most `(4 * w + 1) * ls.length` lines, every coefficient and bound at
most `4 * w + 2`, and support at most `2 * w`. -/
theorem IsProof.cuttingPlanesDiv2_weight {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls)
    {w : ℕ} (hw : ∀ c ∈ ls, c.width ≤ w) :
    ∃ ls', CuttingPlanesDiv2.IsProof φ.toIneqs ls' ∧ (∀ c ∈ ls, c.toIneq ∈ ls') ∧
      ls'.length ≤ (4 * w + 1) * ls.length ∧
      CuttingPlanes.maxWeight ls' ≤ 4 * w + 2 ∧
      CuttingPlanes.maxSupport ls' ≤ 2 * w := by
  obtain ⟨ls', g, hmem⟩ := LineProof.GrowsWith.simulate
    (R₂ := CuttingPlanesDiv2.rules V) (Γ₂ := φ.toIneqs)
    (P := fun K => K.maxWeight ≤ 4 * w + 2 ∧ K.coeff.support.card ≤ 2 * w)
    Clause.toIneq (4 * w + 1) (CNF.isProof_iff_lineProof.1 h) .nil
    (fun h' c hc hcls => by
      have hcw : c.width ≤ w := hw c hcls
      exact ⟨c.toIneq :: _, (LineProof.GrowsWith.hyp h' (toIneq_mem_toIneqs hc)
        ⟨c.maxWeight_toIneq_le.trans (by omega),
          c.card_support_toIneq_le.trans (by omega)⟩).mono (by omega), List.mem_cons_self⟩)
    fun h' r hr _ hp => by
      obtain ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ := hr
      obtain ⟨hc₁, hc₁'⟩ := hp c₁ (by simp)
      obtain ⟨hc₂, hc₂'⟩ := hp c₂ (by simp)
      have hw₁ : c₁.width ≤ w := hw c₁ hc₁
      have hw₂ : c₂.width ≤ w := hw c₂ hc₂
      obtain ⟨ls₂, hext, hres⟩ := CuttingPlanesDiv2.extends_resolvent hv₁ hv₂ h' hc₁' hc₂'
      have hS_card : ((c₁.toFinset ∪ c₂.toFinset).image Prod.fst).card ≤ 2 * w :=
        (Finset.card_image_le.trans (Finset.card_union_le _ _)).trans
          ((Nat.add_le_add hw₁ hw₂).trans (by omega))
      exact ⟨ls₂, (hext.mono (by omega)).mono_pred fun _ hb =>
        ⟨hb.1.trans (by omega), (Finset.card_le_card hb.2).trans hS_card⟩, hres⟩
  have hP := g.forall_mem (by simp)
  exact ⟨ls', g.lineProof, hmem, g.length_of_nil,
    CuttingPlanes.maxWeight_le_iff.2 fun K hK => (hP K hK).1,
    CuttingPlanes.maxSupport_le_iff.2 fun K hK => (hP K hK).2⟩

/-- **Weight-bounded simulation of resolution refutations by `CP₂`.** -/
theorem RefutableInSize.cuttingPlanesDiv2_weight {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    CuttingPlanesDiv2.RefutableInSizeAndWeight φ.toIneqs
      ((8 * #φ.vars.toFinset + 1) * s) (8 * #φ.vars.toFinset + 2) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', hp', hmem', hlen', hW', _⟩ :=
    hp.cuttingPlanesDiv2_weight (w := 2 * #φ.vars.toFinset) fun c hc => hp.width_le hc
  exact ⟨ls', hp', by simpa using hmem' _ hnil, by nlinarith, by omega⟩

/-- **Bit-size simulation of resolution refutations by `CP₂`:** a resolution refutation of `s`
lines of a CNF on `N` variables translates to a `CP₂` refutation of coefficient cost at most
`(8 N + 1) * s * ((4 N + 1) * (Nat.log 2 (8 N + 2) + 2))`. -/
theorem RefutableInSize.cuttingPlanesDiv2_bitSize {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    CuttingPlanesDiv2.RefutableInBitSize φ.toIneqs
      ((8 * #φ.vars.toFinset + 1) * s *
        ((4 * #φ.vars.toFinset + 1) * (Nat.log 2 (8 * #φ.vars.toFinset + 2) + 2))) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', hp', hmem', hlen', hW', hn'⟩ :=
    hp.cuttingPlanesDiv2_weight (w := 2 * #φ.vars.toFinset) fun c hc => hp.width_le hc
  exact ⟨ls', hp', by simpa using hmem' _ hnil,
    (CuttingPlanes.bitSize_le_of_bounds (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (by nlinarith))⟩

/-- **Weight-bounded simulation of resolution refutations by cutting planes.** -/
theorem RefutableInSize.cuttingPlanes_weight {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    CuttingPlanes.RefutableInSizeAndWeight φ.toIneqs
      ((8 * #φ.vars.toFinset + 1) * s) (8 * #φ.vars.toFinset + 2) :=
  h.cuttingPlanesDiv2_weight.toCuttingPlanes

/-- **Bit-size simulation of resolution refutations by cutting planes.** -/
theorem RefutableInSize.cuttingPlanes_bitSize {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) :
    CuttingPlanes.RefutableInBitSize φ.toIneqs
      ((8 * #φ.vars.toFinset + 1) * s *
        ((4 * #φ.vars.toFinset + 1) * (Nat.log 2 (8 * #φ.vars.toFinset + 2) + 2))) :=
  h.cuttingPlanesDiv2_bitSize.toCuttingPlanes

end CNF

end

end Cslib.Logic.PL
