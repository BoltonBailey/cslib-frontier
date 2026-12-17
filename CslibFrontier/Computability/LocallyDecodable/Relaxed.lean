/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Smoothing
public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonadaptive Relaxed Locally Decodable and Correctable Codes

This module formalizes nonadaptive standard and relaxed locally decodable codes (LDCs / RLDCs)
and locally correctable codes (LCCs / RLCCs) over arbitrary finite nonempty alphabets, together
with canonical form under perfect completeness, heavy/light coordinate smoothing, soundness
amplification, and exact nonadaptive RLDC-to-LDC / RLCC-to-LCC reductions.

A nonadaptive `q`-query relaxed decoder selects a local query set `Q ⊆ Fin n` (`|Q| ≤ q`) and a
truth table `(Q → Γ) → Option Γ`, where `none` represents the abort symbol `⊥`. Under completeness
`1 - ε` and soundness `s` at corruption radius `δ`, coordinates with query probability exceeding
`q / (δ n)` form a heavy set `H_i` of size at most `δ n`. Uniformly resampling `H_i` stays within
Hamming distance `δ n` and fools every rule whose truth table is ambiguous on the remaining light
coordinates `L_i = Fin n \ H_i` with probability at least `|Γ| ^ (-q)`. Bounding the nonsmoothable
mass by `s * |Γ| ^ q` and the corrupted-light probability by `r * q / δ` yields a nonadaptive
`q`-query standard LDC/LCC with error `ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ` at any
decoding radius `r ≥ 0`.

## Provenance and model boundary

Relaxed locally decodable codes were introduced by Ben-Sasson, Goldreich, Harsha, Sudan, and
Vadhan (2006). `IsNonadaptiveRelaxedTargetDecoder` uses the **two-condition** (completeness +
relaxed soundness) RLDC formulation and omits the third non-triviality / global success-rate clause
of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (2006). Because the third clause is omitted from the
hypotheses, the reduction theorems proved here from `IsNonadaptiveRLDC` / `IsNonadaptiveRLCC` to
standard LDCs / LCCs (`nonadaptive_relaxed_to_local_imperfect`, `rldc_to_ldc_imperfect`,
`rlcc_to_lcc_imperfect`) apply strictly more generally (and in particular hold for any code
satisfying the three-condition definition). By contrast, `canonical_nonadaptive_target`,
`canonical_nonadaptive_rldc`, `canonical_nonadaptive_rlcc`, and the amplification theorems
`nonadaptive_relaxed_target_amplification`, `nonadaptive_rldc_amplification`,
`nonadaptive_rlcc_amplification` only re-establish the two-condition predicate and do not preserve
BGHSV06's third global-decoding condition.

The same-budget (`q`-query) heavy/light coordinate smoothing reduction and explicit finite-alphabet
error bound `ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ` formalized here are an original
derivation in this library for `NonadaptiveRule` PMFs (distinct from the daisy simulation and
daisy-partition constructions of Gur and Lachish, 2021, and Dall'Agnol, Gur, and Lachish, 2023).

## Main definitions

* `Cslib.Code.NonadaptiveRule`: deterministic nonadaptive `q`-query local rule `(querySet, table)`,
  with bridge `NonadaptiveRule.toNonadaptivePlan` into `Cslib.Code.NonadaptivePlan`.
* `Cslib.Code.IsNonadaptiveLDC`, `Cslib.Code.IsNonadaptiveLCC`,
  `Cslib.Code.IsNonadaptiveRLDC`, `Cslib.Code.IsNonadaptiveRLCC`: nonadaptive standard and
  two-condition relaxed locally decodable / correctable code predicates.
* `Cslib.Code.IsCanonicalRule`, `Cslib.Code.IsCanonicalNonadaptiveDecoder`: canonical form under
  perfect completeness.

## Main results

* `Cslib.Code.NonadaptiveRule.querySet_toNonadaptivePlan`,
  `Cslib.Code.NonadaptiveRule.eval_toNonadaptivePlan`: query-set and evaluation agreement for the
  Boolean-output bridge to `Cslib.Code.NonadaptivePlan`.
* `Cslib.Code.canonical_nonadaptive_target`, `Cslib.Code.canonical_nonadaptive_rldc`,
  `Cslib.Code.canonical_nonadaptive_rlcc`: every perfect-completeness nonadaptive relaxed decoder
  admits a canonical form.
* `Cslib.Code.nonadaptive_relaxed_to_local_imperfect`,
  `Cslib.Code.rldc_to_ldc_imperfect`, `Cslib.Code.rlcc_to_lcc_imperfect`: exact nonadaptive
  RLDC-to-LDC and RLCC-to-LCC reductions under arbitrary completeness `1 - ε`.
* `Cslib.Code.nonadaptive_relaxed_target_amplification`,
  `Cslib.Code.nonadaptive_rldc_amplification`, `Cslib.Code.nonadaptive_rlcc_amplification`:
  unanimous repetition amplifies perfect-completeness soundness from `s` to `s ^ t`.
-/

public section

open scoped ENNReal BigOperators

namespace Cslib.Code

/-! ### Nonadaptive local rules -/

section NonadaptiveRule

universe u v

/-- A deterministic nonadaptive `q`-query local rule: a query set `querySet ⊆ Fin n` of size at
most `q` together with a local truth table `table : (querySet → Γ) → β`. -/
@[ext]
structure NonadaptiveRule (n : ℕ) (Γ : Type u) (β : Type v) (q : ℕ) : Type (max u v) where
  /-- Set of codeword coordinates queried nonadaptively. -/
  querySet : Finset (Fin n)
  /-- Query budget bound `|querySet| ≤ q`. -/
  card_le : querySet.card ≤ q
  /-- Local decision function acting on the restriction of the received word to `querySet`. -/
  table : (querySet → Γ) → β

namespace NonadaptiveRule

/-- Evaluate a nonadaptive rule on an oracle word `y : Fin n → Γ`. -/
@[expose] def eval {n q : ℕ} {Γ : Type u} {β : Type v} (r : NonadaptiveRule n Γ β q)
    (y : Fin n → Γ) : β :=
  r.table (fun j ↦ y j.val)

/-- Post-compose a nonadaptive rule with `f : β → γ`. -/
private def map {n q : ℕ} {Γ : Type u} {β γ : Type v} (f : β → γ)
    (r : NonadaptiveRule n Γ β q) : NonadaptiveRule n Γ γ q where
  querySet := r.querySet
  card_le := r.card_le
  table z := f (r.table z)

/-- Evaluating `r.map f` applies `f` to `r.eval y`. -/
private theorem eval_map {n q : ℕ} {Γ : Type u} {β γ : Type v} (f : β → γ)
    (r : NonadaptiveRule n Γ β q) (y : Fin n → Γ) :
    (r.map f).eval y = f (r.eval y) := rfl

/-- Two words agreeing on `r.querySet` yield the same output under `r.eval`. -/
theorem eval_eq_of_eqOn {n q : ℕ} {Γ : Type u} {β : Type v}
    (r : NonadaptiveRule n Γ β q) {y₁ y₂ : Fin n → Γ}
    (h : ∀ j ∈ r.querySet, y₁ j = y₂ j) : r.eval y₁ = r.eval y₂ := by
  simp only [eval]
  congr 1
  funext j
  exact h j.val j.property

/-- Combine `t` nonadaptive `q`-query rules into a single nonadaptive `(t * q)`-query rule
returning the `Fin t`-tuple of their outputs. -/
private def tuple {n q t : ℕ} {Γ : Type u} {β : Type v}
    (rs : Fin t → NonadaptiveRule n Γ β q) : NonadaptiveRule n Γ (Fin t → β) (t * q) where
  querySet := Finset.univ.biUnion fun ℓ ↦ (rs ℓ).querySet
  card_le := by
    calc
      (Finset.univ.biUnion fun ℓ : Fin t ↦ (rs ℓ).querySet).card
          ≤ ∑ ℓ : Fin t, (rs ℓ).querySet.card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ : Fin t, q := Finset.sum_le_sum fun ℓ _ ↦ (rs ℓ).card_le
      _ = t * q := by simp
  table z ℓ :=
    (rs ℓ).table fun j ↦ z ⟨j.val, Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, j.property⟩⟩

/-- Evaluating `tuple rs` on `y` returns `fun ℓ ↦ (rs ℓ).eval y`. -/
private theorem eval_tuple {n q t : ℕ} {Γ : Type u} {β : Type v}
    (rs : Fin t → NonadaptiveRule n Γ β q) (y : Fin n → Γ) :
    (tuple rs).eval y = fun ℓ ↦ (rs ℓ).eval y := rfl

/-- Convert a Boolean-output `NonadaptiveRule` into a `Cslib.Code.NonadaptivePlan` by
enumerating its query set in the first `r.querySet.card` slots and leaving the remaining slots as
`none`. This connects the standard Boolean case of `NonadaptiveRule` directly to the smoothing and
decoding-matching API in `CslibFrontier.Computability.LocallyDecodable.Smoothing`. -/
@[expose] noncomputable def toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) : NonadaptivePlan (Fin n) Γ q :=
  let e : Fin r.querySet.card ≃ r.querySet := r.querySet.equivFin.symm
  { queries := fun k =>
      if hk : k.val < r.querySet.card then some (e ⟨k.val, hk⟩).val else none
    decide := fun vals =>
      r.table fun j =>
        let idx := r.querySet.equivFin j
        (vals ⟨idx.val, lt_of_lt_of_le idx.isLt r.card_le⟩).getD (Classical.arbitrary Γ) }

/-- Slot `k` of `r.toNonadaptivePlan` queries `(r.querySet.equivFin.symm ⟨k.val, hk⟩).val` when
`k.val < r.querySet.card`, and `none` otherwise. -/
theorem toNonadaptivePlan_queries {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) (k : Fin q) :
    r.toNonadaptivePlan.queries k =
      if hk : k.val < r.querySet.card then
        some (r.querySet.equivFin.symm ⟨k.val, hk⟩).val
      else none :=
  rfl

/-- Decision rule of `r.toNonadaptivePlan` feeds `r.table` the slot values read at
`r.querySet.equivFin j` (defaulting `none` to `Classical.arbitrary Γ`). -/
theorem toNonadaptivePlan_decide {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) (vals : Fin q → Option Γ) :
    r.toNonadaptivePlan.decide vals =
      r.table fun j =>
        let idx := r.querySet.equivFin j
        (vals ⟨idx.val, lt_of_lt_of_le idx.isLt r.card_le⟩).getD (Classical.arbitrary Γ) :=
  rfl

/-- The queried positions of `r.toNonadaptivePlan` agree with `r.querySet`. -/
theorem querySet_toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) :
    r.toNonadaptivePlan.querySet = r.querySet := by
  ext j
  rw [NonadaptivePlan.mem_querySet_iff]
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [toNonadaptivePlan] at hk
    split_ifs at hk with hlt
    · have hj := Option.some.inj hk
      exact hj ▸ (r.querySet.equivFin.symm ⟨k.val, hlt⟩).property
  · intro hj
    let idx := r.querySet.equivFin ⟨j, hj⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt r.card_le⟩, ?_⟩
    dsimp only [toNonadaptivePlan]
    rw [dite_eq_left idx.isLt]
    exact congrArg some (congrArg Subtype.val (r.querySet.equivFin.symm_apply_apply ⟨j, hj⟩))

/-- Evaluating `r.toNonadaptivePlan` on any word `y` agrees with `r.eval y`. -/
theorem eval_toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) (y : Fin n → Γ) :
    r.toNonadaptivePlan.eval y = r.eval y := by
  dsimp only [NonadaptivePlan.eval, toNonadaptivePlan, NonadaptiveRule.eval]
  congr 1
  funext j
  have hlt : (r.querySet.equivFin j).val < r.querySet.card := (r.querySet.equivFin j).isLt
  rw [dite_eq_left hlt]
  simp

/-- Over a finite alphabet `Γ` and finite output type `β`, `NonadaptiveRule n Γ β q` is finite. -/
noncomputable instance instFintype {n q : ℕ} {Γ : Type u} {β : Type v}
    [Fintype Γ] [Fintype β] : Fintype (NonadaptiveRule n Γ β q) :=
  open Classical in
  let e : NonadaptiveRule n Γ β q ≃
      Σ Q : {Q : Finset (Fin n) // Q.card ≤ q}, (Q.val → Γ) → β :=
    { toFun := fun r => ⟨⟨r.querySet, r.card_le⟩, r.table⟩
      invFun := fun p => ⟨p.1.val, p.1.property, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  Fintype.ofEquiv _ e.symm

end NonadaptiveRule

end NonadaptiveRule

/-! ### Nonadaptive LDCs/LCCs and RLDCs/RLCCs -/

section LocalCodes

universe u

variable {n k m q : ℕ} {Γ : Type u}

/-- A nonadaptive `q`-query local decoder for `m` target coordinates over words of length `n` and
alphabet `Γ`. -/
abbrev NonadaptiveLocalDecoder (n m : ℕ) (Γ : Type u) (q : ℕ) : Type u :=
  Fin m → PMF (NonadaptiveRule n Γ Γ q)

/-- A nonadaptive `q`-query relaxed local decoder returning values in `Option Γ` (`none` represents
the abort symbol `⊥`). -/
abbrev NonadaptiveRelaxedLocalDecoder (n m : ℕ) (Γ : Type u) (q : ℕ) : Type u :=
  Fin m → PMF (NonadaptiveRule n Γ (Option Γ) q)

/-- Output distribution of a `NonadaptiveLocalDecoder` on oracle word `y` and index `i`. -/
noncomputable def evalNonadaptiveLocalDecoder (D : NonadaptiveLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) : PMF Γ :=
  (D i).map fun r ↦ r.eval y

/-- Output distribution of a `NonadaptiveRelaxedLocalDecoder` on oracle word `y` and index `i`. -/
noncomputable def evalNonadaptiveRelaxedDecoder (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) : PMF (Option Γ) :=
  (D i).map fun r ↦ r.eval y

/-- `evalNonadaptiveLocalDecoder` pushes `D i` forward along `NonadaptiveRule.eval · y`. -/
theorem evalNonadaptiveLocalDecoder_eq_map (D : NonadaptiveLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) :
    evalNonadaptiveLocalDecoder D y i = (D i).map fun r ↦ r.eval y := by rfl

/-- `evalNonadaptiveRelaxedDecoder` pushes `D i` forward along `NonadaptiveRule.eval · y`. -/
theorem evalNonadaptiveRelaxedDecoder_eq_map (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) :
    evalNonadaptiveRelaxedDecoder D y i = (D i).map fun r ↦ r.eval y := by rfl

/-- Error probability `Pr[σ ≠ a]` equals `1 - Pr[σ = a]` for any `PMF Γ`. -/
private theorem toOuterMeasure_ne_toReal_eq_one_sub (p : PMF Γ) (a : Γ) :
    (p.toOuterMeasure {σ | σ ≠ a}).toReal = 1 - (p a).toReal := by
  simpa only [PMF.toOuterMeasure_apply_singleton, Set.compl_singleton_eq] using
    Cslib.Probability.PMF.toOuterMeasure_toReal_compl p {a}

/-- Nonadaptive `(q, δ, s)` local decoding predicate for a code `C : (Fin k → Γ) → (Fin n → Γ)`
and target function `target : (Fin k → Γ) → (Fin m → Γ)` (message projection for LDCs, `C` for
LCCs). -/
def IsNonadaptiveLocalTargetDecoder [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (δ s : ℝ)
    (D : NonadaptiveLocalDecoder n m Γ q) : Prop :=
  ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
    (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
    ((evalNonadaptiveLocalDecoder D y i).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤ s

/-- Characterization of `IsNonadaptiveLocalTargetDecoder`. -/
theorem isNonadaptiveLocalTargetDecoder_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ} {D : NonadaptiveLocalDecoder n m Γ q} :
    IsNonadaptiveLocalTargetDecoder C target δ s D ↔
      ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
        (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
        ((evalNonadaptiveLocalDecoder D y i).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤ s := by
  rfl

/-- Nonadaptive `(q, δ, c, s)` relaxed local decoding predicate for a code `C` and `target`.

This uses the **two-condition** RLDC formulation (completeness on uncorrupted codewords and relaxed
soundness within Hamming distance `δ n`), omitting the third non-triviality / global success-rate
clause of Ben-Sasson, Goldreich, Harsha, Sudan, and Vadhan (2006). Lower bounds and reductions
whose hypothesis is `IsNonadaptiveRelaxedTargetDecoder` are therefore strictly stronger than under
the three-condition definition. -/
structure IsNonadaptiveRelaxedTargetDecoder [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (δ c s : ℝ)
    (D : NonadaptiveRelaxedLocalDecoder n m Γ q) : Prop where
  /-- Completeness on uncorrupted codewords. -/
  completeness : ∀ (b : Fin k → Γ) (i : Fin m),
    c ≤ (evalNonadaptiveRelaxedDecoder D (C b) i (some (target b i))).toReal
  /-- Relaxed soundness on corrupted words within Hamming distance `δ n`. -/
  soundness : ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
    (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
    ((evalNonadaptiveRelaxedDecoder D y i).toOuterMeasure
      {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal ≤ s

/-- A code `C` is a nonadaptive `(q, δ, s)`-LDC. -/
def IsNonadaptiveLDC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ)) (q : ℕ) (δ s : ℝ) : Prop :=
  ∃ D : NonadaptiveLocalDecoder n k Γ q, IsNonadaptiveLocalTargetDecoder C (fun b i ↦ b i) δ s D

/-- An injective code `C` with a nonadaptive `(q, δ, s)` corrector. For image-only correction
use `IsNonadaptiveLocalTargetDecoder C C` directly. -/
def IsNonadaptiveLCC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ)) (q : ℕ) (δ s : ℝ) : Prop :=
  Function.Injective C ∧ ∃ D : NonadaptiveLocalDecoder n n Γ q,
    IsNonadaptiveLocalTargetDecoder C C δ s D

/-- A code `C` is a two-condition nonadaptive `(q, δ, c, s)`-RLDC (see
`IsNonadaptiveRelaxedTargetDecoder`). -/
def IsNonadaptiveRLDC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (q : ℕ) (δ c s : ℝ) : Prop :=
  ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
    IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ c s D

/-- An injective code `C` is a two-condition nonadaptive `(q, δ, c, s)`-RLCC (see
`IsNonadaptiveRelaxedTargetDecoder`). -/
def IsNonadaptiveRLCC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (q : ℕ) (δ c s : ℝ) : Prop :=
  Function.Injective C ∧ ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q,
    IsNonadaptiveRelaxedTargetDecoder C C δ c s D

/-- Characterization of `IsNonadaptiveLDC`. -/
theorem isNonadaptiveLDC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ} :
    IsNonadaptiveLDC C q δ s ↔
      ∃ D : NonadaptiveLocalDecoder n k Γ q,
        IsNonadaptiveLocalTargetDecoder C (fun b i ↦ b i) δ s D := by rfl

/-- Characterization of `IsNonadaptiveLCC`. -/
theorem isNonadaptiveLCC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ} :
    IsNonadaptiveLCC C q δ s ↔
      Function.Injective C ∧ ∃ D : NonadaptiveLocalDecoder n n Γ q,
        IsNonadaptiveLocalTargetDecoder C C δ s D := by rfl

/-- Characterization of `IsNonadaptiveRLDC`. -/
theorem isNonadaptiveRLDC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ c s : ℝ} :
    IsNonadaptiveRLDC C q δ c s ↔
      ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
        IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ c s D := by rfl

/-- Characterization of `IsNonadaptiveRLCC`. -/
theorem isNonadaptiveRLCC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ c s : ℝ} :
    IsNonadaptiveRLCC C q δ c s ↔
      Function.Injective C ∧ ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q,
        IsNonadaptiveRelaxedTargetDecoder C C δ c s D := by rfl

/-! ### Canonical form under perfect completeness -/

/-- A nonadaptive rule `r` is canonical for `(C, target, i)` if on every local view
`z : r.querySet → Γ`:
1. whenever `z` is consistent with `C b`, `r.table z = some (target b i)`;
2. whenever no codeword is consistent with `z`, `r.table z = none`. -/
def IsCanonicalRule (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (i : Fin m)
    (r : NonadaptiveRule n Γ (Option Γ) q) : Prop :=
  ∀ z : r.querySet → Γ,
    (∀ b : Fin k → Γ, (∀ j : r.querySet, C b j.val = z j) → r.table z = some (target b i)) ∧
    ((¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j) → r.table z = none)

/-- A nonadaptive relaxed decoder is canonical if every rule in its support is canonical. -/
def IsCanonicalNonadaptiveDecoder (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (D : NonadaptiveRelaxedLocalDecoder n m Γ q) : Prop :=
  ∀ i r, r ∈ (D i).support → IsCanonicalRule C target i r

/-- Characterization of `IsCanonicalRule`. -/
theorem isCanonicalRule_iff {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {i : Fin m} {r : NonadaptiveRule n Γ (Option Γ) q} :
    IsCanonicalRule C target i r ↔
      ∀ z : r.querySet → Γ,
        (∀ b : Fin k → Γ, (∀ j : r.querySet, C b j.val = z j) → r.table z = some (target b i)) ∧
        ((¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j) → r.table z = none) := by rfl

/-- Characterization of `IsCanonicalNonadaptiveDecoder`. -/
theorem isCanonicalNonadaptiveDecoder_iff {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {D : NonadaptiveRelaxedLocalDecoder n m Γ q} :
    IsCanonicalNonadaptiveDecoder C target D ↔
      ∀ i r, r ∈ (D i).support → IsCanonicalRule C target i r := by rfl

private theorem eq_of_mem_support_of_one_le {α : Type*} {p : PMF α} {a : α}
    (h1 : 1 ≤ (p a).toReal) {x : α} (hx : x ∈ p.support) : x = a := by
  have hpa : p a = 1 := le_antisymm (PMF.coe_le_one p a) <| by
    simpa only [ENNReal.ofReal_one, ENNReal.ofReal_toReal (PMF.apply_ne_top p a)] using
      ENNReal.ofReal_le_ofReal h1
  simpa only [(PMF.apply_eq_one_iff p a).mp hpa, Set.mem_singleton_iff] using hx

/-- On a perfect-completeness nonadaptive relaxed decoder, every rule in the support outputs
`some (target b i)` on `C b`. -/
private theorem eval_eq_some_of_perfect_completeness [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D)
    {i : Fin m} {r : NonadaptiveRule n Γ (Option Γ) q} (hr : r ∈ (D i).support)
    (b : Fin k → Γ) : r.eval (C b) = some (target b i) := by
  have hmem : r.eval (C b) ∈ (evalNonadaptiveRelaxedDecoder D (C b) i).support := by
    rw [evalNonadaptiveRelaxedDecoder_eq_map, PMF.support_map]
    exact ⟨r, hr, rfl⟩
  exact eq_of_mem_support_of_one_le (hD.completeness b i) hmem

/-- Canonical post-processing of a nonadaptive rule `r` for `(C, target, i)`. -/
private noncomputable def canonicalizeRule (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (i : Fin m)
    (r : NonadaptiveRule n Γ (Option Γ) q) : NonadaptiveRule n Γ (Option Γ) q where
  querySet := r.querySet
  card_le := r.card_le
  table z := by
    classical
    exact if h : ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j
      then some (target h.choose i) else none

/-- Every perfect-completeness nonadaptive relaxed target decoder can be canonicalized without
increasing query complexity or soundness error. -/
theorem canonical_nonadaptive_target [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D) :
    ∃ D' : NonadaptiveRelaxedLocalDecoder n m Γ q,
      IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D' ∧
      IsCanonicalNonadaptiveDecoder C target D' := by
  classical
  let D' : NonadaptiveRelaxedLocalDecoder n m Γ q := fun i ↦
    (D i).map (canonicalizeRule C target i)
  have hcanon_rule (i : Fin m) (r : NonadaptiveRule n Γ (Option Γ) q) (hr : r ∈ (D i).support) :
      IsCanonicalRule C target i (canonicalizeRule C target i r) := by
    rw [isCanonicalRule_iff]
    intro z
    constructor
    · intro b hb
      have hex : ∃ b' : Fin k → Γ, ∀ j : r.querySet, C b' j.val = z j := ⟨b, hb⟩
      have htab : (canonicalizeRule C target i r).table z = some (target hex.choose i) := by
        simp only [canonicalizeRule, hex, ↓reduceDIte]
      rw [htab]
      have h1 : r.eval (C hex.choose) = some (target hex.choose i) :=
        eval_eq_some_of_perfect_completeness hD hr hex.choose
      have h2 : r.eval (C b) = some (target b i) :=
        eval_eq_some_of_perfect_completeness hD hr b
      have heq : r.eval (C hex.choose) = r.eval (C b) :=
        r.eval_eq_of_eqOn fun j hj ↦ (hex.choose_spec ⟨j, hj⟩).trans (hb ⟨j, hj⟩).symm
      exact h1.symm.trans (heq.trans h2)
    · intro hno
      have hno' : ¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j := hno
      change (if h : ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j
        then some (target h.choose i) else none) = none
      simp only [hno', ↓reduceDIte]
  refine ⟨D', ⟨?_, ?_⟩, ?_⟩
  · intro b i
    have hconst : ∀ r ∈ (D i).support, (canonicalizeRule C target i r).eval (C b) =
        some (target b i) := fun r hr ↦
      (isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ C b j.val)).1 b (fun _ ↦ rfl)
    have hmap : evalNonadaptiveRelaxedDecoder D' (C b) i = PMF.pure (some (target b i)) := by
      rw [evalNonadaptiveRelaxedDecoder_eq_map]
      dsimp only [D']
      rw [PMF.map_comp]
      exact Cslib.Probability.PMF.map_eq_pure_iff.mpr hconst
    simp [hmap]
  · intro b i y hy
    have hle : (evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
        {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} ≤
        (evalNonadaptiveRelaxedDecoder D y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} := by
      simp only [evalNonadaptiveRelaxedDecoder_eq_map, D', PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun r ↦ ?_
      by_cases hr : r ∈ (D i).support
      · by_cases hbad : (canonicalizeRule C target i r).eval y ≠ some (target b i) ∧
            (canonicalizeRule C target i r).eval y ≠ none
        · have hex : ∃ b' : Fin k → Γ, ∀ j : r.querySet, C b' j.val = y j.val := by
            by_contra hno
            exact hbad.2 ((isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ y j.val)).2 hno)
          rcases hex with ⟨b', hb'⟩
          have hcan : (canonicalizeRule C target i r).eval y = some (target b' i) :=
            (isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ y j.val)).1 b' hb'
          have horig : r.eval y = some (target b' i) :=
            (r.eval_eq_of_eqOn fun j hj ↦ (hb' ⟨j, hj⟩).symm).trans
              (eval_eq_some_of_perfect_completeness hD hr b')
          have hbad' : r.eval y ≠ some (target b i) ∧ r.eval y ≠ none := by
            rw [horig, ← hcan]
            exact hbad
          simp [Set.indicator, hbad, hbad']
        · simp [Set.indicator, hbad]
      · simp [Set.indicator, ((D i).apply_eq_zero_iff r).mpr hr]
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans
      (hD.soundness b i y hy)
  · rw [isCanonicalNonadaptiveDecoder_iff]
    intro i r' hr'
    dsimp only [D'] at hr'
    rw [PMF.support_map] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    exact hcanon_rule i r hr

/-- Every two-condition nonadaptive `(q, δ, 1, s)`-RLDC admits a canonical two-condition
nonadaptive `(q, δ, 1, s)`-RLDC decoder. -/
theorem canonical_nonadaptive_rldc [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ}
    (h : IsNonadaptiveRLDC C q δ 1 s) :
    ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
      IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ 1 s D ∧
      IsCanonicalNonadaptiveDecoder C (fun b i ↦ b i) D :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp h
  canonical_nonadaptive_target hD

/-- Every two-condition nonadaptive `(q, δ, 1, s)`-RLCC admits a canonical two-condition
nonadaptive `(q, δ, 1, s)`-RLCC decoder. -/
theorem canonical_nonadaptive_rlcc [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ}
    (h : IsNonadaptiveRLCC C q δ 1 s) :
    ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q,
      IsNonadaptiveRelaxedTargetDecoder C C δ 1 s D ∧
      IsCanonicalNonadaptiveDecoder C C D :=
  let ⟨_, _, hD⟩ := isNonadaptiveRLCC_iff.mp h
  canonical_nonadaptive_target hD

/-! ### Heavy/light coordinates, smoothability, and derived local rules -/

/-- Query probability `p_i(j) = Pr_{r ~ D i}[j ∈ r.querySet]`. -/
private noncomputable def queryProb (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (i : Fin m) (j : Fin n) : ℝ :=
  ((D i).toOuterMeasure {r | j ∈ r.querySet}).toReal

/-- Heavy coordinates `H_i = {j : Fin n | q / (δ * n) < p_i(j)}`. -/
private noncomputable def heavyCoords (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter fun j ↦ (q : ℝ) / (δ * (n : ℝ)) < queryProb D i j

/-- Light coordinates `L_i = Fin n \ H_i`. -/
private noncomputable def lightCoords (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) : Finset (Fin n) :=
  Finset.univ \ heavyCoords D δ i

/-- Membership in `heavyCoords`. -/
private theorem mem_heavyCoords_iff (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    j ∈ heavyCoords D δ i ↔ (q : ℝ) / (δ * (n : ℝ)) < queryProb D i j := by
  classical
  simp [heavyCoords]

/-- Membership in `lightCoords`. -/
private theorem mem_lightCoords_iff (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    j ∈ lightCoords D δ i ↔ queryProb D i j ≤ (q : ℝ) / (δ * (n : ℝ)) := by
  classical
  simp [lightCoords, mem_heavyCoords_iff]

/-- Sum of query probabilities over all coordinates is at most `q`. -/
private theorem sum_queryProb_le (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (i : Fin m) :
    ∑ j : Fin n, queryProb D i j ≤ (q : ℝ) := by
  classical
  have hterm (j : Fin n) :
      queryProb D i j = (((D i).map fun r ↦ decide (j ∈ r.querySet)) true).toReal := by
    rw [queryProb, Cslib.Probability.PMF.map_decide_apply_true]
  simp_rw [hterm]
  refine Cslib.Probability.PMF.sum_toReal_indicator_le (D i)
    (fun r j ↦ decide (j ∈ r.querySet)) q fun r _ ↦ ?_
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ decide (j ∈ r.querySet) = true) =
      r.querySet := by
    ext j
    simp
  rw [hfilt]
  exact r.card_le

/-- The number of heavy coordinates is at most `δ * n`. -/
private theorem card_heavyCoords_le (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin m) :
    ((heavyCoords D δ i).card : ℝ) ≤ δ * (n : ℝ) := by
  classical
  set H := heavyCoords D δ i
  rcases H.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg n)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by
      obtain ⟨j, _⟩ := hNe
      exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    have hsumH : ∑ j ∈ H, queryProb D i j ≤ (q : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
        fun _ _ _ ↦ ENNReal.toReal_nonneg).trans (sum_queryProb_le D i)
    have hlt : (H.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) < (q : ℝ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty hNe fun j hj ↦ (mem_heavyCoords_iff D δ i j).mp hj
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1.trans_le hsumH
    have hdn : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
    have hmul : (H.card : ℝ) * (q : ℝ) < (q : ℝ) * (δ * (n : ℝ)) := by
      have heq : (H.card : ℝ) * (q : ℝ) =
          (H.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) * (δ * (n : ℝ)) := by
        field_simp [hdn.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_right hlt hdn
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) q) with hq0 | hqpos
      · exfalso
        rw [← hq0] at hmul
        linarith
      · exact hqpos
    exact (lt_of_mul_lt_mul_left (by linarith : (q : ℝ) * (H.card : ℝ) < (q : ℝ) * (δ * (n : ℝ)))
      hq_pos.le).le

/-- Truth-table-level nonsmoothability (without requiring canonicality or perfect completeness):
rule `r` admits a completion `z` agreeing with `C b` on `r.querySet ∩ L` whose output `r.table z`
is a symbol `σ ≠ target b i`. -/
private def IsRuleNonsmoothable (C : (Fin k → Γ) → (Fin n → Γ)) (target : (Fin k → Γ) → (Fin m → Γ))
    (L : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ)
    (r : NonadaptiveRule n Γ (Option Γ) q) : Prop :=
  ∃ z : r.querySet → Γ,
    (∀ j : r.querySet, j.val ∈ L → z j = C b j.val) ∧
    ∃ σ : Γ, σ ≠ target b i ∧ r.table z = some σ

/-- A light pattern `a` on `r.querySet ∩ L` is *good* with unique symbol `σ` under local rule `r`
if at least one completion yields `some σ` and every completion yields `some σ` or `none`. -/
private def IsGoodLightPattern (L : Finset (Fin n)) (r : NonadaptiveRule n Γ (Option Γ) q)
    (a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ) (σ : Γ) : Prop :=
  (∃ z : r.querySet → Γ,
    (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) ∧
    r.table z = some σ) ∧
  (∀ z : r.querySet → Γ,
    (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) →
    r.table z = some σ ∨ r.table z = none)

/-- Any two symbols witnessing `IsGoodLightPattern` for the same light pattern must be equal. -/
private theorem IsGoodLightPattern.unique {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q}
    {a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ} {σ₁ σ₂ : Γ}
    (h₁ : IsGoodLightPattern L r a σ₁) (h₂ : IsGoodLightPattern L r a σ₂) : σ₁ = σ₂ := by
  rcases h₁.1 with ⟨z, hz, htab⟩
  rcases h₂.2 z hz with hsome | hnone
  · exact Option.some.inj (htab.symm.trans hsome)
  · cases htab.symm.trans hnone

/-- Derived nonadaptive standard local rule with fallback symbol `u`: outputs the unique symbol
`σ` if the observed light pattern is good, and `u` otherwise. -/
private noncomputable def derivedRule (L : Finset (Fin n)) (r : NonadaptiveRule n Γ (Option Γ) q)
    (u : Γ) : NonadaptiveRule n Γ Γ q where
  querySet := r.querySet
  card_le := r.card_le
  table z := by
    classical
    let a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ := fun j hj ↦ z ⟨j, (Finset.mem_inter.mp hj).1⟩
    exact if h : ∃ σ : Γ, IsGoodLightPattern L r a σ then h.choose else u

/-- When the light pattern of `y` on `r.querySet ∩ L` is good with symbol `σ`, `derivedRule`
outputs `σ`. -/
private theorem derivedRule_eval_of_isGoodLightPattern {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q} {y : Fin n → Γ} {σ : Γ}
    (hgood : IsGoodLightPattern L r (fun j _ ↦ y j) σ) (u : Γ) :
    (derivedRule L r u).eval y = σ := by
  classical
  have hex : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ := ⟨σ, hgood⟩
  change (if h : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ then h.choose else u) = σ
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.unique hgood

/-- When the light pattern of `y` on `r.querySet ∩ L` is not good for any symbol, `derivedRule`
outputs the fallback symbol `u`. -/
private theorem derivedRule_eval_of_not_exists_isGoodLightPattern {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q} {y : Fin n → Γ}
    (hbad : ¬ ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ) (u : Γ) :
    (derivedRule L r u).eval y = u := by
  classical
  change (if h : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ then h.choose else u) = u
  simp only [hbad, ↓reduceDIte]

/-! ### Heavy-coordinate resampling and core smoothing bounds -/

/-- Resample coordinates in `H` independently and uniformly from `Γ`, leaving all coordinates
outside `H` equal to `c`. -/
private noncomputable def heavyResample [Fintype Γ] [Nonempty Γ]
    (H : Finset (Fin n)) (c : Fin n → Γ) : PMF (Fin n → Γ) :=
  Cslib.Probability.PMF.pi fun j : Fin n ↦
    if j ∈ H then Cslib.Probability.PMF.uniformOfFintype Γ else PMF.pure (c j)

/-- Every word in the support of `heavyResample H c` agrees with `c` outside `H`, hence lies
within Hamming distance `|H|` of `c`. -/
private theorem hammingDist_le_of_mem_support_heavyResample [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {H : Finset (Fin n)} {c w : Fin n → Γ} (hw : w ∈ (heavyResample H c).support) :
    hammingDist w c ≤ H.card := by
  refine Finset.card_le_card fun j hj ↦ ?_
  have hne : w j ≠ c j := (Finset.mem_filter.mp hj).2
  by_contra hjH
  have hsupp := (Cslib.Probability.PMF.mem_support_pi_iff _ w).mp hw j
  simp only [hjH, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hsupp
  exact hne hsupp

private theorem heavyResample_match_prob [Fintype Γ] [Nonempty Γ]
    (H Q : Finset (Fin n)) (c : Fin n → Γ) (z : Q → Γ)
    (hagree : ∀ j : Q, j.val ∉ H → z j = c j.val) :
    ((heavyResample H c).toOuterMeasure {w | ∀ j : Q, w j.val = z j}).toReal =
      (Fintype.card Γ : ℝ)⁻¹ ^ (Q ∩ H).card := by
  classical
  let p : Fin n → PMF Γ := fun j ↦
    if j ∈ H then Cslib.Probability.PMF.uniformOfFintype Γ else PMF.pure (c j)
  let S : Fin n → Set Γ := fun j ↦ if hj : j ∈ Q then {z ⟨j, hj⟩} else Set.univ
  have hset : ({w : Fin n → Γ | ∀ j : Q, w j.val = z j} : Set (Fin n → Γ)) =
      {w | ∀ j : Fin n, w j ∈ S j} := by
    ext w
    simp only [Set.mem_ofPred_eq, S]
    constructor
    · intro h j
      split_ifs with hj
      · exact h ⟨j, hj⟩
      · trivial
    · intro h j
      simpa [j.property] using h j.val
  rw [heavyResample, hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall p S, ENNReal.toReal_prod]
  have hterm (j : Fin n) :
      ((p j).toOuterMeasure (S j)).toReal =
      if j ∈ Q ∩ H then (Fintype.card Γ : ℝ)⁻¹ else 1 := by
    by_cases hjQ : j ∈ Q
    · by_cases hjH : j ∈ H
      · have hjQH : j ∈ Q ∩ H := Finset.mem_inter.mpr ⟨hjQ, hjH⟩
        simp only [p, S, hjH, ↓reduceIte, hjQ, ↓reduceDIte, hjQH,
          PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · have hjQH : j ∉ Q ∩ H := fun h ↦ hjH (Finset.mem_inter.mp h).2
        have hzc : z ⟨j, hjQ⟩ = c j := hagree ⟨j, hjQ⟩ hjH
        simp only [p, S, hjH, ↓reduceIte, hjQ, ↓reduceDIte, hjQH,
          PMF.toOuterMeasure_apply_singleton, hzc, PMF.pure_apply_self, ENNReal.toReal_one]
    · have hjQH : j ∉ Q ∩ H := fun h ↦ hjQ (Finset.mem_inter.mp h).1
      simp only [S, hjQ, ↓reduceDIte, hjQH, ↓reduceIte]
      rw [PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- If `r` is rule-nonsmoothable for `(i, b)` relative to `L = Finset.univ \ H`, then resampling
`H` fools `r` with probability at least `|Γ| ^ (-q)`. -/
private theorem rule_nonsmoothable_fooled_prob_ge [Fintype Γ] [Nonempty Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    (H : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ)
    {r : NonadaptiveRule n Γ (Option Γ) q}
    (hns : IsRuleNonsmoothable C target (Finset.univ \ H) i b r) :
    (Fintype.card Γ : ℝ)⁻¹ ^ q ≤
      ((heavyResample H (C b)).toOuterMeasure
        {w | r.eval w ≠ some (target b i) ∧ r.eval w ≠ none}).toReal := by
  rcases hns with ⟨z, hz, σ, hσne, htab⟩
  have hagree : ∀ j : r.querySet, j.val ∉ H → z j = C b j.val := fun j hjH ↦
    hz j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjH⟩)
  have hmatch := heavyResample_match_prob H r.querySet (C b) z hagree
  have hpow : (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ (Fintype.card Γ : ℝ)⁻¹ ^ (r.querySet ∩ H).card := by
    have hcard_le : (r.querySet ∩ H).card ≤ q :=
      (Finset.card_le_card Finset.inter_subset_left).trans r.card_le
    have hle1 : (Fintype.card Γ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    exact pow_le_pow_of_le_one (by positivity) hle1 hcard_le
  refine hpow.trans (hmatch.symm.trans_le
    (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun w hw ↦ ?_))
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have heval : r.eval w = some σ := by
    change r.table (fun j : r.querySet ↦ w j.val) = some σ
    rw [funext hw, htab]
  rw [heval]
  exact ⟨fun h ↦ hσne (Option.some.inj h), by simp⟩

/-- General nonsmoothable-mass bound (for arbitrary completeness `c`, without canonicality):
`Pr_{r ~ D i}[IsRuleNonsmoothable C target L_i i b r] ≤ s * |Γ| ^ q`. -/
private theorem rule_nonsmoothable_mass_le [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ c s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ c s D)
    (hδ : 0 < δ) (i : Fin m) (b : Fin k → Γ) :
    ((D i).toOuterMeasure
      {r | IsRuleNonsmoothable C target (lightCoords D δ i) i b r}).toReal ≤
        s * (Fintype.card Γ : ℝ) ^ q := by
  classical
  set H := heavyCoords D δ i
  set L := lightCoords D δ i
  let μ := heavyResample H (C b)
  let bad (r : NonadaptiveRule n Γ (Option Γ) q) (w : Fin n → Γ) : ℝ :=
    if r.eval w ≠ some (target b i) ∧ r.eval w ≠ none then 1 else 0
  have hHcard : (H.card : ℝ) ≤ δ * (n : ℝ) := card_heavyCoords_le D hδ i
  have hupper : ∑ w : Fin n → Γ, (μ w).toReal *
      ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w ≤ s := by
    refine Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun w hw ↦ ?_
    have hdist : (hammingDist w (C b) : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr (hammingDist_le_of_mem_support_heavyResample hw)).trans hHcard
    have hmeas : ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w =
        ((evalNonadaptiveRelaxedDecoder D w i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal := by
      simp only [evalNonadaptiveRelaxedDecoder_eq_map, PMF.toOuterMeasure_map_apply]
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [bad]
    rw [hmeas]
    exact hD.soundness b i w hdist
  have hlower :
      ((D i).toOuterMeasure {r | IsRuleNonsmoothable C target L i b r}).toReal *
        (Fintype.card Γ : ℝ)⁻¹ ^ q ≤
      ∑ w : Fin n → Γ, (μ w).toReal *
        ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w := by
    have hswap :
        ∑ w : Fin n → Γ, (μ w).toReal *
          ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w =
        ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal *
          ∑ w : Fin n → Γ, (μ w).toReal * bad r w := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hswap, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hns : IsRuleNonsmoothable C target L i b r
    · simp only [hns, ↓reduceIte, mul_one]
      have hfool : (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ ∑ w : Fin n → Γ, (μ w).toReal * bad r w := by
        have hmeas : ∑ w : Fin n → Γ, (μ w).toReal * bad r w =
            (μ.toOuterMeasure {w | r.eval w ≠ some (target b i) ∧ r.eval w ≠ none}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [bad]
        rw [hmeas]
        exact rule_nonsmoothable_fooled_prob_ge H i b hns
      exact mul_le_mul_of_nonneg_left hfool ENNReal.toReal_nonneg
    · simp only [hns, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by dsimp [bad]; positivity)
  have hcomb : ((D i).toOuterMeasure {r | IsRuleNonsmoothable C target L i b r}).toReal *
      (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ s := hlower.trans hupper
  have hpos : (0 : ℝ) < (Fintype.card Γ : ℝ) ^ q := by
    have : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb hpos.le
  have hcancel : (Fintype.card Γ : ℝ)⁻¹ ^ q * (Fintype.card Γ : ℝ) ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow]
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

/-- For any corruption set `Err ⊆ Fin n` with `|Err| ≤ r * n`, the probability that a random
query set contains a corrupted light coordinate is at most `r * q / δ`. -/
private theorem corrupted_light_prob_le
    (D : NonadaptiveRelaxedLocalDecoder n m Γ q) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (i : Fin m) (Err : Finset (Fin n)) (hErr : (Err.card : ℝ) ≤ r * (n : ℝ)) :
    ((D i).toOuterMeasure
      {rule | (rule.querySet ∩ lightCoords D δ i ∩ Err).Nonempty}).toReal ≤
        r * (q : ℝ) / δ := by
  classical
  have hset : ({rule : NonadaptiveRule n Γ (Option Γ) q |
      (rule.querySet ∩ lightCoords D δ i ∩ Err).Nonempty} : Set _) =
      ⋃ j ∈ lightCoords D δ i ∩ Err, {rule | j ∈ rule.querySet} := by
    ext rule
    simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, ⟨hjQ, hjL⟩, hjE⟩ ↦ ⟨j, ⟨hjL, hjE⟩, hjQ⟩,
      fun ⟨j, ⟨hjL, hjE⟩, hjQ⟩ ↦ ⟨j, ⟨hjQ, hjL⟩, hjE⟩⟩
  have hmarkov :
      ((D i).toOuterMeasure
        {rule | (rule.querySet ∩ lightCoords D δ i ∩ Err).Nonempty}).toReal ≤
      ∑ j ∈ lightCoords D δ i ∩ Err, queryProb D i j := by
    rw [hset]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le (D i)
      (lightCoords D δ i ∩ Err) (fun j ↦ {rule | j ∈ rule.querySet})
  have hlight_bound :
      ∑ j ∈ lightCoords D δ i ∩ Err, queryProb D i j ≤
      ((lightCoords D δ i ∩ Err).card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) :=
    (Finset.sum_le_sum fun j hj ↦
      (mem_lightCoords_iff D δ i j).mp (Finset.mem_inter.mp hj).1).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : ((lightCoords D δ i ∩ Err).card : ℝ) ≤ (Err.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hqdn : 0 ≤ (q : ℝ) / (δ * (n : ℝ)) := by positivity
  calc
    ((D i).toOuterMeasure
      {rule | (rule.querySet ∩ lightCoords D δ i ∩ Err).Nonempty}).toReal
        ≤ ((lightCoords D δ i ∩ Err).card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) :=
          hmarkov.trans hlight_bound
    _ ≤ (Err.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le hqdn
    _ ≤ (r * (n : ℝ)) * ((q : ℝ) / (δ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hErr hqdn
    _ ≤ r * (q : ℝ) / δ := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp only [Nat.cast_zero, mul_zero, zero_mul]
            positivity
          · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
            exact le_of_eq (by field_simp [hnR.ne', hδ.ne'])

/-! ### Exact nonadaptive RLDC-to-LDC and RLCC-to-LCC reductions -/

private theorem derivedRule_eval_clean
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    {L : Finset (Fin n)} {i : Fin m} {b : Fin k → Γ} {y : Fin n → Γ}
    {rule : NonadaptiveRule n Γ (Option Γ) q}
    (hclean : ∀ j ∈ rule.querySet ∩ L, y j = C b j)
    (hcomp : rule.eval (C b) = some (target b i)) (u : Γ) :
    (¬ IsRuleNonsmoothable C target L i b rule → (derivedRule L rule u).eval y = target b i) ∧
    (IsRuleNonsmoothable C target L i b rule → (derivedRule L rule u).eval y = u) := by
  classical
  constructor
  · intro hnotns
    have hgood : IsGoodLightPattern L rule (fun j _ ↦ y j) (target b i) := by
      refine ⟨⟨fun j ↦ C b j.val, fun j hj ↦ (hclean j hj).symm, hcomp⟩, ?_⟩
      intro z hz
      cases htab : rule.table z with
      | none => exact Or.inr rfl
      | some σ =>
        by_cases hσ : σ = target b i
        · exact Or.inl (by rw [hσ])
        · exfalso
          apply hnotns
          refine ⟨z, fun j hjL ↦ ?_, σ, hσ, htab⟩
          have hjinter : j.val ∈ rule.querySet ∩ L := Finset.mem_inter.mpr ⟨j.property, hjL⟩
          exact (hz j.val hjinter).trans (hclean j.val hjinter)
    exact derivedRule_eval_of_isGoodLightPattern hgood u
  · intro hns
    have hnotgood : ¬ ∃ σ : Γ, IsGoodLightPattern L rule (fun j _ ↦ y j) σ := by
      rintro ⟨σ, hgood⟩
      rcases hns with ⟨z', hz', τ, hτne, htab'⟩
      have h1 := hgood.2 (fun j ↦ C b j.val) (fun j hj ↦ (hclean j hj).symm)
      have h2 := hgood.2 z' fun j hj ↦ (hz' ⟨j, (Finset.mem_inter.mp hj).1⟩
        (Finset.mem_inter.mp hj).2).trans (hclean j hj).symm
      rw [show rule.table (fun j ↦ C b j.val) = some (target b i) from hcomp] at h1
      rw [htab'] at h2
      have hσ1 : target b i = σ := by
        rcases h1 with h | h
        · exact Option.some.inj h
        · cases h
      have hσ2 : τ = σ := by
        rcases h2 with h | h
        · exact Option.some.inj h
        · cases h
      exact hτne (hσ2.trans hσ1.symm)
    exact derivedRule_eval_of_not_exists_isGoodLightPattern hnotgood u

/-- **Master nonadaptive RLDC/RLCC-to-LDC/LCC reduction**: every two-condition nonadaptive
`(q, δ, 1 - ε, s)` relaxed target decoder yields a nonadaptive
`(q, r, ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)` local target decoder for every decoding
radius `r ≥ 0`. -/
theorem nonadaptive_relaxed_to_local_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ ε s r : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ (1 - ε) s D)
    (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∃ D' : NonadaptiveLocalDecoder n m Γ q,
      IsNonadaptiveLocalTargetDecoder C target r
        (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) +
          r * (q : ℝ) / δ) D' := by
  classical
  let D' : NonadaptiveLocalDecoder n m Γ q := fun i ↦
    (D i).bind fun rule ↦
      (Cslib.Probability.PMF.uniformOfFintype Γ).map (derivedRule (lightCoords D δ i) rule)
  refine ⟨D', isNonadaptiveLocalTargetDecoder_iff.mpr fun b i y hy ↦ ?_⟩
  set L := lightCoords D δ i
  let Err : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ y j ≠ C b j
  have hErr : (Err.card : ℝ) ≤ r * (n : ℝ) := hy
  have h1sub_nn : 0 ≤ 1 - 1 / (Fintype.card Γ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h1
  have hexpand :
      ((evalNonadaptiveLocalDecoder D' y i).toOuterMeasure {σ | σ ≠ target b i}).toReal =
      ∑ rule : NonadaptiveRule n Γ (Option Γ) q, ((D i) rule).toReal *
        (((Cslib.Probability.PMF.uniformOfFintype Γ).map
          fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal := by
    have hmap : evalNonadaptiveLocalDecoder D' y i =
        (D i).bind fun rule ↦
          (Cslib.Probability.PMF.uniformOfFintype Γ).map fun u ↦ (derivedRule L rule u).eval y := by
      simp only [evalNonadaptiveLocalDecoder_eq_map, D', PMF.map_bind, PMF.map_comp,
        Function.comp_def, L]
    rw [hmap, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun rule _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [hexpand]
  have hpoint (rule : NonadaptiveRule n Γ (Option Γ) q) :
      (((Cslib.Probability.PMF.uniformOfFintype Γ).map
        fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤
      (1 - 1 / (Fintype.card Γ : ℝ)) *
        (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) +
      (if (rule.querySet ∩ L ∩ Err).Nonempty then (1 : ℝ) else 0) +
      (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0) := by
    by_cases hfail : (rule.querySet ∩ L ∩ Err).Nonempty ∨ rule.eval (C b) ≠ some (target b i)
    · have hle1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
        ((Cslib.Probability.PMF.uniformOfFintype Γ).map fun u ↦ (derivedRule L rule u).eval y)
        {σ | σ ≠ target b i}
      have hge1 : (1 : ℝ) ≤
          (if (rule.querySet ∩ L ∩ Err).Nonempty then (1 : ℝ) else 0) +
          (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0) := by
        rcases hfail with hcor | hbadc
        · rw [ite_eq_left hcor]
          linarith [show (0 : ℝ) ≤ if rule.eval (C b) ≠ some (target b i) then 1 else 0 by
            positivity]
        · rw [ite_eq_left hbadc]
          linarith [show (0 : ℝ) ≤ if (rule.querySet ∩ L ∩ Err).Nonempty then 1 else 0 by
            positivity]
      have hnn1 : 0 ≤ (1 - 1 / (Fintype.card Γ : ℝ)) *
          (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) := by positivity
      linarith
    · rw [not_or, not_ne_iff] at hfail
      rcases hfail with ⟨hnotcor, hcomp⟩
      simp only [hnotcor, hcomp, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
      have hclean : ∀ j ∈ rule.querySet ∩ L, y j = C b j := by
        intro j hj
        by_contra hne
        exact hnotcor ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩⟩
      by_cases hns : IsRuleNonsmoothable C target L i b rule
      · simp only [hns, ↓reduceIte, mul_one]
        have heq : (Cslib.Probability.PMF.uniformOfFintype Γ).map
            (fun u ↦ (derivedRule L rule u).eval y) =
            Cslib.Probability.PMF.uniformOfFintype Γ := by
          have hfun : (fun u ↦ (derivedRule L rule u).eval y) = id :=
            funext fun u ↦ (derivedRule_eval_clean hclean hcomp u).2 hns
          rw [hfun, PMF.map_id]
        rw [heq, toOuterMeasure_ne_toReal_eq_one_sub,
          Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, one_div]
      · simp only [hns, ↓reduceIte, mul_zero]
        have heq : (Cslib.Probability.PMF.uniformOfFintype Γ).map
            (fun u ↦ (derivedRule L rule u).eval y) = PMF.pure (target b i) := by
          have hfun : (fun u ↦ (derivedRule L rule u).eval y) = Function.const Γ (target b i) :=
            funext fun u ↦ (derivedRule_eval_clean hclean hcomp u).1 hns
          rw [hfun, PMF.map_const]
        rw [heq, toOuterMeasure_ne_toReal_eq_one_sub, PMF.pure_apply_self, ENNReal.toReal_one,
          sub_self]
  have hsum_le :
      ∑ rule : NonadaptiveRule n Γ (Option Γ) q, ((D i) rule).toReal *
        (((Cslib.Probability.PMF.uniformOfFintype Γ).map
          fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤
      (1 - 1 / (Fintype.card Γ : ℝ)) *
        ((D i).toOuterMeasure {rule | IsRuleNonsmoothable C target L i b rule}).toReal +
      ((D i).toOuterMeasure {rule | (rule.querySet ∩ L ∩ Err).Nonempty}).toReal +
      ((D i).toOuterMeasure {rule | rule.eval (C b) ≠ some (target b i)}).toReal := by
    refine (Finset.sum_le_sum fun rule _ ↦
      mul_le_mul_of_nonneg_left (hpoint rule) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun rule _ ↦ by ring
  have hns_le := rule_nonsmoothable_mass_le hD hδ i b
  have hcor_le := corrupted_light_prob_le D hδ hr i Err hErr
  have hcomp_le :
      ((D i).toOuterMeasure {rule | rule.eval (C b) ≠ some (target b i)}).toReal ≤ ε := by
    have hpre : ({rule : NonadaptiveRule n Γ (Option Γ) q | rule.eval (C b) ≠ some (target b i)} :
        Set _) =
        (fun rule : NonadaptiveRule n Γ (Option Γ) q ↦ rule.eval (C b)) ⁻¹'
          {o | o ≠ some (target b i)} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, ← evalNonadaptiveRelaxedDecoder_eq_map,
      toOuterMeasure_ne_toReal_eq_one_sub]
    have h1 := hD.completeness b i
    linarith
  have hmul_ns := mul_le_mul_of_nonneg_left hns_le h1sub_nn
  linarith

/-- Nonadaptive RLDC-to-LDC reduction: every two-condition nonadaptive `(q, δ, 1 - ε, s)`-RLDC over
any finite nonempty alphabet `Γ` is a nonadaptive
`(q, r, ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`-LDC for every `r ≥ 0`. -/
theorem rldc_to_ldc_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ ε s r : ℝ}
    (hC : IsNonadaptiveRLDC C q δ (1 - ε) s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLDC C q r
      (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp hC
  isNonadaptiveLDC_iff.mpr (nonadaptive_relaxed_to_local_imperfect hD hδ hr)

/-- Nonadaptive RLCC-to-LCC reduction: every two-condition nonadaptive `(q, δ, 1 - ε, s)`-RLCC over
any finite nonempty alphabet `Γ` is a nonadaptive
`(q, r, ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`-LCC for every `r ≥ 0`. -/
theorem rlcc_to_lcc_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ ε s r : ℝ}
    (hC : IsNonadaptiveRLCC C q δ (1 - ε) s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLCC C q r
      (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) :=
  let ⟨hinj, _, hD⟩ := isNonadaptiveRLCC_iff.mp hC
  isNonadaptiveLCC_iff.mpr ⟨hinj, nonadaptive_relaxed_to_local_imperfect hD hδ hr⟩

/-! ### Unanimous soundness amplification for perfect-completeness relaxed decoders -/

/-- Unanimous agreement combiner for `t` independent relaxed decoder outputs: outputs `some σ`
iff all `t` invocations output `some σ`, else `none`. -/
private def unanimousVote [DecidableEq Γ] {t : ℕ} (ht : 0 < t) (outs : Fin t → Option Γ) :
    Option Γ :=
  if ∀ ℓ : Fin t, outs ℓ = outs ⟨0, ht⟩ then outs ⟨0, ht⟩ else none

/-- Unanimous `t`-fold repetition amplifies perfect-completeness nonadaptive relaxed soundness
from `s` to `s ^ t`. -/
theorem nonadaptive_relaxed_target_amplification [Finite Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ D' : NonadaptiveRelaxedLocalDecoder n m Γ (t * q),
      IsNonadaptiveRelaxedTargetDecoder C target δ 1 (s ^ t) D' := by
  classical
  let := Fintype.ofFinite Γ
  have ht0 : 0 < t := ht
  let D' : NonadaptiveRelaxedLocalDecoder n m Γ (t * q) := fun i ↦
    (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).map fun rs ↦
      (NonadaptiveRule.tuple rs).map (unanimousVote ht0)
  refine ⟨D', ?_, ?_⟩
  · intro b i
    have hconst : ∀ rs ∈ (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).support,
        ((NonadaptiveRule.tuple rs).map (unanimousVote ht0)).eval (C b) =
          some (target b i) := fun rs hrs ↦ by
      have hall : ∀ ℓ : Fin t, (rs ℓ).eval (C b) = some (target b i) := fun ℓ ↦
        eval_eq_some_of_perfect_completeness hD
          ((Cslib.Probability.PMF.mem_support_pi_iff _ rs).mp hrs ℓ) b
      simp [NonadaptiveRule.eval_map, NonadaptiveRule.eval_tuple, unanimousVote, hall]
    have hmap : evalNonadaptiveRelaxedDecoder D' (C b) i = PMF.pure (some (target b i)) := by
      rw [evalNonadaptiveRelaxedDecoder_eq_map]
      dsimp only [D']
      rw [PMF.map_comp]
      exact Cslib.Probability.PMF.map_eq_pure_iff.mpr hconst
    simp [hmap]
  · intro b i y hy
    let Bad : Set (NonadaptiveRule n Γ (Option Γ) q) :=
      {r | r.eval y ≠ some (target b i) ∧ r.eval y ≠ none}
    have hbad_le : ((D i).toOuterMeasure Bad).toReal ≤ s := by
      have hpre : Bad = (fun r : NonadaptiveRule n Γ (Option Γ) q ↦ r.eval y) ⁻¹'
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, ← evalNonadaptiveRelaxedDecoder_eq_map]
      exact hD.soundness b i y hy
    have hsub :
        (evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} ≤
        (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure
          {rs | ∀ ℓ, rs ℓ ∈ Bad} := by
      simp only [evalNonadaptiveRelaxedDecoder_eq_map, D', PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      refine (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure.mono ?_
      intro rs hrs
      simp only [Set.mem_preimage, Function.comp_def, NonadaptiveRule.eval_map,
        NonadaptiveRule.eval_tuple, Set.mem_ofPred_eq, unanimousVote] at hrs
      by_cases hall : ∀ ℓ : Fin t, (rs ℓ).eval y = (rs ⟨0, ht0⟩).eval y
      · simp only [hall, implies_true, ↓reduceIte] at hrs
        intro ℓ
        simpa only [Bad, Set.mem_ofPred_eq, hall ℓ] using hrs
      · simp only [hall, ↓reduceIte] at hrs
        exact absurd rfl hrs.2
    calc
      ((evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal
          ≤ ((Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure
              {rs | ∀ ℓ, rs ℓ ∈ Bad}).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
      _ = ∏ _ℓ : Fin t, ((D i).toOuterMeasure Bad).toReal := by
            rw [Cslib.Probability.PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod]
      _ ≤ ∏ _ℓ : Fin t, s :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun _ _ ↦ hbad_le
      _ = s ^ t := by simp

/-- Soundness amplification for two-condition perfect-completeness nonadaptive RLDCs. -/
theorem nonadaptive_rldc_amplification [Finite Γ] [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {δ s : ℝ} (hC : IsNonadaptiveRLDC C q δ 1 s) {t : ℕ} (ht : 1 ≤ t) :
    IsNonadaptiveRLDC C (t * q) δ 1 (s ^ t) :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp hC
  isNonadaptiveRLDC_iff.mpr (nonadaptive_relaxed_target_amplification hD ht)

/-- Soundness amplification for two-condition perfect-completeness nonadaptive RLCCs. -/
theorem nonadaptive_rlcc_amplification [Finite Γ] [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {δ s : ℝ} (hC : IsNonadaptiveRLCC C q δ 1 s) {t : ℕ} (ht : 1 ≤ t) :
    IsNonadaptiveRLCC C (t * q) δ 1 (s ^ t) :=
  let ⟨hinj, _, hD⟩ := isNonadaptiveRLCC_iff.mp hC
  isNonadaptiveRLCC_iff.mpr ⟨hinj, nonadaptive_relaxed_target_amplification hD ht⟩

end LocalCodes

end Cslib.Code
