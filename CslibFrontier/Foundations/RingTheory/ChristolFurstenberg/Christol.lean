/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries

import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FractionBridge
import Mathlib.FieldTheory.Finite.Basic

/-!
# Christol–Kamae–Mendès France–Rauzy Four-Way Algebraicity Theorem

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of base-`q`
least-significant-digit expansions (`natDigitsLSD`), deterministic finite automata with output
(`FiniteLSDAutomaton`), inseparable-safe Ore `q`-linearized leading-coefficient normalization via
Cartier section descent (`isOreAlgebraicSeries_exists_coeff_zero_ne_zero`), the fraction-field
bridge `polyFracToSeriesFrac`, and the complete four-way equivalence of G. Christol (1979) and
G. Christol, T. Kamae, M. Mendès France, and G. Rauzy (1980) over every finite field `F`
(`christol_four_way_algebraic_iff`).

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.natDigitsLSD`: Least-significant-first base-`q` digits.
* `Cslib.RingTheory.ChristolAutomaticSeries.NatDigitsLSDSpec`: Bundled recurrence and base-`q`
  evaluation specification for `natDigitsLSD`.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton`: Deterministic finite automaton
  with output (DFAO) reading base-`q` digits least-significant first with trailing-zero invariance.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits`: DFAO output on digits.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalNat`: DFAO output on `n : ℕ`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsQAutomatic`: `q`-automaticity of a sequence.
* `Cslib.RingTheory.ChristolAutomaticSeries.ChristolEquiv`: Bundled four-way equivalence between
  algebraicity, Ore `q`-linearized relations, finite `q`-kernels, and `q`-automaticity.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.natDigitsLSD_spec`: Recurrence and base-`q` evaluation
  identity for `natDigitsLSD`.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits_append_zeros`:
  Trailing-zero padding invariance of `FiniteLSDAutomaton.evalDigits` (choice-free).
* `Cslib.RingTheory.ChristolAutomaticSeries.isOreAlgebraicSeries_exists_coeff_zero_ne_zero`:
  Inseparable-safe Ore normalization `c 0 ≠ 0` by Cartier section descent.
* `Cslib.RingTheory.ChristolAutomaticSeries.christol_four_way_algebraic_iff`: Christol–Kamae–
  Mendès France–Rauzy four-way equivalence over every finite field.

## Implementation notes

* `natDigitsLSD` is defined by fuel-bounded `Nat.rec` rather than well-founded recursion so that
  concrete inputs reduce directly by `rfl` / `decide` without unfolding `WellFounded.fix`.
* The fraction-field bridge (`FractionBridge`) is imported privately so that `Christol` exposes no
  localization imports in its public signature.

## References

* G. Christol, *Ensembles presque périodiques $k$-reconnaissables*,
  *Theoret. Comput. Sci.* **9**(1) (1979), 141–145 (prime-field $\mathbb{F}_p$ case).
* G. Christol, T. Kamae, M. Mendès France, and G. Rauzy,
  *Suites algébriques, automates et substitutions*, *Bull. Soc. Math. France* **108** (1980),
  401–419 (general finite fields $\mathbb{F}_q$, $q$-kernels, and substitutions).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators

universe u v

/-! ### Base-`q` LSD digits and finite automata -/

section DigitsAndAutomata

/-- Canonical least-significant-first base-`q` digit list of `n : ℕ` (`q ≥ 2`, `[]` for `n = 0`). -/
@[expose] def natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : List (Fin q) :=
  Nat.rec (motive := fun _ => ℕ → List (Fin q))
    (fun _ => [])
    (fun _ ih m =>
      match m with
      | 0 => []
      | k + 1 =>
        ⟨(k + 1) % q, Nat.mod_lt (k + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          ih ((k + 1) / q))
    n n

private def natDigitsLSDFuel (q : ℕ) (hq : 2 ≤ q) : ℕ → ℕ → List (Fin q) :=
  Nat.rec (motive := fun _ => ℕ → List (Fin q))
    (fun _ => [])
    (fun _ ih m =>
      match m with
      | 0 => []
      | k + 1 =>
        ⟨(k + 1) % q, Nat.mod_lt (k + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          ih ((k + 1) / q))

private theorem natDigitsLSDFuel_indep (q : ℕ) (hq : 2 ≤ q) :
    ∀ fuel1 fuel2 m : ℕ, m ≤ fuel1 → m ≤ fuel2 →
      natDigitsLSDFuel q hq fuel1 m = natDigitsLSDFuel q hq fuel2 m := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 m hm1 _
    have hm0 : m = 0 := by omega
    subst hm0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    intro fuel2 m hm1 hm2
    cases m with
    | zero =>
      cases fuel2 <;> rfl
    | succ k =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        have hlt : (k + 1) / q < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
        change _ :: _ = _ :: _
        congr 1
        exact ih f2 ((k + 1) / q) (by omega) (by omega)

private def evalDigitsBase (q : ℕ) : List (Fin q) → ℕ
  | [] => 0
  | d :: ds => d.val + q * evalDigitsBase q ds

private theorem sum_digits_eq_evalDigitsBase (q : ℕ) (ds : List (Fin q)) :
    ∑ i : Fin ds.length, (ds[i.val]).val * q ^ i.val = evalDigitsBase q ds := by
  induction ds with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, evalDigitsBase]
  | cons d ds ih =>
    change ∑ i : Fin (ds.length + 1), ((d :: ds)[i.val]).val * q ^ i.val =
      evalDigitsBase q (d :: ds)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, evalDigitsBase]
    have hmul :
        ∑ j : Fin ds.length, (ds[j.val]).val * q ^ (j.val + 1) =
          q * ∑ j : Fin ds.length, (ds[j.val]).val * q ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hmul, ih]

/-- Bundled recurrence and positional-evaluation specification for `natDigitsLSD`. -/
structure NatDigitsLSDSpec (q : ℕ) (hq : 2 ≤ q) : Prop where
  /-- Zero has the empty digit list. -/
  zero : natDigitsLSD q hq 0 = []
  /-- Positive inputs emit the least-significant digit `n % q` followed by `n / q`. -/
  of_pos : ∀ n : ℕ, 1 ≤ n →
    natDigitsLSD q hq n =
      ⟨n % q, Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
        natDigitsLSD q hq (n / q)
  /-- Positional base-`q` evaluation recovers `n`. -/
  eval_eq : ∀ n : ℕ,
    ∑ i : Fin (natDigitsLSD q hq n).length, ((natDigitsLSD q hq n)[i.val]).val * q ^ i.val = n

/-- Exact recurrence and base-`q` evaluation law pinning `natDigitsLSD`. -/
theorem natDigitsLSD_spec (q : ℕ) (hq : 2 ≤ q) : NatDigitsLSDSpec q hq := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      natDigitsLSD q hq n =
        ⟨n % q, Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          natDigitsLSD q hq (n / q) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have hlt : (m + 1) / q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      change _ :: _ = _ :: _
      congr 1
      exact natDigitsLSDFuel_indep q hq m ((m + 1) / q) ((m + 1) / q) (by omega) (le_refl _)
  refine ⟨rfl, hrec, fun n => ?_⟩
  rw [sum_digits_eq_evalDigitsBase]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [hrec (m + 1) (Nat.succ_pos m)]
      dsimp only [evalDigitsBase]
      have hdiv_lt : (m + 1) / q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      rw [ih ((m + 1) / q) hdiv_lt, add_comm, Nat.div_add_mod]

/-- Deterministic finite automaton with output (DFAO) reading base-`q` digits least-significant
first, with trailing-zero output invariance `zero_out` so arbitrary zero-padding of base-`q`
expansions produces the identical output value. -/
structure FiniteLSDAutomaton (q : ℕ) (hq : 2 ≤ q) (α : Type u) (S : Type v) where
  /-- Initial state. -/
  start : S
  /-- Transition function consuming one base-`q` digit. -/
  step : S → Fin q → S
  /-- Output value attached to each state. -/
  out : S → α
  /-- Trailing-zero output invariance ensuring padding-independent base-`q` evaluation. -/
  zero_out : ∀ s : S, out (step s ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩) = out s

/-- Output of an LSD `q`-DFAO on an arbitrary base-`q` digit stream `ds`. -/
@[expose] def FiniteLSDAutomaton.evalDigits {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (ds : List (Fin q)) : α :=
  A.out (ds.foldl A.step A.start)

/-- Output of an LSD `q`-DFAO on `n : ℕ`, invariant under appending any number of trailing `0`s. -/
@[expose] def FiniteLSDAutomaton.evalNat {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (n : ℕ) : α :=
  A.evalDigits (natDigitsLSD q hq n)

/-- Trailing-zero padding invariance: appending `t` zero digits never alters `evalDigits`. -/
theorem FiniteLSDAutomaton.evalDigits_append_zeros {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (ds : List (Fin q)) (t : ℕ) :
    A.evalDigits (ds ++ List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩) =
      A.evalDigits ds := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    dsimp only [FiniteLSDAutomaton.evalDigits] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, A.zero_out]
    exact ih

/-- A sequence `a : ℕ → α` is `q`-automatic (`q ≥ 2`) if some finite-state LSD `q`-DFAO computes
`a n` for every `n : ℕ`. -/
@[expose] def IsQAutomatic (q : ℕ) (hq : 2 ≤ q) {α : Type u} (a : ℕ → α) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (A : FiniteLSDAutomaton q hq α S),
    ∀ n : ℕ, A.evalNat n = a n

/-- Induction principle for verifying a base-`2` LSD automaton against a state-indexed
specification `spec : S → ℕ → α`. -/
theorem foldl_natDigitsLSD_two_eq {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton 2 (le_refl 2) α S) (spec : S → ℕ → α)
    (h0 : ∀ s : S, A.out s = spec s 0)
    (hstep : ∀ (m : ℕ) (s : S),
      (1 ≤ m → spec (A.step s ⟨0, by omega⟩) m = spec s (2 * m)) ∧
      spec (A.step s ⟨1, by omega⟩) m = spec s (2 * m + 1)) :
    ∀ (n : ℕ) (s : S), A.out ((natDigitsLSD 2 (le_refl 2) n).foldl A.step s) = spec s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s
    cases n with
    | zero =>
      rw [(natDigitsLSD_spec 2 (le_refl 2)).zero, List.foldl_nil]
      exact h0 s
    | succ m =>
      rw [(natDigitsLSD_spec 2 (le_refl 2)).of_pos (m + 1) (Nat.succ_pos m), List.foldl_cons]
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      rw [ih ((m + 1) / 2) hdiv_lt]
      have hmod_cases : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hmod_cases with hm0 | hm1
      · have hd : (⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext hm0
        have hm_pos : 1 ≤ (m + 1) / 2 := by omega
        have h2m : 2 * ((m + 1) / 2) = m + 1 := by omega
        rw [hd, (hstep ((m + 1) / 2) s).left hm_pos, h2m]
      · have hd : (⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext hm1
        have h2m : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
        rw [hd, (hstep ((m + 1) / 2) s).right, h2m]

private theorem evalDigitsBase_natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    evalDigitsBase q (natDigitsLSD q hq n) = n := by
  rw [← sum_digits_eq_evalDigitsBase]
  exact (natDigitsLSD_spec q hq).eval_eq n

private def natDigitsFixed (q : ℕ) (hq : 2 ≤ q) : ℕ → ℕ → List (Fin q)
  | 0, _ => []
  | k + 1, r =>
    ⟨r % q, Nat.mod_lt r (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
      natDigitsFixed q hq k (r / q)

private theorem natDigitsFixed_eq_append_zeros (q : ℕ) (hq : 2 ≤ q) (k r : ℕ) (hr : r < q ^ k) :
    ∃ t : ℕ,
      natDigitsFixed q hq k r =
        natDigitsLSD q hq r ++ List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by
      simp only [pow_zero] at hr
      omega
    subst hr0
    refine ⟨0, ?_⟩
    rw [(natDigitsLSD_spec q hq).zero]
    rfl
  | succ k ih =>
    have hq_pos : 0 < q := by omega
    have hr_div : r / q < q ^ k := by
      rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]
      exact hr
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨t, ht⟩ := ih 0 (pow_pos hq_pos k)
      refine ⟨t + 1, ?_⟩
      dsimp only [natDigitsFixed]
      rw [Nat.zero_div, ht, (natDigitsLSD_spec q hq).zero, List.nil_append, List.nil_append]
      have h0mod : (⟨0 % q, Nat.mod_lt 0 (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ : Fin q) =
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := Fin.ext (Nat.zero_mod q)
      rw [h0mod, List.replicate_succ]
    · obtain ⟨t, ht⟩ := ih (r / q) hr_div
      refine ⟨t, ?_⟩
      dsimp only [natDigitsFixed]
      rw [(natDigitsLSD_spec q hq).of_pos r (by omega), List.cons_append, ht]

private theorem natDigitsFixed_append_natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (k r n : ℕ)
    (hr : r < q ^ k) :
    ∃ t : ℕ,
      natDigitsFixed q hq k r ++ natDigitsLSD q hq n =
        natDigitsLSD q hq (q ^ k * n + r) ++
          List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := by
  by_cases hn : n = 0
  · subst hn
    rw [(natDigitsLSD_spec q hq).zero, List.append_nil, mul_zero, zero_add]
    exact natDigitsFixed_eq_append_zeros q hq k r hr
  · refine ⟨0, ?_⟩
    rw [List.replicate_zero, List.append_nil]
    have hq_pos : 0 < q := by omega
    induction k generalizing r with
    | zero =>
      have hr0 : r = 0 := by
        simp only [pow_zero] at hr
        omega
      subst hr0
      simp only [natDigitsFixed, List.nil_append, pow_zero, one_mul, add_zero]
    | succ k ih =>
      have hr_div : r / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]
        exact hr
      have hpos : 1 ≤ q ^ (k + 1) * n + r := by
        have h1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq_pos
        have h2 : 1 ≤ n := by omega
        nlinarith
      have hmod : (q ^ (k + 1) * n + r) % q = r % q := by
        rw [pow_succ', mul_assoc, Nat.mul_add_mod]
      have hdiv : (q ^ (k + 1) * n + r) / q = q ^ k * n + r / q := by
        rw [pow_succ', mul_assoc, Nat.mul_add_div hq_pos]
      dsimp only [natDigitsFixed]
      rw [(natDigitsLSD_spec q hq).of_pos _ hpos, List.cons_append, ih (r / q) hr_div, hdiv]
      congr 1
      exact Fin.ext hmod.symm

private theorem exists_finset_cartier_closed_of_seriesQKernel_finite {R : Type u}
    {q : ℕ} (hq : 2 ≤ q) {f : FormalSeries R} (hfin : (seriesQKernel q f).Finite) :
    ∃ S : Finset (FormalSeries R),
      f ∈ S ∧ ∀ g ∈ S, ∀ r < q, cartierOp q r g ∈ S := by
  have hq_pos : 0 < q := by omega
  let K0 : Set (FormalSeries R) := {g | g.coeff ∈ seriesQKernel q f}
  have hK0_fin : K0.Finite :=
    hfin.preimage (Set.injOn_of_injective (fun _ _ h => FormalSeries.ext h))
  refine ⟨hK0_fin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    have h01 : 0 < q ^ 0 := by
      rw [pow_zero]
      exact Nat.zero_lt_one
    refine ⟨0, 0, h01, ?_⟩
    ext n
    simp only [pow_zero, one_mul, add_zero]
  · intro g hg r hr
    rw [Set.Finite.mem_toFinset] at hg ⊢
    rcases hg with ⟨k, r0, hr0, hg_eq⟩
    refine ⟨k + 1, q ^ k * r + r0, ?_, ?_⟩
    · have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
      rw [pow_succ]
      nlinarith
    · ext n
      have h1 := congrFun hg_eq (q * n + r)
      change g.coeff (q * n + r) = _
      rw [h1]
      congr 1
      ring

private theorem seriesQKernel_finite_iff_isQAutomatic {R : Type u} (q : ℕ) (hq : 2 ≤ q)
    (f : FormalSeries R) :
    (seriesQKernel q f).Finite ↔ IsQAutomatic q hq f.coeff := by
  constructor
  -- Forward: turn the finite Cartier-closed kernel set into the states of an LSD `q`-DFAO.
  · intro hfin
    obtain ⟨S, hfS, hS_closed⟩ := exists_finset_cartier_closed_of_seriesQKernel_finite hq hfin
    let s : ℕ := S.card
    let e : {g // g ∈ S} ≃ Fin s := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let A : FiniteLSDAutomaton q hq R (Fin s) :=
      { start := e ⟨f, hfS⟩
        step := fun i d => e ⟨cartierOp q d.val (e.symm i).val,
          hS_closed (e.symm i).val (e.symm i).property d.val d.isLt⟩
        out := fun i => (e.symm i).val.coeff 0
        zero_out := fun i => by
          simp only [Equiv.symm_apply_apply, cartierOp, mul_zero, add_zero] }
    have hfold : ∀ (ds : List (Fin q)) (st : {g // g ∈ S}),
        (e.symm (ds.foldl A.step (e st))).val =
          cartierIter q ds.length (evalDigitsBase q ds) st.val := by
      intro ds
      induction ds with
      | nil =>
        intro st
        ext n
        change (e.symm (e st)).val.coeff n = st.val.coeff (q ^ 0 * n + 0)
        rw [Equiv.symm_apply_apply, pow_zero, one_mul, add_zero]
      | cons d ds ih =>
        intro st
        have hstep : A.step (e st) d =
            e ⟨cartierOp q d.val st.val, hS_closed st.val st.property d.val d.isLt⟩ := by
          dsimp only [A]
          simp only [Equiv.symm_apply_apply]
        rw [List.foldl_cons, hstep, ih ⟨cartierOp q d.val st.val, _⟩]
        ext n
        simp only [cartierIter, cartierOp, List.length_cons, evalDigitsBase]
        congr 1
        ring
    refine ⟨Fin s, inferInstance, A, fun n => ?_⟩
    dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits, A]
    have h0 := congrArg (fun g : FormalSeries R => g.coeff 0) (hfold (natDigitsLSD q hq n) ⟨f, hfS⟩)
    rw [h0]
    simp only [cartierIter, mul_zero, zero_add, evalDigitsBase_natDigitsLSD]
  -- Converse: every `q`-kernel sequence is realized by restarting the DFAO from a reachable state.
  · rintro ⟨S, hFinS, A, hA⟩
    let phi : S → (ℕ → R) := fun s n => A.out ((natDigitsLSD q hq n).foldl A.step s)
    have hsub : seriesQKernel q f ⊆ Set.range phi := by
      rintro g ⟨k, r, hr, rfl⟩
      refine ⟨(natDigitsFixed q hq k r).foldl A.step A.start, ?_⟩
      ext n
      dsimp only [phi]
      obtain ⟨t, ht⟩ := natDigitsFixed_append_natDigitsLSD q hq k r n hr
      have heval := congrArg A.evalDigits ht
      rw [A.evalDigits_append_zeros] at heval
      rw [← hA (q ^ k * n + r)]
      change A.out ((natDigitsLSD q hq n).foldl A.step
        ((natDigitsFixed q hq k r).foldl A.step A.start)) =
          A.evalDigits (natDigitsLSD q hq (q ^ k * n + r))
      rw [← List.foldl_append]
      exact heval
    exact (Set.finite_range phi).subset hsub

end DigitsAndAutomata

/-! ### Cartier polynomial descent and Ore normalization -/

section OreCartierDescent

variable {R : Type u} [CommRing R]

private noncomputable def cartierPoly (q r : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.monomial n (p.coeff (q * n + r))

private theorem coeff_cartierPoly {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (p : Polynomial R) (n : ℕ) :
    (cartierPoly q r p).coeff n = p.coeff (q * n + r) := by
  dsimp only [cartierPoly]
  rw [coeff_sum_range_monomial]
  by_cases hn : n < p.natDegree + 1
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by nlinarith)).symm

private theorem polyToSeries_cartierPoly {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (p : Polynomial R) :
    polyToSeries (cartierPoly q r p) = cartierOp q r (polyToSeries p) := by
  ext n
  dsimp only [cartierOp]
  rw [(polyToSeries_spec (R := R)).coeff, (polyToSeries_spec (R := R)).coeff]
  exact coeff_cartierPoly hq r p n

private theorem natDegree_cartierPoly_le {q : ℕ} (hq : 1 ≤ q) (r B : ℕ)
    (p : Polynomial R) (hp : p.natDegree ≤ q * B) :
    (cartierPoly q r p).natDegree ≤ B := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_cartierPoly hq]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by nlinarith)

private theorem exists_cartierPoly_ne_zero {q : ℕ} (hq : 1 ≤ q)
    {p : Polynomial R} (hp : p ≠ 0) :
    ∃ r < q, cartierPoly q r p ≠ 0 := by
  have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  refine ⟨p.natDegree % q, Nat.mod_lt p.natDegree (by omega), fun hzero => hlead ?_⟩
  have h := congrArg (fun f => f.coeff (p.natDegree / q)) hzero
  rw [coeff_cartierPoly hq, Polynomial.coeff_zero, Nat.div_add_mod] at h
  exact h

variable {F : Type u} [Field F] [Fintype F]

private theorem ore_coeff_zero_descent {f : FormalSeries F} :
    ∀ (k : ℕ) (m : ℕ) (c : Fin (m + 1) → Polynomial F) (i0 : Fin (m + 1)),
      i0.val = k → c i0 ≠ 0 → (∀ j : Fin (m + 1), j.val < k → c j = 0) →
      ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0 →
      ∃ (m' : ℕ) (c' : Fin (m' + 1) → Polynomial F),
        c' 0 ≠ 0 ∧ ∑ i : Fin (m' + 1), polyToSeries (c' i) * f ^ (Fintype.card F ^ i.val) = 0 := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hsemilin := (cartierOp_section_semilinear_and_iter (F := F)).semilinear
  intro k
  induction k with
  | zero =>
    intro m c i0 hi0 hci0 _ hsum
    have h0 : i0 = 0 := Fin.ext hi0
    rw [h0] at hci0
    exact ⟨m, c, hci0, hsum⟩
  | succ k ih =>
    intro m c i0 hi0 hci0 hlt hsum
    cases m with
    | zero =>
      have := i0.isLt
      omega
    | succ m' =>
      -- Pick a residue `r0 < q` keeping `cartierPoly q r0 (c i0) ≠ 0`, then apply `Λ_{q, r0}`.
      obtain ⟨r0, hr0, hcp_ne⟩ := exists_cartierPoly_ne_zero hq1 hci0
      let c' : Fin (m' + 1) → Polynomial F := fun j => cartierPoly q r0 (c j.succ)
      have hc0 : c 0 = 0 := hlt 0 (Nat.succ_pos k)
      have hsum' : ∑ j : Fin (m' + 1), polyToSeries (c' j) * f ^ (q ^ j.val) = 0 := by
        have happ : cartierOp q r0
            (∑ i : Fin (m' + 2), polyToSeries (c i) * f ^ (q ^ i.val)) = 0 := by
          rw [hsum, cartierOp_zero]
        rw [Fin.sum_univ_succ, hc0, map_zero, zero_mul, zero_add, cartierOp_sum] at happ
        rw [← happ]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : f ^ (q ^ j.succ.val) = (f ^ (q ^ j.val)) ^ q := by
          rw [Fin.val_succ, pow_succ, pow_mul]
        rw [hpow, mul_comm (polyToSeries (c j.succ)), hsemilin r0 hr0,
          ← polyToSeries_cartierPoly hq1 r0 (c j.succ), mul_comm]
      have hk_lt : k < m' + 1 := by
        have := i0.isLt
        omega
      let i0' : Fin (m' + 1) := ⟨k, hk_lt⟩
      have hi0'_succ : i0'.succ = i0 := Fin.ext (by simp only [Fin.val_succ, i0', hi0])
      have hci0' : c' i0' ≠ 0 := by
        dsimp only [c']
        rw [hi0'_succ]
        exact hcp_ne
      have hlt' : ∀ j : Fin (m' + 1), j.val < k → c' j = 0 := by
        intro j hj
        have hsucc : j.succ.val < k + 1 := by
          simp only [Fin.val_succ]
          omega
        have hzero : c j.succ = 0 := hlt j.succ hsucc
        dsimp only [c', cartierPoly]
        rw [hzero]
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp only [Polynomial.coeff_zero, Polynomial.monomial_zero_right]
      exact ih m' c' i0' rfl hci0' hlt' hsum'

/-- Ore leading-coefficient normalization (via Cartier section descent): every Ore `q`-linearized
series over a finite field `F` satisfies an Ore `q`-linearized relation with `c 0 ≠ 0` (handling
inseparable algebraic equations cleanly without field extensions or derivatives). -/
theorem isOreAlgebraicSeries_exists_coeff_zero_ne_zero
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) :
    ∃ (m : ℕ) (c : Fin (m + 1) → Polynomial F),
      c 0 ≠ 0 ∧ ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0 := by
  rcases hf with ⟨m, c, ⟨i, hi⟩, hsum⟩
  classical
  have hex : ∃ n : ℕ, ∃ h : n < m + 1, c ⟨n, h⟩ ≠ 0 := ⟨i.val, i.isLt, hi⟩
  obtain ⟨hk_lt, hck⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin (m + 1), j.val < Nat.find hex → c j = 0 := fun j hj =>
    of_not_not fun hne => Nat.find_min hex hj ⟨j.isLt, hne⟩
  exact ore_coeff_zero_descent (Nat.find hex) m c ⟨Nat.find hex, hk_lt⟩ rfl hck hmin hsum

end OreCartierDescent

/-! ### Christol–Kamae–Mendès France–Rauzy four-way theorem -/

section ChristolTheorem

open scoped ChristolSeriesFrac

variable {F : Type u} [Field F] [Fintype F]

private theorem isOreAlgebraicSeries_of_isAlgebraicSeries
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) : IsOreAlgebraicSeries f := by
  classical
  set q := Fintype.card F
  obtain ⟨M, hM_monic, hd_pos, hM_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hf
  let d := M.natDegree
  let L := FractionRing (FormalSeries F)
  let x : L := algebraMap (FormalSeries F) L f
  let t : Finset L := Finset.univ.image fun j : Fin d => x ^ j.val
  have ht_card : t.card ≤ d :=
    le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
  have hmem : ∀ i : Fin (d + 1),
      algebraMap (FormalSeries F) L (f ^ (q ^ i.val)) ∈
        Submodule.span (FractionRing (Polynomial F)) (t : Set L) := fun i => by
    rw [map_pow]
    have h1 := pow_mem_span_of_monic_aeval hM_monic hd_pos hM_aeval (q ^ i.val)
    have hsub : Set.range (fun j : Fin d => x ^ j.val) ⊆ (t : Set L) := by
      rintro _ ⟨j, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact Submodule.span_mono hsub h1
  obtain ⟨c, hc_ne, hsum⟩ := exists_poly_rel_of_mem_finset_span t ht_card
    (fun i : Fin (d + 1) => f ^ (q ^ i.val)) hmem
  exact ⟨d, c, hc_ne, hsum⟩

private theorem isAlgebraicSeries_of_isOreAlgebraicSeries
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) : IsAlgebraicSeries f := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases hf with ⟨m, c, ⟨i0, hi0⟩, hsum⟩
  let P : Polynomial (Polynomial F) :=
    ∑ i : Fin (m + 1), Polynomial.monomial (q ^ i.val) (c i)
  have hP_ne : P ≠ 0 := fun h0 => hi0 <| by
    have hcoeff := congrArg (fun g => g.coeff (q ^ i0.val)) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single i0] at hcoeff
    · simpa only [Polynomial.coeff_monomial_apply, ↓reduceIte] using hcoeff
    · intro i _ hne
      have hpow_ne : q ^ i.val ≠ q ^ i0.val := fun heq =>
        hne (Fin.ext (Nat.pow_right_injective hq heq))
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hpow_ne.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i0))
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [Polynomial.eval₂_finsetSum]
  calc ∑ i : Fin (m + 1), Polynomial.eval₂ polyToSeries f (Polynomial.monomial (q ^ i.val) (c i))
      = ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (q ^ i.val) :=
        Finset.sum_congr rfl fun _ _ => Polynomial.eval₂_monomial polyToSeries f
    _ = 0 := hsum

private theorem seriesQKernel_finite_of_isOreAlgebraicSeries
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) :
    (seriesQKernel (Fintype.card F) f).Finite := by
  set q := Fintype.card F with hq_def
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  -- Normalize the Ore relation so the `i = 0` coefficient `c 0` is nonzero.
  obtain ⟨m, c, hc0, hsum⟩ := isOreAlgebraicSeries_exists_coeff_zero_ne_zero hf
  rw [← hq_def] at hsum
  let B : ℕ := Finset.univ.sup fun i : Fin (m + 1) => (c i).natDegree
  have hc_deg : ∀ i : Fin (m + 1), (c i).natDegree ≤ B := fun i =>
    Finset.le_sup (f := fun j : Fin (m + 1) => (c j).natDegree) (Finset.mem_univ i)
  let G : FormalSeries F := polyToSeries (c 0)
  have hG_ne : G ≠ 0 := fun h0 =>
    hc0 ((polyToSeries_spec (R := F)).injective (h0.trans (map_zero polyToSeries).symm))
  -- Define the bounded-degree Ore span `V` containing `f`.
  let V : Set (FormalSeries F) :=
    {u | ∃ a : Fin (m + 1) → Polynomial F,
      (∀ i : Fin (m + 1), (a i).natDegree ≤ B) ∧
      G * u = ∑ i : Fin (m + 1), polyToSeries (a i) * f ^ (q ^ i.val)}
  have hfV : f ∈ V := by
    let a : Fin (m + 1) → Polynomial F := fun i => if i = 0 then c 0 else 0
    refine ⟨a, fun i => ?_, ?_⟩
    · dsimp only [a]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact hc_deg 0
      · simp only [hi, ↓reduceIte, Polynomial.natDegree_zero, Nat.zero_le]
    · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp only [a, ↓reduceIte, Fin.val_zero, pow_zero, pow_one, G]
      · intro i _ hi
        simp only [a, hi, ↓reduceIte, map_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
  -- Show `V` is finite: `G * ·` is injective and degree-`≤ B` polynomials over `F` are finite.
  have hV_fin : V.Finite := by
    let PolyB := {p : Polynomial F // p.natDegree ≤ B}
    have hPolyB_fin : Finite PolyB := by
      refine Finite.of_injective (f := fun p : PolyB => fun j : Fin (B + 1) => p.val.coeff j.val) ?_
      intro p1 p2 heq
      apply Subtype.ext
      ext n
      by_cases hn : n < B + 1
      · exact congrFun heq ⟨n, hn⟩
      · have h1 : p1.val.natDegree < n := by
          have := p1.property
          omega
        have h2 : p2.val.natDegree < n := by
          have := p2.property
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
          Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    let evalA : (Fin (m + 1) → PolyB) → FormalSeries F :=
      fun a => ∑ i : Fin (m + 1), polyToSeries (a i).val * f ^ (q ^ i.val)
    have hsub : (fun u => G * u) '' V ⊆ Set.range evalA := by
      rintro _ ⟨u, ⟨a, ha_deg, hu_eq⟩, rfl⟩
      exact ⟨fun i => ⟨a i, ha_deg i⟩, hu_eq.symm⟩
    exact ((Set.finite_range evalA).subset hsub).of_finite_image
      (Set.injOn_of_injective (mul_right_injective₀ hG_ne))
  -- Show `V` is closed under every Cartier section operator `Λ_{q, r}` (`r < q`).
  have hV_closed : ∀ u ∈ V, ∀ r < q, cartierOp q r u ∈ V := by
    rintro u ⟨a, ha_deg, hu_eq⟩ r hr
    have hGf : G * f = - ∑ j : Fin m, polyToSeries (c j.succ) * f ^ (q ^ j.succ.val) := by
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, pow_one] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hG2u : G * (G * u) =
        ∑ j : Fin m,
          polyToSeries (c 0 * a j.succ - a 0 * c j.succ) * f ^ (q ^ j.succ.val) := by
      rw [hu_eq, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, pow_one]
      rw [mul_add, ← mul_assoc, mul_comm G (polyToSeries (a 0)), mul_assoc, hGf,
        mul_neg, Finset.mul_sum, Finset.mul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, map_mul, map_mul, sub_mul]
      dsimp only [G]
      ring
    let P : Fin m → Polynomial F := fun j => c 0 ^ (q - 2) * (c 0 * a j.succ - a 0 * c j.succ)
    have hGqu : G ^ q * u =
        ∑ j : Fin m, polyToSeries (P j) * (f ^ (q ^ j.val)) ^ q := by
      have hq_split : G ^ q * u = G ^ (q - 2) * (G * (G * u)) := by
        have hpow : G ^ q = G ^ (q - 2) * G * G := by
          rw [mul_assoc, ← sq, ← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      rw [hq_split, hG2u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpowf : f ^ (q ^ j.succ.val) = (f ^ (q ^ j.val)) ^ q := by
        rw [Fin.val_succ, pow_succ, pow_mul]
      dsimp only [P, G]
      rw [hpowf, map_mul, map_pow, mul_assoc]
    have hP_deg : ∀ j : Fin m, (P j).natDegree ≤ q * B := fun j => by
      have hmul_deg : ∀ p1 p2 : Polynomial F, p1.natDegree ≤ B → p2.natDegree ≤ B →
          (p1 * p2).natDegree ≤ 2 * B := fun p1 p2 hp1 hp2 => by
        calc (p1 * p2).natDegree ≤ p1.natDegree + p2.natDegree := Polynomial.natDegree_mul_le
          _ ≤ B + B := add_le_add hp1 hp2
          _ = 2 * B := by omega
      have hsub : (c 0 * a j.succ - a 0 * c j.succ).natDegree ≤ 2 * B :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (hmul_deg _ _ (hc_deg 0) (ha_deg j.succ))
            (hmul_deg _ _ (ha_deg 0) (hc_deg j.succ)))
      have hpow : (c 0 ^ (q - 2)).natDegree ≤ (q - 2) * B :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (q - 2) (hc_deg 0))
      calc (P j).natDegree
          ≤ (c 0 ^ (q - 2)).natDegree + (c 0 * a j.succ - a 0 * c j.succ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (q - 2) * B + 2 * B := add_le_add hpow hsub
        _ = q * B := by
            rw [← add_mul]
            congr 1
            omega
    let a' : Fin (m + 1) → Polynomial F :=
      fun i => if h : i.val < m then cartierPoly q r (P ⟨i.val, h⟩) else 0
    refine ⟨a', fun i => ?_, ?_⟩
    · dsimp only [a']
      split_ifs with hi
      · exact natDegree_cartierPoly_le hq1 r B (P ⟨i.val, hi⟩) (hP_deg ⟨i.val, hi⟩)
      · rw [Polynomial.natDegree_zero]
        exact Nat.zero_le B
    · have hsemilin := (cartierOp_section_semilinear_and_iter (F := F)).semilinear
      rw [← hq_def] at hsemilin
      have happ := congrArg (cartierOp q r) hGqu
      rw [hsemilin r hr G u, cartierOp_sum] at happ
      rw [happ, Fin.sum_univ_castSucc]
      have hlast : a' (Fin.last m) = 0 := by
        dsimp only [a']
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [hlast, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (polyToSeries (P j)), hsemilin r hr,
        ← polyToSeries_cartierPoly hq1 r (P j), mul_comm]
      have hcast : a' j.castSucc = cartierPoly q r (P j) := by
        dsimp only [a']
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
      rw [hcast, Fin.val_castSucc]
  -- By induction on `k`, every iterated Cartier section `Λ_{q, k, r}(f)` belongs to `V`.
  have hiter_mem : ∀ (k r : ℕ), r < q ^ k → cartierIter q k r f ∈ V := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by
        simp only [pow_zero] at hr
        omega
      subst hr0
      have hfeq : cartierIter q 0 0 f = f := by
        ext n
        simp only [cartierIter, pow_zero, one_mul, add_zero]
      rw [hfeq]
      exact hfV
    | succ k ih =>
      intro r hr
      have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
      have hrem : r % q ^ k < q ^ k := Nat.mod_lt r hqk_pos
      have hdiv : r / q ^ k < q := by
        rw [Nat.div_lt_iff_lt_mul hqk_pos, ← pow_succ']
        exact hr
      have hcomp := (cartierOp_section_semilinear_and_iter (F := F)).comp_iter
        k (r % q ^ k) (r / q ^ k) f
      rw [Nat.div_add_mod] at hcomp
      rw [← hcomp]
      exact hV_closed _ (ih (r % q ^ k) hrem) (r / q ^ k) hdiv
  have hsub_kern : seriesQKernel q f ⊆ FormalSeries.coeff '' V := by
    rintro g ⟨k, r, hr, rfl⟩
    exact ⟨cartierIter q k r f, hiter_mem k r hr, rfl⟩
  exact (hV_fin.image FormalSeries.coeff).subset hsub_kern

private theorem isOreAlgebraicSeries_of_seriesQKernel_finite
    {f : FormalSeries F} (hfin : (seriesQKernel (Fintype.card F) f).Finite) :
    IsOreAlgebraicSeries f := by
  classical
  set q := Fintype.card F with hq_def
  obtain ⟨S, hfS, hS_closed⟩ :=
    exists_finset_cartier_closed_of_seriesQKernel_finite (Fintype.one_lt_card (α := F)) hfin
  set s : ℕ := S.card
  set K := FractionRing (Polynomial F)
  set L := FractionRing (FormalSeries F)
  set t : Finset L := S.image fun h : FormalSeries F =>
    algebraMap (FormalSeries F) L (h ^ (q ^ s))
  set W : Submodule K L := Submodule.span K (t : Set L)
  -- Reverse-induct from `q ^ s` down to `q ^ 0` via the one-step Cartier section formula.
  have hgen_mem : ∀ j ≤ s, ∀ g ∈ S,
      algebraMap (FormalSeries F) L (g ^ (q ^ (s - j))) ∈ W := by
    intro j
    induction j with
    | zero =>
      intro _ g hg
      rw [Nat.sub_zero]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    | succ j ih =>
      intro hj g hg
      set u := s - (j + 1)
      have hu1 : u + 1 = s - j := by omega
      have hsec := (cartierOp_section_semilinear_and_iter (F := F)).section_sum g
      rw [← hq_def] at hsec
      have hpow : g ^ (q ^ u) =
          ∑ r ∈ Finset.range q,
            polyToSeries (Polynomial.X ^ (r * q ^ u)) * (cartierOp q r g) ^ (q ^ (u + 1)) := by
        conv_lhs => rw [hsec]
        rw [hq_def, formalSeries_pow_card_pow_sum, ← hq_def]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', map_pow,
          (polyToSeries_spec (R := F)).map_X]
      rw [hpow, map_sum]
      refine Submodule.sum_mem W fun r hr => ?_
      have hr_lt : r < q := Finset.mem_range.mp hr
      rw [map_mul, ← polyFracToSeriesFrac_algebraMap]
      change (algebraMap (Polynomial F) K (Polynomial.X ^ (r * q ^ u))) •
          algebraMap (FormalSeries F) L ((cartierOp q r g) ^ (q ^ (u + 1))) ∈ W
      rw [hu1]
      exact Submodule.smul_mem W _ (ih (by omega) (cartierOp q r g) (hS_closed g hg r hr_lt))
  have hf_mem : ∀ i : Fin (s + 1),
      algebraMap (FormalSeries F) L (f ^ (q ^ i.val)) ∈ W := fun i => by
    have hi : i.val ≤ s := Nat.lt_succ_iff.mp i.isLt
    have hsub : s - (s - i.val) = i.val := by omega
    rw [← hsub]
    exact hgen_mem (s - i.val) (Nat.sub_le s i.val) f hfS
  have ht_card : t.card ≤ s := Finset.card_image_le
  obtain ⟨c, hc_ne, hsum⟩ := exists_poly_rel_of_mem_finset_span t ht_card
    (fun i : Fin (s + 1) => f ^ (q ^ i.val)) hf_mem
  exact ⟨s, c, hc_ne, hsum⟩

/-- Bundled four-way equivalence of G. Christol (1979) and G. Christol, T. Kamae, M. Mendès
France, and G. Rauzy (1980) for a formal power series `f` over a finite field `F` of cardinality
`q = Fintype.card F`. -/
structure ChristolEquiv (f : FormalSeries F) : Prop where
  /-- `f` is algebraic over `F[X]` iff it satisfies a nontrivial Ore `q`-linearized relation. -/
  algebraic_iff_ore : IsAlgebraicSeries f ↔ IsOreAlgebraicSeries f
  /-- `f` satisfies a nontrivial Ore `q`-linearized relation iff its `q`-kernel is finite. -/
  ore_iff_finite_qKernel : IsOreAlgebraicSeries f ↔ (seriesQKernel (Fintype.card F) f).Finite
  /-- The `q`-kernel of `f` is finite iff `f.coeff` is `q`-automatic. -/
  finite_qKernel_iff_automatic :
    (seriesQKernel (Fintype.card F) f).Finite ↔
      IsQAutomatic (Fintype.card F) Fintype.one_lt_card f.coeff
  /-- `f` is algebraic over `F[X]` iff `f.coeff` is `q`-automatic. -/
  algebraic_iff_automatic :
    IsAlgebraicSeries f ↔ IsQAutomatic (Fintype.card F) Fintype.one_lt_card f.coeff

/-- G. Christol (1979) and G. Christol, T. Kamae, M. Mendès France, & G. Rauzy's (1980) complete
four-way finite-field algebraicity theorem: for every finite field `F` (`q = Fintype.card F`) and
every formal power series `f : FormalSeries F`, algebraicity over `F[X]`, Ore `q`-linearized
relations, finiteness of `seriesQKernel q f`, and `q`-automaticity of `f.coeff` are pairwise
equivalent. -/
theorem christol_four_way_algebraic_iff (f : FormalSeries F) : ChristolEquiv f := by
  have h12 : IsAlgebraicSeries f ↔ IsOreAlgebraicSeries f :=
    ⟨isOreAlgebraicSeries_of_isAlgebraicSeries, isAlgebraicSeries_of_isOreAlgebraicSeries⟩
  have h23 : IsOreAlgebraicSeries f ↔ (seriesQKernel (Fintype.card F) f).Finite :=
    ⟨seriesQKernel_finite_of_isOreAlgebraicSeries, isOreAlgebraicSeries_of_seriesQKernel_finite⟩
  have h34 : (seriesQKernel (Fintype.card F) f).Finite ↔
      IsQAutomatic (Fintype.card F) Fintype.one_lt_card f.coeff :=
    seriesQKernel_finite_iff_isQAutomatic (Fintype.card F) Fintype.one_lt_card f
  exact ⟨h12, h23, h34, h12.trans (h23.trans h34)⟩

end ChristolTheorem

end Cslib.RingTheory.ChristolAutomaticSeries
