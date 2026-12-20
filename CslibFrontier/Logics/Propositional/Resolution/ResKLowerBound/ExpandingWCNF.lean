/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound.SwitchingLemma
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
public import CslibFrontier.Logics.Propositional.Resolution.TotalSpace
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Logics.Propositional.Resolution.BoundaryExpansion
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unsatisfiable expanding `w`-CNFs and restriction survival

This module constructs unsatisfiable expanding `w`-CNFs on `Fin n` with `2 ^ w * n` clauses and
proves that their linear resolution width survives random small restrictions `decodeRestrict M ω`
with high probability, supplying the formula-side ingredients for Segerlind, Buss, and
Impagliazzo's general `Res(k)` lower bound [SegerlindBussImpagliazzo2004]:

1. **Finite counting for unsatisfiability and variable expansion**
   (`exists_unsat_expanding_wcnf`): uniform counting over `Fin (2 ^ w * n) → WClause n w` shows
   that strictly fewer than half of all formulas are satisfiable (`card_sat_wcnf_lt_half`) and
   strictly fewer than half fail `((2 * w - 3) / 2)`-variable expansion up to size
   `n / expandDenom w` (`card_badExp_at_size_le`).
2. **Small-restriction damage bound** (`restrictProb_clause_damaged_le`): under independent
   `1 / M` random restrictions, the probability that some clause loses at least `q` variables is
   at most `m * 2 ^ w / M ^ q`.
3. **Width preservation under undamaged restrictions**
   (`not_refutableInWidth_restrictBy_of_goodRestrict`): any restriction fixing at most `w / 4`
   variables per clause leaves a `(r, 1)`-boundary expander, which requires resolution width
   strictly above `r / 2` by Ben-Sasson and Wigderson's boundary-expansion width theorem
   `CNF.width_lower_of_isBoundaryExpander` [BenSassonWigderson2001].

## Main definitions

* `Cslib.Logic.PL.SBI.WClause`, `Cslib.Logic.PL.SBI.WClause.toClause`,
  `Cslib.Logic.PL.SBI.toCNF`: `w`-clauses with distinct variables and indexed `w`-CNFs.
* `Cslib.Logic.PL.SBI.expandDenom`: explicit expansion denominator `c_inv w`.

## Main results

* `Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf`: existence of unsatisfiable expanding `w`-CNFs
  with `2 ^ w * n` clauses.
* `Cslib.Logic.PL.SBI.restrictProb_clause_damaged_le`: union bound for clauses damaged by a
  random `1 / M` restriction.
* `Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict`: small restrictions leaving
  at least `3 * w / 4` literals per clause preserve linear resolution width.

## Implementation notes

* `WClause n w` stores an injection `Fin w ↪ Fin n` paired with signs `Fin w → Bool`, so exact
  clause counts factor cleanly via `Nat.descFactorial n w * 2 ^ w` without duplicate-variable
  corner cases.
* `card_sat_wcnf_lt_half` and `card_badExp_at_size_le` operate directly on `Finset.univ.filter`
  over `WCNF n w (2 ^ w * n)` and combine via a two-event union bound in
  `exists_unsat_expanding_wcnf`.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset
open CNF (clauseVars configVars uniqueBoundary)

/-! ### `w`-clauses and indexed `w`-CNFs -/

/-- A `w`-clause on `Fin n`, consisting of an injection `vars : Fin w ↪ Fin n` of `w` distinct
variables and a sign vector `signs : Fin w → Bool`. -/
@[ext]
structure WClause (n w : ℕ) where
  /-- The `w` distinct variables appearing in the clause. -/
  vars : Fin w ↪ Fin n
  /-- The polarity of each literal in the clause. -/
  signs : Fin w → Bool

private def wClauseEquiv (n w : ℕ) : WClause n w ≃ (Fin w ↪ Fin n) × (Fin w → Bool) where
  toFun c := (c.vars, c.signs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeWClause (n w : ℕ) : Fintype (WClause n w) :=
  Fintype.ofEquiv _ (wClauseEquiv n w).symm

/-- Convert a `WClause` to a `Clause (Fin n)`. -/
@[expose] def WClause.toClause {n w : ℕ} (c : WClause n w) : Clause (Fin n) :=
  (List.finRange w).map fun i => (c.vars i, c.signs i)

/-- Convert a family of `m` `w`-clauses to a `CNF (Fin n)`. -/
@[expose] def toCNF {n w m : ℕ} (Φ : Fin m → WClause n w) : CNF (Fin n) :=
  (List.finRange m).map fun i => (Φ i).toClause

/-- A `WClause n w` translates to a clause of exact length `w`. -/
theorem WClause.length_toClause {n w : ℕ} (c : WClause n w) :
    c.toClause.length = w := by
  simp [WClause.toClause]

private lemma WClause.clauseVars_eq_image {n w : ℕ} (c : WClause n w) :
    clauseVars c.toClause = Finset.univ.image c.vars := by
  ext v
  simp [clauseVars, WClause.toClause, Finset.mem_image]

private lemma WClause.card_clauseVars {n w : ℕ} (c : WClause n w) :
    (clauseVars c.toClause).card = w := by
  rw [WClause.clauseVars_eq_image, Finset.card_image_of_injective _ c.vars.injective,
    Finset.card_univ, Fintype.card_fin]

/-- Explicit expansion denominator `c_inv w`: ensures `r = n / c_inv w` gives `< 1/2` failure
probability for variable expansion of random `w`-CNFs with `2 ^ w * n` clauses. -/
@[expose] def expandDenom (w : ℕ) : ℕ :=
  w * (4 * 3 * 2 ^ w * 3 ^ w * w) ^ 2

/-! ### Finite counting for unsatisfiability and variable expansion -/

/-- Shorthand for an indexed family of `m` `w`-clauses on `Fin n`. -/
private abbrev WCNF (n w m : ℕ) := Fin m → WClause n w

/-- Maximum variable count for a clause subset of size `s` failing expansion. -/
private abbrev badExpVarCap (w s : ℕ) : ℕ := (2 * w - 3) * s / 2

private lemma badExpVarCap_le (w s : ℕ) : badExpVarCap w s ≤ w * s :=
  Nat.div_le_of_le_mul <| (Nat.mul_le_mul_right s (Nat.sub_le _ _)).trans_eq (mul_assoc 2 w s)

/-- Predicate that a `w`-CNF has a size-`s` clause subset violating variable expansion. -/
private def FailsExpansionAt {n w m : ℕ} (Φ : WCNF n w m) (s : ℕ) : Prop :=
  ∃ I : Finset (Fin m), I.card = s ∧
    2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card ≤ (2 * w - 3) * s

section Counting

variable {n w m : ℕ}

private lemma card_WClause (n w : ℕ) :
    Fintype.card (WClause n w) = Nat.descFactorial n w * 2 ^ w := by
  simp [Fintype.card_congr (wClauseEquiv n w)]

private lemma card_WClause_sat (n w : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true).card =
      Nat.descFactorial n w * (2 ^ w - 1) := by
  classical
  let badSign (f : Fin w ↪ Fin n) : Fin w → Bool := fun i => !(σ (f i))
  have hiff (c : WClause n w) : c.toClause.eval σ = true ↔ c.signs ≠ badSign c.vars := by
    rw [Clause.eval_eq_true_iff, Function.ne_iff]
    simp only [WClause.toClause, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
      badSign]
    refine exists_congr fun i => ?_
    cases σ (c.vars i) <;> cases c.signs i <;> decide
  have hbad : (Finset.univ.filter fun c : WClause n w => c.signs = badSign c.vars).card =
      Nat.descFactorial n w := by
    rw [← Fintype.card_subtype]
    have e : {c : WClause n w // c.signs = badSign c.vars} ≃ (Fin w ↪ Fin n) :=
      { toFun := fun c => c.val.vars
        invFun := fun f => ⟨⟨f, badSign f⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hs⟩ => Subtype.ext (WClause.ext rfl hs.symm)
        right_inv := fun _ => rfl }
    simp [Fintype.card_congr e]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (WClause n w)))
    (fun c => c.signs = badSign c.vars)
  simp only [Finset.card_univ, card_WClause, hbad, ← hiff] at hsum
  have hle := Nat.le_mul_of_pos_right (Nat.descFactorial n w) (Nat.one_le_two_pow (n := w))
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

private lemma card_WClause_subset (n w : ℕ) (U : Finset (Fin n)) :
    (Finset.univ.filter fun c : WClause n w => clauseVars c.toClause ⊆ U).card =
      Nat.descFactorial U.card w * 2 ^ w := by
  classical
  have hiff (c : WClause n w) : clauseVars c.toClause ⊆ U ↔ ∀ i, c.vars i ∈ U := by
    simp [WClause.clauseVars_eq_image, Finset.image_subset_iff]
  rw [← Fintype.card_subtype]
  have e : {c : WClause n w // clauseVars c.toClause ⊆ U} ≃ (Fin w ↪ U) × (Fin w → Bool) :=
    { toFun := fun ⟨c, hc⟩ =>
        (⟨fun i => ⟨c.vars i, (hiff c).mp hc i⟩,
          fun _ _ h => c.vars.injective (congrArg Subtype.val h)⟩, c.signs)
      invFun := fun ⟨g, s⟩ =>
        ⟨⟨⟨fun i => (g i).val, fun _ _ h => g.injective (Subtype.ext h)⟩, s⟩,
          (hiff _).mpr fun i => (g i).property⟩
      left_inv := fun _ => Subtype.ext (WClause.ext (DFunLike.ext _ _ fun _ => rfl) rfl)
      right_inv := fun _ => Prod.ext (DFunLike.ext _ _ fun _ => Subtype.ext rfl) rfl }
  simp [Fintype.card_congr e]

private lemma descFactorial_div_le_pow {t n : ℕ} (htn : t ≤ n) :
    ∀ w ≤ n, (Nat.descFactorial t w : ℝ) / (Nat.descFactorial n w : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ w
  | 0, _ => by simp
  | w + 1, hw => by
    by_cases htw : t < w + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr htw, Nat.cast_zero, zero_div]
      positivity
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ']
      have hfac : ((t - w : ℕ) : ℝ) / ((n - w : ℕ) : ℝ) ≤ (t : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - w))
          (by exact_mod_cast (by omega : 0 < n))]
        have hnat : (t - w) * n ≤ t * (n - w) := by
          zify [show w ≤ t by omega, show w ≤ n by omega]
          nlinarith
        exact_mod_cast hnat
      have ih := descFactorial_div_le_pow htn w (by omega)
      gcongr

private lemma card_wcnf_eval_eq_true (n w m : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun Φ : WCNF n w m => (toCNF Φ).eval σ = true).card =
      (Nat.descFactorial n w * (2 ^ w - 1)) ^ m := by
  classical
  have hset : (Finset.univ.filter fun Φ : WCNF n w m => (toCNF Φ).eval σ = true) =
      Fintype.piFinset fun _ : Fin m =>
        Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true := by
    ext Φ
    simp [toCNF, CNF.eval_eq_true_iff]
  rw [hset, Fintype.card_piFinset, Finset.prod_const, card_WClause_sat, Finset.card_univ,
    Fintype.card_fin]

private lemma card_wcnf_pos_real (hwn : w ≤ n) (m : ℕ) :
    (0 : ℝ) < (Fintype.card (WCNF n w m) : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_WClause]
  have := Nat.descFactorial_pos.mpr hwn
  positivity

private lemma card_sat_wcnf_lt_half (hw : 3 ≤ w) (hwn : w ≤ n)
    [DecidablePred fun Φ : WCNF n w (2 ^ w * n) => (toCNF Φ).Satisfiable] :
    ((Finset.univ.filter fun Φ : WCNF n w (2 ^ w * n) => (toCNF Φ).Satisfiable).card : ℝ) /
      (Fintype.card (WCNF n w (2 ^ w * n)) : ℝ) < 1 / 2 := by
  classical
  let m := 2 ^ w * n
  let Ω := WCNF n w m
  have hle1 : ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card : ℝ) ≤
      (2 : ℝ) ^ n * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card ≤
        (Finset.univ.biUnion fun σ : Fin n → Bool =>
          Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card :=
      Finset.card_le_card fun Φ hΦ => by
        obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hΦ).2
        exact Finset.mem_biUnion.mpr ⟨σ, mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
    have hle := hcard.trans <| Finset.card_biUnion_le.trans_eq <|
      Finset.sum_congr rfl fun σ _ => card_wcnf_eval_eq_true n w m σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at hle
    exact_mod_cast hle
  have hratio : (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) / (Fintype.card Ω : ℝ) =
      (1 - 1 / (2 : ℝ) ^ w) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_WClause]
    push_cast [Nat.one_le_two_pow]
    rw [← div_pow, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hwn).ne'),
      sub_div, div_self (by positivity)]
  have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ w :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have h1 : 1 - 1 / (2 : ℝ) ^ w ≤ Real.exp (-(1 / (2 : ℝ) ^ w)) := by
    linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ w))]
  calc ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).Satisfiable).card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ ((2 : ℝ) ^ n * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ)) /
          (Fintype.card Ω : ℝ) := by gcongr
    _ = (2 : ℝ) ^ n * (1 - 1 / (2 : ℝ) ^ w) ^ m := by rw [mul_div_assoc, hratio]
    _ ≤ (2 : ℝ) ^ n * (Real.exp (-(1 / (2 : ℝ) ^ w))) ^ m := by gcongr
    _ < 1 / 2 := by
        have hn3' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr (by omega)
        have hq : (8 : ℝ) < 3 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        dsimp only [m]
        real_log [hq, show (27 : ℝ) * 2 < 64 by norm_num]

private lemma card_wcnf_subset_eq (I : Finset (Fin m)) (U : Finset (Fin n)) :
    (Finset.univ.filter fun Φ : WCNF n w m =>
        ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card =
      (Nat.descFactorial U.card w * 2 ^ w) ^ I.card *
        (Fintype.card (WClause n w)) ^ (Iᶜ : Finset (Fin m)).card := by
  classical
  let S (i : Fin m) : Finset (WClause n w) :=
    if i ∈ I then Finset.univ.filter fun c => clauseVars c.toClause ⊆ U else Finset.univ
  have hset : (Finset.univ.filter fun Φ : WCNF n w m =>
      ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U) = Fintype.piFinset S := by
    ext Φ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    refine forall_congr' fun i => ?_
    split_ifs with hi <;> simp [hi]
  have hcompl : Finset.univ.filter (· ∉ I) = Iᶜ := by
    ext i
    simp
  rw [hset, Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I),
    Finset.filter_mem_eq_inter, Finset.univ_inter, hcompl]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [S, hi, card_WClause_subset]
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [S, Finset.mem_compl.mp hi]

private lemma badExp_pair_prob_le (hwn : w ≤ n) {s t : ℕ} (htn : t ≤ n)
    {I : Finset (Fin m)} (hIs : I.card = s) {U : Finset (Fin n)} (hUt : U.card = t) :
    ((Finset.univ.filter fun Φ : WCNF n w m =>
        ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card : ℝ) /
      (Fintype.card (WCNF n w m) : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
  classical
  have hcardW_pos : 0 < Fintype.card (WClause n w) := by
    rw [card_WClause]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr hwn) (by positivity)
  have htot' : (Fintype.card (WCNF n w m) : ℝ) =
      (Fintype.card (WClause n w) : ℝ) ^ s *
        (Fintype.card (WClause n w) : ℝ) ^ (Iᶜ : Finset (Fin m)).card := by
    rw [← pow_add, ← hIs, Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [card_wcnf_subset_eq I U, hIs, hUt, htot', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_div_mul_right _ _ (by positivity), ← div_pow, card_WClause, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity), pow_mul]
  have := descFactorial_div_le_pow htn w hwn
  gcongr

private lemma badExpVarCap_mul_le {n w s : ℕ} (hsr : s ≤ n / expandDenom w) :
    badExpVarCap w s * (4 * 3 * 2 ^ w * 3 ^ w * w) ^ 2 ≤ n :=
  ((Nat.mul_le_mul_right _ ((badExpVarCap_le w s).trans (Nat.mul_le_mul_left w hsr))).trans_eq
    (by
      simp only [expandDenom]
      ring)).trans (Nat.div_mul_le_self n (expandDenom w))

private lemma badExp_term_bound_le {s : ℕ} (hw : 3 ≤ w) (hs1 : 1 ≤ s)
    (hsr : s ≤ n / expandDenom w) :
    ((2 ^ w * n).choose s : ℝ) * (n.choose (badExpVarCap w s) : ℝ) *
      ((badExpVarCap w s : ℝ) / (n : ℝ)) ^ (w * s) ≤ (1 / 4 : ℝ) ^ s := by
  let t := badExpVarCap w s
  let Cexp : ℕ := 12 * 2 ^ w * 3 ^ w * w
  have htws : t ≤ w * s := badExpVarCap_le w s
  have htn_nat : t * Cexp ^ 2 ≤ n := badExpVarCap_mul_le hsr
  have ht_pos : 1 ≤ t := Nat.div_pos (Nat.mul_le_mul (show 2 ≤ 2 * w - 3 by omega) hs1) (by omega)
  have h2t_le : 2 * t ≤ (2 * w - 3) * s := Nat.mul_div_le _ 2
  have hws_sub : s ≤ 2 * (w * s - t - s) ∧ w * s - t - s + t + s = w * s := by
    have : (2 * w - 3) * s + 3 * s = 2 * (w * s) := by
      zify [show 3 ≤ 2 * w by omega]
      ring
    omega
  have hCexp_pos : 0 < Cexp := by positivity
  have hn_pos : 0 < n := by nlinarith [pow_pos hCexp_pos 2]
  have htn_pow : ((t : ℝ) / (n : ℝ)) ^ (w * s - t - s) ≤
      (1 / ((12 : ℝ) * (2 : ℝ) ^ w * (3 : ℝ) ^ w * (w : ℝ))) ^ s := by
    have h1 : ((t : ℝ) / (n : ℝ)) ^ (w * s - t - s) ≤ (1 / (Cexp : ℝ)) ^ s := by
      have htnR : (t : ℝ) * (Cexp : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast htn_nat
      have hwsR : (s : ℝ) ≤ 2 * ((w * s - t - s : ℕ) : ℝ) := by exact_mod_cast hws_sub.1
      have hC1 : (1 : ℝ) ≤ (Cexp : ℝ) := by exact_mod_cast hCexp_pos
      real_log [htnR]
    dsimp only [Cexp] at h1
    push_cast at h1
    exact h1
  have hch (a b : ℕ) : (a.choose b : ℝ) ≤ (3 * (a : ℝ) / (b : ℝ)) ^ b := by
    refine (Nat.choose_le_exp_mul_div_pow a b).trans ?_
    have := Real.exp_one_lt_d9
    gcongr
    linarith
  calc ((2 ^ w * n).choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s)
      ≤ (3 * ((2 ^ w * n : ℕ) : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        have := hch (2 ^ w * n) s
        have := hch n t
        gcongr
    _ ≤ (1 / 4 : ℝ) ^ s := by
        have htwsR : (t : ℝ) ≤ (w : ℝ) * (s : ℝ) := by exact_mod_cast htws
        have hsubR : ((w * s - t - s : ℕ) : ℝ) = (w : ℝ) * (s : ℝ) - (t : ℝ) - (s : ℝ) := by
          cast_linarith [hws_sub.2]
        have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        push_cast
        real_log [htwsR, htn_pow]

private lemma card_badExp_at_size_le {s : ℕ} (hw : 3 ≤ w) (hwn : w ≤ n)
    (hs1 : 1 ≤ s) (hsr : s ≤ n / expandDenom w)
    [DecidablePred fun Φ : WCNF n w (2 ^ w * n) => FailsExpansionAt Φ s] :
    ((Finset.univ.filter fun Φ : WCNF n w (2 ^ w * n) => FailsExpansionAt Φ s).card : ℝ) /
      (Fintype.card (WCNF n w (2 ^ w * n)) : ℝ) ≤ (1 / 4 : ℝ) ^ s := by
  classical
  let m := 2 ^ w * n
  let Ω := WCNF n w m
  let t := badExpVarCap w s
  have htn : t ≤ n :=
    (Nat.le_mul_of_pos_right t (by positivity)).trans (badExpVarCap_mul_le hsr)
  let Pairs := (Finset.powersetCard s (Finset.univ : Finset (Fin m))) ×ˢ
    (Finset.powersetCard t (Finset.univ : Finset (Fin n)))
  let BadAt : Finset Ω := Finset.univ.filter fun Φ => FailsExpansionAt Φ s
  have hsub_pairs : BadAt ⊆ Pairs.biUnion fun p =>
      Finset.univ.filter fun Φ : Ω => ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2 := fun Φ hΦ => by
    obtain ⟨-, I, hIs, hUle⟩ := Finset.mem_filter.mp hΦ
    have hVle : (I.biUnion fun i => clauseVars (Φ i).toClause).card ≤ t :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
    obtain ⟨U, hVsub, hUcard⟩ := Finset.exists_superset_card_eq hVle (by simpa using htn)
    exact Finset.mem_biUnion.mpr ⟨(I, U), by simp [Pairs, Finset.mem_powersetCard, hIs, hUcard],
      Finset.mem_filter.mpr
        ⟨mem_univ _, fun i hi => (Finset.subset_biUnion_of_mem _ hi).trans hVsub⟩⟩
  calc (BadAt.card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ (∑ p ∈ Pairs, ((Finset.univ.filter fun Φ : Ω =>
          ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ)) / (Fintype.card Ω : ℝ) := by
        gcongr
        exact_mod_cast (Finset.card_le_card hsub_pairs).trans Finset.card_biUnion_le
    _ = ∑ p ∈ Pairs, (((Finset.univ.filter fun Φ : Ω =>
          ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) / (Fintype.card Ω : ℝ)) :=
        Finset.sum_div ..
    _ ≤ ∑ _p ∈ Pairs, ((t : ℝ) / (n : ℝ)) ^ (w * s) :=
        Finset.sum_le_sum fun ⟨I, U⟩ hp => by
          simp only [Pairs, mem_product, Finset.mem_powersetCard] at hp
          exact badExp_pair_prob_le hwn htn hp.1.2 hp.2.2
    _ = (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        simp [Pairs, Finset.card_product, Finset.card_powersetCard]
    _ ≤ (1 / 4 : ℝ) ^ s := badExp_term_bound_le hw hs1 hsr

private lemma sum_one_fourth_pow_lt_half (r : ℕ) :
    ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s < 1 / 2 := by
  have hsum : ∑ s ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ s =
      1 + ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s := by
    rw [show Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) by
      ext x
      simp only [mem_range, mem_insert, mem_Icc]
      omega, Finset.sum_insert (by simp), pow_zero]
  have hgeom := geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) (r + 1)
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (r + 1) := by positivity
  norm_num at hgeom
  linarith

end Counting

/-- **Existence of an unsatisfiable expanding `w`-CNF** with `m = 2 ^ w * n` clauses:
for `w ≥ 3` and `w ≤ n`, there exists `Φ : Fin (2 ^ w * n) → WClause n w` that is unsatisfiable
and satisfies `2 * |vars(I)| > (2 * w - 3) * |I|` for all `1 ≤ |I| ≤ n / expandDenom w`. -/
theorem exists_unsat_expanding_wcnf {n w : ℕ} (hw : 3 ≤ w) (hwn : w ≤ n) :
    ∃ Φ : Fin (2 ^ w * n) → WClause n w,
      ¬ (toCNF Φ).Satisfiable ∧
      ∀ I : Finset (Fin (2 ^ w * n)), 1 ≤ I.card → I.card ≤ n / expandDenom w →
        (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card := by
  classical
  let m := 2 ^ w * n
  let r := n / expandDenom w
  let Ω := WCNF n w m
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := card_wcnf_pos_real hwn m
  let BadSat : Finset Ω := Finset.univ.filter fun Φ => (toCNF Φ).Satisfiable
  have hBadSat : (BadSat.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := card_sat_wcnf_lt_half hw hwn
  let BadExp : Finset Ω := Finset.univ.filter fun Φ => ∃ s ∈ Finset.Icc 1 r, FailsExpansionAt Φ s
  let BadAt : ℕ → Finset Ω := fun s => Finset.univ.filter fun Φ => FailsExpansionAt Φ s
  have hBadExp : (BadExp.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := calc
    (BadExp.card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (∑ s ∈ Finset.Icc 1 r, ((BadAt s).card : ℝ)) / (Fintype.card Ω : ℝ) := by
          gcongr
          exact_mod_cast (Finset.card_le_card fun Φ hΦ => by
            simp only [BadExp, mem_filter, mem_univ, true_and] at hΦ
            obtain ⟨s, hs, hfail⟩ := hΦ
            exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨mem_univ _, hfail⟩⟩).trans
            Finset.card_biUnion_le
      _ = ∑ s ∈ Finset.Icc 1 r, (((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ)) :=
          Finset.sum_div ..
      _ ≤ ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s :=
          Finset.sum_le_sum fun s hs =>
            card_badExp_at_size_le hw hwn (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
      _ < 1 / 2 := sum_one_fourth_pow_lt_half r
  have hlt : (BadSat ∪ BadExp).card < (Finset.univ : Finset Ω).card := by
    have hsum : (BadSat.card : ℝ) + BadExp.card < (Fintype.card Ω : ℝ) := by
      rw [← div_lt_one htot_pos, add_div]
      linarith
    rw [Finset.card_univ]
    exact_mod_cast (show ((BadSat ∪ BadExp).card : ℝ) < (Fintype.card Ω : ℝ) by
      cast_linarith [Finset.card_union_le BadSat BadExp])
  obtain ⟨Φ, -, hΦ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or, BadSat, BadExp, mem_filter, mem_univ, true_and] at hΦ
  refine ⟨Φ, hΦ.1, fun I hI1 hIr => ?_⟩
  by_contra hle
  push Not at hle
  exact hΦ.2 ⟨I.card, Finset.mem_Icc.mpr ⟨hI1, hIr⟩, I, rfl, hle⟩

/-! ### Restriction survival and resolution-width preservation -/

/-- Probability that a formula `Φ : Fin m → WClause n w` has some clause with at least `q`
variables fixed by `decodeRestrict M ω`. -/
theorem restrictProb_clause_damaged_le {n w m M q : ℕ} (hM : 1 ≤ M)
    (Φ : Fin m → WClause n w) :
    restrictProb M (fun ω =>
      ∃ i : Fin m, q ≤ ((clauseVars (Φ i).toClause).filter
        fun v => decodeCoord M (ω v) ≠ none).card) ≤
      (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ q := by
  classical
  have hper (i : Fin m) :
      restrictProb M (fun ω =>
        q ≤ ((clauseVars (Φ i).toClause).filter fun v => decodeCoord M (ω v) ≠ none).card) ≤
        (2 : ℝ) ^ w / (M : ℝ) ^ q := by
    let Vc := clauseVars (Φ i).toClause
    calc restrictProb M (fun ω => q ≤ (Vc.filter fun v => decodeCoord M (ω v) ≠ none).card)
        ≤ ∑ S : { S // S ∈ Finset.powersetCard q Vc },
            restrictProb M (fun ω => ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none) :=
          (restrictProb_mono fun ω hq => by
            obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hq
            exact ⟨⟨S, Finset.mem_powersetCard.mpr
                ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩⟩,
              fun v hv => (Finset.mem_filter.mp (hSsub hv)).2⟩).trans (restrictProb_exists_le _)
      _ = ((w.choose q : ℕ) : ℝ) * (1 / (M : ℝ)) ^ q := by
          rw [Finset.sum_congr (g := fun _ => (1 / (M : ℝ)) ^ q) rfl fun S _ => by
            rw [restrictProb_all_fixed hM S.val, (Finset.mem_powersetCard.mp S.property).2]]
          simp [Vc, WClause.card_clauseVars]
      _ ≤ (2 : ℝ) ^ w * (1 / (M : ℝ)) ^ q := by
          have : (w.choose q : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.choose_le_two_pow w q
          gcongr
      _ = (2 : ℝ) ^ w / (M : ℝ) ^ q := by rw [one_div, inv_pow, div_eq_mul_inv]
  exact ((restrictProb_exists_le _).trans <| by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ ((2 : ℝ) ^ w / (M : ℝ) ^ q) fun i _ => hper i).trans_eq
    (mul_div_assoc ..).symm

/-- When an expanding `w`-CNF (`w ≥ 6`) is hit by a restriction `ρ` that fixes at most `w / 4`
variables in every clause, the restricted CNF still requires resolution width `> r / 2`. -/
theorem not_refutableInWidth_restrictBy_of_goodRestrict {n w m r : ℕ}
    (hw : 6 ≤ w) (hr : 1 ≤ r) (Φ : Fin m → WClause n w)
    (hexp : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
      (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card)
    (ρ : PartialAssignment (Fin n))
    (hgood : ∀ i : Fin m,
      ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card ≤ w / 4) :
    ¬ ((toCNF Φ).restrictBy ρ).RefutableInWidth (r / 2) := by
  classical
  let ψ := (toCNF Φ).restrictBy ρ
  have hpre_ex : ∀ c ∈ ψ.toFinset, ∃ i : Fin m,
      c = (Φ i).toClause.filter fun l => decide (ρ l.1 = none) := fun c hc => by
    obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrictBy.mp (List.mem_toFinset.mp hc)
    simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨i, rfl⟩
  choose pre hpre_eq using hpre_ex
  have hexp_ψ : ψ.IsBoundaryExpander r 1 1 := by
    intro I hIsub hIr
    by_cases hI0 : I.card = 0
    · simp [hI0]
    simp only [one_mul]
    let J : Finset (Fin m) := I.attach.image fun c => pre c.val (hIsub c.property)
    have hpre_inj : Function.Injective (fun c : {c // c ∈ I} => pre c.val (hIsub c.property)) :=
      fun c₁ c₂ heq => by
        dsimp only at heq
        exact Subtype.ext (by
          rw [hpre_eq c₁.val (hIsub c₁.property), hpre_eq c₂.val (hIsub c₂.property), heq])
    have hJcard : J.card = I.card := by
      rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_attach]
    have hJexp := hexp J (by omega) (by omega)
    rw [hJcard] at hJexp
    let Fset := J.biUnion fun i => (clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none
    have hJsub : (J.biUnion fun i => clauseVars (Φ i).toClause) ⊆ configVars I ∪ Fset := by
      intro v hv
      simp only [mem_biUnion, mem_union, configVars, Fset, mem_filter] at hv ⊢
      obtain ⟨i, hiJ, hvi⟩ := hv
      by_cases hρv : ρ v = none
      · simp only [J, mem_image, mem_attach, true_and, Subtype.exists] at hiJ
        obtain ⟨c, hcI, rfl⟩ := hiJ
        refine Or.inl ⟨c, hcI, ?_⟩
        rw [hpre_eq c (hIsub hcI)]
        simp only [clauseVars, Finset.mem_image, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq] at hvi ⊢
        grind
      · exact Or.inr ⟨i, hiJ, hvi, hρv⟩
    have hvars_ge : (J.biUnion fun i => clauseVars (Φ i).toClause).card ≤
        (configVars I).card + (w / 4) * I.card :=
      (Finset.card_le_card hJsub).trans <| (Finset.card_union_le _ _).trans <|
        Nat.add_le_add_left (Finset.card_biUnion_le.trans <|
          (Finset.sum_le_card_nsmul _ _ _ fun i _ => hgood i).trans_eq <| by
            rw [hJcard, smul_eq_mul, mul_comm]) _
    have hcw : ∀ c ∈ I, (clauseVars c).card ≤ w := fun c hc => by
      rw [hpre_eq c (hIsub hc)]
      exact (CNF.card_clauseVars_le_width _).trans <| (List.toFinset_card_le _).trans <|
        (List.length_filter_le _ _).trans (WClause.length_toClause _).le
    have hinc := CNF.two_mul_card_configVars_le hcw
    have hw4 : (2 * (w / 4) + 4) * I.card ≤ w * I.card := Nat.mul_le_mul_right _ (by omega)
    zify [show 3 ≤ 2 * w by omega] at hJexp hvars_ge hinc hw4
    linarith
  intro hwidth
  have hlb := CNF.width_lower_of_isBoundaryExpander hr hexp_ψ hwidth
  omega

end SBI

end Cslib.Logic.PL
