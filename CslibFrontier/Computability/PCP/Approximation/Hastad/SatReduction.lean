/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction
public import CslibFrontier.Computability.PCP.Approximation.Hastad.SatTest
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Field

/-!
# Håstad's two-sided folded Long Code reduction from Label Cover to E3-CNF

This module constructs the explicit unweighted polynomial-time reduction turning a Label Cover
instance `g : Graph (β → γ)` into an exact 3-CNF formula with three pairwise distinct variables per
clause (`CNF.IsExactThreeDistinct`), realizing a uniform mixture of Håstad's perfect-completeness
3-bit SAT tests `3S_{a / q}` (`Cslib.PCP.Hastad.satProb`) over rational noise numerators
`scales : List ℕ` [Håstad, Section 6, Theorem 6.5][Hastad2001]. Enumerating uniform noise digits
`r : β → Fin q` over a finite list of rational numerators concretely eliminates clause weights while
preserving perfect completeness and distinct variables. This is an intermediate step toward Håstad's
Theorem 6.5 (tracked in `#8364`): it builds the reduction and proves distinctness, nonemptiness,
perfect completeness, soundness transfer to `satProb`, and native multi-tape polynomial-time
computability, without proving the multi-scale Fourier soundness bound or NP-hardness.

1. **Two-sided folding (`Reduction.decodeRight`, `decodeLeft`)**: reusing
   `Cslib.PCP.Hastad.Reduction.Tables`, `Tables.Valid`, `foldArg`, `rightVar`, `leftVar`, and
   `decodeRight` (folded around `T.pivot : γ`), this module adds left-side folding around
   `leftPivot : β` (`decodeLeft`, `isOdd_decodeLeft`), absorbing both pivot bits into literal
   polarities.
2. **Unweighted rational noise**: for each numerator `a ∈ scales` with `a ≤ q`, sampling
   `r : β → Fin q` uniformly and taking `x ↦ decide ((r x : ℕ) < a)` realizes
   `bernoulliAverage (a / q)` via `BitString.expect_fin_lt_eq_bernoulliAverage`.
3. **Distinct variables (`isExactThreeDistinct_reduceSat`)**: even right variables (`rightVar`) and
   odd left variables (`leftVar`) cannot collide, and dropping constant conditional masks
   (`h = 0 ∨ h = fun _ => true`) keeps the two folded left queries distinct. Because decoded left
   tables are odd (`isOdd_decodeLeft`), every dropped all-ones triple satisfies
   `A g₁ || A (g₁ + 1) = true`, so dropping all-ones triples cannot raise the satisfied fraction;
   only the zero-mask triples contribute to the soundness loss, bounded by `(1 / 2) ^ minImg` via
   `Cslib.PCP.Hastad.prob_satMask_eq_zero_le`. If no clause survives, `reduceSat` falls back to a
   single satisfiable distinct-variable clause so the output is always nonempty
   (`length_reduceSat_pos`).
4. **Perfect completeness, soundness transfer, and polynomial time**: any satisfying Label Cover
   labelling induces a satisfying assignment (`satisfiable_reduceSat_of_satisfies`), soundness
   transfers to `satProb` for all `a ≤ q` and `0 < minImg` with denominator `1 - (1 / 2) ^ minImg`
   (`one_sub_countUnsat_reduceSat_div_length_le`, `one_sub_unsatVal_reduceSat_le`), and fixed-table
   reductions run in native multi-tape polynomial time (`isPolyTime_reduceSat`).

## Main definitions

* `Cslib.PCP.Hastad.SatReduction.decodeLeft`: decoding an assignment into folded (odd) left Long
  Code tables around `leftPivot`.
* `Cslib.PCP.Hastad.SatReduction.reduceSat`: unweighted exact 3-CNF reduction from Label Cover.

## Main results

* `Cslib.PCP.Hastad.SatReduction.isExactThreeDistinct_reduceSat`: every clause has three distinct
  variables.
* `Cslib.PCP.Hastad.SatReduction.length_reduceSat_pos`: the output formula is always nonempty.
* `Cslib.PCP.Hastad.SatReduction.satisfiable_reduceSat_of_satisfies`: perfect completeness.
* `Cslib.PCP.Hastad.SatReduction.one_sub_countUnsat_reduceSat_div_length_le`,
  `Cslib.PCP.Hastad.SatReduction.one_sub_unsatVal_reduceSat_le`: soundness transfer to `satProb`
  with factor `1 / (1 - (1 / 2) ^ minImg)`.
* `Cslib.PCP.Hastad.SatReduction.isPolyTime_reduceSat`: native polynomial-time certificate.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 6, Theorem 6.5.
-/

public section

namespace Cslib.PCP.Hastad.SatReduction

open Finset Cslib.BitString Cslib.Logic.PL Cslib.PCP.Encoded Cslib.Complexity Turing.MultiTapeTM
open Cslib.PCP.Hastad.Reduction hiding decodeLeft
open scoped BigOperators

/-! ### Left-side folding and exact 3-CNF clause emission -/

/-- Decode folded (odd) left Long Code tables around `leftPivot` from an assignment
`σ : ℕ → Bool`. -/
@[expose] def decodeLeft {β γ : Type} {q : ℕ} (T : Tables β γ q) (leftPivot : β)
    (σ : ℕ → Bool) (u : ℕ) : (β → Bool) → Bool :=
  BitString.foldTable leftPivot (Reduction.decodeLeft T σ u)

/-- Every decoded left table is folded (odd). -/
theorem isOdd_decodeLeft {β γ : Type} {q : ℕ} (T : Tables β γ q) (leftPivot : β)
    (σ : ℕ → Bool) (u : ℕ) : IsOdd (decodeLeft T leftPivot σ u) :=
  isOdd_foldTable leftPivot _

/-- Boolean noise mask of rate `a / q` induced by a digit vector `r : β → Fin q`. -/
private def maskOfDigit {β : Type} {q : ℕ} (a : ℕ) (r : β → Fin q) (x : β) : Bool :=
  decide ((r x : ℕ) < a)

/-- Emit a single two-sided folded 3-SAT clause for edge `d`, noise numerator `a`, right query `f`,
noise digits `r`, and left query `g₁`, returning `none` when
`satMask d.constraint f (maskOfDigit a r)` is constant (`0` or all-`true`) so that the two folded
left queries remain distinct. -/
private def emitClause {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (d : Edge (β → γ)) (a : ℕ) (f : γ → Bool)
    (r : β → Fin q) (g₁ : β → Bool) : Option (Clause ℕ) :=
  let h := satMask d.constraint f (maskOfDigit a r)
  if h = 0 ∨ h = (fun _ => true) then none
  else
    some
      [(rightVar d.dst (T.rightIdx (foldArg T.pivot f)), !f T.pivot),
        (leftVar d.src (T.leftIdx (foldArg leftPivot g₁)), !g₁ leftPivot),
        (leftVar d.src (T.leftIdx (foldArg leftPivot (g₁ + h))), !(g₁ + h) leftPivot)]

/-- Clauses emitted for one edge `d` at a single noise numerator `a`. -/
private def scaleClauses {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (d : Edge (β → γ)) (a : ℕ) : CNF ℕ :=
  T.rightQueries.flatMap fun f =>
    T.noiseDigits.flatMap fun r =>
      T.leftQueries.filterMap fun g₁ =>
        emitClause T leftPivot d a f r g₁

/-- Clauses emitted for a single Label Cover edge `d` across all noise numerators in `scales`. -/
private def edgeClauses {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (d : Edge (β → γ)) : CNF ℕ :=
  scales.flatMap (scaleClauses T leftPivot d)

/-- Fixed satisfiable 3-clause on three distinct variables, used when no edge clauses are
emitted. -/
private def trivialClause : Clause ℕ :=
  [(0, true), (1, true), (2, true)]

/-- **Håstad's unweighted two-sided folded Long Code reduction** from Label Cover to exact 3-CNF
with distinct variables per clause (`CNF ℕ`), falling back to `[trivialClause]` when no clauses are
emitted so the output formula is always nonempty. -/
def reduceSat {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (g : Graph (β → γ)) : CNF ℕ :=
  let clauses := g.edges.flatMap (edgeClauses T leftPivot scales)
  if clauses.isEmpty then [trivialClause] else clauses

/-! ### Structural properties: nonemptiness and distinct variables -/

private theorem foldArg_ne_add {β : Type} (x₀ : β) (g₁ h : β → Bool)
    (h0 : h ≠ 0) (h1 : h ≠ fun _ => true) :
    foldArg x₀ g₁ ≠ foldArg x₀ (g₁ + h) := by
  intro heq
  have hconst (x : β) : h x = h x₀ := by
    have hx := congrFun heq x
    simp only [foldArg, Pi.add_apply] at hx
    cases h1 : g₁ x <;> cases h2 : g₁ x₀ <;> cases h3 : h x <;> cases h4 : h x₀ <;>
      simp_all [Bool.add_eq_xor]
  cases hx₀ : h x₀
  · exact h0 (funext fun x => (hconst x).trans hx₀)
  · exact h1 (funext fun x => (hconst x).trans hx₀)

private theorem isExactThreeDistinct_emitClause {β γ : Type} [Fintype β] {q : ℕ}
    {T : Tables β γ q} (hT : T.Valid) {leftPivot : β} {d : Edge (β → γ)} {a : ℕ}
    {f : γ → Bool} {r : β → Fin q} {g₁ : β → Bool} {c : Clause ℕ}
    (hc : emitClause T leftPivot d a f r g₁ = some c) : c.IsExactThreeDistinct := by
  simp only [emitClause] at hc
  split_ifs at hc with hdeg
  obtain rfl := Option.some.inj hc
  rw [Clause.isExactThreeDistinct_iff]
  exact ⟨_, _, _, rfl, rightVar_ne_leftVar _ _ _ _, rightVar_ne_leftVar _ _ _ _, fun heq =>
    foldArg_ne_add leftPivot g₁ _ (not_or.1 hdeg).1 (not_or.1 hdeg).2
      (hT.leftIdx_injective (leftVar_inj heq).2)⟩

/-- Every clause emitted by `reduceSat` has three pairwise distinct variables. -/
theorem isExactThreeDistinct_reduceSat {β γ : Type} [Fintype β] {q : ℕ}
    {T : Tables β γ q} (hT : T.Valid) (leftPivot : β) (scales : List ℕ) (g : Graph (β → γ)) :
    (reduceSat T leftPivot scales g).IsExactThreeDistinct := by
  intro c hc
  simp only [reduceSat] at hc
  split_ifs at hc
  · exact List.mem_singleton.1 hc ▸ by decide
  · simp only [edgeClauses, scaleClauses, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hemit⟩ := hc
    exact isExactThreeDistinct_emitClause hT hemit

/-- The formula produced by `reduceSat` is always nonempty. -/
theorem length_reduceSat_pos {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (g : Graph (β → γ)) :
    0 < (reduceSat T leftPivot scales g).length := by
  simp only [reduceSat]
  split_ifs with h
  · simp [trivialClause]
  · exact List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 h))

/-! ### Evaluation and perfect completeness -/

private theorem eval_foldLit {α : Type} (x₀ : α) (idx : (α → Bool) → ℕ)
    (σ : ℕ → Bool) (f : α → Bool) :
    Literal.eval σ (idx (foldArg x₀ f), !f x₀) = foldTable x₀ (fun f' => σ (idx f')) f := by
  simp only [Literal.eval, foldArg, foldTable]
  cases f x₀ <;> simp

private theorem eval_emitClause_eq {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (σ : ℕ → Bool) {d : Edge (β → γ)} {a : ℕ}
    {f : γ → Bool} {r : β → Fin q} {g₁ : β → Bool} {c : Clause ℕ}
    (hc : emitClause T leftPivot d a f r g₁ = some c) :
    c.eval σ = (decodeRight T σ d.dst f || decodeLeft T leftPivot σ d.src g₁ ||
      decodeLeft T leftPivot σ d.src (g₁ + satMask d.constraint f (maskOfDigit a r))) := by
  simp only [emitClause] at hc
  split_ifs at hc
  obtain rfl := Option.some.inj hc
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false,
    eval_foldLit T.pivot (fun f' => rightVar d.dst (T.rightIdx f')),
    eval_foldLit leftPivot (fun g' => leftVar d.src (T.leftIdx g')),
    decodeRight, decodeLeft, Bool.or_assoc]
  rfl

/-- **Perfect completeness of `reduceSat`**: if a Label Cover labelling `(ℓ, r)` satisfies every
edge of `g`, then `reduceSat T leftPivot scales g` is satisfiable (hence has `unsatVal = 0`). -/
theorem satisfiable_reduceSat_of_satisfies {β γ : Type} [Fintype β] {q : ℕ}
    {T : Tables β γ q} (hT : T.Valid) (leftPivot : β) (scales : List ℕ) {g : Graph (β → γ)}
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    (reduceSat T leftPivot scales g).Satisfiable := by
  simp only [reduceSat]
  split_ifs
  · exact ⟨fun _ => true, by decide⟩
  · refine ⟨encodeTables T (fun w => longCode (r w)) (fun u => longCode (ℓ u)),
      (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    simp only [edgeClauses, scaleClauses, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨d, hd, a, _, f, _, r', _, g₁, _, hemit⟩ := hc
    rw [eval_emitClause_eq T leftPivot _ hemit,
      decodeRight_encodeTables hT (fun w => isOdd_longCode (r w)), decodeLeft,
      decodeLeft_encodeTables hT, (isOdd_longCode (ℓ d.src)).foldTable_eq leftPivot, ← hℓr d hd]
    exact satEval_longCode d.constraint f g₁ (maskOfDigit a r') (ℓ d.src)

/-! ### Unweighted counting and soundness transfer -/

section SoundnessTransfer

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Total number of unfiltered `(f, r, g₁)` triples per `(edge, scale)`. -/
private def triplesPerScale (β γ : Type) [Fintype β] [Fintype γ] (q : ℕ) : ℕ :=
  2 ^ Fintype.card γ * q ^ Fintype.card β * 2 ^ Fintype.card β

/-- Number of zero-mask triples dropped for edge `d` at scale `a`. -/
private def scaleDropZero (q : ℕ) (d : Edge (β → γ)) (a : ℕ) : ℕ :=
  (∑ f : γ → Bool, ∑ r : β → Fin q,
    if satMask d.constraint f (maskOfDigit a r) = 0 then 1 else 0) *
    Fintype.card (β → Bool)

/-- Number of all-ones-mask triples dropped for edge `d` at scale `a`. -/
private def scaleDropOne (q : ℕ) (d : Edge (β → γ)) (a : ℕ) : ℕ :=
  (∑ f : γ → Bool, ∑ r : β → Fin q,
    if satMask d.constraint f (maskOfDigit a r) = (fun _ => true) then 1 else 0) *
    Fintype.card (β → Bool)

/-- Number of unfiltered triples for `(d, a)` satisfied by `(B, A)`. -/
private def scaleAllSat (q : ℕ) (d : Edge (β → γ)) (a : ℕ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℕ :=
  ∑ f : γ → Bool, ∑ r : β → Fin q, ∑ g₁ : β → Bool,
    if B f || A g₁ || A (g₁ + satMask d.constraint f (maskOfDigit a r)) then 1 else 0

omit [DecidableEq β] [Fintype γ] [DecidableEq γ] in
private theorem filterMap_emitClause_eq {q : ℕ} (T : Tables β γ q) (leftPivot : β)
    (d : Edge (β → γ)) (a : ℕ) (f : γ → Bool) (r : β → Fin q) :
    T.leftQueries.filterMap (emitClause T leftPivot d a f r) =
      if satMask d.constraint f (maskOfDigit a r) = 0 ∨
          satMask d.constraint f (maskOfDigit a r) = (fun _ => true) then
        []
      else
        T.leftQueries.map fun g₁ =>
          [(rightVar d.dst (T.rightIdx (foldArg T.pivot f)), !f T.pivot),
            (leftVar d.src (T.leftIdx (foldArg leftPivot g₁)), !g₁ leftPivot),
            (leftVar d.src (T.leftIdx (foldArg leftPivot
              (g₁ + satMask d.constraint f (maskOfDigit a r)))),
              !(g₁ + satMask d.constraint f (maskOfDigit a r)) leftPivot)] := by
  split_ifs with hdeg
  · simp [emitClause, hdeg]
  · exact List.filterMap_eq_map_iff_forall_eq_some.2 fun g₁ _ => by simp [emitClause, hdeg]

private theorem length_scaleClauses_add_drops [Nonempty β] {q : ℕ} {T : Tables β γ q}
    (hT : T.Valid) (leftPivot : β) (d : Edge (β → γ)) (a : ℕ) :
    (scaleClauses T leftPivot d a).length + scaleDropOne q d a + scaleDropZero q d a =
      triplesPerScale β γ q := by
  have hleft := hT.leftQueries_nodup.length_eq_card_of_forall_mem hT.mem_leftQueries
  have hne01 : (0 : β → Bool) ≠ fun _ => true := fun h => by
    simpa using congrFun h (Classical.arbitrary β)
  simp only [scaleClauses, scaleDropOne, scaleDropZero, List.length_flatMap,
    hT.rightQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
      iff_of_true (hT.mem_rightQueries x) (mem_univ x),
    hT.noiseDigits_nodup.sum_map_eq_sum_of_mem_iff fun x =>
      iff_of_true (hT.mem_noiseDigits x) (mem_univ x),
    filterMap_emitClause_eq, Finset.sum_mul, ← sum_add_distrib]
  calc _ = ∑ _f : γ → Bool, ∑ _r : β → Fin q, Fintype.card (β → Bool) :=
        sum_congr rfl fun f _ => sum_congr rfl fun r _ => by split_ifs <;> simp_all [hne01.symm]
    _ = triplesPerScale β γ q := by
        simp only [sum_const, card_univ, smul_eq_mul, triplesPerScale, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, mul_assoc]

private theorem scaleDropZero_le {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) (d : Edge (β → γ))
    {minImg : ℕ} (himg : minImg ≤ (Finset.univ.image d.constraint).card) :
    (scaleDropZero q d a : ℝ) ≤ (1 / 2 : ℝ) ^ minImg * (triplesPerScale β γ q : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hprob := (prob_satMask_eq_zero_le d.constraint (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.2 ha) (by positivity))).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) himg)
  simp_rw [← expect_fin_lt_eq_bernoulliAverage hq ha, Fintype.expect_eq_sum_div_card,
    ← sum_div, div_div, mul_comm (Fintype.card (β → Fin q) : ℝ)] at hprob
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos))]
    at hprob
  have hmul := mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg (Fintype.card (β → Bool)))
  simp only [scaleDropZero, triplesPerScale, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] at hmul ⊢
  exact hmul.trans_eq (by ring)

private theorem scaleAllSat_eq_mul_satProb {q a : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (d : Edge (β → γ)) (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    (scaleAllSat q d a B A : ℝ) =
      (triplesPerScale β γ q : ℝ) * satProb d.constraint ((a : ℝ) / q) B A := by
  rw [show satProb d.constraint ((a : ℝ) / q) B A =
      𝔼 f : γ → Bool, 𝔼 r : β → Fin q, 𝔼 g₁ : β → Bool,
        if B f || A g₁ || A (g₁ + satMask d.constraint f (maskOfDigit a r)) then (1 : ℝ)
        else 0 from expect_congr rfl fun f _ => by
          simp_rw [← expect_fin_lt_eq_bernoulliAverage hq ha]
          rw [expect_comm]
          rfl]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div, scaleAllSat, triplesPerScale,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  field_simp

private theorem countSat_scaleClauses_add_dropOne_le {q : ℕ} {T : Tables β γ q} (hT : T.Valid)
    (leftPivot : β) (σ : ℕ → Bool) (d : Edge (β → γ)) (a : ℕ) :
    (scaleClauses T leftPivot d a).countP (Clause.eval σ) + scaleDropOne q d a ≤
      scaleAllSat q d a (decodeRight T σ d.dst) (decodeLeft T leftPivot σ d.src) := by
  simp only [scaleClauses, scaleDropOne, scaleAllSat, List.countP_flatMap, Function.comp_def,
    sum_mul,
    hT.rightQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
      iff_of_true (hT.mem_rightQueries x) (mem_univ x),
    hT.noiseDigits_nodup.sum_map_eq_sum_of_mem_iff fun x =>
      iff_of_true (hT.mem_noiseDigits x) (mem_univ x),
    ← sum_add_distrib]
  refine sum_le_sum fun f _ => sum_le_sum fun r _ => ?_
  rw [filterMap_emitClause_eq]
  by_cases h1 : satMask d.constraint f (maskOfDigit a r) = (fun _ => true)
  · have hodd (g₁ : β → Bool) :
        (decodeRight T σ d.dst f || decodeLeft T leftPivot σ d.src g₁ ||
          decodeLeft T leftPivot σ d.src (g₁ + fun _ => true)) = true := by
      rw [isOdd_decodeLeft T leftPivot σ d.src g₁]
      cases decodeRight T σ d.dst f <;> cases decodeLeft T leftPivot σ d.src g₁ <;> rfl
    simp [h1, hodd]
  · by_cases h0 : satMask d.constraint f (maskOfDigit a r) = 0
    · simp [h0, (h0 ▸ h1 : (0 : β → Bool) ≠ fun _ => true)]
    · simp only [h0, h1, or_self, ↓reduceIte, zero_mul, add_zero,
        ← List.sum_map_eq_countP (fun _ _ => rfl), List.map_map,
        hT.leftQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
          iff_of_true (hT.mem_leftQueries x) (mem_univ x),
        Function.comp_apply, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        eval_foldLit T.pivot (fun f' => rightVar d.dst (T.rightIdx f')),
        eval_foldLit leftPivot (fun g' => leftVar d.src (T.leftIdx g')),
        decodeRight, decodeLeft, Bool.or_assoc]
      exact le_rfl

private theorem countSat_div_add_countUnsat_div {φ : CNF ℕ} (hφ : 0 < φ.length) (σ : ℕ → Bool) :
    (φ.countP (Clause.eval σ) : ℝ) / φ.length + (φ.countUnsat σ : ℝ) / φ.length = 1 := by
  rw [← add_div, ← Nat.cast_add,
    show φ.countP (Clause.eval σ) + φ.countUnsat σ = φ.length from
      (List.length_eq_countP_add_countP (Clause.eval σ)).symm,
    div_self (Nat.cast_pos.2 hφ).ne']

/-- **Soundness transfer of Håstad's two-sided folded SAT reduction (per assignment)**: on a
nonempty Label Cover instance `g` whose edge projections all have image size at least
`minImg > 0`, for any nonempty list of noise numerators `scales` with `a ≤ q` and every assignment
`σ : ℕ → Bool`, the fraction of clauses of `reduceSat T leftPivot scales g` satisfied by `σ` is at
most the average of `satProb` over `scales` and `g.edges` on the decoded folded tables
`(decodeRight T σ, decodeLeft T leftPivot σ)`, divided by `1 - (1 / 2) ^ minImg`. -/
theorem one_sub_countUnsat_reduceSat_div_length_le {q : ℕ} (hq : 0 < q)
    {T : Tables β γ q} (hT : T.Valid) (leftPivot : β) {scales : List ℕ} (hscales : scales ≠ [])
    (ha : ∀ a ∈ scales, a ≤ q) {g : Graph (β → γ)} (hg : g.edges ≠ []) {minImg : ℕ}
    (hmin : 0 < minImg) (himg : ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card)
    (σ : ℕ → Bool) :
    1 - ((reduceSat T leftPivot scales g).countUnsat σ : ℝ) /
        (reduceSat T leftPivot scales g).length ≤
      ((scales.map fun a : ℕ =>
          𝔼 i : Fin g.edges.length,
            satProb g.edges[i].constraint ((a : ℝ) / q)
              (decodeRight T σ g.edges[i].dst)
              (decodeLeft T leftPivot σ g.edges[i].src)).sum /
        scales.length) / (1 - (1 / 2 : ℝ) ^ minImg) := by
  have : Nonempty β := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil g.edges hg
    obtain ⟨_, hx⟩ := Finset.card_pos.1 (hmin.trans_le (himg d hd))
    exact ⟨(Finset.mem_image.1 hx).choose⟩
  let clauses : CNF ℕ := g.edges.flatMap (edgeClauses T leftPivot scales)
  let D₁ : ℕ := (g.edges.map fun d => (scales.map (scaleDropOne q d)).sum).sum
  let w : ℝ := (1 / 2 : ℝ) ^ minImg
  let M : ℝ := triplesPerScale β γ q
  let N : ℝ := (g.edges.length : ℝ) * (scales.length : ℝ) * M
  let P : ℝ := (scales.map fun a : ℕ => 𝔼 i : Fin g.edges.length,
    satProb g.edges[i].constraint ((a : ℝ) / q)
      (decodeRight T σ g.edges[i].dst)
      (decodeLeft T leftPivot σ g.edges[i].src)).sum / scales.length
  have h1w : 0 < 1 - w := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) hmin.ne')
  have hge_pos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hg)
  have hsc_pos : (0 : ℝ) < scales.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hscales)
  have hN_pos : 0 < N := by
    simp only [N, M, triplesPerScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hlen_ge : (1 - w) * N ≤ (clauses.length : ℝ) + (D₁ : ℝ) := by
    rw [show (1 - w) * N = (g.edges.map fun _ => (scales.map fun _ => (1 - w) * M).sum).sum by
      simp only [N, List.map_const', List.sum_replicate, nsmul_eq_mul]
      ring]
    simp only [clauses, D₁, List.length_flatMap, edgeClauses, Nat.cast_list_sum,
      List.map_map, Function.comp_def, ← List.sum_map_add]
    refine List.sum_le_sum fun d hd => List.sum_le_sum fun a ha' => ?_
    have hsum : ((scaleClauses T leftPivot d a).length : ℝ) + (scaleDropOne q d a : ℝ) +
        (scaleDropZero q d a : ℝ) = M := by
      dsimp only [M]
      exact_mod_cast length_scaleClauses_add_drops hT leftPivot d a
    linarith [scaleDropZero_le hq (ha a ha') d (himg d hd)]
  have hsat_le : (clauses.countP (Clause.eval σ) : ℝ) + (D₁ : ℝ) ≤ N * P := by
    simp only [clauses, D₁, List.countP_flatMap, edgeClauses, Nat.cast_list_sum, List.map_map,
      Function.comp_def, ← List.sum_map_add]
    conv_lhs => rw [← List.ofFn_getElem (xs := g.edges), List.map_ofFn, List.sum_ofFn]
    dsimp only [Function.comp_apply]
    refine (Finset.sum_le_sum (g := fun i : Fin g.edges.length => (scales.map fun a : ℕ => M *
        satProb g.edges[i].constraint ((a : ℝ) / q) (decodeRight T σ g.edges[i].dst)
          (decodeLeft T leftPivot σ g.edges[i].src)).sum) fun i _ =>
        List.sum_le_sum fun a ha' => ?_).trans_eq ?_
    · rw [← Nat.cast_add]
      exact (Nat.cast_le.2
        (countSat_scaleClauses_add_dropOne_le hT leftPivot σ g.edges[i] a)).trans_eq
        (scaleAllSat_eq_mul_satProb hq (ha a ha') g.edges[i] _ _)
    · dsimp only [N, P]
      rw [← List.ofFn_getElem (xs := scales)]
      simp only [List.map_ofFn, List.sum_ofFn, List.length_ofFn, Function.comp_apply,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      field_simp
  by_cases hcl : clauses.isEmpty = true
  · simp only [List.isEmpty_iff.1 hcl, List.length_nil, List.countP_nil, Nat.cast_zero,
      zero_add] at hlen_ge hsat_le
    exact (sub_le_self (1 : ℝ) (by positivity)).trans ((le_div_iff₀ h1w).2 (by nlinarith))
  · have hcl_pos : 0 < clauses.length :=
      List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hcl))
    have hdiv : (clauses.countP (Clause.eval σ) : ℝ) / clauses.length ≤ P / (1 - w) :=
      (div_le_div_iff₀ (Nat.cast_pos.2 hcl_pos) h1w).2 <| le_of_mul_le_mul_left
        (by nlinarith [Nat.cast_nonneg (α := ℝ) D₁,
          Nat.cast_le (α := ℝ).2 (List.countP_le_length (l := clauses) (p := Clause.eval σ))])
        hN_pos
    rw [show reduceSat T leftPivot scales g = clauses by simp [reduceSat, hcl, clauses]]
    linarith [countSat_div_add_countUnsat_div hcl_pos σ]

/-- **Soundness transfer of Håstad's two-sided folded SAT reduction (`unsatVal` form)**: if every
pair of folded (odd) right and left tables `(B, A)` achieves average `satProb` at most `M` across
`scales` (with `a ≤ q`) and `g.edges` (with projection image size at least `minImg > 0`), then
`1 - (reduceSat T leftPivot scales g).unsatVal ≤ M / (1 - (1 / 2) ^ minImg)`. -/
theorem one_sub_unsatVal_reduceSat_le {q : ℕ} (hq : 0 < q)
    {T : Tables β γ q} (hT : T.Valid) (leftPivot : β) {scales : List ℕ} (hscales : scales ≠ [])
    (ha : ∀ a ∈ scales, a ≤ q) {g : Graph (β → γ)} (hg : g.edges ≠ []) {minImg : ℕ}
    (hmin : 0 < minImg) (himg : ∀ d ∈ g.edges, minImg ≤ (Finset.univ.image d.constraint).card)
    {M : ℝ}
    (hM : ∀ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
      (∀ w, IsOdd (B w)) → (∀ u, IsOdd (A u)) →
      (scales.map fun a : ℕ =>
          𝔼 i : Fin g.edges.length,
            satProb g.edges[i].constraint ((a : ℝ) / q)
              (B g.edges[i].dst) (A g.edges[i].src)).sum / scales.length ≤ M) :
    1 - (reduceSat T leftPivot scales g).unsatVal ≤ M / (1 - (1 / 2 : ℝ) ^ minImg) := by
  have h1w : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ minImg :=
    sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) hmin.ne')
  refine sub_le_comm.mp ((CNF.le_unsatVal_iff _).2 fun σ => sub_le_comm.mp ?_)
  exact (one_sub_countUnsat_reduceSat_div_length_le hq hT leftPivot hscales ha hg hmin himg σ).trans
    (div_le_div_of_nonneg_right
      (hM _ _ (isOdd_decodeRight T σ) (isOdd_decodeLeft T leftPivot σ)) h1w.le)

end SoundnessTransfer

/-! ### Polynomial-time computability -/

section PolyTime

/-- Edge-local clause template, depending only on the finite projection `π : β → γ`. -/
private structure ClauseTemplate where
  rightIdx : ℕ
  rightPol : Bool
  leftIdx₁ : ℕ
  leftPol₁ : Bool
  leftIdx₂ : ℕ
  leftPol₂ : Bool

private enc_structure encClauseTemplate : ClauseTemplate where
  rightIdx : encUnary, rightPol : encBool,
  leftIdx₁ : encUnary, leftPol₁ : encBool,
  leftIdx₂ : encUnary, leftPol₂ : encBool

private def emitTemplate {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (π : β → γ) (a : ℕ) (f : γ → Bool)
    (r : β → Fin q) (g₁ : β → Bool) : Option ClauseTemplate :=
  let h := satMask π f (maskOfDigit a r)
  if h = 0 ∨ h = (fun _ => true) then none
  else
    some
      ⟨T.rightIdx (foldArg T.pivot f), !f T.pivot,
        T.leftIdx (foldArg leftPivot g₁), !g₁ leftPivot,
        T.leftIdx (foldArg leftPivot (g₁ + h)), !(g₁ + h) leftPivot⟩

private def edgeTemplates {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (π : β → γ) : List ClauseTemplate :=
  scales.flatMap fun a =>
    T.rightQueries.flatMap fun f =>
      T.noiseDigits.flatMap fun r =>
        T.leftQueries.filterMap fun g₁ =>
          emitTemplate T leftPivot π a f r g₁

private def instantiateTemplate {C : Type} (d : Edge C) (t : ClauseTemplate) : Clause ℕ :=
  [(rightVar d.dst t.rightIdx, t.rightPol),
    (leftVar d.src t.leftIdx₁, t.leftPol₁),
    (leftVar d.src t.leftIdx₂, t.leftPol₂)]

private theorem edgeClauses_eq_map_templates {β γ : Type} [Fintype β] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (d : Edge (β → γ)) :
    edgeClauses T leftPivot scales d =
      (edgeTemplates T leftPivot scales d.constraint).map (instantiateTemplate d) := by
  have hemit (a : ℕ) (f : γ → Bool) (r : β → Fin q) (g₁ : β → Bool) :
      (emitTemplate T leftPivot d.constraint a f r g₁).map (instantiateTemplate d) =
        emitClause T leftPivot d a f r g₁ := by
    dsimp only [emitTemplate, emitClause, instantiateTemplate]
    split_ifs <;> rfl
  unfold edgeClauses scaleClauses
  simp only [edgeTemplates, List.map_flatMap, List.map_filterMap, hemit]

/-- **Håstad's two-sided folded SAT reduction is polynomial-time** for fixed finite label sets
`β, γ`, fixed denominator `q`, fixed finite tables `T`, fixed `leftPivot`, and fixed `scales`, from
`Graph.encoding (encPi encG)` (unary endpoints, complete projection tables) to `encCNF` (binary
variable indices). -/
@[fun_prop]
theorem isPolyTime_reduceSat {β γ : Type} [Fintype β] [Finite γ] {q : ℕ}
    (T : Tables β γ q) (leftPivot : β) (scales : List ℕ) (encG : γ ↪ List Bool) :
    ComputableInPolyTime (reduceSat T leftPivot scales)
      (Graph.encoding (encPi encG)) encCNF := by
  unfold encCNF
  have htpl : ComputableInPolyTime (edgeTemplates T leftPivot scales) (encPi encG)
      (encList encClauseTemplate) := .of_finite _
  have hedge : ComputableInPolyTime (edgeClauses T leftPivot scales)
      (Edge.encoding (encPi encG)) (encList (encList (encProd encNat encBool))) := by
    rw [show edgeClauses T leftPivot scales = fun d =>
        (edgeTemplates T leftPivot scales d.constraint).map (instantiateTemplate d)
      from funext (edgeClauses_eq_map_templates T leftPivot scales)]
    polytime [instantiateTemplate]
  have hclauses : ComputableInPolyTime
      (fun g : Graph (β → γ) => g.edges.flatMap (edgeClauses T leftPivot scales))
      (Graph.encoding (encPi encG)) (encList (encList (encProd encNat encBool))) := by polytime
  exact ComputableInPolyTime.ite ((ComputableInPolyTime.listIsEmpty' _).comp hclauses)
    (.const [trivialClause]) hclauses

end PolyTime

/-! ### Concrete boundary and non-vacuity witnesses -/

/-- Boundary witness on `Bool → Bool` with `Tables.ofFintype`: `reduceSat` preserves
`IsExactThreeDistinct`, emits clauses directly before fallback on `id` at `scales = [1]`,
satisfies the output via `satisfiable_reduceSat_of_satisfies`, and falls back to `[trivialClause]`
on a constant projection at `a = 0` as well as at the all-ones boundary `a = q`. -/
private example :
    let T := Tables.ofFintype (β := Bool) (γ := Bool) 4 false
    let g : Graph (Bool → Bool) := ⟨2, [⟨0, 1, id⟩]⟩
    let gConst : Graph (Bool → Bool) := ⟨2, [⟨0, 1, fun _ => false⟩]⟩
    (reduceSat T false [1] g).IsExactThreeDistinct ∧
      0 < (g.edges.flatMap (edgeClauses T false [1])).length ∧
      (reduceSat T false [1] g).Satisfiable ∧
      reduceSat T false [0] gConst = [trivialClause] ∧
      reduceSat T false [4] g = [trivialClause] := by
  intro T g gConst
  have hT : T.Valid := Tables.valid_ofFintype 4 false
  have hconst_none (f : Bool → Bool) (r : Bool → Fin 4) (g₁ : Bool → Bool) :
      emitClause T false ⟨0, 1, fun _ => false⟩ 0 f r g₁ = none := by
    have hdeg : satMask (fun _ => false) f (maskOfDigit 0 r) = 0 ∨
        satMask (fun _ => false) f (maskOfDigit 0 r) = (fun _ => true) := by
      cases hf : f false
      · exact Or.inr (funext fun _ => by simp [satMask, maskOfDigit, hf])
      · exact Or.inl (funext fun _ => by simp [satMask, maskOfDigit, hf, Bool.zero_eq_false])
    simp [emitClause, hdeg]
  have hall_none (f : Bool → Bool) (r : Bool → Fin 4) (g₁ : Bool → Bool) :
      emitClause T false ⟨0, 1, id⟩ 4 f r g₁ = none := by
    have h1 : satMask (id : Bool → Bool) f (maskOfDigit 4 r) = (fun _ => true) :=
      funext fun x => by simp [satMask, maskOfDigit, (r x).isLt]
    simp [emitClause, h1]
  have hfallback0 : reduceSat T false [0] gConst = [trivialClause] := by
    have hempty : gConst.edges.flatMap (edgeClauses T false [0]) = [] := by
      simp [gConst, edgeClauses, scaleClauses, hconst_none]
    simp [reduceSat, hempty]
  have hfallback4 : reduceSat T false [4] g = [trivialClause] := by
    have hempty : g.edges.flatMap (edgeClauses T false [4]) = [] := by
      simp [g, edgeClauses, scaleClauses, hall_none]
    simp [reduceSat, hempty]
  refine ⟨isExactThreeDistinct_reduceSat hT false [1] g, ?_,
    satisfiable_reduceSat_of_satisfies hT false [1] (ℓ := fun _ => false) (r := fun _ => false)
      (fun _ hd => List.mem_singleton.1 hd ▸ rfl), hfallback0, hfallback4⟩
  have hnotdeg : ¬(satMask (id : Bool → Bool) id (maskOfDigit 1 fun _ => (1 : Fin 4)) = 0 ∨
      satMask (id : Bool → Bool) id (maskOfDigit 1 fun _ => (1 : Fin 4)) = fun _ => true) := by
    rintro (h0 | h1)
    · simpa [satMask, maskOfDigit] using congrFun h0 false
    · simpa [satMask, maskOfDigit] using congrFun h1 true
  have hc :
      (emitClause T false ⟨0, 1, id⟩ 1 id (fun _ => (1 : Fin 4)) (fun _ => false)).isSome := by
    simp [emitClause, hnotdeg]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  exact List.length_pos_of_mem <| List.mem_flatMap.2 ⟨⟨0, 1, id⟩, by simp [g],
    List.mem_flatMap.2 ⟨1, by simp,
      List.mem_flatMap.2 ⟨id, hT.mem_rightQueries _,
        List.mem_flatMap.2 ⟨fun _ => (1 : Fin 4), hT.mem_noiseDigits _,
          List.mem_filterMap.2 ⟨fun _ => false, hT.mem_leftQueries _, hc⟩⟩⟩⟩⟩

/-- Non-vacuity and non-triviality of `one_sub_unsatVal_reduceSat_le` in the intended regime: at
`minImg = 4` on `Fin 4 → Fin 4` with `q = 4` and `scales = [1]`, all hypotheses hold and the
soundness-transfer upper bound `(7 / 8) / (1 - (1 / 2) ^ 4) = 14 / 15` is strictly below `1`. -/
private example :
    let T := Tables.ofFintype (β := Fin 4) (γ := Fin 4) 4 (0 : Fin 4)
    let g : Graph (Fin 4 → Fin 4) := ⟨2, [⟨0, 1, id⟩]⟩
    T.Valid ∧ (0 < 4) ∧ ([1] ≠ ([] : List ℕ)) ∧ (∀ a ∈ [1], a ≤ 4) ∧ g.edges ≠ [] ∧
      (0 < 4) ∧ (∀ d ∈ g.edges, 4 ≤ (Finset.univ.image d.constraint).card) ∧
      (7 / 8 : ℝ) / (1 - (1 / 2 : ℝ) ^ 4) < 1 := by
  refine ⟨Tables.valid_ofFintype 4 0, by norm_num, by simp, by simp, by simp, by norm_num, ?_,
    by norm_num⟩
  intro d hd
  simp only [List.mem_singleton] at hd
  subst hd
  simp

end Cslib.PCP.Hastad.SatReduction
