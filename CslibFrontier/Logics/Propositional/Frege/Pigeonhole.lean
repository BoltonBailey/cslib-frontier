/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import CslibFrontier.Logics.Propositional.Frege.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Pigeonhole
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.Frege.Counting
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.NatLog

/-!
# Polynomial-size Frege refutations of the pigeonhole principle

This module proves that the propositional pigeonhole formula `PHP^{n+1}_n`
(`Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`, encoded as Frege hypotheses via
`Cslib.Logic.PL.Clause.toFormula`) has polynomial AST-size Frege refutations, following
[Buss][Buss1987] (§2 pp. 917–918, §3 p. 918, §4 Lemmas 5–6 and Main Theorem 7 pp. 923–925, and
Theorem 10 p. 926), and pairs this upper bound with the exponential resolution lower bound
`Cslib.Logic.PL.CNF.two_pow_le_of_refutableInSize_pigeonhole` (proved via the simplified bottleneck
argument of [Beame and Pitassi, §2–§3, pp. 275–277; Theorem 2, p. 277][BeamePitassi1996], after
[Haken][Haken1985]) to establish an unconditional exponential separation between Frege and
resolution, including ruling out any polynomially bounded translation from Frege AST size to
resolution line count
(`Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole`).

## Source mapping and model choices

* **Formula encoding**: [Buss, §3, p. 918][Buss1987] proves the pigeonhole principle as a
  tautology; here we refute the unsatisfiable non-onto CNF `CNF.pigeonhole (n + 1) n`, whose
  clauses assert that every row (pigeon) is inhabited and every column (hole) has at most one true
  entry (allowing a pigeon to occupy more than one hole). The translation `Clause.toFormula`
  preserves Boolean semantics (`Clause.eval_toFormula`).
* **Proof system and counting strategy**: we work in the native Hilbert-style Frege calculus
  `Cslib.Logic.PL.Frege` with bundled CNF hypotheses `(CNF.pigeonhole (n + 1) n).map
  Clause.toFormula`, using a hole-first inductive invariant, balanced binary trees of ripple-carry
  adders (`Cslib.Logic.PL.Frege.countBits`, whose valuation semantics is
  `Cslib.Logic.PL.Frege.lsbValue_map_countBits`), and quantitative Kalmár truth-table instantiation
  (`Cslib.Logic.PL.Frege.derivableInLinesAndFormulaSize_of_valid`) in place of Buss's carry-save
  addition.
* **Size measures and lower-bound route**: [Buss, §2, pp. 917–918][Buss1987] counts printed
  formula symbols including the digits of variable indices, whereas Lean's `Frege.proofSize` counts
  each atom as one AST node (`Proposition.size`). Variable coordinates add at most a logarithmic
  name-length factor, and the explicit numeric bound `2 ^ 92 * (n + 2) ^ 20` is for AST node count.
  On the resolution side, `CNF.RefutableInSize` counts clause lines; the imported `2 ^ (n / 24)`
  lower bound uses the [Beame–Pitassi][BeamePitassi1996] simplification (§2–§3, pp. 275–277;
  Theorem 2, p. 277) with a different constant and floor, retaining [Haken][Haken1985] as
  historical attribution.

## Proof outline

Write `p_{i, j}` for the atom `(i, j) : Fin (n + 1) × Fin n` ("pigeon `i` sits in hole `j`"), and
let `qf n i ℓ` be `p_{i, 0} ∨ ⋯ ∨ p_{i, ℓ - 1}` ("pigeon `i` sits in one of the first `ℓ` holes").
Choosing tree height `D` with `n + 1 ≤ 2 ^ D ≤ 2 * (n + 1)`, the balanced adder tree
`Cslib.Logic.PL.Frege.countBits` counts the vector `(qf n i ℓ)_{i ≤ n}` in `D + 1` bits of
polynomial formula size. From the Frege hypotheses
`(CNF.pigeonhole (n + 1) n).map Clause.toFormula`:

1. **Initialization**: every `qf n i 0` is `⊥`, so `derivableInLinesAndFormulaSize_count_const` and
   `derivableInLinesAndFormulaSize_le_init` derive the count invariant `A_0 ≤ 0 + [⊥]`.
2. **Hole-by-hole induction**: to pass from phase `ℓ` to phase `ℓ + 1`, step through the hybrid
   vectors in which pigeons `i < t` already use `qf n i (ℓ + 1)`. Consecutive hybrids differ at a
   single leaf `t`, so `derivableInLinesAndFormulaSize_count_inc_single_bit`, the hole axioms
   `¬(p_{t, ℓ} ∧ (p_{0, ℓ} ∨ ⋯ ∨ p_{t - 1, ℓ}))`, and `derivableInLinesAndFormulaSize_le_step`
   advance the invariant `A_{ℓ, t} ≤ ℓ + [p_{0, ℓ} ∨ ⋯ ∨ p_{t - 1, ℓ}]`, and
   `derivableInLinesAndFormulaSize_le_weaken` closes each phase, yielding `A_n ≤ n + [⊥]`.
3. **Pigeon axioms**: each pigeon clause `(CNF.pigeonClause n i).toFormula` yields `qf n i n` in
   `O(n²)` Frege lines, so `derivableInLinesAndFormulaSize_count_const` derives `A_n = n + 1`.
4. **Contradiction and size bound**: `derivableInLinesAndFormulaSize_le_contra` derives `⊥` from
   `A_n ≤ n + [⊥]` and `A_n = n + 1`. Multiplying the line and width budgets bounds the total AST
   size `Frege.proofSize L` by `2 ^ 92 * (n + 2) ^ 20`.

## Main results

* `Cslib.Logic.PL.CNF.exists_frege_refutation_pigeonhole_poly`: for every `n`,
  `CNF.pigeonhole (n + 1) n` has a Frege refutation of AST size at most `2 ^ 92 * (n + 2) ^ 20`
  ([Buss, Main Theorem 7 and Theorem 10][Buss1987]).
* `Cslib.Logic.PL.CNF.two_pow_le_of_forall_frege_refutableInSize_pigeonhole` and
  `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole`: quantitative
  and asymptotic separation mirroring `Cslib.Logic.PL.CuttingPlanes.Separation`: no polynomially
  bounded function `f` maps Frege AST refutation size on `PHP^{n+1}_n` to resolution line count.

## References

* [S. R. Buss, *Polynomial size proofs of the propositional pigeonhole principle*][Buss1987]
* [P. Beame, T. Pitassi, *Simplified and improved resolution lower bounds*][BeamePitassi1996]
* [A. Haken, *The intractability of resolution*][Haken1985]
-/

public section

namespace Cslib.Logic.PL

open Frege Frege.Formula

namespace CNF

/-! ### Pigeonhole formulas, hybrid leaf vectors, and budgets -/

/-- Hypotheses corresponding to the clauses of `PHP^{n+1}_n`. -/
private abbrev phpΓ (n : ℕ) : List (Formula (Fin (n + 1) × Fin n)) :=
  (pigeonhole (n + 1) n).map Clause.toFormula

/-- Variable `p_{i, j}` ("pigeon `i` sits in hole `j`"), defaulting to `⊥` out of range. -/
private def pv (n i j : ℕ) : Formula (Fin (n + 1) × Fin n) :=
  if h : i < n + 1 ∧ j < n then var (⟨i, h.1⟩, ⟨j, h.2⟩) else ⊥

private theorem pv_size (n i j : ℕ) : (pv n i j).size = 1 := by
  unfold pv
  split <;> rfl

private theorem pv_eq {n i j : ℕ} (hi : i < n + 1) (hj : j < n) :
    pv n i j = var (⟨i, hi⟩, ⟨j, hj⟩) := by
  unfold pv
  simp only [hi, hj, and_self, ↓reduceDIte]

/-- Left-associated prefix disjunction `f 0 ∨ ⋯ ∨ f (k - 1)`, with `⊥` at `0`. -/
private def prefixOr {V : Type*} (f : ℕ → Formula V) : ℕ → Formula V
  | 0 => ⊥
  | k + 1 => .or (prefixOr f k) (f k)

private theorem prefixOr_size {V : Type*} (f : ℕ → Formula V) (hf : ∀ k, (f k).size = 1) :
    ∀ k : ℕ, (prefixOr f k).size = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp only [prefixOr, Proposition.size, prefixOr_size f hf k, hf]; omega

/-- `qf n i ℓ`: pigeon `i` sits in one of the first `ℓ` holes, `p_{i, 0} ∨ ⋯ ∨ p_{i, ℓ - 1}`. -/
private abbrev qf (n i : ℕ) : ℕ → Formula (Fin (n + 1) × Fin n) := prefixOr (pv n i)

private theorem qf_size (n i ℓ : ℕ) : (qf n i ℓ).size = 2 * ℓ + 1 :=
  prefixOr_size (pv n i) (pv_size n i) ℓ

/-- `Pf n ℓ t`: one of the first `t` pigeons sits in hole `ℓ`, `p_{0, ℓ} ∨ ⋯ ∨ p_{t - 1, ℓ}`. -/
private abbrev Pf (n ℓ : ℕ) : ℕ → Formula (Fin (n + 1) × Fin n) := prefixOr (fun t => pv n t ℓ)

private theorem Pf_size (n ℓ t : ℕ) : (Pf n ℓ t).size = 2 * t + 1 :=
  prefixOr_size (fun t => pv n t ℓ) (fun t => pv_size n t ℓ) t

/-- Hybrid leaf vector between phases `ℓ` and `ℓ + 1`: pigeons `i < t` use `qf n i (ℓ + 1)`,
remaining pigeons use `qf n i ℓ`, and padding leaves are `⊥`. -/
private def hyb (n ℓ t : ℕ) : ℕ → Formula (Fin (n + 1) × Fin n) :=
  fun i => if i < n + 1 then (if i < t then qf n i (ℓ + 1) else qf n i ℓ) else ⊥

private theorem hyb_size {n ℓ : ℕ} (hℓ : ℓ ≤ n) (t i : ℕ) : (hyb n ℓ t i).size ≤ 2 * n + 3 := by
  circuit_bound [hyb, qf_size, Proposition.size]

private theorem hyb_succ_agree (n ℓ t i : ℕ) (hi : i ≠ t) : hyb n ℓ t i = hyb n ℓ (t + 1) i := by
  unfold hyb
  rcases Nat.lt_or_ge i t with h | h
  · have h' : i < t + 1 := by omega
    simp only [h, h', ↓reduceIte]
  · have h₁ : ¬ i < t := by omega
    have h₂ : ¬ i < t + 1 := by omega
    simp only [h₁, h₂, ↓reduceIte]

private theorem hyb_at {n t : ℕ} (ℓ : ℕ) (ht : t < n + 1) : hyb n ℓ t t = qf n t ℓ := by
  unfold hyb
  simp only [ht, Nat.lt_irrefl, ↓reduceIte]

private theorem hyb_succ_at {n t : ℕ} (ℓ : ℕ) (ht : t < n + 1) :
    hyb n ℓ (t + 1) t = qf n t (ℓ + 1) := by
  unfold hyb
  simp only [ht, Nat.lt_succ_self, ↓reduceIte]

private theorem hyb_full (n ℓ i : ℕ) : hyb n ℓ (n + 1) i = hyb n (ℓ + 1) 0 i := by
  unfold hyb
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · simp only [h, Nat.not_lt_zero, ↓reduceIte]
  · have h₁ : ¬ i < n + 1 := by omega
    simp only [h₁, ↓reduceIte]

private theorem hyb_zero_lt {n i : ℕ} (ℓ : ℕ) (hi : i < n + 1) : hyb n ℓ 0 i = qf n i ℓ := by
  unfold hyb
  simp only [hi, Nat.not_lt_zero, ↓reduceIte]

private theorem hyb_ge {n i : ℕ} (ℓ t : ℕ) (hi : ¬ i < n + 1) : hyb n ℓ t i = ⊥ := by
  unfold hyb
  simp only [hi, ↓reduceIte]

private theorem hyb_zero_zero (n i : ℕ) : hyb n 0 0 i = ⊥ := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · rw [hyb_zero_lt 0 h]; rfl
  · exact hyb_ge 0 0 (by omega)

/-- Bit-size budget for the counting tree at height `D`. -/
private def phpE (n D : ℕ) : ℕ := 2 * 90 ^ D * (2 * n + 3)

/-- Width budget for the pigeonhole refutation at height `D`. -/
private def phpW (n D : ℕ) : ℕ := countWidth D (phpE n D)

private theorem le_phpE (n D : ℕ) : 2 * (2 * n + 3) ≤ phpE n D := by
  have h₁ : 2 * 1 ≤ 2 * 90 ^ D := Nat.mul_le_mul_left 2 (Nat.pow_pos (by decide))
  have h₂ : 2 * 1 * (2 * n + 3) ≤ 2 * 90 ^ D * (2 * n + 3) := Nat.mul_le_mul_right _ h₁
  unfold phpE
  omega

private theorem le_phpW (n D : ℕ) : 1000 * n + 10000 ≤ phpW n D := by
  have hE := le_phpE n D
  have hpow : 16 ≤ 2 ^ (2 * D + 4) := by nat_log
  have htt : 16 * (2 * phpE n D + 8) ≤ ttSize D (phpE n D) :=
    Nat.mul_le_mul_right _ hpow
  unfold phpW countWidth
  omega

private theorem hyb_sizeOK {n ℓ : ℕ} (hℓ : ℓ ≤ n) (t D : ℕ) :
    CountSizeOK (hyb n ℓ t) D (phpE n D) :=
  countSizeOK_of_leaf (hyb_size hℓ t) D

private def Cv (n D ℓ t : ℕ) : List (Formula (Fin (n + 1) × Fin n)) :=
  countBits (hyb n ℓ t) D 0

private def Kinv (n D ℓ t : ℕ) : Formula (Fin (n + 1) × Fin n) :=
  Formula.leAddNat ℓ (Pf n ℓ t) (Cv n D ℓ t)

private theorem Cv_length (n D ℓ t : ℕ) : (Cv n D ℓ t).length = D + 1 :=
  countBits_length _ D 0

private theorem Cv_size {n ℓ : ℕ} (hℓ : ℓ ≤ n) (t D : ℕ) : ∀ x ∈ Cv n D ℓ t, x.size ≤ phpE n D :=
  hyb_sizeOK hℓ t D D (Nat.le_refl D) 0

private theorem Cv_full (n D ℓ : ℕ) : Cv n D ℓ (n + 1) = Cv n D (ℓ + 1) 0 :=
  countBits_congr _ _ D 0 fun i _ _ => hyb_full n ℓ i

private theorem countP_range'_lt (m : ℕ) :
    ∀ len : ℕ, (List.range' 0 len).countP (fun i => decide (i < m)) = min m len
  | 0 => by simp
  | len + 1 => by
    rw [List.range'_concat, List.countP_append, countP_range'_lt m len, Nat.zero_add,
      List.countP_cons, List.countP_nil]
    by_cases h : len < m <;> simp [h] <;> omega

/-! ### Elementary Hilbert derivations from the pigeon and hole clauses -/

/-- Detach all antecedents `Δ` from `imps Δ ψ` in `n₀ + Δ.length * (n₁ + 1)` lines. -/
private theorem imps_elim_width {V : Type*} {Γ : List (Formula V)} {ψ : Formula V}
    {n₁ w₁ : ℕ} :
    ∀ (Δ : List (Formula V)) {n₀ w₀ : ℕ},
      DerivableInLinesAndFormulaSize Γ (imps Δ ψ) n₀ w₀ →
      (∀ δ ∈ Δ, DerivableInLinesAndFormulaSize Γ δ n₁ w₁) →
      DerivableInLinesAndFormulaSize Γ ψ (n₀ + Δ.length * (n₁ + 1)) (max w₀ w₁)
  | [], _, _, h, _ => h.mono (by omega) (le_max_left _ _)
  | a :: Δ, n₀, w₀, h, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hstep := h.mp ha
    have hrec := imps_elim_width Δ hstep fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    refine hrec.mono ?_ ?_
    · simp only [List.length_cons, Nat.succ_mul]; omega
    · exact max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)

/-- `p_{i, j} → qf n i m` for every `j < m`, in `7 * m + 1` lines of width `12 * m + 20`. -/
private theorem pv_imp_qf {n : ℕ} {Γ : List (Formula (Fin (n + 1) × Fin n))} (i j : ℕ) :
    ∀ m : ℕ, j < m →
      DerivableInLinesAndFormulaSize Γ (imp (pv n i j) (qf n i m)) (7 * m + 1) (12 * m + 20)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    have hp := pv_size n i j
    have hq := qf_size n i m
    have hpm := pv_size n i m
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
    · have ih := pv_imp_qf (n := n) (Γ := Γ) i j m hlt
      have hL := DerivableInLinesAndFormulaSize.ax (Γ := Γ) (IsAxiom.orIntroL (qf n i m) (pv n i m))
      refine (ih.trans hL).mono (by omega) ?_
      simp only [Proposition.size]
      omega
    · have hR := DerivableInLinesAndFormulaSize.ax (Γ := Γ) (IsAxiom.orIntroR (qf n i j) (pv n i j))
      refine hR.mono (by omega) ?_
      simp only [Proposition.size]
      omega

/-- **Pigeon clause in Frege**: `qf n i n` (`p_{i, 0} ∨ ⋯ ∨ p_{i, n - 1}`) is derivable from
`phpΓ n` in `140 * n ^ 2 + 160 * n + 22` lines of width `400 * n + 800`. -/
private theorem php_row {n : ℕ} (i : ℕ) (hi : i < n + 1) :
    DerivableInLinesAndFormulaSize (phpΓ n) (qf n i n) (140 * n ^ 2 + 160 * n + 22)
      (400 * n + 800) := by
  set Γ' := phpΓ n ++ [Proposition.neg (qf n i n)]
  have hcl_mem : (pigeonClause n ⟨i, hi⟩).toFormula ∈ Γ' :=
    List.mem_append_left _ (List.mem_map_of_mem (mem_pigeonhole.2 (.inl ⟨⟨i, hi⟩, rfl⟩)))
  have hnodup : (pigeonClause n ⟨i, hi⟩).Nodup := by
    refine (List.nodup_finRange n).map fun j₁ j₂ h => ?_
    exact (Prod.mk.inj (Prod.mk.inj h).1).2
  have htoF : (pigeonClause n ⟨i, hi⟩).toFormula =
      imps ((List.finRange n).map fun j => Proposition.neg (var (⟨i, hi⟩, j))) ⊥ := by
    rw [Clause.toFormula, hnodup.dedup, pigeonClause, List.map_map]
    rfl
  set Δ : List (Formula (Fin (n + 1) × Fin n)) :=
    (List.finRange n).map fun j => Proposition.neg (var (⟨i, hi⟩, j))
  have hΔ_len : Δ.length = n := by simp [Δ]
  have hΔ_sz : proofSize Δ ≤ 3 * n := by
    circuit_bound [proofSize, Δ, List.map_map, Function.comp_apply, Proposition.size,
      List.length_finRange]
  have hcl : DerivableInLinesAndFormulaSize Γ' (imps Δ ⊥) 1 (4 * n + 1) := by
    have h0 := DerivableInLinesAndFormulaSize.hyp (Γ := Γ') hcl_mem
    rw [htoF] at h0
    refine h0.mono le_rfl ?_
    rw [Formula.size_imps]
    simp only [Proposition.size]
    omega
  have hnegQ : DerivableInLinesAndFormulaSize Γ' (Proposition.neg (qf n i n)) 1 (2 * n + 3) := by
    have h0 :=
      DerivableInLinesAndFormulaSize.hyp (Γ := Γ') (List.mem_append_right _ List.mem_cons_self)
    refine h0.mono le_rfl ?_
    have hq := qf_size n i n
    simp only [Proposition.size]
    omega
  have hΔ : ∀ δ ∈ Δ, DerivableInLinesAndFormulaSize Γ' δ (7 * n + 7) (12 * n + 30) := by
    intro δ hδ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hδ
    have hpq := pv_imp_qf (Γ := Γ') (n := n) i j.val n j.isLt
    rw [pv_eq hi j.isLt] at hpq
    refine (hpq.trans hnegQ).mono (by omega) ?_
    have hq := qf_size n i n
    simp only [Proposition.size]
    omega
  have hbot := imps_elim_width Δ hcl hΔ
  rw [hΔ_len] at hbot
  have hded :=
    DerivableInLinesAndFormulaSize.deduction (Γ := phpΓ n) (Δ := [Proposition.neg (qf n i n)])
      hbot
  have hdne := DerivableInLinesAndFormulaSize.ax (Γ := phpΓ n) (IsAxiom.dne (qf n i n))
  have hq := qf_size n i n
  refine (hdne.mp hded).mono ?_ ?_
  · simp only [List.length_singleton]
    have hsq : n ^ 2 = n * n := Nat.pow_two n
    have hmul : n * (7 * n + 7 + 1) = 7 * (n * n) + 8 * n := by ring
    omega
  · simp only [List.length_singleton, proofSize_cons, proofSize_nil, Proposition.size]
    omega

/-- **Hole clause as implication**: `p_{t', ℓ} → ¬p_{t, ℓ}` for `t' < t` is a hypothesis in
`phpΓ n`. -/
private theorem php_inj_pair {n : ℕ} (t' t ℓ : ℕ) (h : t' < t) (ht : t < n + 1) (hℓ : ℓ < n) :
    DerivableInLinesAndFormulaSize (phpΓ n) (imp (pv n t' ℓ) (Proposition.neg (pv n t ℓ))) 1 5 := by
  have hcl_mem : (holeClause ⟨t', by omega⟩ ⟨t, ht⟩ ⟨ℓ, hℓ⟩).toFormula ∈ phpΓ n :=
    List.mem_map_of_mem (mem_pigeonhole.2 (.inr ⟨⟨t', by omega⟩, ⟨t, ht⟩, ⟨ℓ, hℓ⟩, h, rfl⟩))
  have hne : (((⟨t', by omega⟩, ⟨ℓ, hℓ⟩), false) : Literal (Fin (n + 1) × Fin n)) ≠
      ((⟨t, ht⟩, ⟨ℓ, hℓ⟩), false) := by
    intro heq
    have := congrArg (fun x => x.1.1.val) heq
    dsimp at this
    omega
  have hnodup : (holeClause ⟨t', by omega⟩ ⟨t, ht⟩ ⟨ℓ, hℓ⟩).Nodup := by
    simp [holeClause, hne]
  have htoF : (holeClause ⟨t', by omega⟩ ⟨t, ht⟩ ⟨ℓ, hℓ⟩).toFormula =
      imp (pv n t' ℓ) (Proposition.neg (pv n t ℓ)) := by
    rw [Clause.toFormula, hnodup.dedup, holeClause, pv_eq (by omega) hℓ, pv_eq ht hℓ]
    rfl
  have h0 := DerivableInLinesAndFormulaSize.hyp (Γ := phpΓ n) hcl_mem
  rw [htoF] at h0
  refine h0.mono le_rfl ?_
  have hp₁ := pv_size n t' ℓ
  have hp₂ := pv_size n t ℓ
  simp only [Proposition.size]
  omega

/-- **Hole clauses against a prefix**: `Pf n ℓ t' → ¬p_{t, ℓ}` for `t' ≤ t`. -/
private theorem php_inj_prefix {n : ℕ} (t ℓ : ℕ) (ht : t < n + 1) (hℓ : ℓ < n) :
    ∀ t' : ℕ, t' ≤ t →
      DerivableInLinesAndFormulaSize (phpΓ n) (imp (Pf n ℓ t') (Proposition.neg (pv n t ℓ)))
        (4 * t' + 8) (12 * n + 40)
  | 0, _ => by
    refine (DerivableInLinesAndFormulaSize.exFalso (Proposition.neg (pv n t ℓ))).mono (by omega) ?_
    have hp := pv_size n t ℓ
    simp only [Proposition.size]
    omega
  | t' + 1, h => by
    have ih := php_inj_prefix t ℓ ht hℓ t' (by omega)
    have hpair := php_inj_pair t' t ℓ (by omega) ht hℓ
    have hor := DerivableInLinesAndFormulaSize.ax (Γ := phpΓ n)
      (IsAxiom.orElim (Pf n ℓ t') (pv n t' ℓ) (Proposition.neg (pv n t ℓ)))
    refine ((hor.mp ih).mp hpair).mono (by omega) ?_
    have hP := Pf_size n ℓ t'
    have hp₁ := pv_size n t' ℓ
    have hp₂ := pv_size n t ℓ
    simp only [Proposition.size]
    omega

/-- **Hole clauses, packaged**: `¬(p_{t, ℓ} ∧ Pf n ℓ t)` in `80 * t + 320` lines of width
`400 * n + 1100`. -/
private theorem php_inj {n : ℕ} (t ℓ : ℕ) (ht : t < n + 1) (hℓ : ℓ < n) :
    DerivableInLinesAndFormulaSize (phpΓ n) (Proposition.neg (.and (pv n t ℓ) (Pf n ℓ t)))
      (80 * t + 320) (400 * n + 1100) := by
  set A : Formula (Fin (n + 1) × Fin n) := .and (pv n t ℓ) (Pf n ℓ t)
  set Γ' := phpΓ n ++ [A]
  have hA_sz : A.size = 2 * t + 3 := by
    simp only [A, Proposition.size, pv_size, Pf_size]; omega
  have hA : DerivableInLinesAndFormulaSize Γ' A 1 (2 * t + 3) := by
    have h0 :=
      DerivableInLinesAndFormulaSize.hyp (Γ := Γ') (List.mem_append_right _ List.mem_cons_self)
    exact h0.mono le_rfl (by omega)
  have hL : DerivableInLinesAndFormulaSize Γ' (pv n t ℓ) 3 (2 * t + 5) := by
    have hax := DerivableInLinesAndFormulaSize.ax (Γ := Γ') (IsAxiom.andElimL (pv n t ℓ) (Pf n ℓ t))
    refine (hax.mp hA).mono (by omega) ?_
    simp only [Proposition.size, pv_size, Pf_size]; omega
  have hR : DerivableInLinesAndFormulaSize Γ' (Pf n ℓ t) 3 (4 * t + 5) := by
    have hax := DerivableInLinesAndFormulaSize.ax (Γ := Γ') (IsAxiom.andElimR (pv n t ℓ) (Pf n ℓ t))
    refine (hax.mp hA).mono (by omega) ?_
    simp only [Proposition.size, pv_size, Pf_size]; omega
  have hpre := (php_inj_prefix t ℓ ht hℓ t le_rfl).mono_hyp (Γ' := Γ')
    (fun _ h => List.mem_append_left _ h)
  have hbot : DerivableInLinesAndFormulaSize Γ' ⊥ (4 * t + 16) (12 * n + 40) :=
    ((hpre.mp hR).mp hL).mono (by omega) (by omega)
  have hded := DerivableInLinesAndFormulaSize.deduction (Γ := phpΓ n) (Δ := [A]) hbot
  refine hded.mono ?_ ?_
  · simp only [List.length_singleton]; omega
  · simp only [List.length_singleton, proofSize_cons, proofSize_nil, hA_sz]
    omega

/-! ### Buss's counting argument in Frege -/

private def stepLines (n D : ℕ) : ℕ :=
  (D + 1) * (bacLines D + 1) + bacLines D + (80 * n + 320) + 3

private def phaseLines (n D : ℕ) : ℕ :=
  (n + 1) * stepLines n D + bacLines D + 1

private def initLines (D : ℕ) : ℕ :=
  (2 ^ (D + 1) - 1) * (8 + bacLines D + 2) + bacLines D + 1

private def phpLines (n D : ℕ) : ℕ :=
  (2 ^ (D + 1) - 1) * ((140 * n ^ 2 + 160 * n + 22) + bacLines D + 2) +
    (initLines D + n * phaseLines n D) + bacLines D + 2

/-- **One invariant step**: advance `Kinv n D ℓ t` to `Kinv n D ℓ (t + 1)` using the single-bit
increment lemma along one root-to-leaf path and the hole axioms for hole `ℓ`. -/
private theorem php_step {n D : ℕ} (hD : n + 1 ≤ 2 ^ D) (ℓ t : ℕ) (hℓ : ℓ < n) (ht : t < n + 1)
    {k : ℕ} (h : DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ t) k (phpW n D)) :
    DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ (t + 1)) (k + stepLines n D)
      (phpW n D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  have hPsz := Pf_size n ℓ t
  have hqsz := qf_size n t ℓ
  have hpsz := pv_size n t ℓ
  have hSP : DerivableInLinesAndFormulaSize (phpΓ n)
      (Formula.relNat (qf n t ℓ) (qf n t (ℓ + 1)) (Cv n D ℓ t) (Cv n D ℓ (t + 1)))
      ((D + 1) * (bacLines D + 1)) (phpW n D) := by
    have h₀ := derivableInLinesAndFormulaSize_count_inc_single_bit (Γ := phpΓ n) (H := D)
      (E := phpE n D)
      (hyb n ℓ t) (hyb n ℓ (t + 1)) t (hyb_sizeOK (by omega) t D)
      (hyb_sizeOK (by omega) (t + 1) D) D 0 le_rfl (Nat.zero_le t) (by omega)
      fun i _ _ hne => hyb_succ_agree n ℓ t i hne
    rw [hyb_at ℓ ht, hyb_succ_at ℓ ht] at h₀
    exact h₀
  have hInj : DerivableInLinesAndFormulaSize (phpΓ n)
      (Proposition.neg (.and (pv n t ℓ) (Pf n ℓ t))) (80 * n + 320) (phpW n D) :=
    (php_inj t ℓ ht hℓ).mono (by omega) (by omega)
  have hStep : DerivableInLinesAndFormulaSize (phpΓ n)
      (imp (Proposition.neg (.and (pv n t ℓ) (Pf n ℓ t)))
        (imp (Formula.relNat (qf n t ℓ) (qf n t (ℓ + 1)) (Cv n D ℓ t) (Cv n D ℓ (t + 1)))
          (imp (Kinv n D ℓ t) (Kinv n D ℓ (t + 1)))))
      (bacLines D) (phpW n D) :=
    derivableInLinesAndFormulaSize_le_step (Γ := phpΓ n) (H := D) (E := phpE n D) (ℓ := ℓ)
      (Pf n ℓ t) (pv n t ℓ) (qf n t ℓ) (Cv n D ℓ t) (Cv n D ℓ (t + 1))
      (Cv_length n D ℓ t) (Cv_length n D ℓ (t + 1)) le_rfl
      (by simp only [Proposition.size]; omega)
      (by simp only [Proposition.size]; omega)
      (Cv_size (by omega) t D) (Cv_size (by omega) (t + 1) D)
  refine (((hStep.mp hInj).mp hSP).mp h).mono ?_ ?_
  · unfold stepLines; omega
  · exact max_le (max_le (max_le le_rfl le_rfl) le_rfl) le_rfl

/-- **One phase**: iterate the invariant step over all pigeons `t = 0, …, n`. -/
private theorem php_phase {n D : ℕ} (hD : n + 1 ≤ 2 ^ D) (ℓ : ℕ) (hℓ : ℓ < n) {k : ℕ}
    (h : DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ 0) k (phpW n D)) :
    ∀ t : ℕ, t ≤ n + 1 →
      DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ t) (k + t * stepLines n D) (phpW n D)
  | 0, _ => h.mono (by omega) le_rfl
  | t + 1, ht => by
    have ih := php_phase hD ℓ hℓ h t (by omega)
    have hmul : (t + 1) * stepLines n D = t * stepLines n D + stepLines n D := Nat.succ_mul _ _
    exact (php_step hD ℓ t hℓ (by omega) ih).mono (by omega) le_rfl

/-- **Phase change**: transition from the end of phase `ℓ` to the start of phase `ℓ + 1`. -/
private theorem php_next_phase {n D : ℕ} (ℓ : ℕ) (hℓ : ℓ < n) {k : ℕ}
    (h : DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ (n + 1)) k (phpW n D)) :
    DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D (ℓ + 1) 0) (k + bacLines D + 1)
      (phpW n D) := by
  have hE := le_phpE n D
  have hPsz := Pf_size n ℓ (n + 1)
  have hwk : DerivableInLinesAndFormulaSize (phpΓ n)
      (imp (Kinv n D ℓ (n + 1)) (Formula.leAddNat (ℓ + 1) ⊥ (Cv n D ℓ (n + 1))))
      (bacLines D) (phpW n D) :=
    derivableInLinesAndFormulaSize_le_weaken (Γ := phpΓ n) (H := D) (E := phpE n D) (ℓ := ℓ)
      (Pf n ℓ (n + 1)) (Cv n D ℓ (n + 1)) (Cv_length n D ℓ (n + 1)).le
      (by omega) (Cv_size (by omega) (n + 1) D)
  change DerivableInLinesAndFormulaSize (phpΓ n)
    (Formula.leAddNat (ℓ + 1) ⊥ (Cv n D (ℓ + 1) 0)) _ _
  rw [← Cv_full]
  exact (hwk.mp h).mono (by omega) (max_le le_rfl le_rfl)

/-- **Initial invariant**: all leaves of `hyb n 0 0` are `⊥`, so its count is `0`. -/
private theorem php_init (n D : ℕ) :
    DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D 0 0) (initLines D) (phpW n D) := by
  have hE := le_phpE n D
  have hW := le_phpW n D
  unfold phpW at hW
  have h₀ := derivableInLinesAndFormulaSize_count_const (Γ := phpΓ n) (H := D) (E := phpE n D)
    (nL := 8)
    (hyb n 0 0) (fun _ => false) (hyb_sizeOK (Nat.zero_le n) 0 D) D 0 le_rfl
    fun i _ _ => ⟨fun hg => (by cases hg), fun _ => by
      rw [hyb_zero_zero]
      exact (DerivableInLinesAndFormulaSize.exFalso ⊥).mono le_rfl
        (by simp only [Proposition.size]; omega)⟩
  have hzero : (List.range' 0 (2 ^ D)).countP (fun _ => false) = 0 :=
    List.countP_eq_zero.mpr (by simp)
  rw [hzero] at h₀
  have hin : DerivableInLinesAndFormulaSize (phpΓ n)
      (imp (Formula.eqNat (Cv n D 0 0) 0) (Kinv n D 0 0)) (bacLines D) (phpW n D) :=
    derivableInLinesAndFormulaSize_le_init (Γ := phpΓ n) (H := D) (E := phpE n D) (Cv n D 0 0)
      (Cv_length n D 0 0).le (by omega) (Cv_size (Nat.zero_le n) 0 D)
  exact (hin.mp h₀).mono (by unfold initLines; omega) (max_le le_rfl le_rfl)

/-- **All phases**: derive `Kinv n D ℓ 0` for every `ℓ ≤ n`. -/
private theorem php_phases {n D : ℕ} (hD : n + 1 ≤ 2 ^ D) :
    ∀ ℓ : ℕ, ℓ ≤ n →
      DerivableInLinesAndFormulaSize (phpΓ n) (Kinv n D ℓ 0)
        (initLines D + ℓ * phaseLines n D) (phpW n D)
  | 0, _ => (php_init n D).mono (by omega) le_rfl
  | ℓ + 1, hℓ => by
    have ih := php_phases hD ℓ (by omega)
    have h₁ := php_phase hD ℓ (by omega) ih (n + 1) le_rfl
    have h₂ := php_next_phase ℓ (by omega) h₁
    have hmul : (ℓ + 1) * phaseLines n D = ℓ * phaseLines n D + phaseLines n D := Nat.succ_mul _ _
    exact h₂.mono (by unfold phaseLines at hmul ⊢; omega) le_rfl

/-- **Final count from pigeon axioms**: `Formula.eqNat (Cv n D n 0) (n + 1)`. -/
private theorem php_row_sum {n D : ℕ} (hD : n + 1 ≤ 2 ^ D) :
    DerivableInLinesAndFormulaSize (phpΓ n) (Formula.eqNat (Cv n D n 0) (n + 1))
      ((2 ^ (D + 1) - 1) * ((140 * n ^ 2 + 160 * n + 22) + bacLines D + 2)) (phpW n D) := by
  have hW := le_phpW n D
  unfold phpW at hW
  have h₀ := derivableInLinesAndFormulaSize_count_const (Γ := phpΓ n) (H := D) (E := phpE n D)
    (nL := 140 * n ^ 2 + 160 * n + 22) (hyb n n 0) (fun i => decide (i < n + 1))
    (hyb_sizeOK le_rfl 0 D) D 0 le_rfl
    fun i _ _ => ⟨fun hg => by
      rw [hyb_zero_lt n (of_decide_eq_true hg)]
      exact (php_row i (of_decide_eq_true hg)).mono le_rfl (by omega), fun hg => by
      rw [hyb_ge n 0 (of_decide_eq_false hg)]
      exact (DerivableInLinesAndFormulaSize.exFalso ⊥).mono (by omega)
        (by simp only [Proposition.size]; omega)⟩
  rw [countP_range'_lt, Nat.min_eq_left hD] at h₀
  exact h₀

/-- **Budgeted Buss refutation**: `⊥` is derivable from `phpΓ n` in `phpLines n D` lines of width
`phpW n D` for any `D` with `n + 1 ≤ 2 ^ D`. -/
private theorem php_refute {n D : ℕ} (hD : n + 1 ≤ 2 ^ D) :
    DerivableInLinesAndFormulaSize (phpΓ n) ⊥ (phpLines n D) (phpW n D) := by
  have hE := le_phpE n D
  have hK := php_phases hD n le_rfl
  have hT := php_row_sum hD
  have hC : DerivableInLinesAndFormulaSize (phpΓ n)
      (imp (Kinv n D n 0) (imp (Formula.eqNat (Cv n D n 0) (n + 1)) ⊥))
      (bacLines D) (phpW n D) :=
    derivableInLinesAndFormulaSize_le_contra (Γ := phpΓ n) (H := D) (E := phpE n D) (ℓ := n)
      (Cv n D n 0) (Cv_length n D n 0).le (by omega) (Cv_size le_rfl 0 D)
  exact ((hC.mp hK).mp hT).mono (by unfold phpLines; omega)
    (max_le (max_le le_rfl le_rfl) le_rfl)

/-! ### Explicit polynomial symbol-size bound -/

private theorem exists_height (m : ℕ) (hm : 1 ≤ m) : ∃ D : ℕ, m ≤ 2 ^ D ∧ 2 ^ D ≤ 2 * m :=
  ⟨Nat.log 2 m + 1, by nat_log, by nat_log⟩

private theorem php_size_bound {n D : ℕ} (h₂ : 2 ^ D ≤ 2 * (n + 1)) :
    phpLines n D * phpW n D ≤ 2 ^ 92 * (n + 2) ^ 20 := by
  set Z : ℕ := 2 * (n + 2)
  have hZ : 1 ≤ Z := by omega
  have hDlt : D < 2 ^ D := Nat.lt_two_pow_self
  have hQ : 2 ^ D ≤ Z := by omega
  have hZ1 (k : ℕ) : 1 ≤ Z ^ k := Nat.one_le_pow k Z hZ
  have hlin (m : ℕ) {x c : ℕ} (hx : x ≤ c * Z) (hm : 1 ≤ m) : x ≤ c * Z ^ m :=
    (by simpa using hx : x ≤ c * Z ^ 1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hZ hm))
  have hup (m : ℕ) {x c k : ℕ} (hx : x ≤ c * Z ^ k) (h : k ≤ m) : x ≤ c * Z ^ m :=
    hx.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hZ h))
  have hmul (c m : ℕ) {a b c₁ c₂ k₁ k₂ : ℕ} (ha : a ≤ c₁ * Z ^ k₁) (hb : b ≤ c₂ * Z ^ k₂)
      (hc : c₁ * c₂ ≤ c) (hk : k₁ + k₂ ≤ m) : a * b ≤ c * Z ^ m :=
    ((Nat.mul_le_mul ha hb).trans_eq (by rw [Nat.mul_mul_mul_comm, ← pow_add])).trans
      (Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hk))
  have hpow (k a c : ℕ) (h : 2 ^ a = c) : 2 ^ (k * D + a) ≤ c * Z ^ k := by
    simpa [pow_add, pow_mul, mul_comm, h] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hQ k)
  have hsub : 2 ^ (D + 1) - 1 ≤ 2 * Z ^ 1 := hlin 1 (by simp only [pow_succ]; omega) le_rfl
  have hE : phpE n D ≤ 2 * Z ^ 8 :=
    hmul 2 8 (Nat.mul_le_mul_left 2 (((Nat.pow_le_pow_left (by decide : 90 ≤ 2 ^ 7) D).trans_eq
      (by rw [← pow_mul, mul_comm, pow_mul])).trans (Nat.pow_le_pow_left hQ 7)))
      (hlin 1 (by omega : 2 * n + 3 ≤ 1 * Z) le_rfl) (by decide) le_rfl
  have htt_le (c' m : ℕ) {E c k : ℕ} (hE : E ≤ c * Z ^ k) (hc : 16 * (2 * c + 8) ≤ c')
      (hm : k + 2 = m) : ttSize D E ≤ c' * Z ^ m :=
    hmul c' m (hpow 2 4 16 rfl) (by linarith [hZ1 k] : _ ≤ (2 * c + 8) * Z ^ k) hc (by omega)
  have hW : phpW n D ≤ 2 ^ 25 * Z ^ 10 := by
    unfold phpW countWidth
    linarith [hmul 16 10 (hlin 1 (by omega : 3 * D + 5 ≤ 8 * Z) le_rfl) hE le_rfl (by decide),
      hlin 10 (by omega : 3 * D + 5 ≤ 8 * Z) (by decide), htt_le 192 10 hE le_rfl rfl, hZ1 10]
  have hbac : bacLines D ≤ 2 ^ 37 * Z ^ 7 := by
    have htm := htt_le 3008 3 (hlin 1 (by omega : 90 * 2 ^ D ≤ 90 * Z) le_rfl) le_rfl rfl
    have h3 : 2020 * (3 * D + 6) * (4 * ttSize D (90 * 2 ^ D) + 12) + 6702 ≤ 2 ^ 28 * Z ^ 4 := by
      rw [mul_assoc]
      linarith [hmul 108396 4 (hlin 1 (by omega : 3 * D + 6 ≤ 9 * Z) le_rfl)
        (by linarith [htm, hZ1 3] : 4 * ttSize D (90 * 2 ^ D) + 12 ≤ 12044 * Z ^ 3) le_rfl le_rfl,
        hZ1 4]
    exact hmul (2 ^ 37) 7 (hpow 3 5 32 rfl) h3 (by decide) le_rfl
  have hst : stepLines n D ≤ 2 ^ 39 * Z ^ 8 := by
    unfold stepLines
    linarith [hmul (2 ^ 37 + 1) 8 (hlin 1 (by omega : D + 1 ≤ 1 * Z) le_rfl)
        (by linarith [hZ1 7] : bacLines D + 1 ≤ (2 ^ 37 + 1) * Z ^ 7) le_rfl le_rfl,
      hup 8 hbac (by decide), hlin 8 (by omega : 80 * n + 320 ≤ 80 * Z) (by decide), hZ1 8]
  have hph : phaseLines n D ≤ 2 ^ 41 * Z ^ 9 := by
    unfold phaseLines
    linarith [hmul (2 ^ 39) 9 (hlin 1 (by omega : n + 1 ≤ 1 * Z) le_rfl) hst le_rfl le_rfl,
      hup 9 hbac (by decide), hZ1 9]
  have hin : initLines D ≤ 2 ^ 40 * Z ^ 8 := by
    unfold initLines
    linarith [hmul (2 ^ 38 + 20) 8 hsub
        (by linarith [hZ1 7] : 8 + bacLines D + 2 ≤ (2 ^ 37 + 10) * Z ^ 7) (by decide) le_rfl,
      hup 8 hbac (by decide), hZ1 8]
  have hlines : phpLines n D ≤ 2 ^ 47 * Z ^ 10 := by
    unfold phpLines
    have hsq : n ^ 2 ≤ 1 * Z ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : n ≤ Z) 2
    have harg : (140 * n ^ 2 + 160 * n + 22) + bacLines D + 2 ≤ (2 ^ 37 + 324) * Z ^ 7 := by
      linarith [hup 7 hsq (by decide), hlin 7 (by omega : n ≤ 1 * Z) (by decide), hbac, hZ1 7]
    linarith [hmul (2 ^ 38 + 648) 10 hsub harg (by decide) (by decide), hup 10 hin (by decide),
      hmul (2 ^ 41) 10 (hlin 1 (by omega : n ≤ 1 * Z) le_rfl) hph le_rfl le_rfl,
      hup 10 hbac (by decide), hZ1 10]
  exact (hmul (2 ^ 72) 20 hlines hW (by decide) le_rfl).trans_eq
    (by rw [Nat.mul_pow, ← mul_assoc, ← pow_add])

/-! ### Main theorems: Buss's upper bound and exponential separation from resolution -/

/-- **Buss's theorem** [Buss, §2 pp. 917–918, §3 p. 918, §4 Lemmas 5–6 and Main Theorem 7
pp. 923–925, and Theorem 10 p. 926][Buss1987]: for every `n`, the non-onto pigeonhole CNF
`PHP^{n+1}_n` (`CNF.pigeonhole (n + 1) n`, encoded as Frege hypotheses via `Clause.toFormula`) has
a Frege refutation of AST size (`Frege.proofSize`, counting each atom as one node) at most
`2 ^ 92 * (n + 2) ^ 20`. -/
theorem exists_frege_refutation_pigeonhole_poly (n : ℕ) :
    ∃ L, Frege.IsProof ((pigeonhole (n + 1) n).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * (n + 2) ^ 20 := by
  obtain ⟨D, hD₁, hD₂⟩ := exists_height (n + 1) (Nat.succ_pos n)
  obtain ⟨L, hL, hbot, _, hps⟩ := (php_refute hD₁).exists_proofSize_le
  exact ⟨L, hL, hbot, hps.trans (php_size_bound hD₂)⟩

/-- **Quantitative exponential separation of Frege from resolution on `PHP^{n+1}_n`**
([Buss, Main Theorem 7 and Theorem 10][Buss1987];
[Beame and Pitassi, §2–§3, pp. 275–277; Theorem 2, p. 277][BeamePitassi1996]; after
[Haken][Haken1985]): if every Frege refutation of `PHP^{n+1}_n` with AST size at most `s` yields
a resolution refutation with `f s` lines, then `2 ^ (n / 24) ≤ f (2 ^ 92 * (n + 2) ^ 20)`. -/
theorem two_pow_le_of_forall_frege_refutableInSize_pigeonhole {f : ℕ → ℕ} {n : ℕ}
    (hf : ∀ s,
      (∃ L, Frege.IsProof ((pigeonhole (n + 1) n).map Clause.toFormula) L ∧
        (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧ Frege.proofSize L ≤ s) →
      (pigeonhole (n + 1) n).RefutableInSize (f s)) :
    2 ^ (n / 24) ≤ f (2 ^ 92 * (n + 2) ^ 20) :=
  two_pow_le_of_refutableInSize_pigeonhole (hf _ (exists_frege_refutation_pigeonhole_poly n))

/-- **Resolution does not polynomially simulate Frege on `PHP^{n+1}_n`**
([Buss, Main Theorem 7 and Theorem 10][Buss1987];
[Beame and Pitassi, §2–§3, pp. 275–277; Theorem 2, p. 277][BeamePitassi1996]; after
[Haken][Haken1985]): no polynomially bounded `f` turns every Frege refutation of `PHP^{n+1}_n` of
AST size at most `s`, for every `n`, into a resolution refutation with `f s` clause lines. -/
theorem not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, Frege.IsProof ((pigeonhole (n + 1) n).map Clause.toFormula) L ∧
        (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧ Frege.proofSize L ≤ s) →
      (pigeonhole (n + 1) n).RefutableInSize (f s) := by
  rintro ⟨f, hf, hsim⟩
  have hg : PolynomiallyBounded fun k => f (2 ^ 92 * (24 * k + 2) ^ 20) :=
    hf.comp (by fun_prop)
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  have := two_pow_le_of_forall_frege_refutableInSize_pigeonhole (hsim (24 * k))
  rw [show 24 * k / 24 = k by omega] at this
  exact absurd hk (not_lt.2 this)

end CNF

end Cslib.Logic.PL
