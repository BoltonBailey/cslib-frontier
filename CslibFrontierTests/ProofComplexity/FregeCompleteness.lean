/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Logics.Propositional.Frege.Completeness

/-! Concrete clients for `Frege.proofSize`, `DerivableInLinesAndFormulaSize`, Kalmár completeness,
implicational completeness, and biconditional replacement. -/

namespace CslibFrontierTests.ProofComplexity.FregeCompleteness

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

/-- `proofSize` sums `Proposition.size` over all lines of a derivation. -/
example : proofSize [var (0 : ℕ), imp (var 0) (var 1)] = 4 := by decide

/-- Peirce's law `((p → q) → p) → p` is derivable from empty hypotheses by implicational
completeness. -/
example : ∃ L, IsProof ([] : List (Formula (Fin 2))) L ∧
    imp (imp (imp (var 0) (var 1)) (var 0)) (var 0) ∈ L :=
  exists_isProof_iff_forall_eval.2 fun v _ => by
    simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
    cases v 0 <;> cases v 1 <;> rfl

/-- De Morgan's law `¬(p ∧ q) ↔ ¬p ∨ ¬q` has a Frege proof with explicit line and symbol-size
bounds over arbitrary substituted formulas `φ, ψ`. -/
example {V : Type*} (φ ψ : Formula V) :
    ∃ L, IsProof ([] : List (Formula V)) L ∧
      Formula.iff (Proposition.neg (.and φ ψ)) (.or (Proposition.neg φ) (Proposition.neg ψ)) ∈ L ∧
      proofSize L ≤ (2 ^ 2 * (2020 * (2 + 1) * 27 + 6702)) *
        (3000 * ((φ.size + ψ.size) + 3 * 2 + (2 * (φ.size + ψ.size + 3) +
          2 * (φ.size + ψ.size + 5) + 3)) + 8000) := by
  let T : Formula (Fin 2) :=
    Formula.iff (Proposition.neg (.and (var 0) (var 1)))
      (.or (Proposition.neg (var 0)) (Proposition.neg (var 1)))
  let σ : Fin 2 → Formula V
    | 0 => φ
    | 1 => ψ
  have hd := derivableInLinesAndFormulaSize_of_valid (Γ := []) (List.finRange 2)
    (List.nodup_finRange 2) σ T (fun a _ => List.mem_finRange a) fun v => by
      simp only [T, Formula.eval_iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool]
      rcases Bool.eq_false_or_eq_true (v 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (v 1) with h1 | h1 <;>
        simp [h0, h1]
  obtain ⟨L, hL, hmem, _, hps⟩ := hd.exists_proofSize_le
  have hT_subst : T.subst σ =
      Formula.iff (Proposition.neg (.and φ ψ)) (.or (Proposition.neg φ) (Proposition.neg ψ)) := rfl
  have hT_sz : T.size = 27 := by decide
  have hfr : List.finRange 2 = [0, 1] := rfl
  have hmap : proofSize ((List.finRange 2).map σ) = φ.size + ψ.size := by
    rw [hfr]
    simp only [List.map_cons, List.map_nil, proofSize_cons, proofSize_nil, σ]
    omega
  have hsub_sz : (T.subst σ).size =
      2 * (φ.size + ψ.size + 3) + 2 * (φ.size + ψ.size + 5) + 3 := by
    rw [hT_subst]
    simp only [Formula.size_iff, Proposition.size]
    omega
  refine ⟨L, hL, hT_subst ▸ hmem, ?_⟩
  rw [List.length_finRange, hT_sz, hmap, hsub_sz] at hps
  exact hps

/-- Structural biconditional replacement lifts atom equivalences through arbitrary templates. -/
example {V : Type*} (Γ : List (Formula V)) (a b a' b' : Formula V)
    (ha : DerivableInLinesAndFormulaSize Γ (Formula.iff a a') 10 20)
    (hb : DerivableInLinesAndFormulaSize Γ (Formula.iff b b') 10 20) :
    ∃ L, IsProof Γ L ∧ Formula.iff (.or (.and a b) a) (.or (.and a' b') a') ∈ L := by
  let T : Formula (Fin 2) := .or (.and (var 0) (var 1)) (var 0)
  let σ : Fin 2 → Formula V
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  let σ' : Fin 2 → Formula V
    | ⟨0, _⟩ => a'
    | ⟨1, _⟩ => b'
  have hd := derivableInLinesAndFormulaSize_iff_subst (Γ := Γ) (σ := σ) (σ' := σ') (n₀ := 10)
    (w₀ := 20) T fun i _ => by
      match i with
      | ⟨0, _⟩ => exact ha
      | ⟨1, _⟩ => exact hb
  obtain ⟨L, hL, hmem, _, _⟩ := hd
  exact ⟨L, hL, hmem⟩

/-- A right-associated conjunction chain of `k + 1` copies of `var 0` has symbol size
`2 * k + 1`. -/
private def bigChain : ℕ → Formula ℕ
  | 0 => var 0
  | k + 1 => .and (var 0) (bigChain k)

private theorem size_bigChain (k : ℕ) : (bigChain k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bigChain, Proposition.size, ih]; omega

/-- **Line-count vs. total-symbol-size separation for Frege**: for every `k`, the K-axiom instance
`bigChain k → (var 0 → bigChain k)` is derivable in `1` line (`Frege.DerivableInLines`) yet has no
Frege proof of total symbol size (`Frege.DerivableInSymbolSize`) at most `4 * k + 4`. -/
theorem frege_derivableInLines_separates_derivableInSymbolSize (k : ℕ) :
    let φ := imp (bigChain k) (imp (var 0) (bigChain k))
    DerivableInLines ([] : List (Formula ℕ)) φ 1 ∧
      ¬ DerivableInSymbolSize ([] : List (Formula ℕ)) φ (4 * k + 4) := by
  intro φ
  refine ⟨DerivableInLines.ax (.k (bigChain k) (var 0)), ?_⟩
  rintro ⟨M, -, hmem, hsz⟩
  have hle : φ.size ≤ proofSize M := List.le_sum_of_mem (List.mem_map_of_mem hmem)
  have hφ : φ.size = 4 * k + 5 := by
    simp only [φ, Proposition.size, size_bigChain]
    omega
  omega

/-- Concrete separation witness (`k = 50`): a 1-line Frege derivation whose total symbol size must
exceed `204`. -/
example :
    let φ := imp (bigChain 50) (imp (var 0) (bigChain 50))
    DerivableInLines ([] : List (Formula ℕ)) φ 1 ∧
      ¬ DerivableInSymbolSize ([] : List (Formula ℕ)) φ 204 :=
  frege_derivableInLines_separates_derivableInSymbolSize 50

end CslibFrontierTests.ProofComplexity.FregeCompleteness
