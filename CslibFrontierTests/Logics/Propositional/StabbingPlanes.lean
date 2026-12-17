/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds

/-! # Tests for Stabbing Planes proof system and lower bounds -/

set_option linter.privateModule false

/-! ## Logics/Propositional/StabbingPlanes.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.StabbingPlanes

open Cslib Cslib.Logic.PL Cslib.Logic.PL.StabbingPlanes

/-- A concrete single-leaf `StabbingPlanes.Tree` refuting `[x₀] ∧ [¬x₀]` certifies
unsatisfiability with size `1`, depth `0`, and `maxLeafMul = 1`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    ∃ T : Tree φ [], T.size = 1 ∧ T.depth = 0 ∧ T.maxLeafMul = 1 ∧ ¬ φ.Satisfiable := by
  intro φ
  let T : Tree φ [] := Tree.leaf
    { clauseMul := fun _ => 1
      ctxMul := Fin.elim0
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        constructor
        · ext
          simp [φ, Clause.toIneq, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two]
        · simp [φ, Clause.toIneq, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two] }
  refine ⟨T, rfl, rfl, ?_, T.not_satisfiable⟩
  simp only [T, Tree.maxLeafMul, FarkasCert.maxClauseMul]
  decide

/-- Concrete Resolution-to-Stabbing-Planes compilation on `[x₀] ∧ [¬x₀]`. -/
example :
    let φ : CNF ℕ := [[(0, true)], [(0, false)]]
    ∃ T : Tree φ [], T.size ≤ 55 ∧ T.depth ≤ 27 := by
  intro φ
  have h1 : CNF.IsProof φ [[(0, true)]] := CNF.IsProof.nil.mem (by simp [φ])
  have h2 : CNF.IsProof φ [[(0, false)], [(0, true)]] := h1.mem (by simp [φ])
  have h3 : CNF.IsProof φ ([] :: [[(0, false)], [(0, true)]]) := by
    have hr := h2.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) (v := (0 : ℕ))
      (by simp) (by simp) (by simp) (by simp)
    simpa [Clause.resolvent] using hr
  obtain ⟨T, hsz, hdp⟩ := of_resolution (s := 3) ⟨_, h3, by simp, by decide⟩
  rw [show φ.vars.toFinset.card = 1 by dsimp [φ]; decide] at hsz hdp
  exact ⟨T, hsz, hdp⟩

/-- Concrete unit-coefficient Stabbing Planes refutation of a 2-vertex, 1-edge odd-charge Tseitin
multigraph via `exists_tseitin_quasipoly`. -/
example :
    let ends : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), (1 : Fin 2))
    let χ : Fin 2 → Bool := fun v => decide (v = 0)
    ∃ T : Tree (CNF.tseitinFormula ends χ) [],
      T.maxCoeff ≤ 1 ∧ T.depth ≤ 3 ∧ T.size ≤ 16 := by
  intro ends χ
  have hdeg : ∀ v : Fin 2, (Multigraph.incidence ends v).card ≤ 1 := fun v =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hodd : parityOn (Finset.univ : Finset (Fin 2)) χ = true := by decide
  obtain ⟨T, hmc, hdp, hsz⟩ := exists_tseitin_quasipoly ends hodd hdeg
  rw [Fintype.card_fin, Fintype.card_fin] at hdp hsz
  exact ⟨T, hmc, hdp.trans (by decide), hsz.trans (by decide)⟩

end CslibFrontierTests.Logics.Propositional.StabbingPlanes
end

/-! ## Logics/Propositional/StabbingPlanes/LowerBounds.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.StabbingPlanes.LowerBounds

open Cslib.Logic.PL Cslib.Logic.PL.StabbingPlanes Cslib.Communication

example :
    let φ : CNF (Unit ⊕ Unit) := [[(.inl (), true)], [(.inl (), false)]]
    (∃ P : RealProtocol (Unit → Bool) (Unit → Bool) (Clause (Unit ⊕ Unit)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧ P.depth ≤ 1 ∧ P.leafCount ≤ 2) ∧
    (∃ P : Protocol (Unit → Bool) (Unit → Bool) (Clause (Unit ⊕ Unit)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧ P.depth ≤ 4) ∧
    Protocol.ecomplexity (SearchCNF φ) Set.univ Set.univ ≤ (4 : ℕ) := by
  intro φ
  let T : Tree φ [] := Tree.leaf
    { clauseMul := fun _ => 1
      ctxMul := Fin.elim0
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        constructor
        · ext v
          rcases v with ⟨⟩ | ⟨⟩ <;>
            simp [φ, Clause.toIneq, Ineq.contra, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two]
        · simp [φ, Clause.toIneq, Ineq.contra, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two] }
  have hW : T.maxCoeff ≤ 0 := by simp [T, Tree.maxCoeff]
  have hM : T.maxLeafMul ≤ 1 := by simp [T, Tree.maxLeafMul, FarkasCert.maxClauseMul]
  have h4 : T.depth * (Nat.clog 2 (2 * Fintype.card Unit * 0 + 1) + 1) +
      Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card Unit * φ.length * 1 + 1) + 1) ≤ 4 := by
    simp only [T, φ, Tree.depth, Fintype.card_unique, List.length_cons, List.length_nil]
    decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P, hS, hd, hl⟩ := exists_realProtocol_of_tree T
    refine ⟨P, hS, hd.trans ?_, hl.trans ?_⟩
    · simp only [T, φ, Tree.depth, List.length_cons, List.length_nil]; decide
    · simp only [T, φ, Tree.size, List.length_cons, List.length_nil]; decide
  · obtain ⟨P, hS, hd⟩ := exists_protocol_of_tree T hW hM
    exact ⟨P, hS, hd.trans h4⟩
  · exact (ecomplexity_searchCNF_le T hW hM).trans (Nat.cast_le.2 h4)

example :
    (liftCNF ([[((0 : Fin 1), true)]] : CNF (Fin 1)) 1).eval
      (Sum.elim (Function.uncurry (fun _ _ => true)) (Function.uncurry (fun _ _ => true))) =
      true ∧
    ¬ (liftCNF ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1)) 1).Satisfiable := by
  constructor
  · rw [eval_liftCNF_eq_true_iff]
    decide
  · refine not_satisfiable_liftCNF ?_
    rintro ⟨σ, hσ⟩
    cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ

example :
    let ψ : CNF (Fin 1) := [[((0 : Fin 1), true)]]
    (liftCNF ψ 1).length ≤ 4 ∧ ∀ d ∈ liftCNF ψ 1, d.length ≤ 2 := by
  refine ⟨?_, fun d hd => ?_⟩
  · simpa using length_liftCNF_le (ψ := [[((0 : Fin 1), true)]]) (w := 1) (by simp) 1
  · simpa using length_mem_liftCNF_le (ψ := [[((0 : Fin 1), true)]]) (w := 1) (by simp) hd

example : ∃ m, 18000 - 1 ≤ m ∧ m ≤ 120 * 18000 ∧
    let b := 2048 * Nat.clog 2 m
    ∃ φ : CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)),
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 ^ 120 * 18000 * 2 ^ (240 * b) ∧
      (∀ d ∈ φ, d.length ≤ 240 * b) ∧
      ∀ (W M : ℕ) (T : Tree φ []), T.maxCoeff ≤ W → T.maxLeafMul ≤ M →
        18000 * b ≤ 18000 * 768 *
          (T.depth * (Nat.clog 2 (2 * (m * b) * W + 1) + 1) +
            Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * M + 1) + 1)) :=
  exists_liftedTseitin_boundedCoeff_spDepth_lb 18000 le_rfl

/-- Concrete intended-regime non-triviality check for
`exists_liftedTseitin_boundedCoeff_spDepth_lb`: at `n = 2 ^ 64`, the `spDepth` lower bound strictly
beats the leaf binary-search term and forces `1 ≤ T.depth` for every unit-coefficient,
unit-leaf-multiplier refutation `T`. -/
example : ∃ m, 2 ^ 64 - 1 ≤ m ∧ m ≤ 120 * 2 ^ 64 ∧
    let b := 2048 * Nat.clog 2 m
    ∃ φ : CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)),
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 ^ 120 * 2 ^ 64 * 2 ^ (240 * b) ∧
      (∀ d ∈ φ, d.length ≤ 240 * b) ∧
      ∀ T : Tree φ [], T.maxCoeff ≤ 1 → T.maxLeafMul ≤ 1 → 1 ≤ T.depth := by
  obtain ⟨m, h1, h2, φ, hunsat, hlen, hwid, hlb⟩ :=
    exists_liftedTseitin_boundedCoeff_spDepth_lb (2 ^ 64) (by decide)
  let b : ℕ := 2048 * Nat.clog 2 m
  refine ⟨m, h1, h2, φ, hunsat, hlen, hwid, fun T hW hM => ?_⟩
  have hcm_lo : 64 ≤ Nat.clog 2 m :=
    (Nat.lt_clog_iff_pow_lt (by decide)).2 (by omega)
  have hcm_hi : Nat.clog 2 m ≤ 71 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (by omega)
  have hb_lo : 2048 * 64 ≤ b := Nat.mul_le_mul_left _ hcm_lo
  have hb_hi : b ≤ 2048 * 71 := Nat.mul_le_mul_left _ hcm_hi
  have hlen_pow : φ.length ≤ 2 ^ (184 + 240 * b) := by
    calc φ.length ≤ 2 ^ 120 * 2 ^ 64 * 2 ^ (240 * b) := hlen
      _ = 2 ^ (184 + 240 * b) := by rw [← pow_add, ← pow_add]
  have hclog_len : Nat.clog 2 φ.length ≤ 184 + 240 * b :=
    (Nat.clog_le_iff_le_pow (by decide)).2 hlen_pow
  have hmb_pow : 2 * (m * b) * φ.length * 1 + 1 ≤ 2 ^ (275 + 240 * b) := by
    have hm_pow : m ≤ 2 ^ 71 := by omega
    have hb_pow : b ≤ 2 ^ 18 := by omega
    have hmul : 2 * (m * b) * φ.length * 1 ≤ 2 ^ (274 + 240 * b) := by
      calc 2 * (m * b) * φ.length * 1
          = 2 ^ 1 * (m * b) * φ.length := by simp only [pow_one, mul_one]
        _ ≤ 2 ^ 1 * (2 ^ 71 * 2 ^ 18) * 2 ^ (184 + 240 * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm_pow hb_pow)) hlen_pow
        _ = 2 ^ (274 + 240 * b) := by
            simp only [← pow_add]
            congr 1
            omega
    have h1_le : 1 ≤ 2 ^ (274 + 240 * b) := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (274 + 240 * b) + 2 ^ (274 + 240 * b) = 2 ^ (275 + 240 * b) := by
      rw [show 275 + 240 * b = (274 + 240 * b) + 1 by omega, pow_succ, Nat.mul_two]
    omega
  have hclog_arg : Nat.clog 2 (2 * (m * b) * φ.length * 1 + 1) ≤ 275 + 240 * b :=
    (Nat.clog_le_iff_le_pow (by decide)).2 hmb_pow
  by_contra h0
  have hd0 : T.depth = 0 := by omega
  have hbound := hlb 1 1 T hW hM
  rw [hd0, zero_mul, zero_add] at hbound
  have hleaf : Nat.clog 2 φ.length * (Nat.clog 2 (2 * (m * b) * φ.length * 1 + 1) + 1) ≤
      (184 + 240 * (2048 * 71)) * (276 + 240 * (2048 * 71)) :=
    Nat.mul_le_mul (hclog_len.trans (by omega)) (by omega)
  have hlb_lo : 2 ^ 64 * (2048 * 64) ≤ 2 ^ 64 * b := Nat.mul_le_mul_left _ hb_lo
  have hbound' : 2 ^ 64 * b ≤
      18000 * 768 * ((184 + 240 * (2048 * 71)) * (276 + 240 * (2048 * 71))) :=
    hbound.trans (Nat.mul_le_mul_left _ hleaf)
  omega

example :
    let ΓA : CNF (Fin 1 ⊕ Unit) := [[(.inl 0, true)]]
    let ΓB : CNF (Fin 1 ⊕ Unit) := [[(.inl 0, false)]]
    ∃ P : RealProtocol ((Fin 1 → Bool) × (Unit → Bool)) ((Fin 1 → Bool) × (Unit → Bool)) (Fin 1),
      P.depth ≤ 0 ∧ P.leafCount ≤ 1 ∧
      P.Solves (fun a b e => ExceedsAt a.fst b.fst e)
        (SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓA}))
        (SemanticDerivation.Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ΓB})) := by
  intro ΓA ΓB
  let T : Tree
      (CNF.relabel (Sum.map id Sum.inl) ΓA ++ CNF.relabel (Sum.map id Sum.inr) ΓB) [] :=
    Tree.leaf
      { clauseMul := fun _ => 1
        ctxMul := Fin.elim0
        nonnegMul := 0
        leOneMul := 0
        cert_sound := by
          constructor
          · ext v
            simp only [Fin.getElem_fin, one_smul, List.length_nil, Finset.univ_eq_empty,
              Finset.sum_empty, add_zero, Finsupp.sum_zero_index, Ineq.coeff_sum,
              FunLike.coe_sum, Finset.sum_apply, FunLike.coe_zero, Pi.zero_apply]
            change ∑ x : Fin 2, _ = (0 : ℤ)
            rw [Fin.sum_univ_two]
            rcases v with i | (⟨⟩ | ⟨⟩)
            · fin_cases i
              simp [ΓA, ΓB, CNF.relabel, Clause.relabel, Clause.toIneq, Literal.toIneq]
            · simp [ΓA, ΓB, CNF.relabel, Clause.relabel, Clause.toIneq, Literal.toIneq]
            · simp [ΓA, ΓB, CNF.relabel, Clause.relabel, Clause.toIneq, Literal.toIneq]
          · simp only [Fin.getElem_fin, one_smul, List.length_nil, Finset.univ_eq_empty,
              Finset.sum_empty, add_zero, Finsupp.sum_zero_index, Ineq.bound_sum]
            change (1 : ℤ) ≤ ∑ x : Fin 2, _
            rw [Fin.sum_univ_two]
            simp [ΓA, ΓB, CNF.relabel, Clause.relabel, Clause.toIneq, Literal.toIneq] }
  obtain ⟨P, hd, hl, hS⟩ := exists_realProtocol_exceedsAt_of_stabbingPlanes (m := 1) le_rfl ΓA ΓB
    (fun c hc i => by
      simp only [ΓA, List.mem_singleton] at hc
      subst hc; fin_cases i; simp [Clause.toIneq])
    (fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂) T
  exact ⟨P,
    hd.trans (by simp only [T, ΓA, Tree.depth, List.length_cons, List.length_nil]; decide),
    hl.trans (by simp only [T, ΓA, Tree.size, List.length_cons, List.length_nil]; decide), hS⟩

end CslibFrontierTests.Logics.Propositional.StabbingPlanes.LowerBounds
end
