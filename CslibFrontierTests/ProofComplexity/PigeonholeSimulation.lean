/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Simulation
import Mathlib.Algebra.Field.ZMod

/-!
# Replaying functional pigeonhole refutations

Renaming a refutation of `algFPHP 3 2 (ZMod 2)` into the first three rows preserves its
monomial count on every two-hole grid with at least three pigeons. The examples track size
and degree through both PCR translations, including the degree-zero empty-clause case.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.PigeonholeSimulation

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial

private def firstThree {m : ℕ} (hm : 3 ≤ m) : Fin 3 × Fin 2 ↪ Literal (Fin m × Fin 2) where
  toFun v := ((v.1.castLE hm, v.2), true)
  inj' := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa using h

private theorem replay {V W : Type*} {R : Type*} [CommSemiring R] (f : V → W)
    {F p : List (MvPolynomial V R)} (hp : PC.IsProof F p) :
    PC.IsProof (F.map (rename f)) (p.map (rename f)) := by
  induction hp with
  | nil => exact .nil
  | mem _ ha ih => exact ih.mem (List.mem_map_of_mem ha)
  | linear a b _ hx hy ih =>
    simpa only [List.map_cons, map_add, map_mul, rename_C] using
      ih.linear a b (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)
  | mulVar v _ hx ih =>
    simpa only [List.map_cons, map_mul, rename_X] using
      ih.mulVar (f v) (List.mem_map_of_mem hx)

private theorem firstThree_inputs {m : ℕ} (hm : 3 ≤ m) :
    (algFPHP 3 2 (ZMod 2)).map (rename (firstThree hm)) ⊆ algFPHPWithTwins m 2 (ZMod 2) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  rcases mem_algFPHP.1 ha with hc | ⟨v, rfl⟩
  · let f (v : Fin 3 × Fin 2) := (v.1.castLE hm, v.2)
    apply List.mem_append_left _
    refine List.mem_map.2 ⟨rename f a, mem_algFPHPConstraints.2 ?_, rename_rename _ _ _⟩
    rcases mem_algFPHPConstraints.1 hc with ⟨i, rfl⟩ | ⟨i, j, k, hjk, rfl⟩ | ⟨i, k, j, hik, rfl⟩
    · exact .inl ⟨i.castLE hm, by simp [algPHPPigeonPoly, f]⟩
    · exact .inr (.inl ⟨i.castLE hm, j, k, hjk, by simp [f]⟩)
    · exact .inr (.inr ⟨i.castLE hm, k.castLE hm, j, hik, by simp [f]⟩)
  · apply List.mem_append_right _
    simpa [boolAxiom] using PCR.boolAxiom_mem_axioms (R := ZMod 2) (firstThree hm v)

private theorem size_firstThree {m : ℕ} (hm : 3 ≤ m)
    (p : List (MvPolynomial (Fin 3 × Fin 2) (ZMod 2))) :
    PC.size (p.map (rename (firstThree hm))) = PC.size p := by
  have hinj := (firstThree hm).injective
  simp only [PC.size, List.map_map, Function.comp_def, support_rename_of_injective hinj,
    Finset.card_image_of_injective _ (Finsupp.mapDomain_injective (M := ℕ) hinj)]

example :
    ∃ base, PC.IsProof (algFPHP 3 2 (ZMod 2)) base ∧ 1 ∈ base ∧
      ∀ (m : ℕ) (hm : 3 ≤ m),
        let p := base.map (rename (firstThree hm))
        PC.IsProof (algFPHPWithTwins m 2 (ZMod 2)) p ∧ 1 ∈ p ∧
          PC.size p = PC.size base ∧ PC.degree p ≤ 8 ∧
          ∃ q, PC.IsProof ((CNF.functionalPigeonhole m 2).toPCRPolys (ZMod 2)) q ∧ 1 ∈ q ∧
            PC.size q ≤ PC.size p + 6 * PC.size p ^ 3 ∧ PC.degree q ≤ max (PC.degree p) 2 ∧
            ∃ r, PC.IsProof (algFPHPWithTwins m 2 (ZMod 2)) r ∧ 1 ∈ r ∧
              PC.size r ≤ PC.size q + 6 * PC.size q ^ 3 ∧ PC.degree r ≤ PC.degree q := by
  obtain ⟨base, hbase, h1, hd⟩ :=
    pc_refutableInDegree_algFPHP_of_lt (K := ZMod 2) (by decide : 2 < 3)
  refine ⟨base, hbase, h1, fun m hm => ?_⟩
  have hp := (replay (firstThree hm) hbase).mono (firstThree_inputs hm)
  have hp1 : 1 ∈ base.map (rename (firstThree hm)) := by
    simpa only [map_one] using List.mem_map_of_mem (f := rename (firstThree hm)) h1
  refine ⟨hp, hp1, size_firstThree hm base, PC.degree_le_iff.2 ?_, ?_⟩
  · exact List.forall_mem_map.2 fun a ha =>
      (totalDegree_rename_le _ a).trans (PC.degree_le_iff.1 hd a ha)
  · obtain ⟨q, hq, hq1, hsize, hdeg⟩ := hp.exists_functionalPigeonhole_pcr_refutation hp1
    exact ⟨q, hq, hq1, hsize, hdeg, hq.exists_algFPHPWithTwins_refutation hq1⟩

-- Translating the empty-clause refutation in both directions preserves degree zero.
example :
    ∃ q, PC.IsProof (algFPHPWithTwins 1 0 (ZMod 2)) q ∧ 1 ∈ q ∧
      PC.size q ≤ 7 ∧ PC.degree q = 0 ∧
      ∃ r, PC.IsProof ((CNF.functionalPigeonhole 1 0).toPCRPolys (ZMod 2)) r ∧ 1 ∈ r ∧
        PC.size r ≤ PC.size q + 6 * PC.size q ^ 3 ∧ PC.degree r = 0 := by
  have hc : ([] : Clause (Fin 1 × Fin 0)) ∈ CNF.functionalPigeonhole 1 0 := by decide
  have hp : PC.IsProof ((CNF.functionalPigeonhole 1 0).toPCRPolys (ZMod 2)) [1] :=
    PC.IsProof.nil.mem (by simpa using CNF.toPCRPoly_mem_toPCRPolys (R := ZMod 2) hc)
  obtain ⟨q, hq, hq1, hs, hd⟩ := hp.exists_algFPHPWithTwins_refutation (by simp)
  have hzero : PC.degree q = 0 := by simpa using hd
  obtain ⟨r, hr, hr1, hs', hd'⟩ := hq.exists_functionalPigeonhole_pcr_refutation hq1
  exact ⟨q, hq, hq1, by simpa using hs, hzero, r, hr, hr1, hs', by simpa [hzero] using hd'⟩

end CslibFrontierTests.ProofComplexity.PigeonholeSimulation
