/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Local dependence in index-lifted formulas

Each variable of a base clause has a block of pointer and table bits. A falsified
base clause lifts to a falsified clause using only its own blocks. This property
lets us reason locally about resolution proofs of expanded formulas.
-/

public section

namespace Cslib.Communication.Lifting

open Logic.PL Finset

variable {n : ℕ}

/-- The pointer bits and table bits for one variable. -/
def block (b : ℕ) (i : Fin n) : Finset (liftedVar n b) :=
  ({i} ×ˢ (univ : Finset (Fin b))).disjSum ({i} ×ˢ (univ : Finset (Fin (2 ^ b))))

/-- Each block contains one pointer and its full table. -/
theorem card_block (b : ℕ) (i : Fin n) : (block b i).card = b + 2 ^ b := by
  simp [block]

/-- Decode the value of the original variable by looking up the binary pointer. -/
noncomputable def read (b : ℕ) (σ : liftedVar n b → Bool) (i : Fin n) : Bool :=
  σ (.inr (i, BitString.equivFin b (fun j => σ (.inl (i, j)))))

/-- The lookup depends only on the corresponding block. -/
theorem read_eq_of_agree (b : ℕ) {σ τ : liftedVar n b → Bool} (i : Fin n)
    (h : ∀ x ∈ block b i, σ x = τ x) : read b σ i = read b τ i := by
  have he : (fun j : Fin b => σ (.inl (i, j))) = (fun j => τ (.inl (i, j))) :=
    funext fun _ => h _ (by simp [block])
  rw [read, read, he]
  exact h _ (by simp [block])

/-- A falsified base clause gives a falsified lifted clause on the same blocks. -/
theorem local_falsified {b : ℕ} {φ : CNF (Fin n)} (c : Clause (Fin n)) (hc : c ∈ φ)
    (σ : liftedVar n b → Bool) (hfalse : c.eval (read b σ) = false) :
    ∃ d ∈ liftedCNF φ b, d.eval σ = false ∧
      ∀ l ∈ d, l.1 ∈ (c.map Prod.fst).toFinset.biUnion (block b) := by
  let x : Fin n → Fin (2 ^ b) := fun i => BitString.equivFin b fun j => σ (.inl (i, j))
  let y : Fin n → Fin (2 ^ b) → Bool := fun i v => σ (.inr (i, v))
  let f : Fin (c.map Prod.fst).dedup.length → Fin (2 ^ b) :=
    fun i => x (c.map Prod.fst).dedup[i]
  refine ⟨liftedClause c f, mem_liftedCNF_iff.mpr ⟨c, hc, f, rfl⟩, ?_, ?_⟩
  · have hσ : Sum.elim (aliceAssign x) (bobAssign y) = σ := by
      funext w
      cases w with
      | inl p => exact BitString.testBit_equivFin (fun j => σ (.inl (p.1, j))) p.2
      | inr p => rfl
    rw [← hσ]
    exact (liftedClause_eval_iff c f x y).mpr ⟨fun _ => rfl, hfalse⟩
  · intro l hl
    dsimp only [liftedClause] at hl
    rcases List.mem_append.mp hl with h | h
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨i, j, rfl⟩ := h
      exact mem_biUnion.mpr ⟨(c.map Prod.fst).dedup[i],
        List.mem_toFinset.mpr (List.mem_dedup.mp (List.getElem_mem _)), by simp [block]⟩
    · obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp h
      exact mem_biUnion.mpr ⟨l.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hmem, rfl⟩),
        by simp [block]⟩

end Cslib.Communication.Lifting
