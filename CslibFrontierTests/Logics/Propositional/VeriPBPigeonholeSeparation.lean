/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.PseudoBoolean.PigeonholeSeparation
import CslibFrontier.Logics.Propositional.CNF.LRATRat

/-! The separation of the implicational VeriPB kernel (`VeriPB.check`, `Proof.isKernel`) from
LRUP (`CNF.checkLRUP`, RUP-only LRAT without RAT steps) on the pigeonhole formulas, with the
variables of `PHP^{n+1}_n` numbered by `finProdFinEquiv`. Full LRAT with RAT steps
(`CNF.checkLRATRat`) is not separated here. Also includes checked boundary witnesses for
`Proof.size`, `Proof.isKernel`, and RAT rejection by `CNF.checkLRUP`. -/

@[expose] public section

namespace CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation

open Cslib Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-- The variable of pigeon `i` and hole `j` is `i n + j`. -/
def name (n : ℕ) (p : Fin (n + 1) × Fin n) : ℕ := (finProdFinEquiv p : ℕ)

theorem name_injective (n : ℕ) : (name n).Injective :=
  Fin.val_injective.comp finProdFinEquiv.injective

-- Cubic-size cutting-planes VeriPB proofs of `PHP^{n+1}_n`.
example (n : ℕ) :
    ∃ P : Proof, check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true ∧
      P.steps.length ≤ (n + 1) * (n + 2) ^ 2 ∧ P.size ≤ 4 * ((n + 1) * (n + 2) ^ 2) ∧
      P.isKernel = true :=
  let ⟨P, hP, hlen, _, hsize, hker, _⟩ := exists_check_pigeonhole n.lt_succ_self (name_injective n)
  ⟨P, hP, hlen, hsize, hker⟩

-- No polynomially bounded translation of these cutting-planes VeriPB proofs into LRUP certificates.
example :
    ¬ ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧ ∀ (n s : ℕ) (P : Proof),
      check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true →
      P.steps.all Step.IsCP → P.size ≤ s →
      ∃ cert, ((CNF.pigeonhole (n + 1) n).relabel (name n)).checkLRUP cert = true ∧
        min (CNF.lrupHintCount cert.toList) cert.size ≤ g s :=
  not_exists_polynomiallyBounded_checkLRUP_pigeonhole name_injective

-- Every accepted LRUP certificate for these formulas gives an accepted kernel VeriPB proof whose
-- `Proof.size` is polynomially bounded in that of the certificate.
example : ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧
    ∀ (n : ℕ) (cert : Array Std.Tactic.BVDecide.LRAT.IntAction),
    ((CNF.pigeonhole (n + 1) n).relabel (name n)).checkLRUP cert = true →
    ∃ P : Proof, check (((CNF.pigeonhole (n + 1) n).relabel (name n)).map Clause.toPB) P = true ∧
      P.isKernel = true ∧ P.size ≤ g (cert.size + CNF.lrupHintCount cert.toList) :=
  let ⟨g, hg, h⟩ := exists_polynomiallyBounded_check_of_checkLRUP
  ⟨g, hg, fun _ cert hc => h _ _ cert hc le_rfl⟩

-- For every polynomially bounded `g`, some CNF has an accepted kernel VeriPB proof of size `s` and
-- no accepted LRUP certificate of size at most `g s`.
example {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∃ (φ : CNF ℕ) (s : ℕ) (P : Proof), check (φ.map Clause.toPB) P = true ∧
      P.isKernel = true ∧ P.size ≤ s ∧
      ∀ cert, φ.checkLRUP cert = true → g s < cert.size + CNF.lrupHintCount cert.toList := by
  by_contra h
  push Not at h
  exact not_exists_polynomiallyBounded_checkLRUP_of_check ⟨g, hg, h⟩

end CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation

end

namespace CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Std.Tactic.BVDecide

/-! ### Boundary witnesses for `Proof.size`, `Proof.isKernel`, and RAT rejection -/

/-- A 3-clause Horn chain `x₀, ¬x₀ ∨ x₁, ¬x₁`. -/
private abbrev horn : CNF ℕ := [[(0, true)], [(0, false), (1, true)], [(1, false)]]

/-- Single-step `.pol` refutation of `horn`: `steps.length = 1` and `hintCount = 0`, yet
`Proof.size = 6` because the five `PolOp`s are charged. -/
private abbrev hornPolProof : Proof := ⟨[.pol [.id 1, .id 2, .add, .id 3, .add]], 4⟩

example : check (horn.map Clause.toPB) hornPolProof = true ∧ hornPolProof.steps.length = 1 ∧
    hintCount hornPolProof.steps = 0 ∧ hornPolProof.isKernel = true ∧ hornPolProof.size = 6 := by
  decide +kernel

/-- A `pbc` proof whose subproof uses a 5-operation `.pol` step: `Proof.size = 10` charges the
outer `pbc`, the nested `.pol` step and its 5 operations, and the concluding `.rup` step and its
2 hints. -/
private abbrev hornPbcProof : Proof :=
  ⟨[.pbc ⟨[(1, (1, true))], 1⟩ [.pol [.id 1, .id 2, .add, .id 4, .add]] 5,
    .rup ⟨[], 1⟩ [.id 6, .id 3]], 7⟩

example : check (horn.map Clause.toPB) hornPbcProof = true ∧ hornPbcProof.isKernel = true ∧
    hornPbcProof.size = 10 := by
  decide +kernel

/-- Top-level hintless `rupSearch` is accepted by `check` but excluded by `Proof.isKernel`. -/
private abbrev hornRupSearchProof : Proof := ⟨[.rupSearch ⟨[], 1⟩], 4⟩

example : check (horn.map Clause.toPB) hornRupSearchProof = true ∧
    hornRupSearchProof.isKernel = false := by
  decide +kernel

/-- Nested hintless `rupSearch` inside `pbc` is accepted by `check` but excluded by
`Proof.isKernel`. -/
private abbrev hornNestedRupSearchProof : Proof :=
  ⟨[.pbc ⟨[(1, (1, true))], 1⟩ [.rupSearch ⟨[], 1⟩] 5, .rup ⟨[], 1⟩ [.id 6, .id 3]], 7⟩

example : check (horn.map Clause.toPB) hornNestedRupSearchProof = true ∧
    hornNestedRupSearchProof.isKernel = false := by
  decide +kernel

/-- Every clause over two variables, with a full-LRAT refutation using RAT steps: accepted by
`CNF.checkLRATRat`, rejected by `CNF.checkLRUP`. -/
private abbrev twoVar : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

private abbrev certRat : Array LRAT.IntAction :=
  #[.addRat 5 #[3] (3, true) #[] #[], .addRat 6 #[-3, 1] (3, false) #[] #[(5, #[1, 2])],
    .addRup 7 #[1] #[6, 5], .addEmpty 8 #[7, 3, 4]]

example : twoVar.checkLRATRat certRat = true ∧ twoVar.checkLRUP certRat = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBPigeonholeSeparation
