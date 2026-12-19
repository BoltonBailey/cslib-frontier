/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Arithmetization
import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Internal.Compiler

/-!
# Extended Frege and Frege simulate in linear `IPS` (`EF ≤ IPS_LIN`, `Frege ≤ VP-IPS_LIN`)

Every Extended Frege (`EF`) refutation `L` of a CNF `φ` (encoded via `Clause.toFormula`) compiles
constructively along a shared straight-line arithmetic DAG into a **linear-in-axioms Ideal Proof
System (`IPS_LIN`)** refutation (`Cslib.Logic.PL.IPS.IsLinearRefutation`) over **every** commutative
ring `R` (all characteristics, including `char R = 2`), using only constants in `{0, 1, -1}` and
no PIT axioms [GrochowPitassi2018] (building on Pitassi's algebraic simulation of Frege).

1. **Proposition arithmetization (`ExtendedFrege.Arithmetization`):**
   Maps propositions to multivariate polynomials over `R` with `1 = true` and `0 = false` for
   `Proposition.truthPoly`, and `0 = true`, `1 = false` for `Proposition.falsityPoly`
   (`1 - truthPoly`). Connects `Frege/Resolution`'s `Clause.toFormula` directly to
   `Algebraic/CNF/Boolean`'s `Clause.toBoolPoly` via
   `Clause.falsityPoly_toFormula : c.toFormula.falsityPoly R = c.dedup.toBoolPoly R`.
2. **Shared-DAG linear-in-axioms compiler (`EF ≤ IPS_LIN`):**
   Maintains a variable environment storing, for each active variable `u`, both its substituted
   truth polynomial `ρ u` (with `ρ u = X u` on `φ.vars`, `ρ u = 0` on fresh non-extension atoms,
   and `ρ v = aeval ρ (ψ.truthPoly R)` on Cook–Reckhow extension atoms `v ↔ ψ`) and an
   `IsLinearInAxioms` Booleanity lift `B_u` satisfying `substAxioms F B_u = ρ u * (1 - ρ u)`.
   - Duplicate literals in `c` are reduced to `c.dedup` via
     `(1 - l.truthPoly R)^2 - (1 - l.truthPoly R) = boolAxiom l.1` in `≤ 7 * c.length^2 + 2` nodes
     (and `1` node when `c.Nodup`).
   - All 9 `Frege.IsAxiom` schemas (`k`, `s`, `dne`, `andElimL`, `andElimR`, `andIntro`,
     `orIntroL`, `orIntroR`, `orElim`), modus ponens (`(1 - b) * Q_ψ + Q_{ψ → χ}`), and extension
     axioms (`(2 - t*(1-t)) * B_ψ`, encoding `2` as `1 + 1`) preserve `IsLinearInAxioms` and add
     at most `23 * line.size` nodes per proof line.
3. **Simultaneous size-and-degree simulation for Frege (`Frege ≤ VP-IPS_LIN`):**
   Because `Frege.IsProof` has no `ext` rule, every active atom satisfies `deg(ρ u) ≤ 1` and
   `deg(B_u) ≤ 1`, so the same compiler bounds both circuit node size (`≤ 23 * Frege.proofSize L`
   for duplicate-free CNFs, `≤ 23 * Frege.proofSize L + 7 * ∑ c.length^2 + 2 * φ.length` in general)
   and formal certificate degree (`≤ Frege.proofSize L + (φ.map List.length).sum + 1`).

**Scope note:** This module proves unconditional algebraic circuit *size* simulation
(`EF ≤ IPS_LIN`) and simultaneous size-and-degree simulation (`Frege ≤ VP-IPS_LIN`) over arbitrary
commutative rings `R`. Nested `EF` extensions can yield exponential formal degree while keeping
circuit size linear, so `EF` targets unrestricted-degree `IPS.RefutableInLinearSize` rather than
`IPS.RefutableInLinearSizeAndDegree`. Machine-level `MultiTapeTM` polynomial-time compilation
(`p`-simulation) and the conditional reverse direction `IPS ≤_p EF` (requiring PIT axioms) are
separate milestones.

## Main definitions

* `Cslib.Logic.PL.Proposition.truthPoly`: arithmetic truth polynomial (`1 = true`, `0 = false`).
* `Cslib.Logic.PL.Proposition.falsityPoly`: arithmetic falsity polynomial (`1 - truthPoly`).

## Main results

* `Cslib.Logic.PL.Proposition.eval_truthPoly`, `Cslib.Logic.PL.Proposition.eval_falsityPoly`:
  pointwise Boolean-cube evaluation.
* `Cslib.Logic.PL.Proposition.aeval_truthPoly_congr`,
  `Cslib.Logic.PL.Proposition.aeval_falsityPoly_congr`: dependence only on `Proposition.atoms`.
* `Cslib.Logic.PL.Clause.falsityPoly_toFormula`,
  `Cslib.Logic.PL.Clause.falsityPoly_toFormula_of_nodup`: exact equality with `Clause.toBoolPoly`.
* `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef`,
  `Cslib.Logic.PL.IPS.exists_isLinearRefutation_of_ef_of_nodup`: general `EF ≤ IPS_LIN` compiler
  over arbitrary `[DecidableEq V]` and `[CommRing R]`.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef_of_nodup`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSize_of_ef`: CNF `EF ≤ IPS_LIN` simulation.
* `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege`,
  `Cslib.Logic.PL.CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup`: `Frege ≤ VP-IPS_LIN`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.Logic.PL.Algebraic Cslib.Logic.PL.IPS.ExtendedFrege.Internal

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- **Tight linear-size `EF ≤ IPS_LIN` compilation for duplicate-free CNFs**
[GrochowPitassi2018]: over any `[DecidableEq V]` (including infinite `V`) and any commutative ring
`R`, every `EF` refutation `L` of a duplicate-free CNF `φ` compiles into a linear-in-axioms `IPS`
refutation of any input list `F` containing `φ.toBoolPolys R` and `boolAxiom u` for `u ∈ φ.vars`,
of node size at most `23 * Frege.proofSize L` (no dependence on `|φ|` or `|V|`). -/
theorem IPS.exists_isLinearRefutation_of_ef_of_nodup {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hnodup : ∀ c ∈ φ, c.Nodup)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧ C.size ≤ 23 * Frege.proofSize L := by
  obtain ⟨C, hC, hCs, _⟩ := proofCompiled_to_certificate
    (compileEF_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL) hbot
  exact ⟨C, hC, by simpa [DAGState.empty, DAGState.nodes] using hCs⟩

/-- **General `EF ≤ IPS_LIN` compilation** [GrochowPitassi2018]: over any `[DecidableEq V]` and any
commutative ring `R`, every `EF` refutation `L` of an arbitrary CNF `φ` (allowing duplicate
literals) compiles into an `IPS_LIN` refutation of node size at most
`23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length`. -/
theorem IPS.exists_isLinearRefutation_of_ef {φ : CNF V}
    {F : List (MvPolynomial V R)} {L : List (Frege.Formula V)}
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F)
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧
      C.size ≤ 23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length := by
  obtain ⟨st₀, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨C, hC, hCs, _⟩ := proofCompiled_to_certificate
    (compileEF_program hboolF st₀ ((φ.map List.length).sum + 1) (precompiled_clause_handler hcw) hL)
    hbot
  exact ⟨C, hC, by omega⟩

variable [Fintype V]

/-- **Tight linear-size `EF ≤ IPS_LIN` simulation for duplicate-free CNFs** [GrochowPitassi2018]:
node size `≤ 23 * s` over every commutative ring `R` (no dependence on `|φ|` or `|V|`). -/
theorem CNF.ips_refutableInLinearSize_of_ef_of_nodup {φ : CNF V} {s : ℕ}
    (hnodup : ∀ c ∈ φ, c.Nodup) (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R) (23 * s) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  obtain ⟨C, hC, hCs⟩ := IPS.exists_isLinearRefutation_of_ef_of_nodup hnodup
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) hL hbot
  exact ⟨C, hC, hCs.trans (Nat.mul_le_mul_left 23 hs)⟩

/-- **`EF ≤ IPS_LIN` CNF refutation simulation** [GrochowPitassi2018] (arbitrary CNF, arbitrary
commutative ring `R`). -/
theorem CNF.ips_refutableInLinearSize_of_ef {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    IPS.RefutableInLinearSize (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * s + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  obtain ⟨C, hC, hCs⟩ := IPS.exists_isLinearRefutation_of_ef
    (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    (fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := R) u)) hL hbot
  exact ⟨C, hC, hCs.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 23 hs) _) _)⟩

/-- **`Frege ≤ VP-IPS_LIN` for duplicate-free CNFs** [GrochowPitassi2018]: simultaneous linear
circuit size (`≤ 23 * Frege.proofSize L`) and linear formal certificate degree
(`≤ Frege.proofSize L + 1`) over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege_of_nodup {φ : CNF V}
    {L : List (Frege.Formula V)} (hnodup : ∀ c ∈ φ, c.Nodup)
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L) (Frege.proofSize L + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨C, hC, hCs, hCd⟩ := proofCompiled_to_certificate
    (compileFrege_program hboolF DAGState.empty 1 (nodup_clause_handler hnodup hφF) hL) hbot
  exact ⟨C, hC, by simpa [DAGState.empty, DAGState.nodes] using hCs, hCd rfl⟩

/-- **`Frege ≤ VP-IPS_LIN` (general CNF)** [GrochowPitassi2018]: simultaneous polynomial size and
polynomial formal certificate degree over every commutative ring `R`. -/
theorem CNF.ips_refutableInLinearSizeAndDegree_of_frege {φ : CNF V}
    {L : List (Frege.Formula V)}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Frege.Formula V) ∈ L) :
    IPS.RefutableInLinearSizeAndDegree (φ.toBoolPolys R ++ boolAxioms V R)
      (23 * Frege.proofSize L + 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length)
      (Frege.proofSize L + (φ.map List.length).sum + 1) := by
  have hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hboolF : ∀ u ∈ φ.vars,
      (boolAxiom u : MvPolynomial V R) ∈ φ.toBoolPolys R ++ boolAxioms V R :=
    fun u _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms u)
  obtain ⟨st₀, hn₀, hcw⟩ := compileAllClauses φ hφF hboolF
  obtain ⟨C, hC, hCs, hCd⟩ := proofCompiled_to_certificate
    (compileFrege_program hboolF st₀ ((φ.map List.length).sum + 1) (precompiled_clause_handler hcw)
      hL) hbot
  exact ⟨C, hC, by omega, hCd rfl⟩

end Cslib.Logic.PL
