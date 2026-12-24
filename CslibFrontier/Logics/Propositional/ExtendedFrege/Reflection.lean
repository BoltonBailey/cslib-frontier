/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.ExtendedFrege.CookReckhow
public import CslibFrontier.Logics.Propositional.Frege.ListConnectives
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propositional Reflection Principles, Consistency, and Reflection-Implies-Simulation for `EF`

This module formalizes circuit-specific **propositional reflection principles** `RFN(V)`
(`rfnFormula V`) and **consistency principles** `CON(V)` (`conFormula V`) for explicit De Morgan
verifier circuits `V`, introduces a non-uniform, one-sided simulating sound verifier interface
`VerifierCircuitFamily P` for Cook–Reckhow propositional proof systems
`P : Cslib.Complexity.ProofSystem encCNF UNSAT`, and proves the Cook / Krajíček–Pudlák
non-uniform **reflection-implies-simulation theorem** for Extended Frege (`EF`) ([Cook1975];
[CookReckhow1979]; [KrajicekPudlak1989]; [Krajicek1995]; [Krajicek2019]):

1. **Atom compaction and concrete circuit-trace evaluation in `EF` (Part 1):**
   - `EF.size_andList_circuitExtLines_le`: linear size bound `≤ 12 * g + 3` for the conjunction of
     circuit wire-extension equations.
   - `EF.RefutableInSize.of_compact`: transfers any `EF` refutation of `φ.compact` back to `φ`
     with identical symbol size.
   - `EF.exists_frege_andList_subst_circuitExtLines`: any concrete-input substitution of
     `EF.circuitExtLines w p` (setting every wire to its exact Boolean trace value) has a closed
     `O((g + 1) ^ 2)`-symbol `Frege` proof of its conjunction.
2. **Propositional reflection principles `rfnFormula` and Reflection-Implies-Simulation (Part 2):**
   - Encodes an `m`-clause CNF over `< n` variables as a `2 * m * n`-bit signed-literal matrix
     (`cnfMatrixBits`, `matrixBitsToCNF`), paired with `cnfSatFormula n m L` asserting that a truth
     assignment `α : Fin n → Bool` satisfies every clause.
   - `exists_verifierCircuitFamily_of_proofSystem`: unconditionally extracts
     `Nonempty (VerifierCircuitFamily P)` for **every** Cook–Reckhow proof system
     `P : ProofSystem encCNF UNSAT` from extensional `P.toFun` via `CNF.isPolyTime_compact`,
     `Cslib.Circuits.Boolean.PPoly.exists_of_polyTime`, and
     `Cslib.Circuits.Boolean.complexity_substitute_le`.
   - `rfnFormula V`: the propositional reflection tautology
     `andList (EF.circuitExtLines w V.program) → var (w (V.outputs 0)) → cnfSatFormula n m L → ⊥`
     (`eval_rfnFormula_eq_true`).
   - `EF.refutableInSize_of_derivableInSize_rfnFormula` &
     `EF.proofSystem_simulates_of_hasPolyReflection`: non-uniform reflection-implies-simulation
     theorem (`EF.proofSystem.Simulates P`) from polynomial-size `EF` proofs of `rfnFormula` for a
     sound verifier circuit family `V : VerifierCircuitFamily P` ([Cook1975];
     [KrajicekPudlak1989]).
3. **Propositional consistency `conFormula` and `RFN → CON` (Part 3):**
   - `conFormula V` (`m = 0`, asserting `V` rejects every purported proof of the trivially
     satisfiable empty CNF `[]`) and linear-size `EF` reduction
     `EF.derivableInSize_conFormula_of_rfnFormula`.

## Scope and citation note

This module proves the non-uniform reflection-implies-simulation direction (`HasPolyReflection V` ⇒
`EF.proofSystem.Simulates P`) for arbitrary `P : ProofSystem encCNF UNSAT` and the linear-size
reduction `RFN(V) → CON(V)`. Specifically:

* **Circuit-specific `RFN(V)` and `CON(V)`:** `rfnFormula V` and `conFormula V` formalize
  propositional reflection and consistency for a *given* De Morgan circuit `V`, not canonical
  intensional `RFN(P)` or `CON(P)` of a proof system `P`.
* **Non-uniform simulating verifier interface:** `VerifierCircuitFamily P` is intentionally kept as
  a loose, non-uniform, one-sided simulating sound verifier interface so that hypothesis-position
  theorems (`proofSystem_simulates_of_hasPolyReflection` and
  `ExtendedFregeOptimal.proofSystem_isOptimal_of_forall_hasPolyReflection`) stay maximally general.
  It requires `UNSAT`-soundness on `matrixBitsToCNF n m mbits` rather than exact `P`-proof
  validity, imposes no circuit uniformity or functional relation between `π` and the accepted
  witness `w`, and leaves the `m = 0` slice `V.circuit n 0 L` unconstrained by `complete` (because
  `(P π).compact ≠ []` for every sound `P`). Consequently, neither `∃ V, HasPolyReflection V` nor
  `∀ V, HasPolyReflection V` expresses canonical `EF ⊢_poly RFN(P)` (nor is `EF.Simulates P` a
  direct converse in this interface), and `exists_verifierCircuitFamily_of_proofSystem` (which
  returns `Nonempty (VerifierCircuitFamily P)` from extensional `P.toFun`, identically `false` at
  `m = 0`) does not yield a canonical `CON(P)` (which requires a fixed uniform or
  Turing-machine-tableau circuit for `P`'s intensional verifier).

Optimality consequences live in
`CslibFrontier.Computability.Complexity.ProofSystem.ExtendedFregeOptimal`; an explicit checked
`HasPolyReflection` instance (`EF.resVerifierCircuitFamily`) for `Resolution.proofSystem` is proved
in the Resolution reflection modules. Canonical uniform/tableau `RFN(P)` / `CON(P)`, the uniform
`EF.PSimulates P` converse via `PV`-provable soundness, and explicit `RFN(CP*)` / `RFN(Frege)`
instances are left to future work. Paper citations ([Cook1975]; [CookReckhow1979];
[KrajicekPudlak1989]; [Krajicek1995]; [Krajicek2019]) identify the classical sources of these
results; specific theorem-level locators in those texts were not directly consulted.

## Main definitions

* `Cslib.Logic.PL.EF.RFNVar`, `Cslib.Logic.PL.EF.cnfMatrixBits`,
  `Cslib.Logic.PL.EF.matrixBitsToCNF`, `Cslib.Logic.PL.EF.cnfSatFormula`: canonical bit-matrix
  CNF representation and propositional satisfiability formula.
* `Cslib.Logic.PL.EF.IsSoundVerifierCircuit`, `Cslib.Logic.PL.EF.VerifierCircuitFamily`,
  `Cslib.Logic.PL.EF.rfnFormula`, `Cslib.Logic.PL.EF.HasPolyReflection`,
  `Cslib.Logic.PL.EF.conFormula`: non-uniform simulating sound verifier interface and
  circuit-specific propositional reflection and consistency principles `RFN(V)` / `CON(V)`.

## Main results

* `Cslib.Logic.PL.EF.RefutableInSize.of_compact`,
  `Cslib.Logic.PL.EF.exists_frege_andList_subst_circuitExtLines`: compaction transfer and
  quadratic-size concrete circuit-trace evaluation in `Frege`/`EF`.
* `Cslib.Logic.PL.EF.exists_verifierCircuitFamily_of_proofSystem`: unconditional extraction of a
  polynomial-size sound verifier circuit family for every `P : ProofSystem encCNF UNSAT`.
* `Cslib.Logic.PL.EF.eval_rfnFormula_eq_true`,
  `Cslib.Logic.PL.EF.refutableInSize_of_derivableInSize_rfnFormula`,
  `Cslib.Logic.PL.EF.proofSystem_simulates_of_hasPolyReflection`: non-uniform Cook /
  Krajíček–Pudlák reflection-implies-simulation theorem for `EF`.
* `Cslib.Logic.PL.EF.eval_conFormula_eq_true`,
  `Cslib.Logic.PL.EF.derivableInSize_conFormula_of_rfnFormula`: tautology verification and
  linear-size `EF` reduction from `RFN` to `CON`.

## References

* [S. A. Cook, *Feasibly constructive proofs and the propositional calculus*][Cook1975]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*][Krajicek1995]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
* [J. Krajíček, P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*][KrajicekPudlak1989]
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Frege Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace EF

/-! ### Part 1: Compaction Transfer and Concrete Circuit-Trace Evaluation -/

/-- The conjunction `andList (circuitExtLines w p)` of a `g`-gate De Morgan circuit's wire
extension equations has symbol size at most `12 * g + 3`. -/
theorem size_andList_circuitExtLines_le {n g : ℕ} {V : Type*} (w : Wire n g → V)
    (p : Program Boolean.signature n g) :
    (andList (circuitExtLines w p)).size ≤ 12 * g + 3 := by
  have h1 := Frege.size_andList (circuitExtLines w p)
  have h2 := proofSize_circuitExtLines_le w p
  rw [length_circuitExtLines] at h1
  omega

/-- **Compaction transfer for `EF` refutations**: any `EF` refutation of `φ.compact` transfers back
to an `EF` refutation of `φ` with the exact same symbol size. -/
theorem RefutableInSize.of_compact {φ : CNF ℕ} {s : ℕ}
    (h : RefutableInSize (φ.compact.map Clause.toFormula) s) :
    RefutableInSize (φ.map Clause.toFormula) s := by
  classical
  let B : ℕ := φ.vars.toFinset.sup id + 1
  have hltB : ∀ v ∈ φ.vars, v < B := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.2 hv))
  let uncomp : ℕ → ℕ := fun i =>
    if hi : i ∈ φ.compact.vars then φ.vars[i]'(CNF.mem_vars_compact_lt φ hi) else i + B
  have huncomp_idxOf : ∀ v ∈ φ.vars, uncomp (φ.vars.idxOf v) = v := by
    intro v hv
    have hmem_c : φ.vars.idxOf v ∈ φ.compact.vars := by
      rw [CNF.mem_vars] at hv ⊢
      obtain ⟨c, hc, b, hlb⟩ := hv
      exact ⟨Clause.relabel φ.vars.idxOf c, List.mem_map.2 ⟨c, hc, rfl⟩, b,
        List.mem_map.2 ⟨(v, b), hlb, rfl⟩⟩
    simp only [uncomp, hmem_c, ↓reduceDIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  have huncomp_inj : Function.Injective uncomp := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ φ.compact.vars <;> by_cases h2 : i₂ ∈ φ.compact.vars <;>
      simp only [uncomp, h1, h2, ↓reduceDIte] at heq
    · have hidx (i : ℕ) (hi : i ∈ φ.compact.vars) :
          φ.vars.idxOf (φ.vars[i]'(CNF.mem_vars_compact_lt φ hi)) = i := by
        obtain ⟨_, hc, b, hl⟩ := CNF.mem_vars.1 hi
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        obtain ⟨⟨v₀, b₀⟩, hl₀, hpair⟩ := List.mem_map.1 hl
        rcases Prod.mk.inj hpair with ⟨rfl, -⟩
        exact congrArg φ.vars.idxOf
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem (CNF.mem_vars.2 ⟨c₀, hc₀, b₀, hl₀⟩)))
      have e1 := hidx i₁ h1
      rw [heq] at e1
      exact e1.symm.trans (hidx i₂ h2)
    · have := hltB _ (List.getElem_mem (CNF.mem_vars_compact_lt φ h1))
      omega
    · have := hltB _ (List.getElem_mem (CNF.mem_vars_compact_lt φ h2))
      omega
    · omega
  have hmap_clause : ∀ c ∈ φ,
      ((Clause.relabel φ.vars.idxOf c).toFormula).subst (var ∘ uncomp) = c.toFormula := by
    intro c hc
    have hcomp_c : (Clause.relabel φ.vars.idxOf c).map (Prod.map uncomp id) = c := by
      simp only [Clause.relabel, List.map_map]
      conv_rhs => rw [← List.map_id c]
      refine List.map_congr_left fun ⟨v, b⟩ hl => ?_
      simp only [Function.comp_apply, Prod.map, id_eq]
      exact Prod.ext (huncomp_idxOf v (CNF.mem_vars.2 ⟨c, hc, b, hl⟩)) rfl
    have hdedup : (Clause.relabel φ.vars.idxOf c).dedup.map (Prod.map uncomp id) = c.dedup := by
      rw [← List.dedup_map_of_injective (huncomp_inj.prodMap Function.injective_id), hcomp_c]
    rw [Clause.toFormula, Clause.toFormula, Frege.subst_imps, ← hdedup]
    change imps _ ⊥ = imps _ ⊥
    congr 1
    simp only [List.map_map]
    refine List.map_congr_left fun ⟨v, b⟩ _ => ?_
    cases b <;> rfl
  obtain ⟨L, hL, hbot, hsize⟩ := derivableInSize_iff_of_infinite.1 h
  have hL' := hL.mapAtoms huncomp_inj
  have hΓeq : (φ.compact.map Clause.toFormula).map (Proposition.subst (var ∘ uncomp)) =
      φ.map Clause.toFormula := by
    simp only [CNF.compact, CNF.relabel, List.map_map]
    exact List.map_congr_left hmap_clause
  rw [hΓeq] at hL'
  exact hL'.derivableInSize (List.mem_map_of_mem hbot) (by rwa [Frege.proofSize_map_var])

/-- **Concrete-input circuit-trace evaluation in `Frege`**: substituting every wire `w u` occurring
in `EF.circuitExtLines w p` by its exact concrete Boolean trace constant (`⊤` / `⊥`) yields a
conjunction `andList` provable in closed `Frege` of symbol size `O((g + 1) ^ 2)`. -/
theorem exists_frege_andList_subst_circuitExtLines :
    ∃ C : ℕ, ∀ {n g : ℕ} (p : Program Boolean.signature n g) {V : Type*}
        (w : Wire n g → V), Function.Injective w → ∀ (x : BitString n)
        (σ : V → Formula V),
        (∀ u, (∃ χ ∈ circuitExtLines w p, w u ∈ χ.atoms) →
          σ (w u) = boolConst (p.trace Boolean.interpretation x u)) →
        ∀ (Γ : List (Formula V)),
        ∃ L, Frege.IsProof Γ L ∧
          andList ((circuitExtLines w p).map (Proposition.subst σ)) ∈ L ∧
          proofSize L ≤ C * (g + 1) ^ 2 := by
  refine ⟨202 * 33 * (80 * 33 + 200) + 500, fun {n g} p {V} w hw x σ hσ Γ => ?_⟩
  have hσ3 : ∀ χ ∈ circuitExtLines w p, ∀ v ∈ χ.atoms, (σ v).size ≤ 3 := by
    intro χ hχ v hv
    obtain ⟨u, rfl⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hv
    rw [hσ u ⟨χ, hχ, hv⟩]
    exact size_boolConst_le _
  have hmem_proof : ∀ ψ ∈ (circuitExtLines w p).map (Proposition.subst σ),
      DerivableInSymbolSize Γ ψ (202 * 33 * (80 * 33 + 200)) := by
    intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    have hvars_nil : (χ.subst σ).atoms = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff σ χ v).1 hv
      obtain ⟨u, rfl⟩ := mem_range_of_mem_atoms_circuitExtLines hχ ha
      rw [hσ u ⟨χ, hχ, ha⟩, atoms_boolConst] at hva
      cases hva
    have heval_true : (χ.subst σ).eval (fun _ => false) = true := by
      classical
      rw [Frege.eval_subst_bool]
      let τ : V → Bool := Function.extend w (p.trace Boolean.interpretation x) (fun _ => false)
      have hagree : ∀ v ∈ χ.atoms, (σ v).eval (fun _ => false) = τ v := by
        intro v hv
        obtain ⟨u, rfl⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hv
        rw [hσ u ⟨χ, hχ, hv⟩, eval_boolConst]
        exact (hw.extend_apply _ _ u).symm
      rw [Proposition.eval_congr hagree]
      refine (eval_circuitExtLines_iff_eq_trace w p (σ := τ)).2 (fun u => ?_) χ hχ
      dsimp only [τ]
      rw [hw.extend_apply]
      congr 1
      funext i
      rw [hw.extend_apply, Program.trace_input]
    have hχ_sz : χ.size ≤ 11 := size_mem_circuitExtLines_le w p hχ
    have hsub_sz : (χ.subst σ).size ≤ 33 := by
      have h1 := Frege.size_subst_le (hσ3 χ hχ)
      rw [show max 1 3 = 3 from rfl] at h1
      omega
    have hev := DerivableInSymbolSize.eval_closed (Γ := Γ) hvars_nil
    rw [heval_true, Formula.signed_true] at hev
    exact hev.mono (by nlinarith)
  refine (Frege.derivableInSymbolSize_andList_of_forall _ _ hmem_proof).mono ?_
  have hlen : ((circuitExtLines w p).map (Proposition.subst σ)).length = g := by
    rw [List.length_map, length_circuitExtLines]
  have hss : proofSize ((circuitExtLines w p).map (Proposition.subst σ)) ≤ 33 * g := by
    have h1 := Frege.proofSize_map_subst_le hσ3
    have h2 := proofSize_circuitExtLines_le w p
    rw [show max 1 3 = 3 from rfl] at h1
    omega
  rw [hlen]
  have hstep : g * (202 * 33 * (80 * 33 + 200) +
      10 * (proofSize ((circuitExtLines w p).map (Proposition.subst σ)) + g + 3)) ≤
      g * (202 * 33 * (80 * 33 + 200) + 10 * (33 * g + g + 3)) := Nat.mul_le_mul_left g (by omega)
  nlinarith

/-! ### Part 2: Propositional Reflection Principles `RFN` & Reflection-Implies-Simulation -/

/-- Variable namespace for the propositional reflection principle `rfnFormula` on `m`-clause CNFs
over `n` variables and length-`L` proofs. -/
inductive RFNVar (n m L : ℕ) : Type
  /-- Positive occurrence of variable `i` in clause `j`. -/
  | pos (j : Fin m) (i : Fin n)
  /-- Negative occurrence of variable `i` in clause `j`. -/
  | neg (j : Fin m) (i : Fin n)
  /-- Truth assignment bit `α(i)`. -/
  | val (i : Fin n)
  /-- Bit `k` of the proof string `π : BitString L`. -/
  | proofBit (k : Fin L)
  /-- Internal gate wire `g` of the verifier circuit `V`. -/
  | gate (g : ℕ)
  /-- Fresh `EF` extension atoms. -/
  | ext (idx : ℕ)
  deriving DecidableEq

instance {n m L : ℕ} : Infinite (RFNVar n m L) :=
  Infinite.of_injective RFNVar.ext fun _ _ h => RFNVar.ext.inj h

/-- Canonical injective embedding `RFNVar n m L → ℕ` sending `val i` to `i.val` (matching compact
CNF variables `0, …, n - 1` directly). -/
private def RFNVar.toNat {n m L : ℕ} : RFNVar n m L → ℕ
  | .val i => i.val
  | .pos j i => n + Nat.pair 0 (Nat.pair j.val i.val)
  | .neg j i => n + Nat.pair 1 (Nat.pair j.val i.val)
  | .proofBit k => n + Nat.pair 2 k.val
  | .gate g => n + Nat.pair 3 g
  | .ext idx => n + Nat.pair 4 idx

/-- `RFNVar.toNat` is globally injective. -/
private theorem RFNVar.toNat_injective {n m L : ℕ} :
    Function.Injective (RFNVar.toNat (n := n) (m := m) (L := L)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [RFNVar.toNat, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at h
  all_goals first
    | exact congrArg RFNVar.val (Fin.ext h)
    | exact congrArg₂ _ (Fin.ext h.2.1) (Fin.ext h.2.2)
    | exact congrArg _ (Fin.ext h.2)
    | exact congrArg _ h.2
    | exact absurd h.1 (by decide)
    | exact absurd h (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))
    | exact absurd h.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))

/-- Index arithmetic helper for `2 * (j * n + i) + 1 < 2 * m * n`. -/
theorem matNegIdx_lt {n m : ℕ} (j : Fin m) (i : Fin n) :
    2 * (j.val * n + i.val) + 1 < 2 * m * n := by
  have h1 : j.val * n + i.val < m * n :=
    calc j.val * n + i.val < j.val * n + n := by omega
      _ = (j.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n j.isLt
  have h2 : 2 * m * n = 2 * (m * n) := by ring
  omega

/-- Index arithmetic helper for `2 * (j * n + i) < 2 * m * n`. -/
theorem matPosIdx_lt {n m : ℕ} (j : Fin m) (i : Fin n) :
    2 * (j.val * n + i.val) < 2 * m * n :=
  Nat.lt_of_succ_lt (matNegIdx_lt j i)

/-- Any index below the `2 * m * n` matrix length witnesses `0 < n`. -/
theorem pos_of_lt_matLen {n m k : ℕ} (hk : k < 2 * m * n) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk

/-- Any index `k < 2 * m * n` decodes to a clause index `k / 2 / n < m`. -/
theorem matIdx_div_lt {n m k : ℕ} (hk : k < 2 * m * n) : k / 2 / n < m :=
  Nat.div_lt_of_lt_mul (by
    have h2 : 2 * m * n = 2 * (m * n) := by ring
    have hp : k / 2 < m * n := by omega
    rwa [mul_comm])

/-- Flatten an `m`-clause CNF over `< n` variables into a `2 * m * n`-bit signed-literal matrix:
bit `2 * (j * n + i)` records `(i, true) ∈ φ[j]` and bit `2 * (j * n + i) + 1` records
`(i, false) ∈ φ[j]`. -/
@[expose] def cnfMatrixBits (n m : ℕ) (φ : CNF ℕ) : BitString (2 * m * n) :=
  fun idx =>
    let pairIdx := idx.val / 2
    let j := pairIdx / n
    let i := pairIdx % n
    let b := idx.val % 2 == 0
    decide ((i, b) ∈ φ.getD j [])

/-- Positive-literal bit lookup in `cnfMatrixBits`. -/
theorem cnfMatrixBits_pos {n m : ℕ} (φ : CNF ℕ) (j : Fin m) (i : Fin n) :
    cnfMatrixBits n m φ ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ =
      decide ((i.val, true) ∈ φ.getD j.val []) := by
  simp only [cnfMatrixBits, Nat.mul_comm j.val n,
    show (2 * (n * j.val + i.val)) / 2 = n * j.val + i.val by omega,
    Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,
    show ((2 * (n * j.val + i.val)) % 2 == 0) = true from beq_iff_eq.2 (by omega)]

/-- Negative-literal bit lookup in `cnfMatrixBits`. -/
theorem cnfMatrixBits_neg {n m : ℕ} (φ : CNF ℕ) (j : Fin m) (i : Fin n) :
    cnfMatrixBits n m φ ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ =
      decide ((i.val, false) ∈ φ.getD j.val []) := by
  simp only [cnfMatrixBits, Nat.mul_comm j.val n,
    show (2 * (n * j.val + i.val) + 1) / 2 = n * j.val + i.val by omega,
    Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  rfl

/-- Decode a `2 * m * n`-bit signed-literal matrix back into a `CNF ℕ` of `m` clauses over
`0, …, n - 1`. -/
@[expose] def matrixBitsToCNF (n m : ℕ) (mbits : BitString (2 * m * n)) : CNF ℕ :=
  (List.finRange m).map fun j =>
    (List.finRange n).flatMap fun i =>
      (if mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ then [(i.val, true)] else []) ++
      (if mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ then [(i.val, false)] else [])

/-- Propositional formula asserting that truth assignment `val` satisfies clause `j` of the
bit-matrix `(pos, neg)`. -/
@[expose] def clauseSatFormula {n m L : ℕ} (j : Fin m) : Formula (RFNVar n m L) :=
  orList <| (List.finRange n).map fun i =>
    .or (.and (var (.pos j i)) (var (.val i)))
      (.and (var (.neg j i)) (Proposition.neg (var (.val i))))

/-- Propositional formula asserting that truth assignment `val` satisfies all `m` clauses of the
bit-matrix `(pos, neg)`. -/
@[expose] def cnfSatFormula (n m L : ℕ) : Formula (RFNVar n m L) :=
  andList <| (List.finRange m).map (clauseSatFormula (n := n) (m := m) (L := L))

/-- Symbol-size upper bound for any substitution bounded by `3` on the atoms of
`clauseSatFormula j`. -/
private theorem size_subst_clauseSat_le {n m L : ℕ} {V : Type*} (j : Fin m)
    (τ : RFNVar n m L → Formula V)
    (hpos : ∀ i : Fin n, (τ (.pos j i)).size ≤ 3)
    (hneg : ∀ i : Fin n, (τ (.neg j i)).size ≤ 3)
    (hval : ∀ i : Fin n, (τ (.val i)).size ≤ 3) :
    ((clauseSatFormula j).subst τ).size ≤ 20 * n + 1 := by
  simp only [clauseSatFormula, subst_orList, List.map_map]
  have hitem : ∀ φ ∈ (List.finRange n).map ((Proposition.subst τ) ∘ fun i =>
      Proposition.or (.and (var (.pos j i)) (var (.val i)))
        (.and (var (.neg j i)) (Proposition.neg (var (.val i))))), φ.size ≤ 19 := by
    intro φ hφ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    have h1 := hpos i
    have h2 := hneg i
    have h3 := hval i
    change (Proposition.or (.and (τ (.pos j i)) (τ (.val i)))
      (.and (τ (.neg j i)) (Proposition.neg (τ (.val i))))).size ≤ 19
    simp only [Proposition.size]
    omega
  have hle := size_orList_le hitem
  simp only [List.length_map, List.length_finRange] at hle
  omega

/-- Symbol-size upper bound for any substitution bounded by `3` on the atoms of
`cnfSatFormula n m L`. -/
private theorem size_subst_cnfSatFormula_le {n m L : ℕ} {V : Type*} (τ : RFNVar n m L → Formula V)
    (hpos : ∀ (j : Fin m) (i : Fin n), (τ (.pos j i)).size ≤ 3)
    (hneg : ∀ (j : Fin m) (i : Fin n), (τ (.neg j i)).size ≤ 3)
    (hval : ∀ i : Fin n, (τ (.val i)).size ≤ 3) :
    ((cnfSatFormula n m L).subst τ).size ≤ m * (20 * n + 2) + 3 := by
  simp only [cnfSatFormula, subst_andList, List.map_map]
  refine (size_andList_le (M := 20 * n + 1) fun ψ hψ => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
  exact size_subst_clauseSat_le j τ (hpos j) (hneg j) hval

/-- Symbol-size upper bound for `cnfSatFormula n m L`. -/
theorem size_cnfSatFormula_le (n m L : ℕ) :
    (cnfSatFormula n m L).size ≤ m * (20 * n + 2) + 3 := by
  simpa only [Frege.subst_var] using
    size_subst_cnfSatFormula_le (n := n) (m := m) (L := L) var
      (fun _ _ => by simp [Proposition.size]) (fun _ _ => by simp [Proposition.size])
      (fun _ => by simp [Proposition.size])

/-- Exact Boolean semantics of `cnfSatFormula`: agrees with `(matrixBitsToCNF n m mbits).eval`. -/
theorem eval_cnfSatFormula {n m L : ℕ} (σ : RFNVar n m L → Bool) :
    (cnfSatFormula n m L).eval σ =
      (matrixBitsToCNF n m fun idx =>
        let j : Fin m := ⟨idx.val / 2 / n, matIdx_div_lt idx.isLt⟩
        let i : Fin n := ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen idx.isLt)⟩
        if idx.val % 2 = 0 then σ (.pos j i) else σ (.neg j i)).eval
        (fun v => if hv : v < n then σ (.val ⟨v, hv⟩) else false) := by
  simp only [cnfSatFormula, eval_andList, List.all_map, CNF.eval, matrixBitsToCNF]
  refine List.all_congr rfl fun j => ?_
  simp only [Function.comp_def, clauseSatFormula, eval_orList, List.any_map, Clause.eval,
    List.any_flatMap]
  refine List.any_congr rfl fun i => ?_
  simp only [Nat.mul_comm j.val n,
    show (2 * (n * j.val + i.val)) % 2 = 0 by omega, ↓reduceIte,
    show (2 * (n * j.val + i.val)) / 2 = n * j.val + i.val by omega,
    show (2 * (n * j.val + i.val) + 1) / 2 = n * j.val + i.val by omega,
    Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Fin.eta, Proposition.neg,
    Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.eval_imp_bool,
    Proposition.eval_atom_bool, Proposition.eval_bot_bool]
  cases σ (.pos j i) <;> cases σ (.neg j i) <;> simp [Literal.eval, i.isLt]

/-- Wire naming for a De Morgan verifier circuit `V : Circuit Boolean.signature (2 * m * n + L) 1`
into `RFNVar n m L`. -/
@[expose] def rfnWire {n m L g : ℕ} : Wire (2 * m * n + L) g → RFNVar n m L
  | .gate k => .gate k.val
  | .input idx =>
    if h : idx.val < 2 * m * n then
      let j : Fin m := ⟨idx.val / 2 / n, matIdx_div_lt h⟩
      let i : Fin n := ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen h)⟩
      if idx.val % 2 = 0 then .pos j i else .neg j i
    else .proofBit ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩

/-- `rfnWire` is globally injective on circuit wires. -/
theorem rfnWire_injective {n m L g : ℕ} :
    Function.Injective (rfnWire (n := n) (m := m) (L := L) (g := g)) := by
  intro u₁ u₂ h
  cases u₁ with
  | gate k₁ =>
    cases u₂ with
    | gate k₂ =>
      simp only [rfnWire, RFNVar.gate.injEq] at h
      exact congrArg Wire.gate (Fin.ext h)
    | input idx₂ => simp only [rfnWire] at h; split_ifs at h
  | input idx₁ =>
    cases u₂ with
    | gate k₂ => simp only [rfnWire] at h; split_ifs at h
    | input idx₂ =>
      simp only [rfnWire] at h
      by_cases h1 : idx₁.val < 2 * m * n <;> by_cases h2 : idx₂.val < 2 * m * n
      · simp only [h1, h2, ↓reduceDIte] at h
        have hrec : idx₁.val / 2 / n = idx₂.val / 2 / n →
            idx₁.val / 2 % n = idx₂.val / 2 % n → idx₁.val % 2 = idx₂.val % 2 →
            (Wire.input idx₁ : Wire (2 * m * n + L) g) = Wire.input idx₂ := by
          intro hj' hi' hmod
          have h1d := Nat.div_add_mod (idx₁.val / 2) n
          have h2d := Nat.div_add_mod (idx₂.val / 2) n
          rw [hj', hi'] at h1d
          exact congrArg Wire.input (Fin.ext (by omega))
        by_cases he1 : idx₁.val % 2 = 0 <;> by_cases he2 : idx₂.val % 2 = 0
        · simp only [he1, he2, ↓reduceIte, RFNVar.pos.injEq] at h
          exact hrec (congrArg Fin.val h.1) (congrArg Fin.val h.2) (by omega)
        · simp only [he1, he2, ↓reduceIte] at h; cases h
        · simp only [he1, he2, ↓reduceIte] at h; cases h
        · simp only [he1, he2, ↓reduceIte, RFNVar.neg.injEq] at h
          exact hrec (congrArg Fin.val h.1) (congrArg Fin.val h.2) (by omega)
      · simp only [h1, h2, ↓reduceDIte] at h; split_ifs at h
      · simp only [h1, h2, ↓reduceDIte] at h; split_ifs at h
      · simp only [h1, h2, ↓reduceDIte, RFNVar.proofBit.injEq] at h
        have h' := congrArg Fin.val h
        exact congrArg Wire.input (Fin.ext (by dsimp only at h'; omega))

/-- A De Morgan circuit `V : Circuit Boolean.signature (2 * m * n + L) 1` is a **sound verifier
circuit for `UNSAT`** at parameters `(n, m, L)` if whenever `V` accepts `(mbits, π)`, the encoded
CNF `matrixBitsToCNF n m mbits` is unsatisfiable. -/
@[expose] def IsSoundVerifierCircuit (n m L : ℕ)
    (V : Circuit Boolean.signature (2 * m * n + L) 1) : Prop :=
  ∀ (mbits : BitString (2 * m * n)) (π : BitString L),
    V.eval Boolean.interpretation (Fin.append mbits π) 0 = true →
      ¬ (matrixBitsToCNF n m mbits).Satisfiable

/-- A **non-uniform, one-sided simulating sound verifier circuit family** for a Cook–Reckhow proof
system `P : ProofSystem encCNF UNSAT` ([Cook1975]; [KrajicekPudlak1989]): for every `(n, m, L)`,
provides an `UNSAT`-sound De Morgan circuit `circuit n m L` of size bounded by a fixed polynomial
`sizePoly` in `n + m + L`, together with a polynomial witness-length bound `witnessPoly` such that
every `P`-proof `π` of a CNF whose compacted form has `m` clauses and variables `< n` admits some
accepted witness bitstring `w : BitString L` with `L ≤ witnessPoly.eval (n + m + π.length)`.

This interface intentionally omits circuit uniformity, exact `P`-proof recognition, and any link
between `π` and `w` so hypothesis-position theorems (`proofSystem_simulates_of_hasPolyReflection`)
remain maximally general; note that `complete` is vacuous at `m = 0` because `(P π).compact ≠ []`
for every sound `P`, leaving `circuit n 0 L` unconstrained beyond `size_le` and `sound`. -/
structure VerifierCircuitFamily (P : ProofSystem encCNF UNSAT) where
  /-- The verifier circuit for `m`-clause CNFs over `n` variables and length-`L` witnesses. -/
  circuit (n m L : ℕ) : Circuit Boolean.signature (2 * m * n + L) 1
  /-- Polynomial bound on `(circuit n m L).size` in `n + m + L`. -/
  sizePoly : Polynomial ℕ
  /-- Polynomial bound on the accepted witness length `L` in `n + m + π.length`. -/
  witnessPoly : Polynomial ℕ
  /-- Every circuit in the family has size at most `sizePoly.eval (n + m + L)`. -/
  size_le (n m L : ℕ) : (circuit n m L).size ≤ sizePoly.eval (n + m + L)
  /-- Soundness: accepting `(mbits, w)` certifies `matrixBitsToCNF n m mbits` is unsatisfiable. -/
  sound (n m L : ℕ) : IsSoundVerifierCircuit n m L (circuit n m L)
  /-- Completeness for `P`: every `P`-proof `π` whose compacted CNF has `m` clauses over `< n`
  variables has an accepted witness `w : BitString L` with `L ≤ witnessPoly.eval (n + m + |π|)`. -/
  complete (n m : ℕ) (π : List Bool) :
    (P π).compact.length = m →
    (∀ v ∈ (P π).compact.vars, v < n) →
    ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
      (circuit n m L).eval Boolean.interpretation
        (Fin.append (cnfMatrixBits n m (P π).compact) w) 0 = true

/-- **The propositional reflection principle `rfnFormula V`** for a De Morgan verifier circuit `V`
([Cook1975]; [KrajicekPudlak1989]): asserts that no truth assignment simultaneously satisfies `V`'s
circuit wire-extension equations, makes `V`'s output wire `true`, and satisfies the encoded CNF
`cnfSatFormula n m L`. -/
@[expose] def rfnFormula {n m L : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1) :
    Formula (RFNVar n m L) :=
  imp (andList (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program))
    (imp (var (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)))
      (imp (cnfSatFormula n m L) ⊥))

/-- **`rfnFormula V` is a propositional tautology** whenever `V` is a sound verifier circuit
for `UNSAT`. -/
theorem eval_rfnFormula_eq_true {n m L : ℕ} {V : Circuit Boolean.signature (2 * m * n + L) 1}
    (hV : IsSoundVerifierCircuit n m L V) (σ : RFNVar n m L → Bool) :
    (rfnFormula V).eval σ = true := by
  simp only [rfnFormula, Proposition.eval_imp_bool, eval_andList, Proposition.eval_atom_bool,
    Proposition.eval_bot_bool, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hExt : (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size))
      V.program).all (fun χ => χ.eval σ) = true
  · right
    by_cases hOut : σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)) = true
    · right
      have hEval : σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)) =
          V.eval Boolean.interpretation
            (fun i => σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input i))) 0 :=
        (eval_circuitExtLines_iff_eq_trace (rfnWire (n := n) (m := m) (L := L) (g := V.size))
          V.program).1 (List.all_eq_true.1 hExt) (V.outputs 0)
      rw [hOut] at hEval
      let mbits : BitString (2 * m * n) := fun idx =>
        σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input (Fin.castAdd L idx)))
      let π : BitString L := fun k =>
        σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input (Fin.natAdd (2 * m * n) k)))
      have hApp : (fun i : Fin (2 * m * n + L) =>
          σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input i))) =
          Fin.append mbits π := by
        funext i; refine Fin.addCases (fun a => by simp [mbits]) (fun b => by simp [π]) i
      rw [hApp] at hEval
      have hUnsat := hV mbits π hEval.symm
      rw [eval_cnfSatFormula]
      have hMatEq : (fun idx : Fin (2 * m * n) =>
          let j : Fin m := ⟨idx.val / 2 / n, matIdx_div_lt idx.isLt⟩
          let i : Fin n := ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen idx.isLt)⟩
          if idx.val % 2 = 0 then σ (.pos j i) else σ (.neg j i)) = mbits := by
        funext idx
        simp only [mbits, rfnWire, Fin.val_castAdd, idx.isLt, ↓reduceDIte]
        split_ifs <;> rfl
      rw [hMatEq]
      by_contra hSat
      exact hUnsat ⟨_, Bool.eq_true_of_not_eq_false hSat⟩
    · left; exact Bool.eq_false_iff.2 hOut
  · left; exact Bool.eq_false_iff.2 hExt

/-- **`EF` has polynomial-size proofs of reflection** for a specific verifier circuit family `V` if
`rfnFormula (V.circuit n m L)` has an `EF` proof of symbol size bounded by a polynomial in
`n + m + L`. Because `VerifierCircuitFamily P` is non-uniform and unconstrained by `complete` at
`m = 0`, `HasPolyReflection V` is relative to `V` rather than canonical intensional `RFN(P)`. -/
@[expose] def HasPolyReflection {P : ProofSystem encCNF UNSAT} (V : VerifierCircuitFamily P) :
    Prop :=
  ∃ p : Polynomial ℕ, ∀ n m L : ℕ,
    DerivableInSize ([] : List (Formula (RFNVar n m L))) (rfnFormula (V.circuit n m L))
      (p.eval (n + m + L))

/-! #### Unconditional extraction of polynomial-size sound verifier circuits for any `P` -/

private abbrev CheckMatIn := (ℕ × ℕ) × (List Bool × List Bool)

private abbrev checkMatEnc :=
  encProd (encProd encUnary encUnary) (encProd encBits encBits)

/-- Pure Boolean verifier checking that `(P π).compact` has `m` clauses and agrees on variables
`< n` clause-by-clause with the `2 * m * n`-bit signed-literal matrix `mbits` (literals on
variables `≥ n` are ignored, which only strengthens clauses and preserves `UNSAT`-soundness). -/
private def checkCompactMatrix (P : ProofSystem encCNF UNSAT) (p : CheckMatIn) : Bool :=
  let φ := (P.toFun p.2.2).compact
  (φ.length == p.1.2) &&
    (List.range p.1.2).all fun j =>
      let c := φ.getD j []
      (List.range p.1.1).all fun i =>
        decide (decide ((i, true) ∈ c) = p.2.1.getD (2 * (j * p.1.1 + i)) false) &&
        decide (decide ((i, false) ∈ c) = p.2.1.getD (2 * (j * p.1.1 + i) + 1) false)

private theorem computableInPolyTime_checkCompactMatrix (P : ProofSystem encCNF UNSAT) :
    ComputableInPolyTime (checkCompactMatrix P) checkMatEnc encBool := by
  have hφ : ComputableInPolyTime (fun p : CheckMatIn => (P.toFun p.2.2).compact)
      checkMatEnc (encCNFOver encUnary) :=
    (CNF.isPolyTime_compact encNat).comp (P.computable.comp (by polytime))
  refine bool_and' (unary_beq (CNF.computableInPolyTime_length hφ) (by polytime))
    (allWithInput (by polytime) (allWithInput (by polytime) ?_))
  have hc : ComputableInPolyTime
      (fun x : (CheckMatIn × ℕ) × ℕ => (P.toFun x.1.1.2.2).compact.getD x.1.2 [])
      (encProd (encProd checkMatEnc encUnary) encUnary) (encClause encUnary) :=
    listGetDWithInput (hφ.comp (by polytime)) (by polytime) []
  exact bool_and'
    (decide_eq' (decide_mem hc (by polytime))
      (bitsGetDWithInput (by polytime) (by polytime) false))
    (decide_eq' (decide_mem hc (by polytime))
      (bitsGetDWithInput (by polytime) (by polytime) false))

private theorem checkCompactMatrix_sound {P : ProofSystem encCNF UNSAT} {n m L : ℕ}
    {mbits : BitString (2 * m * n)} {π : BitString L}
    (h : checkCompactMatrix P ((n, m), (List.ofFn mbits, List.ofFn π)) = true) :
    ¬ (matrixBitsToCNF n m mbits).Satisfiable := by
  simp only [checkCompactMatrix, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hlen, hmat⟩ := h
  rintro ⟨σ, hσ⟩
  refine (CNF.satisfiable_compact (P.toFun (List.ofFn π))).not.2 (P.mem (List.ofFn π))
    ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjm : j < m := hlen ▸ hj
  obtain ⟨⟨v, b⟩, hvmem, hveval⟩ := (Clause.eval_eq_true_iff σ _).1 ((CNF.eval_eq_true_iff σ _).1 hσ
    ((matrixBitsToCNF n m mbits)[j]'(by simp [matrixBitsToCNF, hjm])) (List.getElem_mem _))
  simp only [matrixBitsToCNF, List.getElem_map, List.getElem_finRange, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_append] at hvmem
  obtain ⟨i, hmem_i⟩ := hvmem
  have hpair := hmat j hjm i.val i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hpair
  have hpol {idx : ℕ} {hlt : idx < 2 * m * n} {pol : Bool}
      (hm : (v, b) ∈ (if mbits ⟨idx, hlt⟩ then [(i.val, pol)] else []))
      (heq : decide ((i.val, pol) ∈ (P.toFun (List.ofFn π)).compact[j]) =
        (List.ofFn mbits).getD idx false) :
      (P.toFun (List.ofFn π)).compact[j].eval σ = true := by
    split_ifs at hm with hbit
    · rcases Prod.mk.inj (List.mem_singleton.1 hm) with ⟨rfl, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])] at heq
      exact (Clause.eval_eq_true_iff σ _).2
        ⟨(i.val, b), of_decide_eq_true (by simpa [hbit] using heq), hveval⟩
    · cases hm
  exact hmem_i.elim (fun hT => hpol hT hpair.1) (fun hF => hpol hF hpair.2)

private theorem checkCompactMatrix_complete (P : ProofSystem encCNF UNSAT) (n m L : ℕ)
    (π : BitString L) (hlen : (P (List.ofFn π)).compact.length = m) :
    checkCompactMatrix P ((n, m), (List.ofFn (cnfMatrixBits n m (P (List.ofFn π)).compact),
      List.ofFn π)) = true := by
  simp only [checkCompactMatrix, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine ⟨hlen, fun j hjm i hin => ⟨?_, ?_⟩⟩
  · conv_rhs => rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using matPosIdx_lt ⟨j, hjm⟩ ⟨i, hin⟩)]
    simpa [Option.getD_some, List.getElem_ofFn] using
      (cnfMatrixBits_pos (P (List.ofFn π)).compact ⟨j, hjm⟩ ⟨i, hin⟩).symm
  · conv_rhs => rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using matNegIdx_lt ⟨j, hjm⟩ ⟨i, hin⟩)]
    simpa [Option.getD_some, List.getElem_ofFn] using
      (cnfMatrixBits_neg (P (List.ofFn π)).compact ⟨j, hjm⟩ ⟨i, hin⟩).symm

/-- **Unconditional non-uniform simulating sound verifier circuits for every Cook–Reckhow proof
system**: every `P : ProofSystem encCNF UNSAT` admits a `VerifierCircuitFamily P` from extensional
`P.toFun` via `Cslib.Circuits.Boolean.PPoly.exists_of_polyTime` and
`Cslib.Circuits.Boolean.complexity_substitute_le`. Because `(P π).compact ≠ []` for every sound `P`,
the underlying extensional check is identically `false` at `m = 0`, so this existential witness
establishes non-vacuity of `VerifierCircuitFamily P` rather than a canonical intensional `CON(P)`
circuit. -/
theorem exists_verifierCircuitFamily_of_proofSystem (P : ProofSystem encCNF UNSAT) :
    Nonempty (VerifierCircuitFamily P) := by
  classical
  obtain ⟨Lang, hLang, hEq⟩ := PPoly.exists_of_polyTime (computableInPolyTime_checkCompactMatrix P)
  obtain ⟨cPoly, dPoly, hPoly⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hLang)
  let prefixOf (n m : ℕ) : List Bool := delimit (encProd encUnary encUnary (n, m))
  let totalLen (n m L : ℕ) : ℕ := (prefixOf n m).length + (2 * (2 * m * n) + 1 + L)
  let wiring (n m L : ℕ) : Fin (totalLen n m L) → Fin (2 * m * n + L) ⊕ Bool := fun j =>
    if h : j.val < (prefixOf n m).length then .inr ((prefixOf n m)[j.val]'h)
    else frameWiring (2 * m * n) L
      ⟨j.val - (prefixOf n m).length, by have := j.isLt; dsimp only [totalLen] at this; omega⟩
  have hwiring (n m L : ℕ) (mbits : BitString (2 * m * n)) (π : BitString L) :
      List.ofFn (substitute (wiring n m L) (Fin.append mbits π)) =
        checkMatEnc ((n, m), (List.ofFn mbits, List.ofFn π)) := by
    rw [show checkMatEnc ((n, m), (List.ofFn mbits, List.ofFn π)) =
        prefixOf n m ++ (delimit (List.ofFn mbits) ++ List.ofFn π) by
          simp [checkMatEnc, encProd, prefixOf], ← ofFn_substitute_frameWiring mbits π]
    refine List.ext_getElem (by simp [totalLen]) fun j h1 h2 => ?_
    simp only [List.getElem_ofFn, substitute, wiring]
    by_cases hj : j < (prefixOf n m).length
    · rw [List.getElem_append_left hj]; simp [hj]
    · rw [List.getElem_append_right (by omega)]
      simp only [hj, ↓reduceDIte, List.getElem_ofFn, substitute]
  have hcirc (n m L : ℕ) : ∃ V : Circuit Boolean.signature (2 * m * n + L) 1,
      V.size ≤ cPoly * (totalLen n m L + 1) ^ dPoly + 2 ∧
      ∀ (mbits : BitString (2 * m * n)) (π : BitString L),
        V.eval Boolean.interpretation (Fin.append mbits π) 0 =
          checkCompactMatrix P ((n, m), (List.ofFn mbits, List.ofFn π)) := by
    obtain ⟨V, hVcomp, hVsize⟩ := (complexity_le_iff (I := interpretation)
      (f := single (fun x => Lang.slice (totalLen n m L) (substitute (wiring n m L) x)))).1
      ((complexity_substitute_le (f := Lang.slice (totalLen n m L)) (wiring n m L)).trans
        (Nat.add_le_add_right (hPoly (totalLen n m L)) 2))
    exact ⟨V, hVsize, fun mbits π => by
      rw [congrFun (hVcomp (Fin.append mbits π)) 0, single_apply, Bool.eq_iff_iff,
        Language.slice_eq_true_iff, hwiring, hEq]⟩
  choose V hVsize hVeval using hcirc
  refine ⟨⟨V, .C cPoly * (.C 6 * (.X + 1) ^ 2 + 1) ^ dPoly + .C 2, Polynomial.X,
      fun n m L => (hVsize n m L).trans (by
        have htot : totalLen n m L ≤ 6 * (n + m + L + 1) ^ 2 := by
          simp only [totalLen, prefixOf, encProd_apply, encUnary_apply, length_delimit,
            List.length_append, List.length_replicate]; nlinarith
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]; gcongr),
      fun n m L mbits π hacc => checkCompactMatrix_sound (hVeval n m L mbits π ▸ hacc),
      fun n m π hlen _ => ?_⟩⟩
  let w : BitString π.length := fun k => π[k.val]'k.isLt
  have hw : List.ofFn w = π := List.ofFn_getElem
  exact ⟨π.length, w, by simp, by
    rw [hVeval]; simpa [hw] using checkCompactMatrix_complete P n m π.length w (by rwa [hw])⟩

/-! #### Deriving `(cnfSatFormula n m L).subst τ` from `φ.map Clause.toFormula` in `Frege` -/

private abbrev rfnLitConst : ℕ := 21 * (tautBound 2 11 + 30) + 10 * tautBound 2 13 + 200

private abbrev rfnClauseConst : ℕ := 10 * rfnLitConst + 600

/-- From `¬((clauseSatFormula j).subst σ)`, derive `l.negFormula` in `O((n + 1) ^ 2)` `Frege`
symbols for any literal `l ∈ c` when `c` has variables `< n` and `σ` substitutes the exact matrix
bits of `c`. -/
private theorem derivableInSymbolSize_not_clauseSat_imp_negFormula {n m L : ℕ} (j : Fin m)
    (c : Clause ℕ)
    (Γ : List (Formula ℕ)) (σ : RFNVar n m L → Formula ℕ) (hvars : ∀ l ∈ c, l.1 < n)
    (hpos : ∀ i : Fin n, σ (.pos j i) = boolConst (decide ((i.val, true) ∈ c)))
    (hneg : ∀ i : Fin n, σ (.neg j i) = boolConst (decide ((i.val, false) ∈ c)))
    (hval : ∀ i : Fin n, σ (.val i) = var i.val) {l : Literal ℕ} (hl : l ∈ c) :
    DerivableInSymbolSize Γ (imp (Proposition.neg ((clauseSatFormula j).subst σ)) l.negFormula)
      (rfnLitConst * (n + 1) ^ 2) := by
  rcases l with ⟨v, b⟩
  let S := (clauseSatFormula j).subst σ
  let mkItem (i : Fin n) : Formula ℕ :=
    .or (.and (boolConst (decide ((i.val, true) ∈ c))) (var i.val))
      (.and (boolConst (decide ((i.val, false) ∈ c))) (Proposition.neg (var i.val)))
  let items : List (Formula ℕ) := (List.finRange n).map mkItem
  have hSeq : S = orList items := by
    simp only [S, clauseSatFormula, subst_orList, items, List.map_map]
    refine congrArg orList (List.map_congr_left fun i _ => ?_)
    change Proposition.or (.and (σ (.pos j i)) (σ (.val i)))
      (.and (σ (.neg j i)) (Proposition.neg (σ (.val i)))) = mkItem i
    rw [hpos i, hneg i, hval i]
  have hSsize : S.size ≤ 20 * n + 1 :=
    size_subst_clauseSat_le j σ (fun i => hpos i ▸ size_boolConst_le _)
      (fun i => hneg i ▸ size_boolConst_le _) (fun i => hval i ▸ by simp [Proposition.size])
  let i : Fin n := ⟨v, hvars (v, b) hl⟩
  have h1 := derivableInSymbolSize_not_orList_imp_not_mem Γ items
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  rw [← hSeq] at h1
  have hb1 := size_boolConst_le (V := ℕ) (decide ((i.val, true) ∈ c))
  have hb2 := size_boolConst_le (V := ℕ) (decide ((i.val, false) ∈ c))
  let T : Formula (Fin 2) := if b then
    imp (Proposition.neg (.or (.and ⊤ (var 0)) (var 1))) (Proposition.neg (var 0))
  else
    imp (Proposition.neg (.or (var 0) (.and ⊤ (Proposition.neg (var 1))))) (var 1)
  let args : Fin 2 → Formula ℕ := if b then
    ![var v, .and (boolConst (decide ((i.val, false) ∈ c))) (Proposition.neg (var v))]
  else
    ![.and (boolConst (decide ((i.val, true) ∈ c))) (var v), var v]
  have h2 : DerivableInSymbolSize Γ (imp (Proposition.neg (mkItem i)) (Literal.negFormula (v, b)))
      (tautBound 2 13 * 10) := by
    have hsub := derivableInSymbolSize_tautSubst (Γ := Γ) T
      (by cases b <;> exact allBool_eq_true_iff.1 (by decide)) args (M := 9) (fun k => by
        cases b <;> fin_cases k <;> simp [args, Proposition.neg, Bot.bot, Proposition.size] <;>
          omega)
    have heq : T.subst args = imp (Proposition.neg (mkItem i)) (Literal.negFormula (v, b)) := by
      cases b <;> simp [T, args, mkItem, i, hl, boolConst, Literal.negFormula] <;> rfl
    exact heq ▸ (show T.size = 13 by cases b <;> rfl) ▸ hsub
  refine (h1.trans h2).mono ?_
  have hneg_sz : (Literal.negFormula (v, b)).size ≤ 3 := by
    cases b <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size]
  have h1_le := Nat.mul_le_mul_left ((tautBound 2 11 + 30) * (n + 1))
    (show S.size + 1 ≤ 21 * (n + 1) by omega)
  have h2_le := Nat.mul_le_mul_left (10 * tautBound 2 13) (Nat.one_le_pow 2 (n + 1) (by omega))
  simp only [items, List.length_map, List.length_finRange, rfnLitConst, mkItem, Proposition.size]
  nlinarith

/-- From hypothesis `c.toFormula`, derive `(clauseSatFormula j).subst σ` in `O((n + 1) ^ 3)`
`Frege` symbols when `c` has variables `< n` and `σ` substitutes the exact matrix bits of `c`. -/
private theorem derivableInSymbolSize_clauseSat_of_clause {n m L : ℕ} (j : Fin m) (c : Clause ℕ)
    (Γ : List (Formula ℕ)) (σ : RFNVar n m L → Formula ℕ)
    (hcΓ : c.toFormula ∈ Γ) (hvars : ∀ l ∈ c, l.1 < n)
    (hpos : ∀ i : Fin n, σ (.pos j i) = boolConst (decide ((i.val, true) ∈ c)))
    (hneg : ∀ i : Fin n, σ (.neg j i) = boolConst (decide ((i.val, false) ∈ c)))
    (hval : ∀ i : Fin n, σ (.val i) = var i.val) :
    DerivableInSymbolSize Γ ((clauseSatFormula j).subst σ) (rfnClauseConst * (n + 1) ^ 3) := by
  let S := (clauseSatFormula j).subst σ
  have hSsize : S.size ≤ 20 * n + 1 :=
    size_subst_clauseSat_le j σ (fun i => hpos i ▸ size_boolConst_le _)
      (fun i => hneg i ▸ size_boolConst_le _) (fun i => hval i ▸ by simp [Proposition.size])
  have hdedup_le : c.dedup.length ≤ 2 * n := by
    have hcard := Finset.card_le_card
      (show c.dedup.toFinset ⊆ Finset.range n ×ˢ ({false, true} : Finset Bool) from fun l hl => by
        simp [Finset.mem_product, Finset.mem_range,
          hvars l (List.mem_dedup.1 (List.mem_toFinset.1 hl))])
    rw [List.toFinset_card_of_nodup (List.nodup_dedup c), Finset.card_product,
      Finset.card_range, show ({false, true} : Finset Bool).card = 2 from by decide] at hcard
    omega
  have himps_sz : ∀ ds : List (Literal ℕ), (imps (ds.map Literal.negFormula) ⊥).size ≤
      4 * ds.length + 1 := fun ds => by
    induction ds with
    | nil => simp [Bot.bot, Proposition.size]
    | cons l ds ih2 =>
      rcases l with ⟨vl, bl⟩
      have hl : (Literal.negFormula (vl, bl)).size ≤ 3 := by
        cases bl <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size]
      simp only [List.map_cons, imps_cons, Proposition.size, List.length_cons] at ih2 ⊢; omega
  have hpeel : ∀ (Δ : List (Literal ℕ)), (∀ l ∈ Δ, l ∈ c) → ∀ {s : ℕ},
      DerivableInSymbolSize Γ (imp (Proposition.neg S) (imps (Δ.map Literal.negFormula) ⊥)) s →
      DerivableInSymbolSize Γ (imp (Proposition.neg S) ⊥)
        (s + Δ.length * (rfnLitConst * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (Δ.length + 1))) := by
    intro Δ; induction Δ with
    | nil => exact fun _ _ hP => hP.mono (by simp)
    | cons a Δ ih =>
      intro hsub s hP
      have hPa := derivableInSymbolSize_not_clauseSat_imp_negFormula j c Γ σ hvars hpos hneg hval
        (hsub a List.mem_cons_self)
      have hP' := (DerivableInSymbolSize.dAx (.s (Proposition.neg S) a.negFormula
        (imps (Δ.map Literal.negFormula) ⊥))).dMp2 hP hPa
      refine (ih (fun l hl => hsub l (List.mem_cons_of_mem _ hl)) hP').mono ?_
      have hrest := himps_sz Δ
      rcases a with ⟨va, ba⟩
      have ha_sz : (Literal.negFormula (va, ba)).size ≤ 3 := by
        cases ba <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size]
      have hmono := Nat.mul_le_mul_left Δ.length (show rfnLitConst * (n + 1) ^ 2 + 200 * (n + 1) +
        40 * (Δ.length + 1) ≤ rfnLitConst * (n + 1) ^ 2 + 200 * (n + 1) +
        40 * (Δ.length + 1 + 1) by omega)
      simp only [Proposition.size, List.length_cons, Nat.add_mul, one_mul] at hmono ⊢
      omega
  have hQ := hpeel c.dedup (fun l hl => List.mem_dedup.1 hl)
    ((DerivableInSymbolSize.dAx (Γ := Γ) (.k c.toFormula (Proposition.neg S))).dMp (.dHyp hcΓ))
  refine ((DerivableInSymbolSize.dAx (.dne S)).dMp hQ).mono ?_
  have hcsz : c.toFormula.size ≤ 4 * c.dedup.length + 1 := himps_sz c.dedup
  have hpeel_le : c.dedup.length *
      (rfnLitConst * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (c.dedup.length + 1)) ≤
      (2 * n) * (rfnLitConst * (n + 1) ^ 2 + 280 * (n + 1)) := Nat.mul_le_mul hdedup_le (by omega)
  simp only [rfnClauseConst, Proposition.size]
  nlinarith [Nat.le_self_pow (show 3 ≠ 0 by decide) (n + 1),
    Nat.pow_le_pow_right (show 1 ≤ n + 1 by omega) (show 2 ≤ 3 by decide),
    Nat.mul_le_mul_right (rfnLitConst * (n + 1) ^ 2) (show 2 * n ≤ 2 * (n + 1) by omega)]

/-- **Bit-matrix CNF satisfaction derivation in `Frege`**: given an `m`-clause CNF `φ` over
variables `< n` and a substitution `τ` mapping matrix bits to the exact Boolean constants of `φ`
and `val i` to `var i`, `Frege` derives `(cnfSatFormula n m L).subst τ` from
`φ.map Clause.toFormula` in `O((m + 1) ^ 2 * (n + 1) ^ 3)` symbols. -/
private theorem derivableInSymbolSize_subst_cnfSatFormula {n m L : ℕ} (φ : CNF ℕ)
    (τ : RFNVar n m L → Formula ℕ) (hlen : φ.length = m) (hvars : ∀ v ∈ φ.vars, v < n)
    (hpos : ∀ (j : Fin m) (i : Fin n),
      τ (.pos j i) = boolConst (decide ((i.val, true) ∈ φ.getD j.val [])))
    (hneg : ∀ (j : Fin m) (i : Fin n),
      τ (.neg j i) = boolConst (decide ((i.val, false) ∈ φ.getD j.val [])))
    (hval : ∀ i : Fin n, τ (.val i) = var i.val) :
    DerivableInSymbolSize (φ.map Clause.toFormula) ((cnfSatFormula n m L).subst τ)
      ((rfnClauseConst + 350) * (m + 1) ^ 2 * (n + 1) ^ 3) := by
  let fs := (List.finRange m).map fun j => (clauseSatFormula j).subst τ
  have hclause : ∀ ψ ∈ fs, DerivableInSymbolSize (φ.map Clause.toFormula) ψ
      (rfnClauseConst * (n + 1) ^ 3) := by
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    let c := φ[j.val]'(hlen ▸ j.isLt)
    have hgetD : φ.getD j.val [] = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ j.isLt)]; rfl
    exact derivableInSymbolSize_clauseSat_of_clause j c (φ.map Clause.toFormula) τ
      (List.mem_map.2 ⟨c, List.getElem_mem _, rfl⟩)
      (fun l hl => hvars l.1 (CNF.mem_vars.2 ⟨c, List.getElem_mem _, l.2, hl⟩))
      (fun i => hgetD ▸ hpos j i) (fun i => hgetD ▸ hneg j i) hval
  have hCeq : andList fs = (cnfSatFormula n m L).subst τ := by
    simp only [cnfSatFormula, subst_andList, fs, List.map_map, Function.comp_def]
  refine (hCeq ▸ derivableInSymbolSize_andList_of_forall fs _ hclause).mono ?_
  have hfs_sz : proofSize fs ≤ m * (20 * n + 1) := by
    refine (Frege.proofSize_le_mul (w := 20 * n + 1) fun ψ hψ => ?_).trans (by simp [fs])
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    exact size_subst_clauseSat_le j τ (fun i => hpos j i ▸ size_boolConst_le _)
      (fun i => hneg j i ▸ size_boolConst_le _) (fun i => hval i ▸ by simp [Proposition.size])
  have hlen_fs : fs.length = m := by simp [fs]
  rw [hlen_fs]
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hmn : m * (proofSize fs + m + 3) ≤ 25 * (m + 1) ^ 2 * (n + 1) ^ 3 :=
    (Nat.mul_le_mul (show m ≤ m + 1 by omega)
      (show proofSize fs + m + 3 ≤ 25 * (m + 1) * (n + 1) by nlinarith)).trans (by
      have := Nat.mul_le_mul_left (25 * (m + 1) ^ 2) hpow3; nlinarith)
  have hmc : m * (rfnClauseConst * (n + 1) ^ 3) ≤
      rfnClauseConst * (m + 1) ^ 2 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_right (rfnClauseConst * (n + 1) ^ 3) (show m ≤ (m + 1) ^ 2 by nlinarith)
    nlinarith
  nlinarith [Nat.mul_pos (Nat.pow_pos (show 0 < m + 1 by omega) (n := 2))
    (Nat.pow_pos (show 0 < n + 1 by omega) (n := 3))]

private theorem mem_atoms_rfnFormula_cnf {n m L : ℕ}
    {V : Circuit Boolean.signature (2 * m * n + L) 1} {v : RFNVar n m L}
    (hv : v ∈ (cnfSatFormula n m L).atoms) : v ∈ (rfnFormula V).atoms := by
  simp only [rfnFormula, Proposition.atoms, List.mem_append]
  exact Or.inr (Or.inr (Or.inl hv))

private theorem mem_atoms_cnfSatFormula_pos {n m L : ℕ} (j : Fin m) (i : Fin n) :
    RFNVar.pos j i ∈ (cnfSatFormula n m L).atoms ∧
      RFNVar.neg j i ∈ (cnfSatFormula n m L).atoms ∧
      RFNVar.val i ∈ (cnfSatFormula n m L).atoms := by
  simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and]
  refine ⟨⟨_, ⟨j, rfl⟩, ?_⟩, ⟨_, ⟨j, rfl⟩, ?_⟩, ⟨_, ⟨j, rfl⟩, ?_⟩⟩ <;>
    (simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and]
     exact ⟨_, ⟨i, rfl⟩, by simp [Proposition.atoms]⟩)

private theorem ef_weaken_rfn_toNat {n m L : ℕ} {φ : CNF ℕ}
    {L' : List (Formula (RFNVar n m L))} {tgt : Formula (RFNVar n m L)}
    (hpf : IsProof [] tgt L')
    (hγ_sub : ∀ γ ∈ φ.map Clause.toFormula, ∀ u ∈ γ.atoms,
      ∃ i : Fin n, u = i.val ∧ RFNVar.val i ∈ tgt.atoms) :
    IsProof (φ.map Clause.toFormula) ⊥ (L'.map (Proposition.subst (var ∘ RFNVar.toNat))) :=
  hpf.mapAtoms_to RFNVar.toNat_injective (fun _ h => by cases h)
    (fun v _ hvtgt γ hγ hvγ =>
      let ⟨i, hi_eq, hi_tgt⟩ := hγ_sub γ hγ v.toNat hvγ
      hvtgt (RFNVar.toNat_injective (a₂ := .val i) hi_eq ▸ hi_tgt))
    (fun _ _ _ => by simp [Proposition.atoms])

/-- Partial constant substitution instantiating `rfnFormula V` on the concrete CNF `φ`, witness
`π : BitString L`, and resulting internal gate trace of `V`, while keeping `val` and `ext` atoms
symbolic. -/
private def rfnTraceSubst {n m L : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1)
    (φ : CNF ℕ) (π : BitString L) : RFNVar n m L → Formula (RFNVar n m L) := fun v =>
  if _hv : v ∈ (rfnFormula V).atoms then
    match v with
    | .pos j i => boolConst (decide ((i.val, true) ∈ φ.getD j.val []))
    | .neg j i => boolConst (decide ((i.val, false) ∈ φ.getD j.val []))
    | .proofBit k => boolConst (π k)
    | .gate g =>
      if hg : g < V.size then
        boolConst (V.program.trace Boolean.interpretation
          (Fin.append (cnfMatrixBits n m φ) π) (.gate ⟨g, hg⟩))
      else var (.gate g)
    | .val i => var (.val i)
    | .ext idx => var (.ext idx)
  else var v

/-- Every atom mapped by `rfnTraceSubst V φ π` is either left unchanged or replaced by a Boolean
constant (`boolConst b`) on an atom of `rfnFormula V`. -/
private theorem rfnTraceSubst_const {n m L : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1)
    (φ : CNF ℕ) (π : BitString L) (v : RFNVar n m L) :
    rfnTraceSubst V φ π v = var v ∨
      (v ∈ (rfnFormula V).atoms ∧ ∃ b : Bool, rfnTraceSubst V φ π v = boolConst b) := by
  by_cases hv : v ∈ (rfnFormula V).atoms
  · cases v with
    | pos _ _ | neg _ _ | proofBit _ =>
      exact Or.inr ⟨hv, _, by simp only [rfnTraceSubst, hv, ↓reduceDIte]; rfl⟩
    | gate g =>
      by_cases hg : g < V.size
      · exact Or.inr ⟨hv, _, by simp only [rfnTraceSubst, hv, hg, ↓reduceDIte]; rfl⟩
      · exact Or.inl (by simp only [rfnTraceSubst, hv, hg, ↓reduceDIte])
    | val _ | ext _ => exact Or.inl (by simp only [rfnTraceSubst, hv, ↓reduceDIte])
  · exact Or.inl (by simp only [rfnTraceSubst, hv, ↓reduceDIte])

/-- On every wire atom occurring in `rfnFormula V`, `rfnTraceSubst V φ π` substitutes its exact
Boolean trace value on `(cnfMatrixBits n m φ, π)`. -/
private theorem rfnTraceSubst_wire {n m L : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1)
    (φ : CNF ℕ) (π : BitString L) (u : Wire (2 * m * n + L) V.size)
    (hmem : rfnWire u ∈ (rfnFormula V).atoms) :
    rfnTraceSubst V φ π (rfnWire u) =
      boolConst (V.program.trace Boolean.interpretation
        (Fin.append (cnfMatrixBits n m φ) π) u) := by
  cases u with
  | gate k =>
    have hm' : RFNVar.gate k.val ∈ (rfnFormula V).atoms := hmem
    simp only [rfnTraceSubst, rfnWire, hm', k.isLt, ↓reduceDIte]
  | input idx =>
    by_cases hlt : idx.val < 2 * m * n
    · have htr : V.program.trace Boolean.interpretation (Fin.append (cnfMatrixBits n m φ) π)
          (.input idx) = cnfMatrixBits n m φ ⟨idx.val, hlt⟩ := by
        simp only [Program.trace_input]
        convert Fin.append_left (cnfMatrixBits n m φ) π ⟨idx.val, hlt⟩
        exact Fin.ext rfl
      rw [htr]
      by_cases he : idx.val % 2 = 0
      · have hw_eq : rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input idx) =
            .pos ⟨idx.val / 2 / n, matIdx_div_lt hlt⟩
              ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen hlt)⟩ := by
          simp only [rfnWire, hlt, he, ↓reduceDIte, ↓reduceIte]
        rw [hw_eq] at hmem ⊢
        simp only [rfnTraceSubst, hmem, ↓reduceDIte, cnfMatrixBits, beq_iff_eq.2 he]
      · have hw_eq : rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input idx) =
            .neg ⟨idx.val / 2 / n, matIdx_div_lt hlt⟩
              ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen hlt)⟩ := by
          simp only [rfnWire, hlt, he, ↓reduceDIte, ↓reduceIte]
        rw [hw_eq] at hmem ⊢
        simp only [rfnTraceSubst, hmem, ↓reduceDIte, cnfMatrixBits, beq_false_of_ne he]
    · have htr : V.program.trace Boolean.interpretation (Fin.append (cnfMatrixBits n m φ) π)
          (.input idx) = π ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩ := by
        simp only [Program.trace_input]
        convert Fin.append_right (cnfMatrixBits n m φ) π
          ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩
        exact Fin.ext (by dsimp; omega)
      have hw_eq : rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input idx) =
          .proofBit ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩ := by
        simp only [rfnWire, hlt, ↓reduceDIte]
      rw [hw_eq] at hmem ⊢
      rw [htr]
      simp only [rfnTraceSubst, hmem, ↓reduceDIte]

/-- **Quantitative Reflection-Implies-Simulation for `EF`**: given any `EF` proof of `rfnFormula V`
of symbol size `S`, and any CNF `φ` with `φ.length = m` and all variables `< n` together with a
proof `π : BitString L` accepted by `V`, `EF` refutes `φ.map Clause.toFormula` in symbol size
`≤ 3 * S + C * ((V.size + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3)`. -/
theorem refutableInSize_of_derivableInSize_rfnFormula :
    ∃ C : ℕ, ∀ {n m L S : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1)
      (φ : CNF ℕ) (π : BitString L),
      φ.length = m → (∀ v ∈ φ.vars, v < n) →
      V.eval Boolean.interpretation (Fin.append (cnfMatrixBits n m φ) π) 0 = true →
      DerivableInSize ([] : List (Formula (RFNVar n m L))) (rfnFormula V) S →
      RefutableInSize (φ.map Clause.toFormula)
        (3 * S + C * ((V.size + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3)) := by
  obtain ⟨Ccirc, hCcirc⟩ := exists_frege_andList_subst_circuitExtLines
  refine ⟨Ccirc + rfnClauseConst + 600, fun {n m L S} V φ π hlen hvars hacc hrfn => ?_⟩
  obtain ⟨L_rfn, hL_rfn, hm_rfn, hsz_rfn⟩ := derivableInSize_iff_of_infinite.1 hrfn
  let σ := rfnTraceSubst V φ π
  let τ : RFNVar n m L → Formula ℕ := fun v => (σ v).subst (var ∘ RFNVar.toNat)
  let Γ := φ.map Clause.toFormula
  let w : Wire (2 * m * n + L) V.size → RFNVar n m L := rfnWire
  let A_f := (andList (circuitExtLines w V.program)).subst τ
  let B_f := (var (w (V.outputs 0))).subst τ
  let C_f := (cnfSatFormula n m L).subst τ
  obtain ⟨hL_sub, hsz_sub⟩ := hL_rfn.subst_const σ (rfnTraceSubst_const V φ π)
  let L₁ := (L_rfn.map (Proposition.subst σ)).map (Proposition.subst (var ∘ RFNVar.toNat))
  have hL₁_pf : IsProof Γ ⊥ L₁ := by
    refine ef_weaken_rfn_toNat hL_sub fun γ hγ u hu => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hγ
    have hm : 0 < m := hlen ▸ List.length_pos_of_mem hc
    obtain ⟨b, hlb⟩ := Clause.mem_atoms_toFormula.1 hu
    have hu_lt : u < n := hvars u (CNF.mem_vars.2 ⟨c, hc, b, hlb⟩)
    have hmem_v : RFNVar.val ⟨u, hu_lt⟩ ∈ (rfnFormula V).atoms :=
      mem_atoms_rfnFormula_cnf (mem_atoms_cnfSatFormula_pos (L := L) ⟨0, hm⟩ ⟨u, hu_lt⟩).2.2
    exact ⟨⟨u, hu_lt⟩, rfl, (Frege.mem_atoms_subst_iff σ _ _).2 ⟨.val ⟨u, hu_lt⟩, hmem_v, by
      simp only [σ, rfnTraceSubst, hmem_v, ↓reduceDIte, Proposition.atoms, List.mem_singleton]⟩⟩
  have hrfn_mem : imp A_f (imp B_f (imp C_f ⊥)) ∈ L₁ := by
    change (rfnFormula V).subst τ ∈ L₁
    rw [← Frege.subst_subst]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm_rfn)
  have hBeq : B_f = ⊤ := by
    change (rfnTraceSubst V φ π (rfnWire (V.outputs 0))).subst (var ∘ RFNVar.toNat) = ⊤
    rw [rfnTraceSubst_wire V φ π (V.outputs 0) (by simp [rfnFormula, Proposition.atoms]),
      subst_boolConst]
    change boolConst (V.eval Boolean.interpretation _ 0) = ⊤
    rw [hacc]; rfl
  obtain ⟨LA_r, hLA_r, hmLA_r, hszLA_r⟩ := hCcirc V.program w rfnWire_injective
    (Fin.append (cnfMatrixBits n m φ) π) σ (fun u ⟨χ, hχ, hwu⟩ => rfnTraceSubst_wire V φ π u (by
      simp only [rfnFormula, Proposition.atoms, List.mem_append, mem_atoms_andList_iff]
      exact Or.inl ⟨χ, hχ, hwu⟩)) ([] : List (Formula (RFNVar n m L)))
  let LA := LA_r.map (Proposition.subst (var ∘ RFNVar.toNat))
  have hmLA : A_f ∈ LA := by
    have hAeq : (andList ((circuitExtLines w V.program).map (Proposition.subst σ))).subst
        (var ∘ RFNVar.toNat) = A_f := by
      simp only [A_f, subst_andList, List.map_map]
      exact congrArg andList (List.map_congr_left fun χ _ => Frege.subst_subst _ _ χ)
    exact hAeq ▸ List.mem_map_of_mem hmLA_r
  obtain ⟨LB, hLB, hmLB, hszLB⟩ :=
    (DerivableInLinesAndFormulaSize.id (Γ := Γ) (⊥ : Formula ℕ)).derivableInSymbolSize
  have hτ_pos (j : Fin m) (i : Fin n) :
      τ (.pos j i) = boolConst (decide ((i.val, true) ∈ φ.getD j.val [])) := by
    have hm := mem_atoms_rfnFormula_cnf (V := V) (mem_atoms_cnfSatFormula_pos j i).1
    simp only [τ, σ, rfnTraceSubst, hm, ↓reduceDIte, subst_boolConst]
  have hτ_neg (j : Fin m) (i : Fin n) :
      τ (.neg j i) = boolConst (decide ((i.val, false) ∈ φ.getD j.val [])) := by
    have hm := mem_atoms_rfnFormula_cnf (V := V) (mem_atoms_cnfSatFormula_pos j i).2.1
    simp only [τ, σ, rfnTraceSubst, hm, ↓reduceDIte, subst_boolConst]
  have hτ_val (i : Fin n) : τ (.val i) = var i.val := by
    by_cases hm : RFNVar.val i ∈ (rfnFormula V).atoms <;>
      (simp only [τ, σ, rfnTraceSubst, hm, ↓reduceDIte]; rfl)
  obtain ⟨LC, hLC, hmLC, hszLC⟩ :=
    derivableInSymbolSize_subst_cnfSatFormula φ τ hlen hvars hτ_pos hτ_neg hτ_val
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ := EF.IsProof.cut_frege (Γ := Γ) (Δ := [])
    (by rw [List.append_nil]
        exact (((hLA_r.subst (var ∘ RFNVar.toNat)).mono (List.nil_subset Γ)).append hLB).append hLC)
    hL₁_pf (by simp)
  have hmp1 := hM'.mp (hM'_mem _ (List.mem_append_right _ (List.mem_append_right _ hmLA)))
    (List.mem_append_right _ hrfn_mem)
  have hmp2 := hmp1.mp (List.mem_cons_of_mem _ (hM'_mem _ (List.mem_append_right _
    (List.mem_append_left _ (hBeq.symm ▸ hmLB))))) List.mem_cons_self
  have hmp3 := hmp2.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hM'_mem _
    (List.mem_append_left _ hmLC)))) List.mem_cons_self
  refine hmp3.derivableInSize List.mem_cons_self ?_
  have hL₁_sz : proofSize L₁ ≤ 3 * S :=
    (Frege.proofSize_map_var _ _).le.trans (hsz_sub.trans (Nat.mul_le_mul_left 3 hsz_rfn))
  have hszLA : proofSize LA ≤ Ccirc * (V.size + 1) ^ 2 := by
    simpa [LA, Frege.proofSize_map_var] using hszLA_r
  have hsub := size_subst_cnfSatFormula_le τ (fun j i => hτ_pos j i ▸ size_boolConst_le _)
    (fun j i => hτ_neg j i ▸ size_boolConst_le _) (fun i => hτ_val i ▸ by simp [Proposition.size])
  have hmn : (m + 1) * (n + 1) ≤ (m + 1) ^ 2 * (n + 1) ^ 3 :=
    Nat.mul_le_mul (by nlinarith) (Nat.le_self_pow (by decide) _)
  have hpos1 : 1 ≤ (m + 1) ^ 2 * (n + 1) ^ 3 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hsz_B : B_f.size = 3 := by rw [hBeq]; rfl
  dsimp only [C_f]
  simp only [proofSize_cons, proofSize_append, Proposition.size, Bot.bot, hsz_B] at hM'_sz hszLB ⊢
  nlinarith

/-- **Cook (1975) / Krajíček–Pudlák (1989) Non-Uniform Reflection-Implies-Simulation Theorem for
`EF`**: for **every** Cook–Reckhow proof system `P : ProofSystem encCNF UNSAT` and **every** sound
polynomial-size verifier circuit family `V : VerifierCircuitFamily P` (which unconditionally exists
via `exists_verifierCircuitFamily_of_proofSystem`), if `EF` admits polynomial-size proofs of the
reflection principles `rfnFormula (V.circuit n m L)`, then `EF.proofSystem` non-uniformly simulates
`P` (`EF.proofSystem.Simulates P`, i.e., existence of polynomial-size `EF` proofs, as distinct from
Cook's uniform `PSimulates` from `PV`-provable soundness). -/
theorem proofSystem_simulates_of_hasPolyReflection {P : ProofSystem encCNF UNSAT}
    (V : VerifierCircuitFamily P) (hRefl : HasPolyReflection V) :
    EF.proofSystem.Simulates P := by
  obtain ⟨C, hC⟩ := refutableInSize_of_derivableInSize_rfnFormula
  obtain ⟨pRefl, hpRefl⟩ := hRefl
  obtain ⟨cP, dP, hPlen⟩ := P.computable.polyBounded_length.exists_le
  let qLen : Polynomial ℕ := .C cP * (.X + 1) ^ dP
  let qArg : Polynomial ℕ := 2 * qLen + V.witnessPoly.comp (2 * qLen + .X)
  let qEF : Polynomial ℕ :=
    3 * pRefl.comp qArg + .C C * ((V.sizePoly.comp qArg + 1) ^ 2 + (qLen + 1) ^ 2 * (qLen + 1) ^ 3)
  let qOut : Polynomial ℕ := 2 * qLen + 1 + (4 * (qLen + qEF + 1) + 15) * qEF
  refine ⟨qOut, fun π => ?_⟩
  let φ := P π
  let n := φ.vars.length
  let m := φ.length
  have hEnc : (encCNF φ).length ≤ qLen.eval π.length := by
    simpa [qLen, φ, encBits_apply] using hPlen π
  have hm_le : m ≤ qLen.eval π.length := (length_le_length_encList _ φ).trans hEnc
  have hn_le : n ≤ qLen.eval π.length := (SAT.length_vars_le φ).trans hEnc
  obtain ⟨Lw, w, hLw_le, hacc⟩ := V.complete n m π (CNF.length_compact φ)
    (fun v hv => CNF.mem_vars_compact_lt φ hv)
  have harg : n + m + Lw ≤ qArg.eval π.length := by
    have hLw : Lw ≤ (V.witnessPoly.comp (2 * qLen + .X)).eval π.length := by
      rw [Polynomial.eval_comp]
      exact hLw_le.trans (V.witnessPoly.eval_mono (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X]; omega))
    simp only [qArg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  have hRef := (hC (V.circuit n m Lw) φ.compact w (CNF.length_compact φ)
    (fun v hv => CNF.mem_vars_compact_lt φ hv) hacc (hpRefl n m Lw)).of_compact
  have hS_le : 3 * pRefl.eval (n + m + Lw) + C * (((V.circuit n m Lw).size + 1) ^ 2 +
      (m + 1) ^ 2 * (n + 1) ^ 3) ≤ qEF.eval π.length := by
    have hR : pRefl.eval (n + m + Lw) ≤ (pRefl.comp qArg).eval π.length := by
      rw [Polynomial.eval_comp]; exact pRefl.eval_mono harg
    have hV : (V.circuit n m Lw).size ≤ (V.sizePoly.comp qArg).eval π.length := by
      rw [Polynomial.eval_comp]; exact (V.size_le n m Lw).trans (V.sizePoly.eval_mono harg)
    simp only [qEF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
    gcongr
  obtain ⟨πEF, hπEF_eq, hπEF_len⟩ := EF.exists_proofSystem_of_refutableInSize (hRef.mono hS_le)
  refine ⟨πEF, hπEF_eq, hπEF_len.trans ?_⟩
  simp only [qOut, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  gcongr

/-! ### Part 3: Propositional Consistency `conFormula` and Linear-Size `RFN → CON` -/

/-- **Propositional consistency principle `conFormula V`** (`CON(V)`, specializing `rfnFormula` to
the empty CNF `m = 0` for a given circuit `V`): asserts that no truth assignment satisfies `V`'s
circuit wire extensions while making `V`'s output wire `true` on the trivially satisfiable empty CNF
`[]`. Note that in a general `W : VerifierCircuitFamily P`, the `m = 0` slice `W.circuit n 0 L` is
unconstrained by `VerifierCircuitFamily.complete`. -/
@[expose] def conFormula {n L : ℕ} (V : Circuit Boolean.signature (2 * 0 * n + L) 1) :
    Formula (RFNVar n 0 L) :=
  imp (andList (circuitExtLines (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program))
    (imp (var (rfnWire (n := n) (m := 0) (L := L) (g := V.size) (V.outputs 0))) ⊥)

/-- `conFormula V` is a propositional tautology whenever `V` is sound at `m = 0`. -/
theorem eval_conFormula_eq_true {n L : ℕ} {V : Circuit Boolean.signature (2 * 0 * n + L) 1}
    (hV : IsSoundVerifierCircuit n 0 L V) (σ : RFNVar n 0 L → Bool) :
    (conFormula V).eval σ = true := by
  have h := eval_rfnFormula_eq_true hV σ
  simp only [rfnFormula, conFormula, cnfSatFormula, List.finRange_zero, List.map_nil, andList,
    Top.top, Proposition.verum, Proposition.eval_imp_bool, Proposition.eval_bot_bool] at h ⊢
  simpa using h

/-- **Linear-size `EF` reduction `RFN(V) → CON(V)`**: any `EF` proof of `rfnFormula V` at `m = 0`
of symbol size `S` yields an `EF` proof of `conFormula V` of symbol size `≤ S + C * (V.size + 1)`.
-/
theorem derivableInSize_conFormula_of_rfnFormula :
    ∃ C : ℕ, ∀ {n L S : ℕ} (V : Circuit Boolean.signature (2 * 0 * n + L) 1),
      DerivableInSize ([] : List (Formula (RFNVar n 0 L))) (rfnFormula V) S →
      DerivableInSize ([] : List (Formula (RFNVar n 0 L))) (conFormula V)
        (S + C * (V.size + 1)) := by
  refine ⟨20 * tautBound 2 15 + 400, fun {n L S} V hrfn => ?_⟩
  obtain ⟨L_rfn, hL_rfn, hm_rfn, hsz_rfn⟩ := derivableInSize_iff_of_infinite.1 hrfn
  have hvars_eq : (conFormula V).atoms = (rfnFormula V).atoms := by
    simp [conFormula, rfnFormula, cnfSatFormula, andList, Proposition.atoms]
  have hL_con : IsProof ([] : List (Formula (RFNVar n 0 L))) (conFormula V) L_rfn := by
    have h := hL_rfn.mapAtoms_to (Γ' := []) (φ' := conFormula V) Function.injective_id
      (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ hvφ => hvars_eq ▸ hvφ)
    simpa only [Function.comp_id, List.map_congr_left (fun ψ _ => Frege.subst_var ψ),
      List.map_id'] using h
  let A := andList (circuitExtLines (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program)
  let B := var (rfnWire (n := n) (m := 0) (L := L) (g := V.size) (V.outputs 0))
  have hAsz : A.size ≤ 12 * V.size + 3 := size_andList_circuitExtLines_le _ _
  obtain ⟨M, hM, hmM, hszM⟩ := Frege.derivableInSymbolSize_tautSubst (Γ := [])
    (imp (imp (var 0) (imp (var 1) (imp ⊤ ⊥))) (imp (var 0) (imp (var 1) ⊥)))
    (allBool_eq_true_iff.1 (by decide)) ![A, B] (M := 12 * V.size + 3) (fun i => by
      fin_cases i
      · exact hAsz
      · simp [B, Proposition.size])
  have hmM' : imp (rfnFormula V) (conFormula V) ∈ M := hmM
  have hszM' : proofSize M ≤ tautBound 2 15 * (12 * V.size + 4) := hszM
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Δ := []) (by simpa using hM) hL_con (by simp)
  refine (hM'.mp (List.mem_append_right _ hm_rfn) (hM'_mem _ hmM')).derivableInSize
    List.mem_cons_self ?_
  have hcon_sz : (conFormula V).size ≤ 12 * V.size + 7 := by
    change (imp A (imp B ⊥)).size ≤ 12 * V.size + 7
    simp only [Proposition.size, B]; omega
  simp only [proofSize_cons, proofSize_append]
  nlinarith

end EF

end Cslib.Logic.PL
