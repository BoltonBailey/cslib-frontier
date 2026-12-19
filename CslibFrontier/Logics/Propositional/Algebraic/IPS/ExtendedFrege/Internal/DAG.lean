/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.ExtendedFrege.Arithmetization
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Shared-DAG builder and clause deduplication substrate for `EF ≤ IPS_LIN`

Internal straight-line arithmetic DAG builder (`DAGState`, `Build`) and duplicate-literal clause
compiler (`compileAllClauses`, `ClauseHandler`) shared by the `ExtendedFrege` compiler and public
simulation theorems. Sibling modules import this file privately so these helpers do not leak into
the public API of `ExtendedFrege`.
-/

public section

namespace Cslib.Logic.PL.IPS.ExtendedFrege.Internal

open MvPolynomial Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.Algebraic

variable {V R : Type*} [CommRing R]

/-! ### 1. Straight-line arithmetic DAG state and declarative builder -/

/-- State of a growing straight-line arithmetic DAG over original variables `V` and `m` axiom
placeholder variables `Fin m`. -/
structure DAGState (V R : Type*) (m : ℕ) where
  /-- Number of input wires. -/
  n : ℕ
  /-- Number of arithmetic gates. -/
  g : ℕ
  /-- Input-wire labeling into variables `V` and axiom placeholders `Fin m`. -/
  wire : Fin n → V ⊕ Fin m
  /-- Straight-line arithmetic program over `arithSignature R`. -/
  prog : Program (arithSignature R) n g

/-- Empty arithmetic DAG with zero inputs and zero gates. -/
@[expose] def DAGState.empty {m : ℕ} : DAGState V R m :=
  ⟨0, 0, Fin.elim0, .empty⟩

/-- Total node count (`inputCount + gateCount`) of a `DAGState`. -/
@[expose] def DAGState.nodes {m : ℕ} (st : DAGState V R m) : ℕ :=
  st.n + st.g

/-- Formal polynomial carried by wire `w` of a `DAGState`. -/
private noncomputable def DAGState.eval {m : ℕ} (st : DAGState V R m) (w : Wire st.n st.g) :
    MvPolynomial (V ⊕ Fin m) R :=
  st.prog.trace (arithInterpretationWith R C) (X ∘ st.wire) w

/-- `st.Has P` holds when some wire of `st` computes the formal polynomial `P`. -/
def DAGState.Has {m : ℕ} (st : DAGState V R m)
    (P : MvPolynomial (V ⊕ Fin m) R) : Prop :=
  ∃ w : Wire st.n st.g, st.eval w = P

/-- `s.Extends t` means every polynomial computed by `s` remains computed by `t`. -/
@[expose] def DAGState.Extends {m : ℕ} (s t : DAGState V R m) : Prop :=
  ∀ P, s.Has P → t.Has P

/-- Reflexivity of `DAGState.Extends`. -/
theorem DAGState.Extends.refl {m : ℕ} (s : DAGState V R m) : s.Extends s :=
  fun _ h => h

/-- Transitivity of `DAGState.Extends`. -/
theorem DAGState.Extends.trans {m : ℕ} {s t u : DAGState V R m}
    (e₁ : s.Extends t) (e₂ : t.Extends u) : s.Extends u :=
  fun P h => e₂ P (e₁ P h)

private theorem DAGState.addInput {m : ℕ} (st : DAGState V R m) (u : V ⊕ Fin m) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧ st'.Has (X u) := by
  let wire' : Fin (st.n + 1) → V ⊕ Fin m := Fin.snoc st.wire u
  let st' : DAGState V R m := ⟨st.n + 1, st.g, wire', st.prog.mapInputs Fin.castSucc⟩
  have hcomp :
      (X ∘ wire') ∘ Fin.castSucc = (X ∘ st.wire : Fin st.n → MvPolynomial (V ⊕ Fin m) R) := by
    funext i
    simp [wire', Fin.snoc_castSucc]
  refine ⟨st', fun P ⟨w, hw⟩ => ⟨w.mapInputs Fin.castSucc, ?_⟩, ?_,
    ⟨.input (Fin.last st.n), ?_⟩⟩
  · cases w with
    | input i => simpa [DAGState.eval, st', wire', Fin.snoc_castSucc] using hw
    | gate k =>
      simp only [DAGState.eval, st', Wire.mapInputs_gate, Program.trace_gateWire,
        Program.gateFunction, Program.eval_mapInputs]
      rw [hcomp]
      exact hw
  · simp only [DAGState.nodes, st']
    omega
  · change (st.prog.mapInputs Fin.castSucc).trace _ (X ∘ wire') (.input (Fin.last st.n)) = X u
    simp [wire', Fin.snoc_last]

private theorem DAGState.addGate {m : ℕ} (st : DAGState V R m)
    (line : Line (arithSignature R) st.n st.g) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧
      st'.Has (arithInterpretationWith R (C : R → MvPolynomial (V ⊕ Fin m) R)
        line.op fun a => st.eval (line.wires a)) := by
  let st' : DAGState V R m := ⟨st.n, st.g + 1, st.wire, st.prog.gate line⟩
  refine ⟨st', fun P ⟨w, hw⟩ => ⟨w.castSucc, ?_⟩, rfl, ⟨.gate (Fin.last st.g), ?_⟩⟩
  · exact (Program.trace_gate_castSucc _ _ _ _ w).trans hw
  · exact Program.trace_gate_last st.prog line (arithInterpretationWith R C) (X ∘ st.wire)

private theorem DAGState.addConst {m : ℕ} (st : DAGState V R m) (a : R) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧ st'.Has (C a) :=
  st.addGate ⟨.const a, Fin.elim0⟩

private theorem DAGState.addAdd {m : ℕ} (st : DAGState V R m) {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : st.Has P) (hQ : st.Has Q) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧ st'.Has (P + Q) := by
  obtain ⟨w₁, rfl⟩ := hP
  obtain ⟨w₂, rfl⟩ := hQ
  simpa [arithInterpretationWith] using st.addGate ⟨.add, ![w₁, w₂]⟩

private theorem DAGState.addMul {m : ℕ} (st : DAGState V R m) {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : st.Has P) (hQ : st.Has Q) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧ st'.Has (P * Q) := by
  obtain ⟨w₁, rfl⟩ := hP
  obtain ⟨w₂, rfl⟩ := hQ
  simpa [arithInterpretationWith] using st.addGate ⟨.mul, ![w₁, w₂]⟩

/-- Declarative straight-line DAG derivation: `Build S P k` means any `DAGState` computing every
polynomial in `S` can be extended by at most `k` nodes (inputs or arithmetic gates) to compute `P`
while preserving all previously available polynomials. -/
inductive Build {m : ℕ} :
    Set (MvPolynomial (V ⊕ Fin m) R) → MvPolynomial (V ⊕ Fin m) R → ℕ → Prop where
  /-- Reuse an already-computed polynomial at cost `0`. -/
  | mem {S P} : P ∈ S → Build S P 0
  /-- Add an input wire reading variable or placeholder `u` at cost `1`. -/
  | input {S} (u : V ⊕ Fin m) : Build S (X u) 1
  /-- Add a constant gate `C a` at cost `1`. -/
  | const {S} (a : R) : Build S (C a) 1
  /-- Build `P` and `Q` and add an addition gate at cost `k₁ + k₂ + 1`. -/
  | add {S P Q k₁ k₂} : Build S P k₁ → Build S Q k₂ → Build S (P + Q) (k₁ + k₂ + 1)
  /-- Build `P` and `Q` and add a multiplication gate at cost `k₁ + k₂ + 1`. -/
  | mul {S P Q k₁ k₂} : Build S P k₁ → Build S Q k₂ → Build S (P * Q) (k₁ + k₂ + 1)
  /-- Share an intermediate polynomial `P` across the remainder of a derivation. -/
  | let_ {S P Q k₁ k₂} : Build S P k₁ → Build (insert P S) Q k₂ → Build S Q (k₁ + k₂)

private theorem Build.toDAG {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k)
    (st : DAGState V R m) (hS : ∀ Q ∈ S, st.Has Q) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + k ∧ st'.Has P := by
  induction h generalizing st with
  | mem hp => exact ⟨st, .refl st, Nat.le_add_right _ _, hS _ hp⟩
  | input u =>
    obtain ⟨st', he, hn, hw⟩ := st.addInput u
    exact ⟨st', he, by omega, hw⟩
  | const a =>
    obtain ⟨st', he, hn, hw⟩ := st.addConst a
    exact ⟨st', he, by omega, hw⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, hQ⟩ := ih₂ st₁ fun Q hQ => e₁ _ (hS Q hQ)
    obtain ⟨st₃, e₃, hn₃, hPQ⟩ := st₂.addAdd (e₂ _ hP) hQ
    exact ⟨st₃, (e₁.trans e₂).trans e₃, by omega, hPQ⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, hQ⟩ := ih₂ st₁ fun Q hQ => e₁ _ (hS Q hQ)
    obtain ⟨st₃, e₃, hn₃, hPQ⟩ := st₂.addMul (e₂ _ hP) hQ
    exact ⟨st₃, (e₁.trans e₂).trans e₃, by omega, hPQ⟩
  | let_ _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, hQ⟩ := ih₂ st₁ fun Q hQ =>
      hQ.elim (fun h => h ▸ hP) fun h => e₁ _ (hS Q h)
    exact ⟨st₂, e₁.trans e₂, by omega, hQ⟩

/-- Realize a `Build {Q | st.Has Q} P k` derivation directly on `st`. -/
theorem Build.run {m : ℕ} {st : DAGState V R m} {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ}
    (h : Build {Q | st.Has Q} P k) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + k ∧ st'.Has P :=
  h.toDAG st fun _ h => h

/-- Negate a derived polynomial at `2` additional nodes (`P * C (-1)`). -/
theorem Build.neg {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k) :
    Build S (-P) (k + 2) := by
  have hmul : P * C (-1 : R) = -P := by simp
  exact hmul ▸ h.mul (.const (-1))

/-- Subtract two derived polynomials at `3` additional nodes (`P + -Q`). -/
theorem Build.sub {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P Q : MvPolynomial (V ⊕ Fin m) R} {k₁ k₂ : ℕ}
    (h₁ : Build S P k₁) (h₂ : Build S Q k₂) : Build S (P - Q) (k₁ + k₂ + 3) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Form `1 - P` at `4` additional nodes (`-P + C 1`). -/
theorem Build.oneSub {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k) :
    Build S (1 - P) (k + 4) := by
  have hsub : -P + C (1 : R) = 1 - P := by rw [map_one, neg_add_eq_sub]
  exact hsub ▸ h.neg.add (.const 1)

/-! ### 2. `IsLinearInAxioms` and `substAxioms` algebra helpers -/

/-- `1 - rename Sum.inl p` equals `rename Sum.inl (1 - p)`. -/
theorem rename_one_sub {m : ℕ} (p : MvPolynomial V R) :
    (1 : MvPolynomial (V ⊕ Fin m) R) - rename Sum.inl p = rename Sum.inl (1 - p) := by
  simp

/-- Linearity in axiom placeholders is closed under negation. -/
theorem isLinearInAxioms_neg {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R}
    (hP : IPS.IsLinearInAxioms P) : IPS.IsLinearInAxioms (-P) := by
  have h : -P = C (-1 : R) * P := by simp
  rw [h]
  exact hP.C_mul (-1)

/-- Linearity in axiom placeholders is closed under subtraction. -/
private theorem isLinearInAxioms_sub {m : ℕ} {P Q : MvPolynomial (V ⊕ Fin m) R}
    (hP : IPS.IsLinearInAxioms P) (hQ : IPS.IsLinearInAxioms Q) :
    IPS.IsLinearInAxioms (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add (isLinearInAxioms_neg hQ)

/-- `IPS.substAxioms F` preserves subtraction. -/
private theorem substAxioms_sub (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P - Q) = IPS.substAxioms F P - IPS.substAxioms F Q :=
  map_sub _ P Q

/-- Substituting axioms into an input-only polynomial `rename Sum.inl p` leaves `p` unchanged. -/
theorem substAxioms_rename_inl (F : List (MvPolynomial V R)) (p : MvPolynomial V R) :
    IPS.substAxioms F (rename Sum.inl p) = p := by
  simp only [IPS.substAxioms, aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply]

/-- `IPS.substAxioms F` preserves addition. -/
theorem substAxioms_add (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P + Q) = IPS.substAxioms F P + IPS.substAxioms F Q :=
  map_add _ P Q

/-- `IPS.substAxioms F` preserves multiplication. -/
theorem substAxioms_mul (F : List (MvPolynomial V R))
    (P Q : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (P * Q) = IPS.substAxioms F P * IPS.substAxioms F Q :=
  map_mul _ P Q

/-- `IPS.substAxioms F` preserves negation. -/
theorem substAxioms_neg (F : List (MvPolynomial V R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    IPS.substAxioms F (-P) = -IPS.substAxioms F P :=
  map_neg _ P

/-- Package any linear-in-axioms refutation polynomial computed by `st` as an `IPS.Certificate`. -/
theorem dag_to_certificate {F : List (MvPolynomial V R)}
    {st : DAGState V R F.length} {Q : MvPolynomial (V ⊕ Fin F.length) R}
    (hQ : st.Has Q) (hlin : IPS.IsLinearInAxioms Q) (hsub : IPS.substAxioms F Q = 1) :
    ∃ C : IPS.Certificate V R F.length,
      IPS.IsLinearRefutation F C ∧ C.size = st.nodes ∧ C.degree = Q.totalDegree := by
  obtain ⟨w, rfl⟩ := hQ
  let cert : IPS.Certificate V R F.length :=
    ⟨st.n, st.wire, { program := st.prog, outputs := fun _ => w }⟩
  have hpoly : cert.poly = st.eval w := by
    simp only [IPS.Certificate.poly, Circuit.rename_polynomial, Circuit.eval, Function.comp_apply,
      DAGState.eval, cert]
  refine ⟨cert, ⟨⟨hpoly ▸ hlin.substZero_eq_zero, hpoly ▸ hsub⟩, hpoly ▸ hlin⟩, rfl, ?_⟩
  unfold IPS.Certificate.degree
  rw [hpoly]

/-! ### 3. Duplicate-literal clause reduction and clause handlers -/

private theorem toBoolPoly_eq_mul_erase [DecidableEq V] {l : Literal V} {c : Clause V}
    (hl : l ∈ c) :
    c.toBoolPoly R = (1 - l.truthPoly R) * Clause.toBoolPoly R (c.erase l) := by
  induction c with
  | nil => cases hl
  | cons a c ih =>
    by_cases ha : a = l
    · subst ha
      simp only [List.erase_cons_head, Clause.toBoolPoly_cons]
    · have hlc : l ∈ c := (List.mem_cons.1 hl).resolve_left (Ne.symm ha)
      rw [List.erase_cons_tail (by simp [ha]), Clause.toBoolPoly_cons, Clause.toBoolPoly_cons,
        ih hlc, mul_left_comm]

private theorem one_sub_truthPoly_sq_sub (l : Literal V) :
    (1 - l.truthPoly R) * (1 - l.truthPoly R) - (1 - l.truthPoly R) = boolAxiom l.1 := by
  obtain ⟨v, b⟩ := l
  cases b <;>
    simp only [Literal.truthPoly, boolAxiom, ↓reduceIte, Bool.false_eq_true] <;>
    ring

private theorem compilePureLit {m : ℕ} (st : DAGState V R m) (l : Literal V) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + 5 ∧
      st'.Has (rename Sum.inl (1 - l.truthPoly R)) := by
  obtain ⟨v, b⟩ := l
  cases b with
  | true =>
    obtain ⟨st', e, hn, hw⟩ := (Build.oneSub (.input (Sum.inl v))).run (st := st)
    refine ⟨st', e, by omega, ?_⟩
    simpa [Literal.truthPoly] using hw
  | false =>
    obtain ⟨st', e, hn, hw⟩ := (Build.input (Sum.inl v)).run (st := st)
    refine ⟨st', e, by omega, ?_⟩
    simpa [Literal.truthPoly] using hw

private theorem compilePureClause {m : ℕ} (st : DAGState V R m) (c : Clause V) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + 6 * c.length + 1 ∧
      st'.Has (rename Sum.inl (c.toBoolPoly R)) := by
  induction c with
  | nil =>
    obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.const (1 : R)).run (st := st)
    exact ⟨st₁, e₁, by omega, by simpa [Clause.toBoolPoly] using hw₁⟩
  | cons l c ih =>
    obtain ⟨st₁, e₁, hn₁, hc⟩ := ih
    obtain ⟨st₂, e₂, hn₂, hl⟩ := compilePureLit st₁ l
    obtain ⟨st₃, e₃, hn₃, hw⟩ := ((Build.mem hl).mul (.mem (e₂ _ hc))).run
    refine ⟨st₃, (e₁.trans e₂).trans e₃, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [Clause.toBoolPoly_cons, map_mul] using hw

private theorem compileClauseDedupAux [DecidableEq V] {F : List (MvPolynomial V R)}
    (c : Clause V)
    (hbool : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F)
    (st : DAGState V R F.length) (p : MvPolynomial V R) (dp : ℕ)
    (hpdeg : p.totalDegree ≤ dp) (hpw : st.Has (rename Sum.inl p))
    (Q : MvPolynomial (V ⊕ Fin F.length) R) (hQw : st.Has Q)
    (hqlin : IPS.IsLinearInAxioms Q)
    (hqsub : IPS.substAxioms F Q = p * c.toBoolPoly R)
    (hqdeg : Q.totalDegree ≤ dp + c.length + 1) :
    ∃ (st' : DAGState V R F.length) (Q' : MvPolynomial (V ⊕ Fin F.length) R),
      st.Extends st' ∧ st'.nodes ≤ st.nodes + 7 * c.length ^ 2 ∧
      st'.Has Q' ∧ IPS.IsLinearInAxioms Q' ∧
      IPS.substAxioms F Q' = p * Clause.toBoolPoly R c.dedup ∧
      Q'.totalDegree ≤ dp + c.length + 1 := by
  induction c generalizing st p dp Q with
  | nil => exact ⟨st, Q, .refl st, by simp, hQw, hqlin, by simpa using hqsub, hqdeg⟩
  | cons l c ih =>
    simp only [List.length_cons] at hqdeg ⊢
    have hsq_eq : 7 * (c.length + 1) ^ 2 = 7 * c.length ^ 2 + 14 * c.length + 7 := by ring
    by_cases hlc : l ∈ c
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hbool l List.mem_cons_self)
      obtain ⟨st₁, e₁, hn₁, her⟩ := compilePureClause st (c.erase l)
      let Q₁ : MvPolynomial (V ⊕ Fin F.length) R :=
        Q - (rename Sum.inl p * rename Sum.inl (Clause.toBoolPoly R (c.erase l))) * X (Sum.inr idx)
      obtain ⟨st₂, e₂, hn₂, hQ₁⟩ :=
        ((Build.mem (e₁ _ hQw)).sub
          (((Build.mem (e₁ _ hpw)).mul (.mem her)).mul (.input (Sum.inr idx)))).run
      have hlin₁ : IPS.IsLinearInAxioms Q₁ := by
        simpa only [Q₁, ← map_mul] using
          isLinearInAxioms_sub hqlin ((IPS.isLinearInAxioms_X_inr idx).rename_inl_mul _)
      have hsub₁ : IPS.substAxioms F Q₁ = p * Clause.toBoolPoly R c := by
        rw [substAxioms_sub, substAxioms_mul, substAxioms_mul, substAxioms_rename_inl,
          substAxioms_rename_inl, IPS.substAxioms_X_inr, hqsub, hidx, Clause.toBoolPoly_cons,
          toBoolPoly_eq_mul_erase (R := R) hlc, ← one_sub_truthPoly_sq_sub (R := R) l]
        ring
      have herase_len : (c.erase l).length = c.length - 1 := List.length_erase_of_mem hlc
      have hc_pos : 1 ≤ c.length := List.length_pos_of_mem hlc
      obtain ⟨st', Q', ext₂, hn', hQ', hlin', hsub', hdeg'⟩ :=
        ih (fun l' hl' => hbool l' (List.mem_cons_of_mem _ hl')) st₂ p (dp + 1)
          (hpdeg.trans (Nat.le_succ _)) (e₂ _ (e₁ _ hpw)) Q₁ hQ₁ hlin₁ hsub₁
          (by total_degree [Clause.totalDegree_toBoolPoly_le])
      refine ⟨st', Q', (e₁.trans e₂).trans ext₂, by omega, hQ', hlin',
        by rwa [List.dedup_cons_of_mem hlc], by omega⟩
    · obtain ⟨st₁, e₁, hn₁, hel⟩ := compilePureLit st l
      obtain ⟨st₂, e₂, hn₂, hpw'⟩ := ((Build.mem (e₁ _ hpw)).mul (.mem hel)).run
      let p' : MvPolynomial V R := p * (1 - l.truthPoly R)
      obtain ⟨st', Q', ext₂, hn', hQ', hlin', hsub', hdeg'⟩ :=
        ih (fun l' hl' => hbool l' (List.mem_cons_of_mem _ hl')) st₂ p' (dp + 1)
          (by total_degree [Literal.totalDegree_truthPoly_le]) (by simpa [p', map_mul] using hpw')
          Q (e₂ _ (e₁ _ hQw)) hqlin (by rw [hqsub, Clause.toBoolPoly_cons, mul_assoc])
          (by omega)
      refine ⟨st', Q', (e₁.trans e₂).trans ext₂, by omega, hQ', hlin', ?_, by omega⟩
      rw [List.dedup_cons_of_notMem hlc, Clause.toBoolPoly_cons, ← mul_assoc]
      exact hsub'

private theorem compileClauseDedup [DecidableEq V] {F : List (MvPolynomial V R)}
    (st : DAGState V R F.length) (c : Clause V)
    (hcF : c.toBoolPoly R ∈ F)
    (hbool : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F) :
    ∃ (st' : DAGState V R F.length) (Q : MvPolynomial (V ⊕ Fin F.length) R),
      st.Extends st' ∧ st'.nodes ≤ st.nodes + (7 * c.length ^ 2 + 2) ∧
      st'.Has Q ∧ IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = c.toFormula.falsityPoly R ∧
      Q.totalDegree ≤ c.length + 1 := by
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hcF
  obtain ⟨st₁, e₁, hn₁, hw₁⟩ := (Build.const (1 : R)).run (st := st)
  obtain ⟨st₂, e₂, hn₂, hw₂⟩ := (Build.input (Sum.inr idx)).run (st := st₁)
  have hpw : st₂.Has (rename Sum.inl (1 : MvPolynomial V R)) := by
    simpa [map_one] using e₂ _ hw₁
  obtain ⟨st', Q', ext₁, hn, hQ', hlin, hsub, hdeg⟩ :=
    compileClauseDedupAux c hbool st₂ 1 0 (by simp) hpw (X (Sum.inr idx)) hw₂
      (IPS.isLinearInAxioms_X_inr idx) (by rw [IPS.substAxioms_X_inr, hidx, one_mul])
      (by total_degree)
  refine ⟨st', Q', (e₁.trans e₂).trans ext₁, by omega, hQ', hlin, ?_, by omega⟩
  rw [hsub, one_mul, Clause.falsityPoly_toFormula]

/-- Precompile every clause `c ∈ φ` (eliminating duplicate literals via `boolAxiom`) into a single
shared `DAGState` of size at most `7 * ∑ c.length^2 + 2 * φ.length`. -/
theorem compileAllClauses [DecidableEq V] {F : List (MvPolynomial V R)}
    (φ : CNF V)
    (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F)
    (hboolF : ∀ u ∈ φ.vars, (boolAxiom u : MvPolynomial V R) ∈ F) :
    ∃ st : DAGState V R F.length,
      st.nodes ≤ 7 * (φ.map fun c => c.length ^ 2).sum + 2 * φ.length ∧
      ∀ c ∈ φ, ∃ Q : MvPolynomial (V ⊕ Fin F.length) R,
        st.Has Q ∧ IPS.IsLinearInAxioms Q ∧
        IPS.substAxioms F Q = c.toFormula.falsityPoly R ∧
        Q.totalDegree ≤ c.length + 1 := by
  induction φ with
  | nil => exact ⟨DAGState.empty, by simp [DAGState.empty, DAGState.nodes], fun _ h => by cases h⟩
  | cons c φ ih =>
    have hφF' : ∀ c' ∈ φ, c'.toBoolPoly R ∈ F := fun c' hc' => hφF c' (List.mem_cons_of_mem _ hc')
    have hboolF' : ∀ u ∈ CNF.vars φ, (boolAxiom u : MvPolynomial V R) ∈ F := fun u hu => by
      obtain ⟨c', hc', b, hl⟩ := CNF.mem_vars.1 hu
      exact hboolF u (CNF.mem_vars.2 ⟨c', List.mem_cons_of_mem _ hc', b, hl⟩)
    obtain ⟨st₀, hn₀, hinv₀⟩ := ih hφF' hboolF'
    have hbool_c : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F := fun l hl =>
      hboolF l.1 (CNF.mem_vars.2 ⟨c, List.mem_cons_self, l.2, hl⟩)
    obtain ⟨st₁, Qc, ext, hn₁, hQc, hlin_c, hsub_c, hdeg_c⟩ :=
      compileClauseDedup st₀ c (hφF c List.mem_cons_self) hbool_c
    refine ⟨st₁, ?_, fun c' hc' => ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ⟨Qc, hQc, hlin_c, hsub_c, hdeg_c⟩
      · obtain ⟨Q', hQ', hlin', hsub', hdeg'⟩ := hinv₀ c' hc'
        exact ⟨Q', ext _ hQ', hlin', hsub', hdeg'⟩

/-- Abstract clause-hypothesis handler: given any DAG extending `st₀` and any clause `c ∈ φ`,
produces a linear-in-axioms lift of `c.toFormula.falsityPoly R` of degree at most `baseDeg` in at
most `1` additional node. -/
@[expose] def ClauseHandler (φ : CNF V) (F : List (MvPolynomial V R)) [DecidableEq V]
    (st₀ : DAGState V R F.length) (baseDeg : ℕ) : Prop :=
  ∀ (st : DAGState V R F.length), st₀.Extends st → ∀ c ∈ φ,
    ∃ (st' : DAGState V R F.length) (Q : MvPolynomial (V ⊕ Fin F.length) R),
      st.Extends st' ∧ st'.nodes ≤ st.nodes + 1 ∧ st'.Has Q ∧
      IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = c.toFormula.falsityPoly R ∧
      Q.totalDegree ≤ baseDeg

/-- `1`-node clause handler for duplicate-free CNFs reading each clause placeholder directly. -/
theorem nodup_clause_handler [DecidableEq V] {φ : CNF V} {F : List (MvPolynomial V R)}
    (hnodup : ∀ c ∈ φ, c.Nodup) (hφF : ∀ c ∈ φ, c.toBoolPoly R ∈ F) :
    ClauseHandler φ F DAGState.empty 1 := by
  intro st _ c hc
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hφF c hc)
  obtain ⟨st', ext, hn, hw⟩ := (Build.input (Sum.inr idx)).run (st := st)
  refine ⟨st', X (Sum.inr idx), ext, hn, hw, IPS.isLinearInAxioms_X_inr idx, ?_, by total_degree⟩
  rw [IPS.substAxioms_X_inr, hidx, Clause.falsityPoly_toFormula_of_nodup (hnodup c hc)]

/-- `0`-node clause handler backed by precompiled deduplicated clause wires in `st₀`. -/
theorem precompiled_clause_handler [DecidableEq V] {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length}
    (hcw : ∀ c ∈ φ, ∃ Q : MvPolynomial (V ⊕ Fin F.length) R,
      st₀.Has Q ∧ IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = c.toFormula.falsityPoly R ∧
      Q.totalDegree ≤ c.length + 1) :
    ClauseHandler φ F st₀ ((φ.map List.length).sum + 1) := by
  intro st e₀ c hc
  obtain ⟨Q, hQ, hlin, hsub, hdeg⟩ := hcw c hc
  have hlen : c.length ≤ (φ.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
  exact ⟨st, Q, .refl st, Nat.le_succ _, e₀ _ hQ, hlin, hsub, hdeg.trans (by omega)⟩

end Cslib.Logic.PL.IPS.ExtendedFrege.Internal
