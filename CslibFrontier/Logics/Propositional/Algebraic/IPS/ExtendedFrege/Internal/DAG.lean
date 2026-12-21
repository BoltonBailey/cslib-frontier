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
  refine ⟨⟨st.n + 1, st.g, Fin.snoc st.wire u, st.prog.mapInputs Fin.castSucc⟩,
    fun _ ⟨w, hw⟩ => ⟨w.mapInputs Fin.castSucc, ?_⟩, by simp only [DAGState.nodes]; omega,
    ⟨.input (Fin.last st.n), by simp [DAGState.eval, Fin.snoc_last]⟩⟩
  cases w <;>
    simpa [DAGState.eval, Program.gateFunction, Program.eval_mapInputs, Function.comp_def,
      Fin.snoc_castSucc] using hw

private theorem DAGState.addGate {m : ℕ} (st : DAGState V R m)
    (line : Line (arithSignature R) st.n st.g) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes = st.nodes + 1 ∧
      st'.Has (arithInterpretationWith R (C : R → MvPolynomial (V ⊕ Fin m) R)
        line.op fun a => st.eval (line.wires a)) :=
  ⟨⟨st.n, st.g + 1, st.wire, st.prog.gate line⟩,
    fun _ ⟨w, hw⟩ => ⟨w.castSucc, (Program.trace_gate_castSucc _ _ _ _ w).trans hw⟩, rfl,
    ⟨.gate (Fin.last st.g), Program.trace_gate_last _ _ _ _⟩⟩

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
  | input u => exact (st.addInput u).imp fun _ ⟨e, hn, hw⟩ => ⟨e, hn.le, hw⟩
  | const a => exact (st.addGate ⟨.const a, Fin.elim0⟩).imp fun _ ⟨e, hn, hw⟩ => ⟨e, hn.le, hw⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, w₂, rfl⟩ := ih₂ st₁ fun _ hQ => e₁ _ (hS _ hQ)
    obtain ⟨w₁, rfl⟩ := e₂ _ hP
    exact (st₂.addGate ⟨.add, ![w₁, w₂]⟩).imp fun _ ⟨e₃, hn₃, hPQ⟩ =>
      ⟨(e₁.trans e₂).trans e₃, by omega, by simpa [arithInterpretationWith] using hPQ⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, w₂, rfl⟩ := ih₂ st₁ fun _ hQ => e₁ _ (hS _ hQ)
    obtain ⟨w₁, rfl⟩ := e₂ _ hP
    exact (st₂.addGate ⟨.mul, ![w₁, w₂]⟩).imp fun _ ⟨e₃, hn₃, hPQ⟩ =>
      ⟨(e₁.trans e₂).trans e₃, by omega, by simpa [arithInterpretationWith] using hPQ⟩
  | let_ _ _ ih₁ ih₂ =>
    obtain ⟨st₁, e₁, hn₁, hP⟩ := ih₁ st hS
    obtain ⟨st₂, e₂, hn₂, hQ⟩ := ih₂ st₁ fun _ hQ => hQ.elim (· ▸ hP) (e₁ _ <| hS _ ·)
    exact ⟨st₂, e₁.trans e₂, by omega, hQ⟩

/-- Realize a `Build {Q | st.Has Q} P k` derivation directly on `st`. -/
theorem Build.run {m : ℕ} {st : DAGState V R m} {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ}
    (h : Build {Q | st.Has Q} P k) :
    ∃ st' : DAGState V R m, st.Extends st' ∧ st'.nodes ≤ st.nodes + k ∧ st'.Has P :=
  h.toDAG st fun _ h => h

/-- Negate a derived polynomial at `2` additional nodes (`P * C (-1)`). -/
theorem Build.neg {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k) :
    Build S (-P) (k + 2) :=
  (by simp : P * C (-1 : R) = -P) ▸ h.mul (.const (-1))

/-- Subtract two derived polynomials at `3` additional nodes (`P + -Q`). -/
theorem Build.sub {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P Q : MvPolynomial (V ⊕ Fin m) R} {k₁ k₂ : ℕ}
    (h₁ : Build S P k₁) (h₂ : Build S Q k₂) : Build S (P - Q) (k₁ + k₂ + 3) :=
  sub_eq_add_neg P Q ▸ h₁.add h₂.neg

/-- Form `1 - P` at `4` additional nodes (`-P + C 1`). -/
theorem Build.oneSub {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)}
    {P : MvPolynomial (V ⊕ Fin m) R} {k : ℕ} (h : Build S P k) :
    Build S (1 - P) (k + 4) :=
  (by rw [map_one, neg_add_eq_sub] : -P + C (1 : R) = 1 - P) ▸ h.neg.add (.const 1)

/-! ### 2. `IsLinearInAxioms` and `substAxioms` algebra helpers -/

/-- `1 - rename Sum.inl p` equals `rename Sum.inl (1 - p)`. -/
theorem rename_one_sub {m : ℕ} (p : MvPolynomial V R) :
    (1 : MvPolynomial (V ⊕ Fin m) R) - rename Sum.inl p = rename Sum.inl (1 - p) := by
  simp

/-- Linearity in axiom placeholders is closed under negation. -/
theorem isLinearInAxioms_neg {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R}
    (hP : IPS.IsLinearInAxioms P) : IPS.IsLinearInAxioms (-P) := by
  simpa using hP.C_mul (-1)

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
  let cert : IPS.Certificate V R F.length := ⟨st.n, st.wire, ⟨st.prog, fun _ => w⟩⟩
  have hpoly : cert.poly = st.eval w := Circuit.rename_polynomial cert.circuit st.wire 0
  exact ⟨cert, ⟨⟨hpoly ▸ hlin.substZero_eq_zero, hpoly ▸ hsub⟩, hpoly ▸ hlin⟩, rfl,
    congrArg totalDegree hpoly⟩

/-! ### 3. Duplicate-literal clause reduction and clause handlers -/

private theorem toBoolPoly_eq_mul_erase [DecidableEq V] {l : Literal V} {c : Clause V}
    (hl : l ∈ c) :
    c.toBoolPoly R = (1 - l.truthPoly R) * Clause.toBoolPoly R (c.erase l) := by
  rw [← Clause.toBoolPoly_cons, Clause.toBoolPoly, Clause.toBoolPoly, Clause.toPoly, Clause.toPoly,
    ((List.perm_cons_erase hl).map _).prod_eq]

private theorem one_sub_truthPoly_sq_sub (l : Literal V) :
    (1 - l.truthPoly R) * (1 - l.truthPoly R) - (1 - l.truthPoly R) = boolAxiom l.1 := by
  rcases l with ⟨v, _ | _⟩ <;>
    simp only [Literal.truthPoly, boolAxiom, ↓reduceIte, Bool.false_eq_true] <;> ring

private theorem buildPureLit {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)} (l : Literal V) :
    ∃ k ≤ 5, Build S (rename Sum.inl (1 - l.truthPoly R)) k := by
  rcases l with ⟨v, _ | _⟩
  · exact ⟨1, by omega, by simpa [Literal.truthPoly] using Build.input (S := S) (Sum.inl v)⟩
  · exact ⟨5, le_rfl, by simpa [Literal.truthPoly] using (Build.input (S := S) (Sum.inl v)).oneSub⟩

private theorem buildPureClause {m : ℕ} {S : Set (MvPolynomial (V ⊕ Fin m) R)} (c : Clause V) :
    ∃ k ≤ 6 * c.length + 1, Build S (rename Sum.inl (c.toBoolPoly R)) k := by
  induction c with
  | nil => exact ⟨1, by simp, by simpa [Clause.toBoolPoly] using Build.const (S := S) (1 : R)⟩
  | cons l c ih =>
    obtain ⟨k₁, hk₁, hb₁⟩ := buildPureLit (S := S) l
    obtain ⟨k₂, hk₂, hb₂⟩ := ih
    exact ⟨k₁ + k₂ + 1, by simp only [List.length_cons]; omega,
      by simpa [Clause.toBoolPoly_cons] using hb₁.mul hb₂⟩

private theorem buildClauseDedupAux [DecidableEq V] {F : List (MvPolynomial V R)} {D : ℕ}
    (c : Clause V) (hbool : ∀ l ∈ c, (boolAxiom l.1 : MvPolynomial V R) ∈ F)
    (S : Set (MvPolynomial (V ⊕ Fin F.length) R))
    (p : MvPolynomial V R) (hpdeg : p.totalDegree + c.length ≤ D) (hpS : rename Sum.inl p ∈ S)
    (Q : MvPolynomial (V ⊕ Fin F.length) R) (hQS : Q ∈ S)
    (hqlin : IPS.IsLinearInAxioms Q) (hqsub : IPS.substAxioms F Q = p * c.toBoolPoly R)
    (hqdeg : Q.totalDegree ≤ D + 1) :
    ∃ (k : ℕ) (Q' : MvPolynomial (V ⊕ Fin F.length) R),
      k ≤ 7 * c.length ^ 2 ∧ Build S Q' k ∧ IPS.IsLinearInAxioms Q' ∧
      IPS.substAxioms F Q' = p * Clause.toBoolPoly R c.dedup ∧ Q'.totalDegree ≤ D + 1 := by
  induction c generalizing S p Q with
  | nil => exact ⟨0, Q, by simp, .mem hQS, hqlin, by simpa using hqsub, hqdeg⟩
  | cons l c ih =>
    simp only [List.length_cons] at hpdeg ⊢
    have hsq : 7 * (c.length + 1) ^ 2 = 7 * c.length ^ 2 + 14 * c.length + 7 := by ring
    have hbool' l' hl' := hbool l' (List.mem_cons_of_mem _ hl')
    by_cases hlc : l ∈ c
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hbool l List.mem_cons_self)
      obtain ⟨k₁, hk₁, hber⟩ := buildPureClause (S := S) (c.erase l)
      let Q₁ := Q - (rename Sum.inl p * rename Sum.inl (Clause.toBoolPoly R (c.erase l))) *
        X (Sum.inr idx)
      have herase := List.length_erase_of_mem hlc
      have hpos := List.length_pos_of_mem hlc
      obtain ⟨k₂, Q', hk₂, hb₂, hlin', hsub', hdeg'⟩ :=
        ih hbool' (insert Q₁ S) p (by omega) (Set.mem_insert_of_mem _ hpS) Q₁ (Set.mem_insert _ _)
          (by simpa only [Q₁, ← map_mul, sub_eq_add_neg] using
            hqlin.add (isLinearInAxioms_neg ((IPS.isLinearInAxioms_X_inr idx).rename_inl_mul _)))
          (by simp only [Q₁, sub_eq_add_neg, substAxioms_add, substAxioms_neg, substAxioms_mul,
              substAxioms_rename_inl, IPS.substAxioms_X_inr, hqsub, hidx, Clause.toBoolPoly_cons,
              toBoolPoly_eq_mul_erase (R := R) hlc, ← one_sub_truthPoly_sq_sub (R := R) l]; ring)
          (by total_degree [Clause.totalDegree_toBoolPoly_le])
      exact ⟨_, Q', by omega,
        ((Build.mem hQS).sub (((Build.mem hpS).mul hber).mul (.input (Sum.inr idx)))).let_ hb₂,
        hlin', by rwa [List.dedup_cons_of_mem hlc], hdeg'⟩
    · obtain ⟨k₁, hk₁, hbel⟩ := buildPureLit (S := S) l
      let p' := p * (1 - l.truthPoly R)
      have hP' : Build S (rename Sum.inl p') (0 + k₁ + 1) := by
        simpa [p', map_mul] using (Build.mem hpS).mul hbel
      have hdeg_p' : p'.totalDegree ≤ p.totalDegree + 1 := by
        total_degree [Literal.totalDegree_truthPoly_le]
      obtain ⟨k₂, Q', hk₂, hb₂, hlin', hsub', hdeg'⟩ :=
        ih hbool' (insert (rename Sum.inl p') S) p' (by omega) (Set.mem_insert _ _) Q
          (Set.mem_insert_of_mem _ hQS) hqlin
          (by rw [hqsub, Clause.toBoolPoly_cons, mul_assoc]) hqdeg
      exact ⟨(0 + k₁ + 1) + k₂, Q', by omega, hP'.let_ hb₂, hlin',
        by rwa [List.dedup_cons_of_notMem hlc, Clause.toBoolPoly_cons, ← mul_assoc], hdeg'⟩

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
  | nil => exact ⟨DAGState.empty, by simp [DAGState.empty, DAGState.nodes], fun _ h => nomatch h⟩
  | cons c φ ih =>
    obtain ⟨st₀, hn₀, hinv₀⟩ := ih (fun c' hc' => hφF c' (List.mem_cons_of_mem _ hc'))
      fun u hu => let ⟨c', hc', b, hl⟩ := CNF.mem_vars.1 hu
        hboolF u (CNF.mem_vars.2 ⟨c', List.mem_cons_of_mem _ hc', b, hl⟩)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hφF c List.mem_cons_self)
    obtain ⟨k, Qc, hk, hb, hlin_c, hsub_c, hdeg_c⟩ := buildClauseDedupAux (D := c.length) c
      (fun l hl => hboolF l.1 (CNF.mem_vars.2 ⟨c, List.mem_cons_self, l.2, hl⟩))
      (insert (X (Sum.inr idx)) (insert 1 {R' | st₀.Has R'})) 1 (by simp) (by simp)
      (X (Sum.inr idx)) (Set.mem_insert _ _) (IPS.isLinearInAxioms_X_inr idx)
      (by rw [IPS.substAxioms_X_inr, hidx, one_mul]) (by total_degree)
    obtain ⟨st₁, ext, hn₁, hQc⟩ :=
      ((C_1 (σ := V ⊕ Fin F.length) (R := R) ▸ Build.const (1 : R)).let_
        ((Build.input (Sum.inr idx)).let_ hb)).run (st := st₀)
    refine ⟨st₁, by simp only [List.map_cons, List.sum_cons, List.length_cons]; omega, fun c' hc' =>
      (List.mem_cons.1 hc').elim (fun h => h ▸ ⟨Qc, hQc, hlin_c,
        by rw [hsub_c, one_mul, Clause.falsityPoly_toFormula], hdeg_c⟩)
        fun hc' => (hinv₀ c' hc').imp fun _ ⟨hQ', h⟩ => ⟨ext _ hQ', h⟩⟩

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
  exact ⟨st', X (Sum.inr idx), ext, hn, hw, IPS.isLinearInAxioms_X_inr idx,
    by rw [IPS.substAxioms_X_inr, hidx, Clause.falsityPoly_toFormula_of_nodup (hnodup c hc)],
    by total_degree⟩

/-- `0`-node clause handler backed by precompiled deduplicated clause wires in `st₀`. -/
theorem precompiled_clause_handler [DecidableEq V] {φ : CNF V}
    {F : List (MvPolynomial V R)} {st₀ : DAGState V R F.length}
    (hcw : ∀ c ∈ φ, ∃ Q : MvPolynomial (V ⊕ Fin F.length) R,
      st₀.Has Q ∧ IPS.IsLinearInAxioms Q ∧
      IPS.substAxioms F Q = c.toFormula.falsityPoly R ∧
      Q.totalDegree ≤ c.length + 1) :
    ClauseHandler φ F st₀ ((φ.map List.length).sum + 1) := fun st e₀ c hc =>
  let ⟨Q, hQ, hlin, hsub, hdeg⟩ := hcw c hc
  ⟨st, Q, .refl st, Nat.le_succ _, e₀ _ hQ, hlin, hsub,
    hdeg.trans (Nat.add_le_add_right (List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)) 1)⟩

end Cslib.Logic.PL.IPS.ExtendedFrege.Internal
