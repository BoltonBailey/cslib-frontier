/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedLayout
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# An authenticated programmable quantum random oracle

This construction combines the classical authenticated programming interface with a
coherent XOR port. There is one uniform table of typed values indexed by session and key.
The authenticated identity on the call is classical. It controls permission to write and
the session receiving the write, independently of the quantum contents of any register.
Reading needs no permission. One evaluation can address several sessions coherently.

The ideal resource samples a finite table once. A controller can overwrite several entries
in its own session in one classical call. If a key occurs twice in the same batch, its first
occurrence wins. A later batch can overwrite that value again.

The call bound counts one initialization sample and at most one gate per activation.
It gives no time or space bound on the ideal table or the classical update.

These are original execution laws for this resource. The comparison with a classical read
starts from a fixed partial cache and includes the completed table in the result.

## Main definitions

* `Request`, `Lend`, `Reply` describe the public interface before authentication.
* `State` keeps the initial table and the classical oracle's cache of overwrites.
* `resource` exports the stamped interface and has no private wires or imports.

## Main results

* `runWith_eval` gives the joint density operator after an evaluation on arbitrary lent
  wires, including a possibly entangled reference.
* `evolve_xor_density` tracks off-diagonal entries between different sessions.
* `State.lookup_program` and `State.reprogram` describe the effect of successive batches.
* `basis_read` compares a basis query with the classical programmable oracle, including
  the joint law of the output and the completed table.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO

open Cslib.Quantum Cslib.Quantum.CompressedOracle GlobalPort
open UC.ProgrammableRO (Position Writes)

variable {Sid X : Type} {V : X → Type} {a b n : ℕ}

/-- An evaluation borrows its address and output wires. A batch carries typed entries
and no session identifier. -/
inductive Request (V : X → Type) where
  | eval
  | program (w : Writes V)

/-- Address bits followed by output bits for evaluation. A batch is classical. -/
abbrev Lend (a b : ℕ) : Request V → Type
  | .eval => Fin (a + b)
  | .program _ => Empty

/-- Evaluation returns the wires in place. Programming reports acceptance. -/
abbrev Reply (V : X → Type) : Request V → Type
  | .eval => Unit
  | .program _ => Bool

/-- A table sampled once and a cache holding the latest writes in each session. -/
structure State (Sid : Type) (V : X → Type) where
  /-- The initial answers for all session and key pairs. -/
  base : (p : Sid × X) → V p.2
  /-- Overwrites in the classical programmable oracle. -/
  writes : UC.ProgrammableRO.State Sid V

/-- A programmed value overrides the original sample. -/
@[expose] def State.lookup (s : State Sid V) (p : Sid × X) : V p.2 :=
  (s.writes.cells p.1 p.2).getD (s.base p)

/-- Decode the session and key together. Invalid addresses contribute zero to the XOR. -/
@[expose] def State.answer (enc : (x : X) → V x ↪ (Fin b → Bool))
    (addr : (Fin a → Bool) → Option (Sid × X)) (s : State Sid V) :
    (Fin a → Bool) → Fin b → Bool :=
  typedTableAnswer (V := fun p : Sid × X => V p.2) (fun p => enc p.2) addr s.lookup

/-- At any decoded address, the response is the encoding for the key's own type. -/
theorem State.answer_some (enc : (x : X) → V x ↪ (Fin b → Bool))
    {addr : (Fin a → Bool) → Option (Sid × X)} (s : State Sid V)
    {u : Fin a → Bool} {p : Sid × X} (h : addr u = some p) :
    s.answer enc addr u = enc p.2 (s.lookup p) := by
  simp [State.answer, typedTableAnswer, h]

/-- An address that fails to decode contributes the zero string. -/
theorem State.answer_none (enc : (x : X) → V x ↪ (Fin b → Bool))
    {addr : (Fin a → Bool) → Option (Sid × X)} (s : State Sid V)
    {u : Fin a → Bool} (h : addr u = none) :
    s.answer enc addr u = 0 := by
  simp only [State.answer, typedTableAnswer, h]
  rfl

/-- An invalid address gives the identity on every response string. -/
theorem State.invalid (enc : (x : X) → V x ↪ (Fin b → Bool))
    {addr : (Fin a → Bool) → Option (Sid × X)} (s : State Sid V)
    {u : Fin a → Bool} (h : addr u = none) (z : Fin b → Bool) :
    xorPerm (s.answer enc addr) (Fin.append u z) = Fin.append u z := by
  rw [xorPerm_apply, BitString.fstBits_append, BitString.sndBits_append]
  rw [s.answer_none enc h, add_zero]

section Density

open Matrix
open scoped Kronecker

/-- XOR permutes both indices of the joint density matrix. The two addresses may decode
to distinct sessions. The workspace bits and both reference indices stay unchanged. -/
theorem evolve_xor_density {m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (H : (Fin a → Bool) → Fin b → Bool) (e : Fin (a + b) ↪ Fin m)
    (ρ : DeviceState m Ref Unit) (u v : Fin m → Bool) (i j : Ref) :
    (ρ.evolve (place e (xorGate H))).density (u, i) (v, j) =
      ρ.density (queryPerm H e u, i) (queryPerm H e v, j) := by
  have row (x y : Fin m → Bool) :
      (place e (xorGate H) : Matrix _ _ ℂ) x y = if x = queryPerm H e y then 1 else 0 := by
    obtain ⟨⟨z, r, w⟩, rfl⟩ := (queryRegisters e).symm.surjective y
    rw [← xorQuery_matrix, ← PlacedGate.eval_ket_apply, xorQuery_eval_ket,
      queryPerm_queryRegisters_symm, ket_apply]
  have joint (x : Fin m → Bool) (r : Ref) (z : (Fin m → Bool) × Ref) :
      ((place e (xorGate H) : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) (x, r) z =
        if (queryPerm H e x, r) = z then 1 else 0 := by
    rcases z with ⟨y, t⟩
    have h : x = queryPerm H e y ↔ queryPerm H e x = y :=
      (queryPerm_involutive H e).eq_iff.symm
    by_cases hr : r = t <;> simp [row, h, hr]
  rw [DeviceState.evolve_density, densityConj_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, joint, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero]

end Density

variable [DecidableEq Sid] [DecidableEq X]

/-- Delegate permission checks and atomic updates to the classical programmable oracle. -/
@[expose] def State.program (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V) :
    Bool × State Sid V :=
  Prod.map id (fun t => { s with writes := t }) (UC.ProgrammableRO.program c w s.writes)

/-- The effective table under a controller write. `dlookup` selects the first occurrence,
even if several assignments to the same key appear in this batch. -/
theorem State.lookup_program (s : State Sid V) (i : Sid) (w : Writes V) (j : Sid) (x : X) :
    (s.program (.component (⟨i, none⟩ : Position Sid n)) w).2.lookup (j, x) =
      if j = i then (w.dlookup x).getD (s.lookup (j, x)) else s.lookup (j, x) := by
  by_cases h : j = i
  · subst j
    simp only [State.program, UC.ProgrammableRO.program, UC.ProgrammableRO.commit,
      Prod.map_snd, State.lookup, Function.update_self, UC.ProgrammableRO.patch_apply,
      ↓reduceIte]
    cases w.dlookup x <;> rfl
  · simp [State.program, UC.ProgrammableRO.program, UC.ProgrammableRO.commit,
      State.lookup, h]

/-- Even when every party is corrupt, direct adversary and simulator writes fail and
preserve both the initial sample and all cached entries. -/
theorem State.program_access (s : State Sid V) (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (w : Writes V) :
    s.program c.val w = (false, s) := by
  rw [State.program, UC.ProgrammableRO.program_access D C c]
  rfl

/-- The same key may be reprogrammed. The first occurrence in the later batch
supersedes all earlier assignments. -/
theorem State.reprogram (s : State Sid V) (i : Sid) (w : Writes V) (x : X) (v : V x)
    (pre post : Writes V) (first : ∀ e ∈ pre, e.fst ≠ x) :
    let c : Caller (Position Sid n) := .component ⟨i, none⟩
    let s' := (s.program c w).2
    (s'.program c (pre ++ ⟨x, v⟩ :: post)).2.lookup (i, x) = v := by
  have miss : pre.dlookup x = none :=
    List.dlookup_eq_none.mpr (List.notMem_keys.mpr fun _ hv => first _ hv rfl)
  simp [State.lookup_program, List.dlookup_append, miss]

variable [Fintype Sid] [Fintype X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
  (n : ℕ) (enc : (x : X) → V x ↪ (Fin b → Bool))
  (addr : (Fin a → Bool) → Option (Sid × X))

/-- The ideal resource samples one uniform table up front. It applies a single XOR gate
per evaluation and delegates classical writes to `UC.ProgrammableRO.program`. -/
abbrev resource : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
    (Stamped (Position Sid n) (Lend (V := V) a b)) (Stamped (Position Sid n) (Reply V)) where
  State := State Sid V
  init := (fun T => ⟨T, UC.ProgrammableRO.empty⟩) <$> ProbComp.uniform _
  handle
    | (_, .eval) => fun s => (fun _ => ((), s)) <$>
        ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin (a + b)) (fun _ : Empty => Empty)
          OracleSpec.empty)
          (.inl ⟨a + b, Function.Embedding.inr, .unitary (xorGate (s.answer enc addr))⟩)
    | (c, .program w) => fun s => pure (s.program c w)

variable (c : Caller (Position Sid n))

/-- The evaluation step before placing the borrowed wires. -/
theorem handle_eval (s : State Sid V) :
    ((resource n enc addr).handle (c, .eval)).run s = (fun _ => ((), s)) <$>
      ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin (a + b)) (fun _ : Empty => Empty)
        OracleSpec.empty)
        (.inl ⟨a + b, Function.Embedding.inr, .unitary (xorGate (s.answer enc addr))⟩) :=
  rfl

/-- The program step has no device calls, whether accepted or rejected. -/
theorem handle_program (w : Writes V) (s : State Sid V) :
    ((resource n enc addr).handle (c, .program w)).run s = pure (s.program c w) :=
  rfl

variable {W : Type}

/-- Placement of the evaluation in an enclosing machine. -/
theorem simulate_eval (s : State Sid V) (f : Empty ⊕ Fin (a + b) ↪ W) :
    ProbOracleComp.simulate (wireMap f) (((resource n enc addr).handle (c, .eval)).run s) =
      (fun _ => ((), s)) <$> ProbOracleComp.query
        (spec := QPorts W (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl ⟨a + b, Function.Embedding.inr.trans f,
          .unitary (xorGate (s.answer enc addr))⟩) := by
  rw [handle_eval, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rfl

/-- The joint state after a coherent evaluation, including all other wires and
the reference. The caller identity is classical. The address remains coherent. -/
theorem runWith_eval [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (s : State Sid V) (f : Empty ⊕ Fin (a + b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap f) (((resource n enc addr).handle (c, .eval)).run s)) ρ =
    PMF.pure (((), s), ρ.evolve (place ((Function.Embedding.inr.trans f).trans
      Wires.equiv.toEmbedding) (xorGate (s.answer enc addr)))) := by
  rw [simulate_eval, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  exact PMF.pure_map _ _

/-- One ideal sample at initialization and at most one ideal device operation per
activation. The number of entries in a classical batch is unrestricted. -/
theorem resource_isBounded : (resource n enc addr).IsBounded 1 := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_uniform _), ?_⟩
  rintro ⟨c, _ | w⟩ s
  · rw [handle_eval]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  · exact .pure _ _

/-- Basis specialization of the placed device operation on a register consisting of the
address and output wires alone. -/
theorem runWith_eval_basis (s : State Sid V) (u : Fin a → Bool) (z : Fin b → Bool) :
    ProbOracleComp.runWith (closedHandler (Fin (a + b)))
      (ProbOracleComp.simulate (wireMap (Equiv.emptySum Empty (Fin (a + b))).toEmbedding)
        (((resource n enc addr).handle (c, .eval)).run s)) (basis (Fin.append u z)) =
    PMF.pure (((), s), basis (Fin.append u (z + s.answer enc addr u))) := by
  rw [runWith_eval]
  have hg : xorGate (s.answer enc addr) = Gate.ofPerm (xorPerm (s.answer enc addr)) := by
    refine Subtype.ext (Matrix.ext fun y x => ?_)
    exact (xorGate_apply _ _ _).trans (Gate.ofPerm_apply _ _ _).symm
  rw [hg]
  congr 2
  apply evolve_basis_ofPerm
  · intro i
    change Fin.append u (z + s.answer enc addr u) i =
      xorPerm (s.answer enc addr) (Fin.append u z) i
    rw [xorPerm_apply, BitString.fstBits_append, BitString.sndBits_append]
  · exact fun j h => (h ⟨j, rfl⟩).elim

/-- Complete the classical cache with independent uniform draws for every missing
session and key pair, using the quantum resource's initial sampler. -/
private theorem init_lookup (t : UC.ProgrammableRO.State Sid V) :
    (resource n enc addr).init.eval.map (fun s => ({ s with writes := t } : State Sid V).lookup) =
      RandomOracle.complete (Response := fun p : Sid × X => V p.2)
        (fun p => Probability.PMF.uniformOfFintype (V p.2)) (fun p => t.cells p.1 p.2) := by
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    ← Probability.PMF.pi_uniformOfFintype]
  let f := fun (p : Sid × X) (v : V p.2) => (t.cells p.1 p.2).getD v
  refine (Probability.PMF.pi_map (α := fun p : Sid × X => V p.2)
    (β := fun p => V p.2) (fun p => Probability.PMF.uniformOfFintype (V p.2)) f).symm.trans ?_
  unfold RandomOracle.complete
  congr 1 with p : 1
  cases h : t.cells p.1 p.2 with
  | some v =>
    simp only [f, h, Option.getD_some, Option.elim_some]
    exact PMF.map_const _ _
  | none =>
    simp only [f, h, Option.getD_none, Option.elim_none]
    exact PMF.map_id _

private theorem read_complete (t : UC.ProgrammableRO.State Sid V) (i : Sid) (x : X) :
    ((UC.ProgrammableRO.read i x t).eval.bind fun r =>
      (RandomOracle.complete (Response := fun p : Sid × X => V p.2)
        (fun p => Probability.PMF.uniformOfFintype (V p.2))
        (fun p => r.2.cells p.1 p.2)).map (r.1, ·)) =
    (RandomOracle.complete (Response := fun p : Sid × X => V p.2)
      (fun p => Probability.PMF.uniformOfFintype (V p.2))
      (fun p => t.cells p.1 p.2)).map (fun T => (T (i, x), T)) := by
  refine Eq.trans ?_ (RandomOracle.answer_complete (Response := fun p : Sid × X => V p.2)
    (fun p => Probability.PMF.uniformOfFintype (V p.2)) (fun p => t.cells p.1 p.2) (i, x))
  cases h : t.cells i x with
  | some v =>
    simp only [UC.ProgrammableRO.read, RandomOracle.answer, h, ProbComp.eval_pure,
      Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
  | none =>
    simp only [UC.ProgrammableRO.read, RandomOracle.answer, h, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.bind_map,
      Probability.PMF.monad_bind_eq_bind, Function.comp_def]
    congr 1 with v : 1
    have update :
        (fun p : Sid × X =>
          Function.update t.cells i (Function.update (t.cells i) x (some v)) p.1 p.2) =
        Function.update (fun p : Sid × X => t.cells p.1 p.2) (i, x) (some v) := by
      funext ⟨j, y⟩
      by_cases hi : j = i
      · subst j
        by_cases hx : y = x
        · subst y
          simp
        · simp [hx]
      · simp [hi]
    rw [update]

/-- At any address that decodes to a session and key, a basis query gives the
classical programmable oracle's read law. The comparison keeps the whole effective
table alongside the output state. It holds from any fixed partial cache, including an
empty cache, a previous read and an overwritten entry. -/
theorem basis_read (κ : ℕ) (t : UC.ProgrammableRO.State Sid V) (i : Sid) (x : X)
    (u : Fin a → Bool) (decode : addr u = some (i, x)) (z : Fin b → Bool) :
    ((resource n enc addr).init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (Fin (a + b)))
        (ProbOracleComp.simulate (wireMap (Equiv.emptySum Empty (Fin (a + b))).toEmbedding)
          (((resource n enc addr).handle (c, .eval)).run { s with writes := t }))
        (basis (Fin.append u z))).map
        (fun ((_, s'), ρ) => (ρ, s'.lookup))) =
    (Machine.closeEval (((UC.ProgrammableRO.resource n Sid V κ).handle (c, .read i x)).run t)).bind
      fun r => (RandomOracle.complete (Response := fun p : Sid × X => V p.2)
        (fun p => Probability.PMF.uniformOfFintype (V p.2))
        (fun p => r.2.cells p.1 p.2)).map fun T =>
        (basis (Fin.append u (z + enc x r.1)), T) := by
  have h := read_complete t i x
  rw [← init_lookup n enc addr] at h
  have g := congrArg (PMF.map (fun r =>
    (basis (Fin.append u (z + enc x r.1)), r.2))) h.symm
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at g
  refine Eq.trans ?_ (g.trans ?_)
  · rw [← PMF.bind_pure_comp]
    congr 1 with s : 1
    erw [runWith_eval_basis n enc addr c { s with writes := t } u z,
      PMF.pure_map, State.answer_some enc _ decode]
    rfl
  · rw [show Machine.closeEval
          (((UC.ProgrammableRO.resource n Sid V κ).handle (c, .read i x)).run t) =
        (UC.ProgrammableRO.read i x t).eval from Machine.closeEval_sample _]
    rfl

-- The unauthorized attempt cannot undo the first assignment. The next controller
-- batch overwrites it, and its second occurrence is ignored.
private example (s : State Bool (fun _ : Unit => Bool)) :
    let c : Caller (Position Bool 1) := .component ⟨false, none⟩
    let p : Caller (Position Bool 1) := .component ⟨false, some 0⟩
    let t := (s.program c [⟨(), false⟩]).2
    let denied := t.program p [⟨(), true⟩]
    let u := denied.2.program c [⟨(), true⟩, ⟨(), false⟩]
    denied = (false, t) ∧ t.lookup (false, ()) = false ∧
      u.1 = true ∧ u.2.lookup (false, ()) = true ∧ u.2.lookup (true, ()) = s.lookup (true, ()) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO
