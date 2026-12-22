/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.AdaptivePair
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.LocalQuery
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Normalize
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.NormalizeCalls
import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.MeasurementOrder
import CslibFrontierTests.Crypto.UCPPT
import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# Oracle programs with intermediate measurements

These regressions exercise the public quantum-machine semantics on concrete programs. They
check the probabilities of Hadamard readout and feed-forward correction, the different output
bits of marked and reference queries, and a four-bit oracle whose refresh operation erases
the hidden change. The interactive bound for the last pair is at most one half for every event.
Other examples check a client that branches on a truncated reply and a tester with
three native calls but no word queries. The adaptive pair example reads two cells of a
four-cell table and bounds the probability of selecting an all-zero row by 9/32.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCQuantumPureState

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Matrix
open scoped Kronecker ENNReal

/-! ### One wire -/

/-- A call followed by a continuation is a node of the program tree. Rewriting with this puts a
program written in `do` notation in the form that the equations of `History` apply to. -/
theorem query_bind_eq_liftBind {Query : Type} {spec : Query → Type}
    {β : Type} (q : Query) (cont : spec q → ProbOracleComp spec β) :
    ProbOracleComp.query q >>= cont =
      (PFunctor.FreeM.liftBind (Sum.inr q) cont : ProbOracleComp spec β) :=
  rfl

/-- A call alone is a node of the program tree whose continuation returns the reply. -/
theorem query_eq_liftBind {Query : Type} {spec : Query → Type}
    (q : Query) :
    ProbOracleComp.query (spec := spec) q =
      (PFunctor.FreeM.liftBind (Sum.inr q) PFunctor.FreeM.pure : ProbOracleComp spec (spec q)) :=
  rfl

/-- The size of the register of one wire. -/
abbrev N1 : ℕ := Wires.card (Fin 1)

/-- The basis index of the register of one wire with the bit `z`. -/
abbrev e (z : Bool) : Fin N1 → Bool := fun _ => z

/-- The outcome `z` of a one-wire measurement. -/
abbrev bit (z : Bool) : Fin 1 → Bool := fun _ => z

/-- The one wire of the program. -/
abbrev wire : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

theorem eq_bit (x : Fin 1 → Bool) : x = bit (x 0) :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem bit_ne : bit false ≠ bit true := fun h => by simpa using congrFun h 0

theorem e_ne : e false ≠ e true := fun h => by simpa using congrFun h ⟨0, Nat.one_pos⟩

/-- Every wire of the register lies in the range of an embedding of one wire. -/
theorem mem_range (A : Fin 1 ↪ Fin N1) (j : Fin N1) : ∃ i, A i = j := by
  refine ⟨0, Fin.ext ?_⟩
  have h₁ : (A 0).val < 1 := (A 0).isLt
  have h₂ : j.val < 1 := j.isLt
  omega

theorem eq_e (A : Fin 1 ↪ Fin N1) (y : Fin N1 → Bool) : y = e (y (A 0)) := by
  funext j
  obtain ⟨i, rfl⟩ := mem_range A j
  rw [Subsingleton.elim i 0]

/-! ### Gates and projectors on basis vectors -/

/-- `1/√2`. -/
noncomputable abbrev c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem norm_sq_c_smul_ket (z : Fin N1 → Bool) : ‖c • ket z‖ ^ 2 = 2⁻¹ := by
  rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt (by norm_num)]

theorem toEuclideanLin_mul {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- On the trivial reference, a matrix on the register acts on a basis vector of the register. -/
theorem norm_kronecker_one_ket (K : Matrix (Fin N1 → Bool) (Fin N1 → Bool) ℂ)
    (z : Fin N1 → Bool) :
    ‖(K ⊗ₖ (1 : Matrix Unit Unit ℂ)).toEuclideanLin (ket (z, ()))‖ =
      ‖K.toEuclideanLin (ket z)‖ := by
  rw [← prodState_ket, kronecker_one_toEuclideanLin_prodState, norm_prodState, norm_ket, mul_one]

/-- A Hadamard on `|0⟩` gives `(|0⟩ + |1⟩)/√2`. -/
theorem hadamard_ket (A : Fin 1 ↪ Fin N1) :
    (place A Gate.hadamard : Matrix _ _ ℂ).toEuclideanLin (ket (e false)) =
      c • (ket (e false) + ket (e true)) := by
  ext y
  rw [show ((place A Gate.hadamard : Matrix _ _ ℂ).toEuclideanLin (ket (e false))).ofLp y =
      (place A Gate.hadamard : Matrix _ _ ℂ) y (e false) from
    PlacedGate.eval_ket_apply ⟨1, Gate.hadamard, A⟩ (e false) y, place_apply,
    ite_eq_left_of_eq_true _ _ (eq_true fun j hj => absurd (mem_range A j) hj), Gate.hadamard_apply]
  simp only [Function.comp_apply, Bool.and_false, Bool.false_eq_true, ite_false, one_mul,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul]
  rw [eq_e A y]
  cases y (A 0) <;> simp [e_ne, e_ne.symm]

/-- A projector onto the outcome `x` keeps a basis vector that reads `x`, and kills the others. -/
theorem outcomeProjection_ket (A : Fin 1 ↪ Fin N1) (x : Fin 1 → Bool) (z : Bool) :
    (outcomeProjection (fun y => y ∘ A) x).toEuclideanLin (ket (e z)) =
      if bit z = x then ket (e z) else 0 := by
  rw [outcomeProjection_toEuclideanLin]
  ext y
  simp only [projOutcomes_apply, ket_apply]
  by_cases hy : y = e z
  · subst hy
    have hz : e z ∘ A = bit z := rfl
    rw [hz]
    split_ifs <;> simp_all
  · split_ifs <;> simp [hy]

/-- Projecting `|0⟩ + |1⟩` onto the outcome `x` leaves `|x⟩`. -/
theorem ite_add_ite (x : Fin 1 → Bool) :
    ((if bit false = x then ket (e false) else 0) + if bit true = x then ket (e true) else 0) =
      ket (e (x 0)) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = bit z := ⟨_, eq_bit x⟩
  cases z <;> simp [bit_ne, bit_ne.symm]

/-- Apply NOT when the first readout is true. -/
noncomputable abbrev setGate (a : Bool) : Gate 1 := if a then Gate.not else 1

/-- The conditional correction adds the readout bit to the basis bit. -/
theorem setGate_ket (A : Fin 1 ↪ Fin N1) (a z : Bool) :
    (place A (setGate a) : Matrix _ _ ℂ).toEuclideanLin (ket (e z)) = ket (e (z ^^ a)) := by
  cases a with
  | false => simp [setGate]
  | true =>
    change (PlacedGate.mk 1 (Gate.ofPerm _) A).eval (ket (e z)) = _
    rw [PlacedGate.eval_ofPerm_ket]
    congr 1
    funext j
    obtain ⟨i, rfl⟩ := mem_range A j
    rw [splitEquiv_symm_apply_wire]
    cases z <;> rfl

/-! ### A Hadamard, then a measurement -/

/-- A Hadamard on the wire, then a measurement of it. -/
noncomputable def hadamardMeasure : ProbOracleComp (ClosedPorts (Fin 1)) (Fin 1 → Bool) := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1))
    (.inl ⟨1, wire, .unitary Gate.hadamard⟩)
  ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)

/-- **A Hadamard, then a measurement, from `|0⟩`**: through the path form, each outcome has
probability `1/2`. -/
example (b : Fin 1 → Bool) :
    (ProbOracleComp.runWith (closedHandler (Fin 1)) hadamardMeasure (basis (e false))).map
      Prod.fst b = 2⁻¹ := by
  simp only [hadamardMeasure, query_bind_eq_liftBind]
  simp only [query_eq_liftBind]
  rw [basis_eq_pureDeviceState, map_fst_runWith_closedHandler_pure_apply]
  simp only [History.sum_unitary, History.sum_measure, History.sum_pure, History.output_unitary,
    History.output_measure, History.output_pure, History.weight_unitary, History.weight_measure,
    History.weight_pure, History.kraus_unitary, History.kraus_measure, History.kraus_pure,
    one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_kronecker_one_ket, toEuclideanLin_mul, hadamard_ket, map_smul, map_add,
    outcomeProjection_ket, outcomeProjection_ket, ite_add_ite, norm_sq_c_smul_ket,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-! ### A second gate that depends on the first outcome -/

/-- A Hadamard, a measurement with outcome `x`, the gate `setGate x`, and a second measurement. The
gate resets the wire to `0` whatever `x` was. -/
noncomputable def correct : ProbOracleComp (ClosedPorts (Fin 1)) (Fin 1 → Bool) := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1))
    (.inl ⟨1, wire, .unitary Gate.hadamard⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1))
    (.inl ⟨1, wire, .unitary (setGate (x 0))⟩)
  ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)

/-- Along the history with outcomes `x` then `y`, the path vector is `[y = 0]/√2 |0⟩`. -/
theorem correct_path (A : Fin 1 ↪ Fin N1) (x y : Fin 1 → Bool) :
    ‖((outcomeProjection (fun z => z ∘ A) y * (place A (setGate (x 0)) : Matrix _ _ ℂ) *
        outcomeProjection (fun z => z ∘ A) x * (place A Gate.hadamard : Matrix _ _ ℂ)) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)).toEuclideanLin (ket (e false, ()))‖ ^ 2 =
      if bit false = y then 2⁻¹ else 0 := by
  rw [norm_kronecker_one_ket, toEuclideanLin_mul, hadamard_ket, toEuclideanLin_mul, map_smul,
    map_add, outcomeProjection_ket, outcomeProjection_ket, ite_add_ite, map_smul,
    toEuclideanLin_mul, setGate_ket, Bool.xor_self, outcomeProjection_ket]
  split_ifs
  · exact norm_sq_c_smul_ket _
  · simp

/-- **A measurement-dependent gate, from `|0⟩`**: through the path form, the second measurement
reads `0` with certainty. -/
example : (ProbOracleComp.runWith (closedHandler (Fin 1)) correct
    (basis (e false))).map Prod.fst = PMF.pure (bit false) := by
  ext b
  simp only [correct, query_bind_eq_liftBind]
  simp only [query_eq_liftBind]
  rw [basis_eq_pureDeviceState, map_fst_runWith_closedHandler_pure_apply]
  simp only [History.sum_unitary, History.sum_measure, History.sum_pure, History.output_unitary,
    History.output_measure, History.output_pure, History.weight_unitary, History.weight_measure,
    History.weight_pure, History.kraus_unitary, History.kraus_measure, History.kraus_pure,
    one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, correct_path, PMF.pure_apply]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  by_cases hb : b = bit false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb.symm), ite_eq_left_of_eq_true _ _ (eq_true hb),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      pow_one, nsmul_eq_mul, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hb)),
      ite_eq_right_of_eq_false _ _ (eq_false hb), ENNReal.ofReal_zero, smul_zero]

end CslibFrontierTests.Crypto.UCQuantumPureState

namespace CslibFrontierTests.Crypto.MeasurementOrder

open Cslib Cslib.Quantum Matrix CslibFrontierTests.Crypto.UCQuantumPureState
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref] {k : ℕ}
  (w : Fin k ↪ V) (U : Gate k)

-- With probability 6400/2563201 measure the selected wires. Otherwise do nothing.
private noncomputable def probe (Ref : Type) [DecidableEq Ref] (w : Fin k ↪ V) :
    Option (Fin k → Bool) → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ
  | none => (1599 / 1601 : ℂ) • 1
  | some x => (80 / 1601 : ℂ) • placedOutcome Ref w x

private theorem complete (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ x, ‖(probe Ref w x).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Fintype.sum_option]
  simp [probe, norm_smul, mul_pow, ← Finset.mul_sum, sum_norm_sq_placedOutcome]
  ring

private theorem charge : SumSqBound (fun x => placedGate Ref w U * probe Ref w x -
    probe Ref w x * placedGate Ref w U) (160 / 1601) := by
  intro v
  let G := (placedGate Ref w U).toEuclideanLin
  let P := fun x => (placedOutcome Ref w x).toEuclideanLin
  have h (x : Fin k → Bool) : ‖G (P x v) - P x (G v)‖ ^ 2 ≤
      2 * (‖P x v‖ ^ 2 + ‖P x (G v)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [show ‖G (P x v)‖ = ‖P x v‖ from norm_placedGate w U _]
    nlinarith [sq_nonneg (‖P x v‖ - ‖P x (G v)‖)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, P, G, sum_norm_sq_placedOutcome,
    norm_placedGate] at hs
  rw [Fintype.sum_option]
  simp [probe, ← smul_sub, norm_smul, mul_pow, ← Finset.mul_sum]
  linarith

-- Compare probing before and after the Hadamard and its final readout.
example (ψ : EuclideanSpace ℂ (ClosedDev (Fin 1) Unit)) (hψ : ‖ψ‖ = 1)
    (f : (Fin 1 → Bool) → Option (Fin 1 → Bool) → ℝ)
    (h₀ : ∀ a b, 0 ≤ f a b) (h₁ : ∀ a b, f a b ≤ 1) :
    |massFirst (probe Unit wire) hadamardMeasure ψ f -
      massLast (probe Unit wire) hadamardMeasure ψ f| ≤ 160 / 1601 := by
  have hY : AlmostCommuting (probe Unit wire) (160 / 1601) 1 hadamardMeasure := by
    unfold hadamardMeasure
    refine AlmostCommuting.bind (q := 1) (r := 0) ?_ (fun _ => ?_)
    · rw [query_eq_liftBind]
      exact .costly wire Gate.hadamard (charge wire Gate.hadamard) _ (.pure _)
    rw [query_eq_liftBind]
    refine .measure wire ?_ _ fun x => .pure x
    intro x r
    change placedOutcome Unit wire x * probe Unit wire r =
      probe Unit wire r * placedOutcome Unit wire x
    cases r with
    | none => simp [probe]
    | some y =>
      simp only [probe, placedOutcome, ← outcomeProjection_comp_fst]
      simp [outcomeProjection_eq_diagonal, diagonal_mul_diagonal, mul_comm]
  simpa [hψ] using hY.abs_massFirst_sub_massLast_le (complete wire) (by norm_num) f h₀ h₁ ψ

end CslibFrontierTests.Crypto.MeasurementOrder

namespace CslibFrontierTests.Crypto.UCQuantumQueryHybrid

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Matrix
open scoped Kronecker ENNReal

/-- The one wire of the programs. -/
abbrev wire : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- The query gate of side A: a bit flip for `n = true`, the identity for `n = false`. -/
noncomputable def queryGate (n : Bool) : Gate 1 := if n then Gate.not else 1

/-- Side A: the query `queryGate n`, a measurement of the wire, and the measured bit. -/
noncomputable def progA (n : Bool) : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1))
    (.inl ⟨1, wire, .unitary (queryGate n)⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- Side B: the same program with the identity as its query, for every `n`. -/
noncomputable def progB (_n : Bool) : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .unitary 1⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- On the zero basis input the changed gate is detected with certainty at the marked nonce. -/
example :
    ((ProbOracleComp.runWith (closedHandler (Fin 1)) (progA true)
      (basis fun _ => false)).map Prod.fst) = PMF.pure true := by
  let w := wire.trans (Wires.equiv (W := Fin 1)).toEmbedding
  have h : (basis (fun _ : Fin 1 => false)).evolve (place w Gate.not) = basis (fun _ => true) := by
    unfold Gate.not Gate.ofInvolutive
    apply evolve_basis_ofPerm
    · intro i
      rfl
    · intro j hj
      exact (hj ⟨j, rfl⟩).elim
  simp only [progA, queryGate, ite_true, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, closedHandler_unitary,
    PMF.pure_bind, closedHandler_measure]
  erw [h, measure_basis]
  simp

/-- The reference query on the same input leaves the measured bit zero. -/
example :
    ((ProbOracleComp.runWith (closedHandler (Fin 1)) (progB true)
      (basis fun _ => false)).map Prod.fst) = PMF.pure false := by
  have h : (basis (fun _ : Fin 1 => false)).evolve 1 = basis (fun _ => false) := by
    apply DeviceState.ext
    · simp [DeviceState.evolve_density]
    · rfl
  simp only [progB, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, map_one, PMF.pure_bind,
    closedHandler_measure]
  erw [h, measure_basis]
  simp

end CslibFrontierTests.Crypto.UCQuantumQueryHybrid

namespace CslibFrontierTests.Crypto.UCQuantumQueryCoupling

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

/-- A four-bit-address table. -/
abbrev Table : Type := (Fin 4 → Bool) → Fin 1 → Bool

/-- The wires lent by each port: five for the coherent query, none for the refresh. -/
abbrev lend : Bool → Type
  | true => Fin 5
  | false => Empty

/-- The oracle's state: the table and the refresh flag. -/
abbrev OState : Type := Table × Bool

/-- The zero table. -/
def zeroTable : Table := fun _ _ => false

/-- Side A's table: the zero table changed at the point `n`. -/
def tableA (n : Fin 4 → Bool) : Table := Function.update zeroTable n fun _ => true

/-- The oracle: the coherent port applies the XOR gate of the table to the five lent wires; the
refresh port overwrites the table and sets the flag. -/
noncomputable def oracle :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit where
  State := OState
  init := pure (zeroTable, false)
  handle
    | true => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin 5))
          (.inl ⟨4 + 1, Function.Embedding.inr, .unitary (xorGate s.1)⟩)
        return ((), s)
    | false => fun _ => pure ((), (zeroTable, true))

/-- Side A starts from the changed table. -/
def sA (n : Fin 4 → Bool) : oracle.State := (tableA n, false)

/-- Side B starts from the zero table, for every `n`. -/
def sB (_n : Fin 4 → Bool) : oracle.State := (zeroTable, false)

/-- The untriggered phase: the states are the initial ones. -/
def R (a b : (Fin 4 → Bool) → oracle.State) : Prop := a = sA ∧ b = sB

/-- A coherent query costs one query; a refresh costs none. -/
def cost (q : Bool) : ℕ := if q then 1 else 0

/-- **The energy of the table changes**: they lie on the disjoint points `point n`. -/
theorem energy :
    SumSqBound (fun n => (xorGate (tableA n) : Matrix (Fin (4 + 1) → Bool) (Fin (4 + 1) → Bool) ℂ) -
      (xorGate zeroTable : Matrix (Fin (4 + 1) → Bool) (Fin (4 + 1) → Bool) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le zeroTable tableA (fun n => {n})
    (fun _ _ hnm => Set.disjoint_singleton.mpr fun h => hnm h)
    (fun _ _ hx => Function.update_of_ne hx _ _)

/-- **The handlers are coupled**: a coherent query is one coupled query after which the states are
unchanged, and a refresh makes the states equal. -/
theorem handlerCoupled : oracle.HandlerCoupled 2 R cost := by
  rintro (_ | _) a b ⟨rfl, rfl⟩
  · exact .done (fun _ => rfl) (HandlerCoupled.post_refl _)
  · exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (tableA n)) (xorGate zeroTable)
      (fun n _ => pure ((), sA n)) (fun n _ => pure ((), sB n)) energy
      (.ret (fun n => ((), sA n)) (fun n => ((), sB n))
        (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩))

/-- The response wire of the program's register. -/
def responseWire : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The program: one coherent query on its five wires, then a measurement of the response wire. -/
noncomputable def adversary : ProbOracleComp (QPorts (Fin 5) lend fun _ => Unit) Bool := do
  let _ ← ProbOracleComp.query (spec := QPorts (Fin 5) lend fun _ => Unit)
    (.inr ⟨true, Function.Embedding.refl _⟩)
  let x ← ProbOracleComp.query (spec := QPorts (Fin 5) lend fun _ => Unit)
    (.inl ⟨1, responseWire, .measure⟩)
  return x 0

/-- The program makes one coherent query. -/
theorem adversary_cost : OracleComp.IsCostBounded (portCost cost) adversary 1 :=
  (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 5) lend fun _ => Unit))
      (Sum.inr (Sum.inr ⟨true, Function.Embedding.refl _⟩))).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 5) lend fun _ => Unit))
      (Sum.inr (Sum.inl ⟨1, responseWire, .measure⟩))).bind fun (x : Fin 1 → Bool) =>
        .pure (x 0) 0

/-- **Two worlds that draw the nonce uniformly**: from every state of the program's wires, the
probabilities of every event are within `1/2`. -/
example {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card (Fin 5)) Ref Unit) (S : Set Bool) :
    |((({ oracle with init := sA <$> ProbComp.uniform (Fin 4 → Bool) } :
        QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit).run
        adversary ρ).toOuterMeasure S).toReal -
      ((({ oracle with init := sB <$> ProbComp.uniform (Fin 4 → Bool) } :
        QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit).run
        adversary ρ).toOuterMeasure S).toReal| ≤ 1 / 2 := by
  have h := QMachine.abs_sub_run_withInit_le handlerCoupled (by norm_num) adversary adversary_cost
    (PMF.pure ()) (fun _ => sA) (fun _ => sB) (fun _ => ⟨rfl, rfl⟩)
    (sA <$> ProbComp.uniform (Fin 4 → Bool))
    (sB <$> ProbComp.uniform (Fin 4 → Bool))
    (by rw [PMF.pure_bind, ProbComp.eval_map, ProbComp.eval_uniform])
    (by rw [PMF.pure_bind, ProbComp.eval_map, ProbComp.eval_uniform]) ρ S
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  simpa only [hcard, Nat.cast_ofNat, Nat.cast_one, hsqrt, one_mul,
    show (2 : ℝ) / 4 = 1 / 2 by norm_num] using h

end CslibFrontierTests.Crypto.UCQuantumQueryCoupling

/-! ### A reply cap can change how many calls a program makes

A client issues a second request precisely when the first response is nonempty. With a
zero-bit cap, the word implementation and the normalized client make only one call.
The original typed client can make two, so the reply-fit hypothesis matters.
-/

namespace CslibFrontierTests.Crypto.UCQuantumReplyCap

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CslibFrontierTests.Crypto.UCPPT

noncomputable section

private abbrev port := WordInterface.net msgPort
private abbrev L := fun _ : List Bool => Fin 0
private abbrev ports := QPorts (Fin 0) L (netSpec (List Bool) (List Bool))

private def ask : ProbOracleComp ports (List Bool) :=
  ProbOracleComp.query (spec := ports) (.inr ⟨[], Function.Embedding.refl _⟩)

private def client : ProbOracleComp ports (List Bool) := do
  let r ← ask
  if r.isEmpty then pure [] else ask

private theorem one_word_call :
    ProbOracleComp.IsQueryBounded (qLowerWith port (lendCard := fun _ => 0)
      (fun _ => Equiv.refl _) Fin.valEmbedding 0 client) 1 := by
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 1, fun w => ?_⟩
  exact OracleComp.IsCostBounded.pure _ _

example : OracleComp.IsCostBounded (portCost (fun _ => 1)) (normalizeImports port 0 client) 1 :=
  isCostBounded_normalizeImports port (card := fun _ => 0)
    (fun _ => Equiv.refl _) Fin.valEmbedding 0 client one_word_call

example : ¬OracleComp.IsCostBounded (portCost (fun _ => 1)) client 1 := by
  intro h
  have hnext := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 [true]
  have hcost : 1 ≤ 0 := (OracleComp.IsCostBounded.liftBind_iff.mp hnext).1
  exact Nat.not_succ_le_zero 0 hcost

end

end CslibFrontierTests.Crypto.UCQuantumReplyCap

/-! ### A tester with no word queries

The empty measurement and two private draws use three native calls. At word level
they consume no queries. Erasing the measurement and batching the draws gives an
equivalent tester using one native call, even with a reference register.
-/

namespace CslibFrontierTests.Crypto.UCQuantumNativeCalls

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

private abbrev ports := QPorts (Fin 1) (fun _ : Empty => Empty) OracleSpec.empty

private noncomputable def tester : ProbOracleComp ports (Fin 2 × Fin 2) := do
  let _ ← ProbOracleComp.query (spec := ports)
    (.inl ⟨0, Function.Embedding.ofIsEmpty, .measure⟩)
  let a ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b ← ProbOracleComp.sample (ProbComp.unifFin 1)
  return (a, b)

example : ¬OracleComp.IsQueryBounded tester 2 := by
  intro h
  have ha := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 Fin.elim0
  have hb := (OracleComp.IsCostBounded.liftBind_iff.mp ha).2 0
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp hb).1

example :
    ∃ t : ProbOracleComp ports (Fin 2 × Fin 2), OracleComp.IsQueryBounded t 1 ∧
      ∀ (M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
        (fun _ : Empty => Empty) OracleSpec.empty)
        (Ref : Type) [Fintype Ref] [DecidableEq Ref]
        (ρ : DeviceState (Wires.card (Fin 1)) Ref Unit), M.run t ρ = M.run tester ρ := by
  have hz : ProbOracleComp.IsQueryBounded
      (qLowerWith WordInterface.empty (lendCard := fun _ => 0)
        (fun e => e.elim) Fin.valEmbedding 0 tester) 0 := by
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => ?_⟩
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure ..⟩
  have he : OracleComp.QueriesSatisfy IsElementaryReq tester := by
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ => ?_⟩
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ => ?_⟩
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun _ => .pure _⟩
  obtain ⟨t, ht, _, _, h⟩ := exists_bounded_caller WordInterface.empty (card := fun _ => 0)
    (fun e => e.elim) Fin.valEmbedding 0 (fun e => e.elim) tester hz he
  exact ⟨t, ht, h Empty⟩

end CslibFrontierTests.Crypto.UCQuantumNativeCalls

namespace CslibFrontierTests.Crypto.AdaptivePair

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

private abbrev A (_ : Bool × Bool) := Fin 64
private abbrev Program := ProbOracleComp (ClosedPorts (Fin 0)) Bool
private abbrev nextAddr (v : Fin 64) : Bool × Bool := (true, decide (v = 0))

-- No access, a single read, then a read whose address depends on the first reply.
example : TableLocal Unit 0 (fun _ : Table A => (PFunctor.FreeM.pure false : Program)) :=
  .pure false

example : TableLocal Unit 1 (fun T : Table A =>
    (PFunctor.FreeM.pure (decide (T (false, false) = 0)) : Program)) :=
  .read (false, false) (fun v _ => PFunctor.FreeM.pure (decide (v = 0))) fun _ => .pure _

example : pairLoss 0 = 1 ∧ pairLoss 1 = 2 ∧ pairLoss 2 = 18 := by norm_num [pairLoss]

private def adaptive (T : Table A) : Program :=
  PFunctor.FreeM.pure (decide (T (nextAddr (T (false, false))) = 0))

private theorem twoReads : TableLocal Unit 2 adaptive :=
  TableLocal.read (Val := A) (q := 1) (false, false)
    (fun v T => PFunctor.FreeM.pure (decide (T (nextAddr v) = 0)))
    fun v => TableLocal.read (Val := A) (q := 0) (nextAddr v)
      (fun u _ => PFunctor.FreeM.pure (decide (u = 0))) fun _ => .pure _

private noncomputable def input : EuclideanSpace ℂ (ClosedDev (Fin 0) Unit) :=
  EuclideanSpace.single (fun _ => false, ()) 1

private theorem unitInput : ‖input‖ = 1 := by simp [input]

-- The output selects a row. Score one if both entries of that row vanish.
private def score (b : Bool) (T : Table A) : ℝ :=
  if T (b, false) = 0 ∧ T (b, true) = 0 then 1 else 0

example :
    (Fintype.card (Table A) : ℝ)⁻¹ * ∑ T, ∑ b, score b T *
      ((ProbOracleComp.runWith (closedHandler (Fin 0)) (adaptive T)
        (pureDeviceState input unitInput)).map Prod.fst b).toReal ≤ 9 / 32 := by
  refine (twoReads.expect_le_of_pair input unitInput
    (t := fun b => ((b, false), (b, true))) (G := score)
    (Γ := fun z _ T => if T z = 0 then 1 else 0) (β := 1/8)
    (by simp) ?_ ?_ ?_).trans (by norm_num [pairLoss])
  · intro b T
    unfold score
    split <;> norm_num
  · intro z w b hb T
    rcases (Sym2.mk_eq_mk_iff (p := ((b, false), (b, true))) (q := (z, w))).mp hb with h | h
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      unfold score
      split_ifs <;> norm_num
      tauto
  · intro z w _ ξ _ hu
    -- Resampling the uniform cell leaves its slice unchanged.
    rw [← Fintype.card_smul_expect, ← Fintype.expect_expect_update_pi _ z,
      Fintype.card_smul_expect, norm_sq_eq_sum_slice]
    simp only [Fintype.expect_eq_sum_div_card, Function.update_self,
      slice_update_of_uniformAt hu, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
    norm_num [A, div_eq_inv_mul]

-- An XOR query on borrowed wires followed by a classical read. The decoder may
-- disable an address, in which case the response is independent of the table.
example {V : Type} [Wires V] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {a b : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (w : Fin (a + b) ↪ V) (dec : (Fin a → Bool) → Option X)
    (dummy : (Fin a → Bool) → Fin b → Bool) (x : X) :
    let f := fun (T : Table (fun _ : X => Fin b → Bool)) s => match dec s with
      | some j => T j
      | none => dummy s
    TableLocal Ref 2 fun T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + b, w, .unitary (xorGate (f T))⟩))
        (fun _ => PFunctor.FreeM.pure (T x)) := by
  intro f
  refine TableLocal.queryGate w (fun T => xorGate (f T))
    (isLocalKraus_xorGate_decode dec (fun _ v => v) dummy f (fun _ _ => rfl)) ?_
  exact .read x (fun v _ => PFunctor.FreeM.pure v) fun v => .pure v

end CslibFrontierTests.Crypto.AdaptivePair
