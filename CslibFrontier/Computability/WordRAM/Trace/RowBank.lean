/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowPacking
public import CslibFrontier.Computability.WordRAM.Trace.RowSignals

/-!
# Parallel comparisons for chronological register rows

Each output bit checks one column against its guessed predecessor.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl

/-- The step at the first tick reads the initial state. Each later tick reads the
preceding guessed row, including when that row fails to decode. -/
@[expose] def guessedSignals {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) →
      (Fin t → Column r → Fin (2 ^ k)) → Fin t → Signals r
  | 0, _, _, _ => Fin.elim0
  | t + 1, xs, start, ys => Fin.cons (step start (xs 0))
    (guessedSignals step t (Fin.tail xs) (readRow (ys 0)) (Fin.tail ys))

private theorem checksPath_all (f : Family) {r k w : ℕ}
    (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    ChecksPath f step t xs cur ys ↔ ∀ j, Checks f k (guessedSignals step t xs cur ys j) (ys j) := by
  induction t generalizing cur with
  | zero => simp [ChecksPath]
  | succ t ih => simp [ChecksPath, guessedSignals, Fin.forall_fin_succ, ih, Fin.tail]

/-- Input blocks of all comparisons in clock order, with one block per status, value and
register column. Later rows read their guessed predecessor. -/
@[expose] def bankInputs {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) (t : ℕ)
    (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    Fin (t * (r + 2)) → Fin 10 → ℕ := fun i =>
  let pair := finProdFinEquiv.symm i
  let c := columnAt pair.2
  let z := guessedSignals step t xs cur ys pair.1
  input z.action z.current z.arithmetic z.fault c (ys pair.1 c).val

/-- Assert every actual output bit of the single parallel adjacency circuit. -/
@[expose] def BankAccepts (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r))
    (ys : Fin t → Column r → Fin (2 ^ k)) : Prop :=
  let c := (f.circuitry r k).replicateScalar (t * (r + 2))
  let v := bankInputs step t xs cur ys
  let bits := BitString.blocksEquiv.symm (fun i => encode k (v i))
  ∀ i, c.eval interpretation bits i = true

/-- The physical gate bank checks exactly the chained row constraints. -/
theorem bankAccepts_iff (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Column r → Fin (2 ^ k)) :
    BankAccepts f step t xs cur ys ↔ ChecksPath f step t xs cur ys := by
  rw [checksPath_all]
  simp only [BankAccepts, Circuit.eval_replicateScalar, directProduct,
    BitString.block_blocksEquiv_symm]
  constructor
  · intro h j c
    obtain ⟨i, rfl⟩ := columnAt_surjective c
    simpa only [bankInputs, Equiv.symm_apply_apply] using h (finProdFinEquiv (j, i))
  · intro h i
    exact h (finProdFinEquiv.symm i).1 (columnAt (finProdFinEquiv.symm i).2)

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency
