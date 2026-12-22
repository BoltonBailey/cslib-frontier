/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec

/-!
# Indexed reads

## Main results

`Expr.eval_readIndexed_at` checks the complete address of a table entry.
`Evaluates.readIndexed` adds three steps to the index computation.
-/

public section

namespace Cslib.PRAM

open WordRAM (BinOp Fits)

/-- A table lookup at the sum of a fixed base and a computed index. -/
@[expose]
def Expr.readIndexed (base : ℕ) (index : Expr) : Expr :=
  .load (.bin .add index (.literal base))

/-- An indexed read returns the word at the computed address in three extra steps. -/
theorem Expr.eval_readIndexed_at {M w : ℕ} {memory : Memory M w} {base : ℕ} {index : Expr}
    {result : LocalResult (Word w)} {address : Fin M} (heval : index.eval memory = some result)
    (eq : address.val = base + result.value.val) (fit : Fits w address.val) :
    (Expr.readIndexed base index).eval memory =
      some ⟨memory address, result.steps + 3, max result.registers 2⟩ := by
  obtain ⟨a, inBounds⟩ := address
  change a = _ at eq
  subst a
  have hBase : Fits w base := fit.of_le (Nat.le_add_right _ _)
  have hSum : Fits w (BinOp.add.eval result.value.val base) := by
    simpa [BinOp.eval, Nat.add_comm] using fit
  have hAddress := Expr.eval_bin_of_eval heval (Expr.eval_literal memory hBase) hSum
  have hInBounds : BinOp.add.eval result.value.val base < M := by
    simpa [BinOp.eval, Nat.add_comm] using inBounds
  simpa [Expr.readIndexed, BinOp.eval, Nat.add_comm result.value.val base, Nat.add_assoc] using
    Expr.eval_load_of_eval (fallback := none) hAddress hInBounds

namespace Evaluates

variable {M w t₁ r₁ a : ℕ} {memory : Memory M w} {first : Expr}

/-- An indexed read adds three steps and needs two registers or the index peak, if larger. -/
theorem readIndexed (evaluated : Evaluates memory first a t₁ r₁)
    {base : ℕ} {addr : Fin M} (address : addr.val = base + a) (fit : Fits w addr.val) :
    Evaluates memory (.readIndexed base first) (memory addr).val (t₁ + 3) (max r₁ 2) := by
  obtain ⟨out, run, rfl, ht, hr⟩ := evaluated
  exact ⟨_, Expr.eval_readIndexed_at run address fit, rfl,
    Nat.add_le_add_right ht 3, max_le_max hr le_rfl⟩

end Evaluates

end Cslib.PRAM
