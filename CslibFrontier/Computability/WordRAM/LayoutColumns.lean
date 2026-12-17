/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutGrowth

/-!
# Register banks over a subsemiring of layout words

A register bank of a fixed program assigns to each input `x` the contents `f x i` of its
registers `i`. A layout calculation shows that every register is built from known words by
addition, multiplication and fixed vector assembly. The statements here hold for an arbitrary
subsemiring `A` of natural-valued functions, like `scalars`, `polynomial` and `Dimension` in
`CslibFrontier.Computability.WordRAM.LayoutGrowth`. At `scalars env` they say that fixed native
expressions compute the bank.

## Main definitions

* `Word`: a layout word belongs to the chosen subsemiring.
* `Columns`: every register of a bank belongs to the chosen subsemiring.

## Main results

* `Columns.cons`, `Columns.snoc`, `Columns.append` and `Columns.update`: fixed vector assembly
  keeps every register in the subsemiring.

The `Bank` lemmas restate these at `scalars env` with `Scalar` and `Bank` heads, so that callers
with `Bank` goals need not write `(A := scalars env)`.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

variable {α ι : Type*} {A : Subsemiring (α → ℕ)}

/-- A layout word belongs to the chosen arithmetic. Bank statements use this name for
membership. -/
abbrev Word (A : Subsemiring (α → ℕ)) (f : α → ℕ) : Prop := f ∈ A

/-- Every register of the bank belongs to the same arithmetic. -/
@[expose] def Columns (A : Subsemiring (α → ℕ)) (f : α → ι → ℕ) : Prop :=
  ∀ i, Word A (fun x => f x i)

namespace Word

/-- A constant word belongs to every arithmetic. -/
theorem literal (v : ℕ) : Word A (fun _ => v) := by
  simpa only [Pi.natCast_def, Nat.cast_id] using natCast_mem A v

/-- The pointwise sum of two words is a word. -/
theorem add {f g : α → ℕ} (hf : Word A f) (hg : Word A g) :
    Word A (fun x => f x + g x) := A.add_mem hf hg

/-- The pointwise product of two words is a word. -/
theorem mul {f g : α → ℕ} (hf : Word A f) (hg : Word A g) :
    Word A (fun x => f x * g x) := A.mul_mem hf hg

end Word

/-- A constant number of index bits is a dimension of every arithmetic. -/
theorem Dimension.literal (v : ℕ) : Dimension A (fun _ => v) :=
  ⟨Word.literal _, Word.literal _⟩

namespace Columns

/-- A bank that does not depend on the input has its registers in every arithmetic. -/
theorem constant (f : ι → ℕ) : Columns A (fun _ => f) := fun i => Word.literal (f i)

/-- Prepending a word to a bank keeps its registers in the arithmetic. -/
theorem cons {r : ℕ} {f : α → ℕ} {g : α → Fin r → ℕ} (hf : Word A f) (hg : Columns A g) :
    Columns A (fun x => Matrix.vecCons (f x) (g x)) :=
  Fin.cases hf (fun i => hg i)

/-- Appending a word to a bank keeps its registers in the arithmetic. -/
theorem snoc {r : ℕ} {f : α → Fin r → ℕ} {g : α → ℕ} (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Fin.snoc (f x) (g x)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf j

/-- Concatenating two banks keeps their registers in the arithmetic. -/
theorem append {a b : ℕ} {f : α → Fin a → ℕ} {g : α → Fin b → ℕ}
    (hf : Columns A f) (hg : Columns A g) : Columns A (fun x => Fin.append (f x) (g x)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

/-- Overwriting one fixed register by a word keeps the bank in the arithmetic. -/
theorem update [DecidableEq ι] {f : α → ι → ℕ} {g : α → ℕ} (i : ι)
    (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Function.update (f x) i (g x)) := by
  intro j
  by_cases same : j = i
  · subst j
    simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne same] using hf j

end Columns

namespace Bank

variable {n : ℕ} {env : α → Fin n → ℕ}

/-- A bank that does not depend on the input is represented by literals. -/
theorem constant (f : ι → ℕ) : Bank env (fun _ => f) :=
  Columns.constant (A := scalars env) f

/-- Prepending a represented scalar to a represented bank. -/
theorem cons {r : ℕ} {f : α → ℕ} {g : α → Fin r → ℕ} (hf : Scalar env f) (hg : Bank env g) :
    Bank env (fun x => Matrix.vecCons (f x) (g x)) :=
  Columns.cons (A := scalars env) hf hg

/-- Appending a represented scalar to a represented bank. -/
theorem snoc {r : ℕ} {f : α → Fin r → ℕ} {g : α → ℕ} (hf : Bank env f) (hg : Scalar env g) :
    Bank env (fun x => Fin.snoc (f x) (g x)) :=
  Columns.snoc (A := scalars env) hf hg

/-- Concatenating two represented banks. -/
theorem append {a b : ℕ} {f : α → Fin a → ℕ} {g : α → Fin b → ℕ}
    (hf : Bank env f) (hg : Bank env g) : Bank env (fun x => Fin.append (f x) (g x)) :=
  Columns.append (A := scalars env) hf hg

/-- Overwriting one fixed register of a represented bank by a represented scalar. -/
theorem update [DecidableEq ι] {f : α → ι → ℕ} {g : α → ℕ} (i : ι)
    (hf : Bank env f) (hg : Scalar env g) :
    Bank env (fun x => Function.update (f x) i (g x)) :=
  Columns.update (A := scalars env) i hf hg

end Bank

end Cslib.WordRAM.LayoutExpression
