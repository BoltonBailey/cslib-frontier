/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial

/-!
# Local scalar banks for prepared contractions

A scalar list covers a vertex when each entry of each local table occurs in the list.
Coverage is exactly what is needed to construct a bank. If the list has no repeats,
the bank is unique, so a traversal can choose it without carrying a numbering through
every recursive call. For vertices outside the covered grid the traversal can fall back.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction.ScalarBank

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {eval : PreparedContraction N M place A} {v : W}
  {k : ℕ} {scalar : Fin k → K}

/-- Choose an index for each table entry from the coverage witnesses. -/
noncomputable def ofCovers
    (h : ∀ m a, (eval.mapParameters v m).scalar a ∈ Set.range scalar) :
    eval.ScalarBank v scalar where
  number m a := (h m a).choose
  value_eq m a := (h m a).choose_spec

/-- A bank exists exactly when the list covers all local entries, even with repetitions. -/
theorem nonempty_iff :
    Nonempty (eval.ScalarBank v scalar) ↔
      ∀ m a, (eval.mapParameters v m).scalar a ∈ Set.range scalar := by
  refine ⟨?_, fun h => ⟨ofCovers h⟩⟩
  rintro ⟨b⟩ m a
  exact ⟨_, b.value_eq m a⟩

/-- The scalar values determine the numbering if the list is injective. -/
theorem subsingleton (hinj : Function.Injective scalar) :
    Subsingleton (eval.ScalarBank v scalar) := by
  constructor
  intro a b
  have he : a.number = b.number := by
    funext m i
    exact hinj ((a.value_eq m i).trans (b.value_eq m i).symm)
  cases a
  cases b
  congr

variable {α : Type*}

open Classical in
/-- Use a local bank when one exists and the fallback otherwise. -/
@[expose] noncomputable def withBank (f : eval.ScalarBank v scalar → α) (fallback : α) : α :=
  if h : Nonempty (eval.ScalarBank v scalar) then f (Classical.choice h) else fallback

/-- With an injective list, any supplied bank computes the selected result. -/
theorem withBank_eq (hinj : Function.Injective scalar) (b : eval.ScalarBank v scalar)
    (f : eval.ScalarBank v scalar → α) (fallback : α) :
    withBank f fallback = f b := by
  let : Subsingleton (eval.ScalarBank v scalar) := subsingleton hinj
  rw [withBank, dite_eq_left (show Nonempty _ from ⟨b⟩)]
  exact congrArg f (Subsingleton.elim _ _)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction.ScalarBank
