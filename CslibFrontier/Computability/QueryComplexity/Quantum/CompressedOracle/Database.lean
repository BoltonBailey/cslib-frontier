/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Register

/-!
# Queries to a database with a separate value type at each address

A query selects one address coherently and applies its compressed operation. The count
`dbSize` measures occupied cells on a database basis state. The predicate `SparseOn`
lifts this count to state vectors, including when the database is encoded on wires.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open TableRegister

open Matrix Finset

open Cslib.Crypto.QROM (uniformSome localDecomp_uniformSome)

open scoped Kronecker InnerProductSpace

section Database

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, DecidableEq (V x)]
  {Dev : Type*}

variable (V) in
/-- The database basis: register `x` holds `none` (the empty symbol `⊥`) or a value `some v`. -/
abbrev Database := (x : X) → Option (V x)

/-- **The bridge to the table register**: an operator `1 ⊗ M` on `Dev × Option (V x)` that does not
touch the device is `Cslib.Quantum.TableRegister.onRegister x M`, for the registers
`W x = Option (V x)` of the database. -/
theorem atRegister_one_kronecker [DecidableEq Dev] (x : X)
    (M : Matrix (Option (V x)) (Option (V x)) ℂ) :
    atRegister x ((1 : Matrix Dev Dev ℂ) ⊗ₖ M) =
      TableRegister.onRegister (W := fun x => Option (V x)) x M := by
  ext i j
  rw [atRegister_apply]
  simp only [TableRegister.onRegister, kroneckerMap_apply, TableRegister.tableOp_apply,
    Function.update_eq_iff, true_and]
  split_ifs <;> simp

/-- **The compressed-oracle query** `O_{XYD}` generalizes Eq. (7) of Don et al.
[DonFehrMajenzSchaffner2022] to
`Ctrl × (Dev × Database V)`. The control `c` is decoded to an address by `addr`. On an address `x`
it applies `(1 ⊗ F) C (1 ⊗ F)` to the output wires and register `x`, with `C c x o` the unitary that
the value `o` of register `x` applies to the output wires; on a control with no address it applies
`C₀ c` to the output wires alone. -/
@[expose]
noncomputable def query [∀ x, Fintype (V x)] [Fintype Dev] [DecidableEq Dev] {Ctrl : Type*}
    [DecidableEq Ctrl]
    (addr : Ctrl → Option X) (C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ)
    (C₀ : Ctrl → Matrix Dev Dev ℂ) :
    Matrix (Ctrl × (Dev × Database V)) (Ctrl × (Dev × Database V)) ℂ :=
  controlled fun c => match addr c with
    | some x => atRegister x (compressedQuery (V x) (C c x))
    | none => C₀ c ⊗ₖ (1 : Matrix (Database V) (Database V) ℂ)

/-- The database component of a controlled query basis state, in either the abstract or wire
representation. -/
abbrev queryDatabase {Ctrl Dev Db : Type*} (b : Ctrl × (Dev × Db)) : Db :=
  let (_, _, database) := b
  database

/-- The device component of a controlled query basis state, beside its control and database. -/
abbrev queryDevice {Ctrl Dev Db : Type*} (b : Ctrl × (Dev × Db)) : Dev :=
  let (_, device, _) := b
  device

end Database

section Init

variable {X : Type*} [Fintype X] [DecidableEq X] (V : X → Type*) [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)]

/-- The empty database `|⊥ … ⊥⟩`. -/
@[expose]
noncomputable def initDB : EuclideanSpace ℂ (Database V) :=
  EuclideanSpace.single (fun _ => none) 1

/-- The uniform superposition of the `V`-valued tables, embedded by `some`:
`∏ x, |plus⟩` with `|plus⟩ = |V x|^{-1/2} ∑ v, |some v⟩`. -/
@[expose]
noncomputable def uniformTable : EuclideanSpace ℂ (Database V) :=
  WithLp.toLp 2 fun b => ∏ x, (uniformSome (V x)).ofLp (b x)

/-- `F^{⊗X}`: the unitary `F` on every register. -/
@[expose]
noncomputable def FAll : Matrix (Database V) (Database V) ℂ :=
  Matrix.of fun b b' => ∏ x, F (V x) (b x) (b' x)

/-- `F^{⊗X}` maps the uniform superposition of tables to the empty database. This links the
compressed oracle to the purified oracle, whose table register starts uniform. -/
theorem FAll_uniformTable [∀ x, Nonempty (V x)] :
    (FAll V).toEuclideanLin (uniformTable V) = initDB V := by
  have hx (x : X) (o : Option (V x)) :
      ∑ o', F (V x) o o' * (uniformSome (V x)).ofLp o' = (ket (none : Option (V x))).ofLp o := by
    have hx := (F_toEuclideanLin (uniformSome (V x))).trans (localDecomp_uniformSome (V x))
    have h := congrArg (fun v => v.ofLp o) hx
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct] using h
  ext b
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, FAll, uniformTable,
    Matrix.of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x o' => F (V x) (b x) o' * (uniformSome (V x)).ofLp o')]
  simp only [hx, ket, initDB, PiLp.single_apply]
  rw [Fintype.prod_boole]
  exact if_congr funext_iff.symm rfl rfl

end Init

end Cslib.Quantum.CompressedOracle

namespace Cslib.Quantum.CompressedOracle

open TableRegister

open Matrix Finset

open scoped Kronecker InnerProductSpace

section Sparse

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {Dev : Type*} [Fintype Dev] [DecidableEq Dev]
  {Ctrl : Type*} [Fintype Ctrl] [DecidableEq Ctrl]

/-- The number of non-empty registers of a database. -/
@[expose]
def dbSize (D : Database V) : ℕ :=
  (univ.filter fun x => D x ≠ none).card

omit [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] in
/-- Two databases that agree off the register `x` differ by at most one non-empty register. -/
theorem dbSize_le_of_eq_off {x : X} {D D' : Database V} (h : ∀ y, y ≠ x → D y = D' y) :
    dbSize D ≤ dbSize D' + 1 := by
  classical
  unfold dbSize
  refine (card_le_card (t := insert x (univ.filter fun y => D' y ≠ none)) ?_).trans
    (card_insert_le _ _)
  intro y hy
  rw [mem_insert, mem_filter]
  by_cases hyx : y = x
  · exact Or.inl hyx
  · exact Or.inr ⟨mem_univ _, h y hyx ▸ (mem_filter.mp hy).2⟩

omit [Fintype Ctrl] in
/-- Along a nonzero entry of the query, the database gains at most one non-empty register. -/
theorem dbSize_le_of_query_apply_ne_zero {addr : Ctrl → Option X}
    {C : (c : Ctrl) → (x : X) → Option (V x) → Matrix Dev Dev ℂ} {C₀ : Ctrl → Matrix Dev Dev ℂ}
    {b b' : Ctrl × (Dev × Database V)} (h : query addr C C₀ b b' ≠ 0) :
    dbSize (queryDatabase b) ≤ dbSize (queryDatabase b') + 1 := by
  obtain ⟨c, i⟩ := b
  obtain ⟨c', j⟩ := b'
  rw [query, controlled_apply] at h
  dsimp only [queryDatabase] at h ⊢
  split_ifs at h with hc
  · subst hc
    cases hx : addr c with
    | some x =>
      simp only [hx] at h
      rw [atRegister_apply] at h
      split_ifs at h with hag
      · exact dbSize_le_of_eq_off hag
      · exact absurd rfl h
    | none =>
      simp only [hx] at h
      rw [kronecker_apply] at h
      have hij : i.2 = j.2 := by
        by_contra hne
        rw [Matrix.one_apply_ne hne, mul_zero] at h
        exact h rfl
      rw [hij]
      exact Nat.le_succ _
  · exact absurd rfl h

end Sparse

section Support

variable {X : Type*} [Fintype X] {V : X → Type*} {ι : Type*} [Fintype ι]

/-- A vector is supported on databases with at most `k` occupied cells. The map `db`
extracts the database from a basis index, which may also contain device or reference wires. -/
@[expose]
def SparseOn (db : ι → Database V) (k : ℕ) (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ i, k < dbSize (db i) → ψ.ofLp i = 0

/-- An entrywise bound on the number of new cells gives the same bound on vectors.
No norm or unitarity assumption is needed, so the result applies to each outcome separately. -/
theorem SparseOn.toEuclideanLin [DecidableEq ι] {db : ι → Database V} {A : Matrix ι ι ℂ} {k m : ℕ}
    {ψ : EuclideanSpace ℂ ι} (hψ : SparseOn db k ψ)
    (hA : ∀ i j, A i j ≠ 0 → dbSize (db i) ≤ dbSize (db j) + m) :
    SparseOn db (k + m) (A.toEuclideanLin ψ) := by
  intro i hi
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun h => ?_)
  exact hψ j (Nat.lt_of_add_lt_add_right (hi.trans_le (hA i j h)))

end Support

end Cslib.Quantum.CompressedOracle
