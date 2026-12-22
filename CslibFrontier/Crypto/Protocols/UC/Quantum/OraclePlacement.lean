/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.DenseLayout

/-!
# Database wires, scratch space and gate placement

We split a basis string along the borrowed wires and their complement. A gate or
measurement on wires disjoint from the database preserves its occupied cells.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleLayout

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Matrix Finset

open scoped Kronecker

section GateSplit

variable {V : Type} [Wires V] (Ref : Type)

/-- The register of a closed program, split into the `k` wires `w`, the other wires and the
reference, as `place` splits it. -/
@[expose]
noncomputable def gateSplit {k : ℕ} (w : Fin k ↪ V) :
    ClosedDev V Ref ≃ (Fin k → Bool) ×
      (({j // ¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j} → Bool) × Ref) :=
  ((splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)).prodCongr (Equiv.refl Ref)).trans
    (Equiv.prodAssoc _ _ _)

theorem gateSplit_apply {k : ℕ} (w : Fin k ↪ V) (z : ClosedDev V Ref) :
    gateSplit Ref w z = (z.1 ∘ (w.trans (Wires.equiv (W := V)).toEmbedding),
      (fun j => z.1 j.val), z.2) :=
  rfl

/-- **A placed gate is the gate tensored with the identity**, under `gateSplit`. -/
theorem placedGate_eq_submatrix [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    placedGate Ref w U = ((U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ⊗ₖ
      (1 : Matrix (({j // ¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j} → Bool) × Ref)
        _ ℂ)).submatrix (gateSplit Ref w) (gateSplit Ref w) := by
  ext ⟨z, r⟩ ⟨z', r'⟩
  have hp : (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) =
      ((U : Matrix _ _ ℂ) ⊗ₖ 1).submatrix (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding))
        (splitEquiv (w.trans (Wires.equiv (W := V)).toEmbedding)) := rfl
  rw [placedGate, kronecker_apply, hp, submatrix_apply, submatrix_apply, gateSplit_apply,
    gateSplit_apply, kroneckerMap_apply, kroneckerMap_apply, splitEquiv_apply_fst,
    splitEquiv_apply_fst, splitEquiv_apply_snd, splitEquiv_apply_snd]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end GateSplit

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} {n : ℕ} (L : DBLayout V X n) [Fintype X]

/-- The positions of the scratch and the database wires. -/
@[expose]
def sdPos : Fin n ⊕ X × Fin (n + 1) ↪ Fin (Wires.card V) :=
  ⟨Sum.elim L.scrPos L.dbPos, by
    rintro (i | p) (j | p') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, scrPos_apply, dbPos_apply] at h
    · exact congrArg Sum.inl (L.scr.injective ((Wires.equiv (W := V)).injective h))
    · exact absurd ((Wires.equiv (W := V)).injective h).symm (L.db_ne_scr p' i)
    · exact absurd ((Wires.equiv (W := V)).injective h) (L.db_ne_scr p j)
    · exact congrArg Sum.inr (L.db.injective ((Wires.equiv (W := V)).injective h))⟩

/-- The wires off the scratch and the database. -/
abbrev OffSD : Type :=
  {j : Fin (Wires.card V) // ¬∃ s, L.sdPos s = j}

omit [Fintype X] in
/-- Off the scratch wires, two basis states agree iff they agree on the database wires and off the
scratch and the database. -/
theorem agree_off_scr_iff (z z' : Fin (Wires.card V) → Bool) :
    (∀ j, (¬∃ i, (L.scr.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j) ↔
      L.dbWires z = L.dbWires z' ∧ (fun j : L.OffSD => z j.val) = fun j => z' j.val := by
  constructor
  · intro h
    refine ⟨funext fun x => funext fun i => h _ ?_, funext fun j => h _ ?_⟩
    · rintro ⟨k, hk⟩
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at hk
      exact L.db_ne_scr (x, i) k ((Wires.equiv (W := V)).injective hk).symm
    · rintro ⟨k, hk⟩
      exact j.property ⟨Sum.inl k, hk⟩
  · rintro ⟨hdb, hoff⟩ j hj
    by_cases hs : ∃ s, L.sdPos s = j
    · obtain ⟨s, rfl⟩ := hs
      rcases s with k | p
      · exact absurd ⟨k, rfl⟩ hj
      · exact congrFun (congrFun hdb p.1) p.2
    · exact congrFun hoff ⟨j, hs⟩

variable (Ref : Type)

/-- **The splitting of the register for a read**: the scratch and the database wires, then the
other wires with the reference. -/
@[expose]
noncomputable def readSplit :
    ClosedDev V Ref ≃ ((Fin n → Bool) × DenseWires X n) × ((L.OffSD → Bool) × Ref) :=
  let split := (Equiv.piEquivPiSubtypeProd (fun j => ∃ i, L.sdPos i = j) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective L.sdPos L.sdPos.injective).symm
      (Equiv.refl _)) (Equiv.refl _))
  (split.prodCongr (Equiv.refl Ref)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.refl _).prodCongr (Equiv.curry _ _ _))).prodCongr (Equiv.refl _)

theorem readSplit_apply (z : ClosedDev V Ref) :
    L.readSplit Ref z = ((L.scrBits z.1, L.dbWires z.1), ((fun j => z.1 j.val), z.2)) :=
  rfl

omit [Fintype X] in
/-- Outside the read gate's wires, two basis states agree iff they agree on the other registers and
off the scratch and the database. -/
theorem agree_off_readEmb_iff (x : X) (z z' : Fin (Wires.card V) → Bool) :
    (∀ j, (¬∃ i, ((L.readEmb x).trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j) ↔
      (∀ y, y ≠ x → L.dbWires z y = L.dbWires z' y) ∧
        (fun j : L.OffSD => z j.val) = fun j => z' j.val := by
  constructor
  · intro hA
    refine ⟨fun y hy => funext fun i => hA _ ?_, funext fun j => hA _ ?_⟩
    · rintro ⟨k, hk⟩
      induction k using Fin.addCases with
      | left k =>
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_castAdd, dbPos_apply] at hk
        exact L.db_ne_scr (y, i) k ((Wires.equiv (W := V)).injective hk).symm
      | right k =>
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_natAdd, dbPos_apply] at hk
        exact hy (Prod.ext_iff.1 (L.db.injective ((Wires.equiv (W := V)).injective hk))).1.symm
    · rintro ⟨k, hk⟩
      refine j.property ?_
      induction k using Fin.addCases with
      | left k =>
        refine ⟨Sum.inl k, ?_⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_castAdd] at hk
        exact hk
      | right k =>
        refine ⟨Sum.inr (x, k), ?_⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
          appendEmb_natAdd] at hk
        exact hk
  · rintro ⟨hdb, hoff⟩ j hj
    by_cases hs : ∃ s, L.sdPos s = j
    · obtain ⟨s, rfl⟩ := hs
      rcases s with k | ⟨y, i⟩
      · exact absurd ⟨Fin.castAdd (n + 1) k, by
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
            appendEmb_castAdd]
          rfl⟩ hj
      · by_cases hy : y = x
        · subst hy
          exact absurd ⟨Fin.natAdd n i, by
            simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, readEmb,
              appendEmb_natAdd]
            rfl⟩ hj
        · exact congrFun (hdb y hy) i
    · exact congrFun hoff ⟨j, hs⟩

variable [DecidableEq Ref]

/-- An operator that **never changes the database wires**: its entries vanish between basis states
with different database wires. -/
@[expose]
def KeepsDB (A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) : Prop :=
  ∀ z z', A z z' ≠ 0 → L.dbWires z.1 = L.dbWires z'.1

omit [Fintype X] in
/-- **A gate on wires that miss the database keeps the database wires.** -/
theorem keepsDB_placedGate {k : ℕ} {w : Fin k ↪ V} (hw : L.MissesDB w) (U : Gate k) :
    L.KeepsDB Ref (placedGate Ref w U) := by
  rintro ⟨z, r⟩ ⟨z', r'⟩ h
  rw [placedGate, kronecker_apply, place_apply] at h
  by_cases hc : ∀ j, (¬∃ i, (w.trans (Wires.equiv (W := V)).toEmbedding) i = j) → z j = z' j
  · funext x i
    refine hc _ ?_
    rintro ⟨i', hi'⟩
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, dbPos_apply] at hi'
    exact hw i' (x, i) ((Wires.equiv (W := V)).injective hi')
  · rw [ite_eq_right hc, zero_mul] at h
    exact absurd rfl h

omit [Fintype X] in
/-- A measurement outcome keeps the database wires. -/
theorem keepsDB_placedOutcome {k : ℕ} (w : Fin k ↪ V) (v : Fin k → Bool) :
    L.KeepsDB Ref (placedOutcome Ref w v) := by
  rintro ⟨z, r⟩ ⟨z', r'⟩ h
  rw [placedOutcome, kronecker_apply, outcomeProjection_eq_diagonal] at h
  by_cases hzz : z = z'
  · subst hzz
    rfl
  · rw [diagonal_apply_ne _ hzz, zero_mul] at h
    exact absurd rfl h

variable [Fintype Ref]

/-- **`k`-sparsity** on the register: the vector vanishes where the decoded database has more than
`k` non-empty registers. -/
@[expose]
def CSparse (k : ℕ) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : Prop :=
  SparseOn (fun z => dbDec (L.dbWires z.1)) k φ

end DBLayout

namespace DBLayout

variable {V : Type} [Wires V] {X : Type} [Fintype X] {n : ℕ} {L : DBLayout V X n}
  {Ref : Type} [Fintype Ref] [DecidableEq Ref]

theorem KeepsDB.cSparse_apply {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : L.KeepsDB Ref A) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev V Ref)}
    (hψ : L.CSparse Ref k ψ) : L.CSparse Ref k (A.toEuclideanLin ψ) :=
  SparseOn.toEuclideanLin (m := 0) hψ fun z z' h => by rw [hA z z' h, Nat.add_zero]

end DBLayout

end Cslib.Crypto.Protocols.UC.Quantum.OracleLayout
