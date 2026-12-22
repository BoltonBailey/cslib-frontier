/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadExpansion

/-!
# Unique physical tapes for a sequence of shrinking choices

Each level reads a publicly sized block of eight-word rows. The next level's legality can
depend on the preceding selected child. Accepted tapes round-trip exactly, including the
empty tape. Each choice has exactly one accepted encoding.

## Main results

* `PayloadCodec.ofIndex_read_eq_some` characterizes the decoder by all eight words per row.
* `PayloadCodec.ofIndex_read_comp` transports acceptance along demand-preserving row maps.
* `SelectionDecoder.pair` uses the decoded prefix to choose a suffix decoder.
* `PayloadCodec.append` splits the tape at its prescribed row boundary.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- A partial decoder accepts precisely the written tapes, each at a unique index. -/
structure SelectionDecoder (Tape I : Type*) where
  /-- The full physical representation of an index. -/
  write : I → Tape
  /-- Reject or return the chosen index. -/
  read : Tape → Option I
  /-- Reading succeeds exactly on the corresponding written tape. -/
  correct : Function.IsPartialInv write read

/-- The prefix selects the index type and decoder for the suffix. -/
@[expose] def SelectionDecoder.pair {W V I : Type*} {J : I → Type*}
    (a : SelectionDecoder W I) (b : ∀ i, SelectionDecoder V (J i)) :
    SelectionDecoder (W × V) (Sigma J) where
  write k := (a.write k.1, (b k.1).write k.2)
  read t := (a.read t.1).bind fun i => ((b i).read t.2).map (Sigma.mk i)
  correct := by
    rintro ⟨i, j⟩ ⟨w, v⟩
    constructor
    · intro h
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp hy
      cases eq
      exact Prod.ext ((a.correct _ _).mp hx) (((b i).correct _ _).mp hy)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [a.correct.eq, Option.bind_some, (b i).correct.eq, Option.map_some]

/-- A fixed number of consecutive eight-word rows at this stage of the history. -/
abbrev PayloadTape (n : ℕ) := Fin n → Fin 8 → ℕ

/-- An exact partial decoder for a fixed-size shrinking tape. -/
abbrev PayloadCodec (n : ℕ) (I : Type*) := SelectionDecoder (PayloadTape n) I

namespace PayloadCodec

/-- There is a single empty tape at a terminal node. -/
@[expose] def empty : PayloadCodec 0 Unit where
  write _ := Fin.elim0
  read _ := some ()
  correct _ _ := iff_of_true rfl (funext fun i => i.elim0)

/-- Forget the legality proofs in the numbered rows. The resulting table still identifies
the child uniquely, so it has a partial inverse even when there are no legal children. -/
@[expose] noncomputable def ofIndex {K : Type*} {I : Type} {S : ShrinkGrid K} {n : ℕ}
    (idx : S.GuessIndex n I) : PayloadCodec n I :=
  let put : I → PayloadTape n := fun i j => (idx.rows i j).val
  have inj : Function.Injective put := fun _ _ h =>
    idx.rows.injective (funext fun j => Subtype.ext (congrFun h j))
  ⟨put, Function.partialInv put, inj.isPartialInv⟩

/-- The physical row decoder returns this child precisely on the child's full table. -/
theorem ofIndex_read_eq_some {K : Type*} {I : Type} {S : ShrinkGrid K} {n : ℕ}
    (idx : S.GuessIndex n I)
    (t : PayloadTape n) (child : I) :
    (ofIndex idx).read t = some child ↔ ∀ i, (idx.rows child i).val = t i :=
  ((ofIndex idx).correct child t).trans funext_iff

/-- A complete payload decodes exactly when every numbered row is legal. -/
theorem ofIndex_read_isSome_iff {K : Type*} {I : Type} {S : ShrinkGrid K} {n : ℕ}
    (idx : S.GuessIndex n I) (t : PayloadTape n) :
    ((ofIndex idx).read t).isSome ↔ ∀ i,
      LegalPayload S.rate.num.toNat (-S.rate.num).toNat S.rate.den S.allowance
        (SixPartyLayout.gridCopies (idx.demand i) S.resolution S.power) S.power
        (S.shape (idx.direction i)).bound (idx.demand i) (t i) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨child, hit⟩ i
    rw [← (ofIndex_read_eq_some idx t child).mp hit i]
    exact (idx.rows child i).property
  · intro ok
    let rows := fun i => (⟨t i, ok i⟩ : {v // LegalPayload _ _ _ _ _ _ _ _ v})
    exact ⟨idx.rows.symm rows, (ofIndex_read_eq_some idx t _).mpr fun i =>
      congrArg (fun u => (u i).val) (idx.rows.apply_symm_apply rows)⟩

/-- Pull an accepted tape back along a map preserving each row's demands.
The selected child has the corresponding supply words, even if the map
repeats or omits rows. -/
theorem ofIndex_read_comp {K : Type*} {I J : Type} {S : ShrinkGrid K} {m n : ℕ}
    (idx : S.GuessIndex m I) (idx' : S.GuessIndex n J) (σ : Fin n → Fin m)
    (hd : ∀ i, idx'.demand i = idx.demand (σ i)) {t : PayloadTape m} {k : I}
    (h : (ofIndex idx).read t = some k) :
    ∃ k', (ofIndex idx').read (t ∘ σ) = some k' ∧
      ∀ i, (idx'.rows k' i).val = (idx.rows k (σ i)).val := by
  have accepted := (ofIndex_read_isSome_iff idx t).mp (Option.isSome_iff_exists.mpr ⟨k, h⟩)
  have valid : ((ofIndex idx').read (t ∘ σ)).isSome := by
    rw [ofIndex_read_isSome_iff]
    intro i
    have dir : idx'.direction i = idx.direction (σ i) := by
      funext e
      apply Fin.ext
      rw [idx'.direction_eq, idx.direction_eq, hd]
    rw [dir, hd]
    exact accepted (σ i)
  obtain ⟨k', hit⟩ := Option.isSome_iff_exists.mp valid
  exact ⟨k', hit, fun i => ((ofIndex_read_eq_some _ _ _).mp hit i).trans
    ((ofIndex_read_eq_some _ _ _).mp h (σ i)).symm⟩

/-- Split the physical tape into the first level and the selected child's suffix. -/
@[expose] def append {m n : ℕ} {I : Type*} {J : I → Type*} (a : PayloadCodec m I)
    (b : ∀ i, PayloadCodec n (J i)) : PayloadCodec (m + n) (Sigma J) where
  write s := Fin.append (a.write s.1) ((b s.1).write s.2)
  read t := (a.pair b).read (t ∘ Fin.castAdd n, t ∘ Fin.natAdd m)
  correct := by
    intro s t
    rw [(a.pair b).correct]
    exact (Fin.appendEquiv (α := Fin 8 → ℕ) m n).eq_symm_apply

end PayloadCodec

end Cslib.Circuits.Frontier.ShrinkPacking
