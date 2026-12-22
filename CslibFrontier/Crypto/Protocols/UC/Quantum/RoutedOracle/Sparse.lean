/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedSparse
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OraclePlacement

/-!
# Sparsity at a routed oracle call

For every history of an arbitrary caller linked to `CompressedRO`, `cSparse_link`
bounds the number of occupied cells by the sum of the caller's query and read bounds.
The bound allows an arbitrary initially sparse state and reference. Its
single-activation step, `exists_cSparse_handle`, factors each history at the point where
the reply reaches the continuation. A read measures and resets the scratch before that point.

Sparsity here counts the cells occupied under `dbDec` on the dense layout. A space bound for a
slot-based implementation also requires a representation of the valid typed basis states and
circuits for the operations on that representation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle OracleLayout OracleHistory Matrix

open scoped Kronecker

variable {W X Ref : Type} [Wires W] [Fintype X] [Fintype Ref] [DecidableEq Ref] {a w : ℕ}
  {L : DBLayout W X w} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  [∀ x, Nonempty (V x)] (enc : (x : X) → V x ↪ (Fin w → Bool))

private theorem cSparse_query_of_dbWires [DecidableEq X]
    (e : Fin (a + w + Fintype.card X * (w + 1)) ↪ W)
    (he : ∀ z : Fin (Wires.card W) → Bool,
      queryDatabase (queryWiresEquiv X a w
        (z ∘ (e.trans (Wires.equiv (W := W)).toEmbedding))) = L.dbWires z)
    (addr : (Fin a → Bool) → Option X) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev W Ref)}
    (hψ : L.CSparse Ref k ψ) :
    L.CSparse Ref (k + 1) ((placedGate Ref e (typedQueryGate enc addr)).toEuclideanLin ψ) := by
  refine SparseOn.toEuclideanLin hψ fun z z' h => ?_
  rw [placedGate_eq_submatrix, submatrix_apply, kronecker_apply, typedQueryGate_coe,
    submatrix_apply] at h
  have hg := dbSize_le_of_typedDenseQuery_apply_ne_zero enc addr (left_ne_zero_of_mul h)
  rwa [gateSplit_apply, gateSplit_apply, he, he] at hg

private theorem cSparse_readGate (x : X) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev W Ref)}
    (hψ : L.CSparse Ref k ψ) : L.CSparse Ref (k + 1)
      ((placedGate Ref (L.readEmb x) (typedReadGate (enc x))).toEuclideanLin ψ) := by
  refine SparseOn.toEuclideanLin hψ fun z z' h => ?_
  rw [placedGate, kronecker_apply, place_apply] at h
  have hgate := left_ne_zero_of_mul h
  split_ifs at hgate with hoff
  · exact dbSize_le_of_eq_off fun y hy =>
      congrArg regDec (((L.agree_off_readEmb_iff x z.1 z'.1).1 hoff).1 y hy)
  · exact (hgate rfl).elim

/-- On every history of a typed read, the continuation receives a decoded value and a
`(k + 1)`-sparse state. This holds even for a zero-amplitude measurement branch. -/
theorem exists_cSparse_readStep {α : Type} (x : X) (cont : V x → ProbOracleComp (ClosedPorts W) α)
    (h : History (readStep enc L x cont)) {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev W Ref)}
    (hψ : L.CSparse Ref k ψ) :
    ∃ (s : Fin w → Bool) (h' : History (cont (typedDecode (enc x) s)))
      (χ : EuclideanSpace ℂ (ClosedDev W Ref)), L.CSparse Ref (k + 1) χ ∧
        (placedKraus Ref (readStep enc L x cont) h).toEuclideanLin ψ =
          (placedKraus Ref (cont (typedDecode (enc x) s)) h').toEuclideanLin χ := by
  obtain ⟨s, h'⟩ := h
  let G := placedGate Ref (L.readEmb x) (typedReadGate (enc x))
  let P := placedOutcome Ref L.scr s
  let U := placedGate Ref L.scr (xorConstGate s)
  refine ⟨s, h', U.toEuclideanLin (P.toEuclideanLin (G.toEuclideanLin ψ)), ?_, ?_⟩
  · exact (L.keepsDB_placedGate Ref L.missesDB_scr _).cSparse_apply
      ((L.keepsDB_placedOutcome Ref L.scr s).cSparse_apply (cSparse_readGate enc x hψ))
  · have he : placedKraus Ref (readStep enc L x cont) ⟨s, h'⟩ =
        placedKraus Ref (cont (typedDecode (enc x) s)) h' * U * P * G := by
      simp only [placedKraus, U, P, G, placedGate, placedOutcome, ← mul_kronecker_mul,
        Matrix.mul_one]
      rfl
    rw [he, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- At either port of the actual compressed machine, each history of the mapped handler
followed by an arbitrary continuation factors through a reply and a state with at most one
additional occupied cell. The embedding `u` places the private and lent wires in the caller. -/
theorem exists_cSparse_handle [DecidableEq X] {α : Type} (addr : (Fin a → Bool) → Option X)
    (q : Port X) (u : ROWires X w ⊕ Port.Lend a w q ↪ W)
    (cont : Port.Reply V q × Unit → ProbOracleComp (ClosedPorts W) α)
    (h : History ((ProbOracleComp.simulate (wireMap u)
      (((CompressedRO V addr enc).handle q).run ())) >>= cont))
    {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev W Ref)}
    (hψ : (roLayout.map (Function.Embedding.inl.trans u)).CSparse Ref k ψ) :
    ∃ (v : Port.Reply V q) (h' : History (cont (v, ())))
      (χ : EuclideanSpace ℂ (ClosedDev W Ref)),
      (roLayout.map (Function.Embedding.inl.trans u)).CSparse Ref (k + 1) χ ∧
        (placedKraus Ref _ h).toEuclideanLin ψ = (placedKraus Ref _ h').toEuclideanLin χ := by
  cases q with
  | query S =>
    let e := (queryActWires (X := X) (a := a) (w := w)).trans u
    let G := typedQueryGate enc (routedAddr addr S)
    refine ⟨(), h, (placedGate Ref e G).toEuclideanLin ψ, ?_, ?_⟩
    · apply cSparse_query_of_dbWires enc e _ (routedAddr addr S) hψ
      intro z
      funext x i
      change z (Wires.equiv (W := W) (u (queryActWires (Fin.natAdd (a + w)
        (finProdFinEquiv (Fintype.equivFin X x, i)))))) =
        z (Wires.equiv (W := W) (u (Sum.inl (roLayout.db (x, i)))))
      have he (j : Fin (Fintype.card X * (w + 1))) :
          queryActWires (a := a) (Fin.natAdd (a + w) j) = Sum.inl (roLayout.dbEnum j) :=
        appendEmb_natAdd _ _ _ _
      rw [he, DBLayout.dbEnum_finProdFinEquiv]
    · rw [← toEuclideanLin_mul_apply]
      exact congrArg (fun M => M.toEuclideanLin ψ)
        (placedKraus_unitary (Ref := Ref) e G (fun _ => cont ((), ())) h)
  | read x =>
    let L' := roLayout.map (Function.Embedding.inl.trans u)
    have hread : (ProbOracleComp.simulate (wireMap u)
        (((CompressedRO V addr enc).handle (.read x)).run ()) >>= cont) =
        readStep enc L' x (fun v => cont (v, ())) := by
      unfold readStep
      rw [show L'.readEmb x = ((roLayout.map Function.Embedding.inl).readEmb x).trans u by
        rw [DBLayout.readEmb_map, DBLayout.readEmb_map]
        rfl]
      rfl
    revert h
    rw [hread]
    intro h
    obtain ⟨s, h', χ, hs, hk⟩ := exists_cSparse_readStep enc x _ h hψ
    exact ⟨typedDecode (enc x) s, h', χ, hs, hk⟩

/-- For every history of the linked caller, the database grows by at most the caller's
total number of oracle activations. Both port constructors cost one, including routed
queries that exclude all addresses. Caller-local gates, samples, and measurements cost zero. -/
theorem cSparse_link [DecidableEq X] {α : Type} (addr : (Fin a → Bool) → Option X)
    {Z : ProbOracleComp (QPorts W (Port.Lend a w) (Port.Reply V)) α} {t : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost (fun _ => 1)) Z t)
    {k : ℕ} {ψ : EuclideanSpace ℂ (ClosedDev (W ⊕ ROWires X w) Ref)}
    (hψ : (roLayout.map Function.Embedding.inr).CSparse Ref k ψ)
    (h : History (((CompressedRO V addr enc).host W).link Z)) :
    (roLayout.map Function.Embedding.inr).CSparse Ref (k + t)
      ((placedKraus Ref _ h).toEuclideanLin ψ) := by
  let M := (CompressedRO V addr enc).host W
  let L' : DBLayout (W ⊕ ROWires X w) X w := roLayout.map Function.Embedding.inr
  have hl : M.link Z = Prod.fst <$> M.runFrom Z () := by
    simp only [Machine.link, show M.init = pure () from rfl, ProbOracleComp.sample_pure, pure_bind]
  revert h
  rw [hl]
  clear hl
  induction Z using PFunctor.FreeM.rec generalizing t k ψ with
  | pure y =>
    intro b
    change L'.CSparse Ref (k + t) ((placedKraus Ref (PFunctor.FreeM.pure y) ()).toEuclideanLin ψ)
    rw [placedKraus_pure, Matrix.toLpLin_one, LinearMap.id_apply]
    exact fun z hz => hψ z (lt_of_le_of_lt (Nat.le_add_right k t) hz)
  | liftBind qq cont ih =>
    obtain ⟨hc, hr⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hZ
    rcases qq with d | (⟨d, wires, U | _⟩ | ⟨q, l⟩)
    · rintro ⟨i, b⟩
      exact ih i (hr i) hψ b
    · intro b
      let cont' := fun _ : Unit => Prod.fst <$> M.runFrom (cont ()) ()
      have he := placedKraus_unitary (Ref := Ref) (wires.trans Function.Embedding.inl) U cont' b
      have hf := (L'.keepsDB_placedGate Ref (w := wires.trans Function.Embedding.inl)
        (fun _ _ => Sum.inl_ne_inr) U).cSparse_apply hψ
      have hh := ih () (hr ()) hf b
      simp only [portCost, Nat.sub_zero, ← toEuclideanLin_mul_apply] at hh
      exact (congrArg (fun A : Matrix (ClosedDev (W ⊕ ROWires X w) Ref) _ ℂ =>
        L'.CSparse Ref (k + t) (A.toEuclideanLin ψ)) he).mpr hh
    · rintro ⟨v, b⟩
      let cont' := fun v => Prod.fst <$> M.runFrom (cont v) ()
      have he := placedKraus_measure (Ref := Ref) (wires.trans Function.Embedding.inl) cont' v b
      have hf := (L'.keepsDB_placedOutcome Ref
        (wires.trans Function.Embedding.inl) v).cSparse_apply hψ
      have hh := ih v (hr v) hf b
      simp only [portCost, Nat.sub_zero, ← toEuclideanLin_mul_apply] at hh
      exact (congrArg (fun A : Matrix (ClosedDev (W ⊕ ROWires X w) Ref) _ ℂ =>
        L'.CSparse Ref (k + t) (A.toEuclideanLin ψ)) he).mpr hh
    · let K := fun v : Port.Reply V q × Unit => Prod.fst <$> M.runFrom (cont v.1) v.2
      have step :
          (Prod.fst <$> M.runFrom (PFunctor.FreeM.liftBind (.inr (.inr ⟨q, l⟩)) cont) ()) =
            (ProbOracleComp.simulate (wireMap (resolve l))
              (((CompressedRO V addr enc).handle q).run ()) >>= K) := by
        change (Prod.fst <$> M.runFrom (OracleComp.query
          (spec := probOracleSpec (QPorts W (Port.Lend a w) (Port.Reply V)))
          (.inr (.inr ⟨q, l⟩)) >>= cont) ()) = _
        rw [Machine.runFrom_bind, map_bind]
        exact congrArg (· >>= K) (M.runFrom_query (.inr ⟨q, l⟩) ())
      rw [step]
      intro b
      obtain ⟨v, b', χ, hχ, hb⟩ := exists_cSparse_handle enc addr q (resolve l) K b hψ
      rw [hb]
      have hk := ih v (hr v) hχ b'
      change 1 ≤ t at hc
      change L'.CSparse Ref ((k + 1) + (t - 1)) _ at hk
      rwa [show (k + 1) + (t - 1) = k + t by omega] at hk

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
