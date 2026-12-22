/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Read
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleStartState

/-!
# The table and compressed implementations of a routed oracle

A client lends address and output wires for each coherent query and receives a typed classical
value for each read. The proof compares its two hosted executions after erasing the final
private state. A measured scratch word outside the encoding has zero weight.

## Main results

* `runFrom_pathMass_eq_histMass` identifies the two path scores for every client and input vector.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

open Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
  Cslib.Crypto.Protocols.UC.Quantum.OracleLayout Matrix Finset

open Cslib.Quantum.TableRegister

variable {X : Type} [Fintype X] [DecidableEq X] {A : X → Type} [∀ x, Fintype (A x)]
  [∀ x, Nonempty (A x)] [∀ x, DecidableEq (A x)] {n : ℕ}

section Coupling

variable {W V : Type} [Wires W] [Wires V] {α : Type}

/-- Lockstep table and compressed programs, with typed query and classical read steps. -/
inductive Coupled (enc : (x : X) → A x ↪ (Fin n → Bool)) (L : DBLayout V X n) (ι : W ↪ V) :
    (Table A → ProbOracleComp (ClosedPorts W) α) →
      ProbOracleComp (ClosedPorts V) α → Prop
  /-- The same value on both sides. -/
  | pure (a : α) :
      Coupled enc L ι (fun _ => PFunctor.FreeM.pure a) (PFunctor.FreeM.pure a)
  /-- The same uniform sample. -/
  | sample (k : ℕ)
      (cont : Table A → Fin (k + 1) → ProbOracleComp (ClosedPorts W) α)
      (cont' : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, Coupled enc L ι (fun T => cont T i) (cont' i)) :
      Coupled enc L ι (fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inl k) cont')
  /-- A measurement of the wires `w`, and of `ι ∘ w`. -/
  | measure {k : ℕ} (w : Fin k ↪ W)
      (cont : Table A → (Fin k → Bool) →
        ProbOracleComp (ClosedPorts W) α)
      (cont' : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, Coupled enc L ι (fun T => cont T x) (cont' x)) :
      Coupled enc L ι
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w.trans ι, .measure⟩)) cont')
  /-- The gate `U` on the wires `w`, and on `ι ∘ w`. -/
  | same {k : ℕ} (w : Fin k ↪ W) (U : Gate k)
      (cont : Table A → Unit → ProbOracleComp (ClosedPorts W) α)
      (cont' : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Coupled enc L ι (fun T => cont T ()) (cont' ())) :
      Coupled enc L ι
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w.trans ι, .unitary U⟩)) cont')
  /-- A query applies the table query gate on `aw ++ ow`, and the query gate on `ι ∘ aw`,
  `ι ∘ ow` and the database. -/
  | query {a : ℕ} (aw : Fin a ↪ W) (ow : Fin n ↪ W)
      (hq : L.QueryWires (aw.trans ι) (ow.trans ι)) (addr : (Fin a → Bool) → Option X)
      (cont : Table A → Unit → ProbOracleComp (ClosedPorts W) α)
      (cont' : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : Coupled enc L ι (fun T => cont T ()) (cont' ())) :
      Coupled enc L ι
        (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n,
          appendEmb aw ow hq.ne_of_trans,
          .unitary (xorGate (typedTableAnswer enc addr T))⟩)) (cont T))
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1),
          L.queryEmb (aw.trans ι) (ow.trans ι) hq, .unitary (typedQueryGate enc addr)⟩)) cont')
  /-- The encoded scratch measurement returns a value of `A x`. -/
  | read (x : X)
      (cont : A x → Table A →
        ProbOracleComp (ClosedPorts W) α)
      (cont' : A x → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, Coupled enc L ι (cont v) (cont' v)) :
      Coupled enc L ι (fun T => cont (T x) T) (readStep enc L x cont')

variable {L : DBLayout V X n} {ι : W ↪ V}
  {Y : Table A → ProbOracleComp (ClosedPorts W) α} {Y' : ProbOracleComp (ClosedPorts V) α}
  {enc : (x : X) → A x ↪ (Fin n → Bool)} (Ref : Type) [Fintype Ref] [DecidableEq Ref]

private theorem Coupled.pathMass_eq_histMass (hι : L.Avoids ι) (h : Coupled enc L ι Y Y')
    (φ : EuclideanSpace ℂ (ClosedDev W Ref × Table A))
    (s : α → ℝ) :
    pathMass Y φ (fun a _ => s a) = histMass Y' (DBLayout.typedBridge Ref enc hι φ) s := by
  induction h generalizing φ with
  | pure a =>
    simp only [pathMass_pure, histMass_pure, DBLayout.norm_typedBridge, norm_sq_eq_sum_slice,
      Finset.mul_sum]
  | sample k cont cont' _ ih =>
    rw [pathMass_sample, histMass_sample]
    exact Finset.sum_congr rfl fun i _ => by rw [ih i φ]
  | measure w cont cont' _ ih =>
    rw [pathMass_measure, histMass_measure]
    exact Finset.sum_congr rfl fun x _ => by rw [ih x, DBLayout.typedBridge_measure]
  | same w U cont cont' _ ih =>
    rw [pathMass_same, histMass_unitary, DBLayout.typedBridge_same, ih]
  | query aw ow hq addr cont cont' _ ih =>
    rw [pathMass_query, histMass_unitary, DBLayout.typedBridge_query, ih]
  | read x cont cont' _ ih =>
    simp only [readStep, histMass_unitary, histMass_measure, DBLayout.typedBridge_read,
      ← ih]
    simpa only [typedDecode_apply] using
      pathMass_read (fun T : Table A => enc x (T x))
        (fun r => cont (typedDecode (enc x) r)) φ (fun a _ => s a)

end Coupling

section Joint

variable (WZ : Type) [Wires WZ]

/-- The compressed register in the hosted machine. -/
noncomputable abbrev jointLayout : DBLayout (WZ ⊕ ROWires X n) X n :=
  OracleLayout.jointLayout roLayout WZ

/-- Embed the table caller into the compressed machine. -/
abbrev progEmb : WZ ⊕ Empty ↪ WZ ⊕ ROWires X n :=
  OracleLayout.progEmb WZ

omit [DecidableEq X] in
theorem avoids_progEmb : (jointLayout (X := X) (n := n) WZ).Avoids (progEmb WZ) :=
  OracleLayout.avoids_progEmb roLayout WZ

end Joint

section Hosted

variable {WZ β : Type} [Wires WZ] {a : ℕ} (addr : (Fin a → Bool) → Option X)
  (enc : (x : X) → A x ↪ (Fin n → Bool))

private abbrev aw (l : Fin (a + n) ↪ WZ) : Fin a ↪ WZ ⊕ Empty :=
  (Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)

private abbrev ow (l : Fin (a + n) ↪ WZ) : Fin n ↪ WZ ⊕ Empty :=
  (Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)

omit [DecidableEq X] in
private theorem lentQuery (l : Fin (a + n) ↪ WZ) :
    (jointLayout (X := X) WZ).QueryWires ((aw l).trans (progEmb WZ))
      ((ow l).trans (progEmb WZ)) := by
  refine ⟨⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩,
    ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩, fun i j h => ?_⟩
  have h' := l.injective (Sum.inl_injective h)
  have h2 : (i : ℕ) = a + j := by simpa using congrArg Fin.val h'
  omega

omit [DecidableEq X] in
private theorem queryWires_resolve (l : Fin (a + n) ↪ WZ) :
    (jointLayout WZ).queryEmb _ _ (lentQuery (X := X) l) = queryActWires.trans (resolve l) := by
  ext i
  induction i using Fin.addCases with
  | left i =>
    rw [Function.Embedding.trans_apply, show queryActWires (X := X) (Fin.castAdd _ i) =
        Sum.inr i from appendEmb_castAdd _ _ _ i]
    induction i using Fin.addCases with
    | left i =>
      simp only [DBLayout.queryEmb, appendEmb_castAdd]
      rfl
    | right i =>
      simp only [DBLayout.queryEmb, appendEmb_castAdd, appendEmb_natAdd]
      rfl
  | right i =>
    rw [Function.Embedding.trans_apply, show queryActWires (X := X) (Fin.natAdd _ i) =
        Sum.inl (roLayout.dbEnum i) from appendEmb_natAdd _ _ _ i]
    simp only [DBLayout.queryEmb, appendEmb_natAdd]
    rfl

omit [Fintype X] [DecidableEq X] in
private theorem simulate_read {V V' : Type} [Wires V] [Wires V'] (L : DBLayout V X n)
    (f : V ↪ V') (x : X) {γ : Type} (cont : A x → ProbOracleComp (ClosedPorts V) γ) :
    ProbOracleComp.simulate (wireMap f) (readStep enc L x cont) =
      readStep enc (L.map f) x fun v => ProbOracleComp.simulate (wireMap f) (cont v) := by
  rw [readStep, readStep, DBLayout.readEmb_map]
  rfl

/-- Hosting a common adaptive caller on both machines produces coupled programs. -/
theorem hosts_coupled
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β) :
    Coupled enc (jointLayout WZ) (progEmb WZ)
      (fun T => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom Z T)
      (Prod.fst <$> ((CompressedRO A addr enc).host WZ).runFrom Z ()) := by
  induction Z using PFunctor.FreeM.rec with
  | pure b => exact .pure b
  | liftBind qq cont ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨p, l⟩)
    · exact .sample k (fun T i => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont i) T)
        _ ih
    · exact .same (w.trans Function.Embedding.inl) U
        (fun T _ => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont ()) T) _ (ih ())
    · exact .measure (w.trans Function.Embedding.inl)
        (fun T i => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont i) T) _ ih
    · cases p with
      | query S =>
        have h := Coupled.query (L := jointLayout WZ) (ι := progEmb WZ) (enc := enc)
          (aw l) (ow l) (lentQuery l) (routedAddr addr S)
          (fun T _ => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont ()) T)
          (fun _ => Prod.fst <$> ((CompressedRO A addr enc).host WZ).runFrom (cont ()) ())
          (ih ())
        rw [show appendEmb (aw l) (ow l) _ = Function.Embedding.inr.trans (resolve l)
            from appendEmb_lent l _, queryWires_resolve] at h
        exact h
      | read x =>
        have h := Coupled.read (L := jointLayout WZ) (ι := progEmb WZ) (enc := enc) x
          (fun v T => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom (cont v) T)
          (fun v => Prod.fst <$> ((CompressedRO A addr enc).host WZ).runFrom (cont v) ())
          ih
        change Coupled _ _ _ _ (Prod.fst <$>
          (ProbOracleComp.simulate (wireMap (resolve l))
            (readStep enc (roLayout.map Function.Embedding.inl) x (fun v => pure (v, ()))) >>=
            fun res => ((CompressedRO A addr enc).host WZ).runFrom (cont res.1) res.2))
        rw [simulate_read]
        exact h

/-- The erased hosted executions have equal expected scores on every purified client state. -/
theorem runFrom_pathMass_eq_histMass {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts WZ (Port.Lend (X := X) a n) (Port.Reply A)) β)
    (φ : EuclideanSpace ℂ (ClosedDev (WZ ⊕ Empty) Ref × Table A)) (s : β → ℝ) :
    pathMass (fun T => Prod.fst <$> ((TableRO A addr enc).host WZ).runFrom Z T) φ (fun b _ => s b) =
      histMass (Prod.fst <$> ((CompressedRO A addr enc).host WZ).runFrom Z ())
        (DBLayout.typedBridge Ref enc (avoids_progEmb WZ) φ) s :=
  (hosts_coupled addr enc Z).pathMass_eq_histMass Ref (avoids_progEmb WZ) φ s

end Hosted

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle
