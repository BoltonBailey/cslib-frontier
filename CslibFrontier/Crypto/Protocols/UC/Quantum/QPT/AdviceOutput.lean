/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Placement
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Prefix
import CslibFrontier.Tactic.RealizePPT

/-!
# Quantum advice for uniform controllers

`QuantumAdvice` supplies a single initial state for each security parameter. Its width
has a polynomial bound. The state may be mixed and need not have an efficient preparation.
For a fixed advice family, changing the classical input or reply bound leaves the state unchanged.

A typed environment has its own wire labels. `QuantumAdvice.Placed` compares its entire
initial register with the advice at the chosen positions, padding unused wires with zeros.
`DepQEnvironmentOn.IsQPTWithAdvice` combines this requirement with the same uniform
controller and elementary gates used by an ordinary strict-QPT environment.

`DepQEnvironmentOn.IsQPTWithPolyAdvice` also admits nonuniform advice chosen as a
function of the auxiliary word. One width schedule works for all words. The state
on additional work wires is zero. `DepQEnvironmentOn.IsQPTWithFullRegister` allows
arbitrary initial states on an entire polynomially bounded register layout.

For a closed device, `IsQPTWithAdvice` bounds the additional workspace by a polynomial.
`exists_advised_output` gives one such polynomial for every advice family supplied to a
fixed program. `DepQEnvironmentOn.IsQPTWithAdvice.closed` applies this result to a
typed environment. With empty advice, `isQPTWithAdvice_empty_iff` recovers `IsQPT`.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- An arbitrary, possibly mixed state fixed by the security parameter.
No preparation procedure or extra copy is supplied to the word program. -/
structure QuantumAdvice where
  /-- Number of advice wires. -/
  width : ℕ → ℕ
  /-- A single polynomial bounds the entire width schedule. -/
  poly : PolynomiallyBounded width
  /-- The initial state, independent of the auxiliary word and reply bound. -/
  state : ∀ κ, DeviceState (width κ) Unit Unit

namespace QuantumAdvice

/-- No advice wires. -/
def empty : QuantumAdvice where
  width := fun _ => 0
  poly := PolynomiallyBounded.const 0
  state := fun _ => basis fun _ => false

/-- Empty advice occupies no wires. -/
@[simp] theorem empty_width (κ : ℕ) : empty.width κ = 0 := by simp [empty]

/-- Place the one advice register first, with zero work wires in the remaining positions. -/
@[expose] def extend (a : QuantumAdvice) (κ m : ℕ) (h : a.width κ ≤ m) : DeviceState m Unit Unit :=
  padState (V := Fin (a.width κ)) Fin.valEmbedding m (fun j => j.isLt.trans_le h) (a.state κ)

/-- A larger device adds only zero work wires. -/
theorem extend_add (a : QuantumAdvice) (κ m : ℕ) (h : a.width κ ≤ m) (b : ℕ) :
    a.extend κ (m + b) (h.trans (Nat.le_add_right _ _)) = zeroExtend (a.extend κ m h) b :=
  (zeroExtend_padState _ _ _ _ _).symm

/-- Extending empty advice initializes the entire device to zero. -/
@[simp] theorem empty_extend (κ m : ℕ) (h : empty.width κ ≤ m) :
    empty.extend κ m h = basis fun _ => false :=
  padState_zero _ _ _

/-- A typed initial state represents this very advice in the lowering's wire layout.
The equality involves only states, independently of all programs and observations. -/
@[expose] def Placed (a : QuantumAdvice) (κ : ℕ) {V : Type} [Wires V] (pos : WirePos V)
    (s : DeviceState (Wires.card V) Unit Unit) : Prop :=
  ∀ m (hm : ∀ v, pos v < m) (hw : a.width κ ≤ m), padState pos m hm s = a.extend κ m hw

/-- Compare a closed native run with its lowering on a device above any given threshold.
The threshold need only exist for the proof. The uniform program's polynomial address
bound controls its actual register size. -/
private theorem Placed.exists_closed_run {V β : Type} [Wires V] {κ : ℕ} {a : QuantumAdvice}
    {pos : WirePos V} {s : DeviceState (Wires.card V) Unit Unit} (h : a.Placed κ pos s)
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq prog) (b : ℕ) :
    ∃ (m : ℕ) (hm : a.width κ + b ≤ m),
      (ProbOracleComp.runWith (deviceOracle m Unit)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim) pos 0 prog)
        (a.extend κ m ((Nat.le_add_right _ _).trans hm))).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler V) prog s).map Prod.fst := by
  obtain ⟨bound, hb⟩ := WirePos.exists_lt pos
  let m := max (a.width κ + b) bound
  have hpos (v : V) : pos v < m := (hb v).trans_le (le_max_right _ _)
  refine ⟨m, le_max_left _ _, ?_⟩
  rw [← h m hpos]
  exact runWith_qLowerWith_closed pos m hpos 0 prog helem s

/-- Any family of initial states fits one advice family if the chosen wire positions
fit a common polynomial bound. The bound includes the gaps between sparse positions. -/
theorem exists_placed {V : ℕ → Type} [∀ κ, Wires (V κ)] (own : ∀ κ, WirePos (V κ))
    (size : ℕ → ℕ) (hpoly : PolynomiallyBounded size)
    (hsize : ∀ κ v, own κ v < size κ) (s : ∀ κ, DeviceState (Wires.card (V κ)) Unit Unit) :
    ∃ a : QuantumAdvice, a.width = size ∧ ∀ κ, a.Placed κ (own κ) (s κ) := by
  let a : QuantumAdvice := ⟨size, hpoly, fun κ => padState (own κ) (size κ) (hsize κ) (s κ)⟩
  refine ⟨a, rfl, fun κ m hm hw => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show size κ ≤ m from hw)
  exact (zeroExtend_padState (own κ) (size κ) (hsize κ) (s κ) b).symm.trans
    (padState_val (Fin (size κ)) b (a.state κ)).symm

end QuantumAdvice

namespace DepQEnvironmentOn

variable {ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}

/-- A uniform lowered reader with elementary gates and a specified initial advice state. -/
@[expose] def IsQPTWithAdvice (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ κ, ι κ → ℕ} (lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s))
    (advice : QuantumAdvice) : Prop :=
  Z.HasQPTController iS lendS fun own => ∀ κ z, advice.Placed κ (own κ) (Z.init κ z)

/-- A zero-initialized reader is an advised reader with an empty register. -/
theorem IsQPT.withEmptyAdvice {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
    {cardS : ∀ κ, ι κ → ℕ} {lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)}
    (h : Z.IsQPT iS lendS) : Z.IsQPTWithAdvice iS lendS QuantumAdvice.empty := by
  obtain ⟨own, hp, helem, hz⟩ := h
  refine ⟨own, hp, helem, fun κ z m hm hw => ?_⟩
  rw [hz, padState_zero, QuantumAdvice.empty_extend]

variable {cardS : ∀ κ, ι κ → ℕ}

/-- A strict-QPT controller with a polynomially bounded register layout. The entire
initial register can be in an arbitrary state depending on the parameter and auxiliary word. -/
@[expose] def IsQPTWithFullRegister (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  Z.HasQPTController iS lendS fun own =>
    ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧ ∀ k v, own k v < size k

/-- A strict-QPT controller with polynomial-width quantum advice. The initial advice
may depend arbitrarily on the parameter and auxiliary word, with no preparation algorithm.
The controller, wire placement and width schedule are fixed across **all** word families.
Any additional work wires start at zero, as witnessed by `QuantumAdvice.Placed`. -/
@[expose] def IsQPTWithPolyAdvice (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  Z.HasQPTController iS lendS fun own =>
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∀ z : ℕ → List Bool,
      ∃ a : QuantumAdvice, a.width = width ∧ ∀ k, a.Placed k (own k) (Z.init k (z k))

variable {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}

/-- A polynomially bounded register layout supplies a common advice width. -/
theorem IsQPTWithFullRegister.toPolyAdvice
    (h : Z.IsQPTWithFullRegister iS lendS) : Z.IsQPTWithPolyAdvice iS lendS := by
  obtain ⟨own, hp, helem, size, hpoly, hsize⟩ := h
  exact ⟨own, hp, helem, size, hpoly,
    fun z => QuantumAdvice.exists_placed own size hpoly hsize (fun κ => Z.init κ (z κ))⟩

/-- A single advice state per parameter also works for testers that ignore the
auxiliary word when preparing their register. Fresh work wires may be present. -/
theorem IsQPTWithAdvice.toPolyAdvice {a : QuantumAdvice}
    (h : Z.IsQPTWithAdvice iS lendS a) : Z.IsQPTWithPolyAdvice iS lendS := by
  obtain ⟨own, hp, helem, hi⟩ := h
  exact ⟨own, hp, helem, a.width, a.poly, fun z => ⟨a, rfl, fun k => hi k (z k)⟩⟩

/-- Fixing an auxiliary word family gives a single advice state per parameter.
Only initialization is frozen. The controller still reads the actual input word. -/
theorem IsQPTWithPolyAdvice.specialize
    (h : Z.IsQPTWithPolyAdvice iS lendS) (z : ℕ → List Bool) :
    ∃ advice : QuantumAdvice,
      ({ Z with init := fun k _ => Z.init k (z k) } : DepQEnvironmentOn L S).IsQPTWithAdvice
        iS lendS advice := by
  obtain ⟨own, hp, helem, _, _, hinit⟩ := h
  obtain ⟨a, _, ha⟩ := hinit z
  exact ⟨a, own, hp, helem, fun k _ => ha k⟩

end DepQEnvironmentOn

section Word

variable {β : Type} {output : β ↪ List Bool} {law : ℕ → List Bool → PMF β}

/-- A uniform strict-QPT word program started with one advice register. The device size
charges the advice width and a polynomial in the unary parameter and input length.
The output distribution is the same on every larger device. -/
@[expose] def IsQPTWithAdvice (a : QuantumAdvice) (output : β ↪ List Bool)
    (law : ℕ → List Bool → PMF β) : Prop :=
  ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (p : Polynomial ℕ), IsOraclePPT output program ∧
    ∀ κ z m (hm : a.width κ + p.eval (κ + z.length) ≤ m),
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z)
        (a.extend κ m ((Nat.le_add_right _ _).trans hm))).map Prod.fst = law κ z

/-- With no advice the usual strict-QPT output semantics are recovered exactly. -/
theorem isQPTWithAdvice_empty_iff :
    IsQPTWithAdvice QuantumAdvice.empty output law ↔ IsQPT output law := by
  constructor
  · rintro ⟨prog, p, hp, heq⟩
    refine ⟨prog, fun κ z => p.eval (κ + z.length), hp, ?_⟩
    simpa only [QuantumAdvice.empty_extend, QuantumAdvice.empty_width, zero_add] using heq
  · intro h
    obtain ⟨prog, p, hp, heq⟩ := h.exists_polyBounded_size
    refine ⟨prog, p, hp, ?_⟩
    simpa only [QuantumAdvice.empty_extend, QuantumAdvice.empty_width, zero_add] using heq

/-- Every strict device program has a stable law on one advice state. This also covers
malformed inputs. The same polynomial works for every state and advice width. -/
theorem exists_advised_output
    {prog : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β}
    (hp : IsOraclePPT output prog) :
    ∃ p : Polynomial ℕ, ∀ a : QuantumAdvice, ∃ law : ℕ → List Bool → PMF β,
      ∀ κ z m (hm : a.width κ + p.eval (κ + z.length) ≤ m),
        (ProbOracleComp.runWith (deviceOracle m Unit) (prog κ z)
          (a.extend κ m ((Nat.le_add_right _ _).trans hm))).map Prod.fst = law κ z := by
  obtain ⟨p, hbound⟩ := IsOraclePPT.exists_addressesBelow hp
  refine ⟨p, fun a => ?_⟩
  let size (κ : ℕ) (z : List Bool) := a.width κ + p.eval (κ + z.length)
  have hw (κ z) : a.width κ ≤ size κ z := Nat.le_add_right _ _
  refine ⟨fun κ z => (ProbOracleComp.runWith (deviceOracle (size κ z) Unit)
    (prog κ z) (a.extend κ (size κ z) (hw κ z))).map Prod.fst, fun κ z m hm => ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show size κ z ≤ m from hm)
  have h : (prog κ z).QueriesSatisfy (AddressesBelow (size κ z)) :=
    ProbOracleComp.QueriesSatisfy.mono (hbound κ z) fun _ hq n r hr i hi =>
      (hq n r hr i hi).trans_le (Nat.le_add_left _ _)
  rw [a.extend_add κ _ (hw κ z), runWith_deviceOracle_zeroExtend b _ h, PMF.map_comp]
  rfl

end Word

-- A fixed program reads one advice bit. Only the initial state depends on the sequence `f`.
private example (f : ℕ → Bool) :
    ∃ a : QuantumAdvice, a.width = (fun _ => 1) ∧
      IsQPTWithAdvice a encBool (fun κ _ => PMF.pure (f κ)) := by
  let a : QuantumAdvice := ⟨fun _ => 1, PolynomiallyBounded.const 1, fun κ => basis fun _ => f κ⟩
  refine ⟨a, rfl, fun _ _ => DeviceProgram.requestBit (Operation := Empty)
    (.inl .measure) (encUnary 0), 0, ?_, ?_⟩
  · apply IsOraclePPTOn.isOraclePPT
    exact DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty) _ (.inl .measure)
      (ComputableInPolyTime.const (encUnary 0))
  · intro κ z m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from (Nat.le_add_right _ _).trans hm)
    have he : a.extend κ (1 + b) (Nat.le_add_right _ _) =
        zeroExtend (basis (fun _ : Fin 1 => f κ)) b := padState_val (Fin 1) b (a.state κ)
    rw [he, runWith_deviceOracle_requestBit (⟨0, by omega⟩ : Fin (1 + b)), zeroExtend_basis,
      measure_basis, PMF.pure_map]
    exact congrArg PMF.pure (Fin.append_left (fun _ : Fin 1 => f κ) (fun _ : Fin b => false) 0)

/-- A closed advised environment has a strict-QPT output law on the same advice.
The placement may use large wire numbers. The polynomial address bound on the word
program pays only for the workspace it can actually reach. -/
theorem DepQEnvironmentOn.IsQPTWithAdvice.closed
    {Z : DepQEnvironmentOn (ι := fun _ => Empty) (fun _ _ => Empty) (fun _ => OracleSpec.empty)}
    {a : QuantumAdvice}
    (h : Z.IsQPTWithAdvice (.const WordInterface.empty)
      (cardS := fun _ _ => 0) (fun _ e => e.elim) a) :
    Quantum.IsQPTWithAdvice a encBool (fun κ z => (ProbOracleComp.runWith
      (closedHandler (Z.Reg κ)) (Z κ z) (Z.init κ z)).map Prod.fst) := by
  obtain ⟨pos, hp, helem, hi⟩ := h
  let prog κ z := qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
    (pos κ) 0 (Z κ z)
  have hprog : IsOraclePPT encBool prog := IsOraclePPTOn.isOraclePPT
    (hp.preprocess (prepare := fun x : ℕ × List Bool => ⟨x.1, 0, x.2⟩) (by realize_ppt))
  obtain ⟨p, hlaw⟩ := exists_advised_output hprog
  obtain ⟨law, heq⟩ := hlaw a
  refine ⟨prog, p, hprog, fun κ z m hm => ?_⟩
  obtain ⟨m', hm', hout⟩ := (hi κ z).exists_closed_run _ (helem κ z) (p.eval (κ + z.length))
  exact (heq κ z m hm).trans ((heq κ z m' hm').symm.trans hout)

end Cslib.Crypto.Protocols.UC.Quantum
