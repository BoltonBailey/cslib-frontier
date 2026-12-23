/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Cslib.Foundations.Data.Fin.Tuple

/-!
# The closed device bridge for lowered quantum programs

`qLowerWith` lowers a typed quantum program on a register `V`, placed at the word positions
`pos : WirePos V`, to a word program over cslib's native device. This file proves the parallel of
`ProbOracleComp.runWith_lowerWith` in the closed case (no port is called): on a device of `m`
wires, with the register placed at `pos` and every other position an idle wire in `|0⟩`
(`padState`), the lowered program has the output law of the typed program run by `closedHandler`
on its own register, provided every unitary of the program is elementary (`IsElementaryReq`, the
parallel of `hfit`).

## Modelling decisions

* **The device.** `deviceOracle m Ref` is `deviceWordHandler` with no oracle query (`a = b = 0`)
  and no classical service, on `m` wires and a reference `Ref`.
* **Padding.** The positions of a device of `m` wires that `pos` does not use are the idle wires
  `PadWire pos m`. `padState` appends them to the register in `|0⟩` (`zeroExtend`) and moves every
  wire to its device position (`relabelState` along `padEquiv`). It takes the proof `hm` that every
  position is below `m`, since a device state of `m` wires cannot be built otherwise.
* **Measurements.** A `k`-wire measurement is lowered to `k` single-wire readouts. Their joint law
  and conditional state are those of the `k`-wire readout (`measure_bind_measure`).

## Main definitions

* `deviceOracle`: the closed device word handler.
* `posFin`, `PadWire`, `padWires`, `padEquiv`, `padState`: the register placed among idle wires.

## Main results

* `measure_bind_measure`: two readouts in sequence are one joint readout.
* `runWith_closedHandler_zeroExtend`: idle wires in `|0⟩` stay idle.
* `runWith_qLowerWith_closed_state`, `runWith_qLowerWith_closed`: the closed device bridge.
* `computableInPolyTime_gateCodeAt`, `computable_gateCodeAt`: for a fixed gate, its code at
  positions computed in unary polynomial time is computed in polynomial time.
* `isOraclePPTOn_lowerOp_unitary`, `isOraclePPTOn_lowerOp_measure`,
  `isOraclePPTOn_qLowerWith_unitary`, `isOraclePPTOn_qLowerWith_measure`: lowering one elementary
  unitary, and one measurement, is strict oracle PPT when the positions of its wires are computed in
  unary polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM Matrix
open scoped Kronecker

/-! ### The native device -/

/-- The closed native device of `m` wires entangled with a reference `Ref`: cslib's device word
handler with no oracle query and no classical service. -/
@[expose]
noncomputable def deviceOracle (m : ℕ) (Ref : Type) [Fintype Ref] [DecidableEq Ref] :
    (DeviceOperation ⊕ Empty) × List Bool → StateT (DeviceState m Ref Unit) PMF (List Bool) :=
  deviceWordHandler (a := 0) (b := 0) (r := 0) (fun _ i => i.elim0) (fun x => x.1.elim)

/-! ### Sequential readouts -/

section Readout

variable {m : ℕ} {κ σ : Type} [Fintype κ] [DecidableEq κ]

/-- The law of the readout `read` of `s`. -/
private noncomputable def readLaw {A : Type} (s : DeviceState m κ σ)
    (read : (Fin m → Bool) → A) : PMF A :=
  (POVM.basis.measureDensity s.density s.isDensityMatrix).map (read ∘ Prod.fst)

/-- The conditional state after the outcome `y` of the readout `read` of `s`, made total: it is
`s` itself when `y` has no mass. -/
private noncomputable def condState {A : Type} [DecidableEq A] (s : DeviceState m κ σ)
    (read : (Fin m → Bool) → A) (y : A) : DeviceState m κ σ where
  density := if 0 < (classicalDensityBranch (read ∘ Prod.fst) y s.density).trace.re then
    normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) y s.density) else s.density
  isDensityMatrix := by
    split_ifs with hy
    · exact isDensityMatrix_normalizeDensity
        (classicalDensityBranch_posSemidef _ _ s.isDensityMatrix.posSemidef) hy
    · exact s.isDensityMatrix
  serviceState := s.serviceState

private theorem condState_density {A : Type} [DecidableEq A] (s : DeviceState m κ σ)
    (read : (Fin m → Bool) → A) {y : A}
    (hy : 0 < (classicalDensityBranch (read ∘ Prod.fst) y s.density).trace.re) :
    (condState s read y).density =
      normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) y s.density) := by
  simp only [condState, hy, ↓reduceIte]

/-- A readout is its law, paired with the total conditional state. -/
private theorem measure_eq_map {A : Type} [DecidableEq A] (s : DeviceState m κ σ)
    (read : (Fin m → Bool) → A) :
    s.measure read = (readLaw s read).map (fun y => (y, condState s read y)) := by
  have hR := DeviceState.measure_bind read s (fun y t => PMF.pure (y, t))
  have hR' : (s.measure read).bind (fun p => PMF.pure (p.1, p.2)) = s.measure read :=
    PMF.bind_pure _
  refine hR'.symm.trans (hR.trans ?_)
  refine (congrArg (readLaw s read).bindOnSupport (funext fun y => funext fun hy => ?_)).trans
    (PMF.bindOnSupport_eq_bind (readLaw s read) fun y => PMF.pure (y, condState s read y))
  have hpos := trace_classicalDensityBranch_pos_of_mem_support _ _ s.isDensityMatrix y hy
  exact congrArg (fun t => PMF.pure (y, t))
    (DeviceState.ext (condState_density s read hpos).symm rfl)

/-- **Two readouts in sequence are one joint readout**: reading `f`, then reading `g` on the
conditional state, is reading `x ↦ h (f x) (g x)`, with the same conditional state, when `h` is
injective in both arguments. -/
theorem measure_bind_measure {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : (Fin m → Bool) → A) (g : (Fin m → Bool) → B) (h : A → B → C)
    (hh : ∀ a b a' b', h a b = h a' b' → a = a' ∧ b = b') (s : DeviceState m κ σ) :
    (s.measure f).bind (fun p => (p.2.measure g).map fun q => (h p.1 q.1, q.2)) =
      s.measure (fun x => h (f x) (g x)) := by
  classical
  let H : (Fin m → Bool) → C := fun x => h (f x) (g x)
  have key : ∀ x a b, H x = h a b ↔ f x = a ∧ g x = b := fun x a b =>
    ⟨hh _ _ _ _, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have K1 : ∀ a b (M : Matrix ((Fin m → Bool) × κ) ((Fin m → Bool) × κ) ℂ),
      classicalDensityBranch (g ∘ Prod.fst) b (classicalDensityBranch (f ∘ Prod.fst) a M) =
        classicalDensityBranch (H ∘ Prod.fst) (h a b) M := by
    intro a b M
    ext i j
    simp only [classicalDensityBranch_apply, Function.comp_apply, key]
    by_cases h1 : f i.1 = a <;> by_cases h2 : f j.1 = a <;> by_cases h3 : g i.1 = b <;>
      by_cases h4 : g j.1 = b <;> simp [h1, h2, h3, h4]
  have K0 : ∀ c, (∀ a b, c ≠ h a b) →
      ∀ M : Matrix ((Fin m → Bool) × κ) ((Fin m → Bool) × κ) ℂ,
        classicalDensityBranch (H ∘ Prod.fst) c M = 0 := by
    intro c hc M
    ext i j
    simp only [classicalDensityBranch_apply, Function.comp_apply, Matrix.zero_apply]
    exact ite_eq_right_iff.mpr fun h' => absurd h'.1.symm (hc _ _)
  -- the second readout, from a supported conditional state of the first
  have inner : ∀ a ∈ (readLaw s f).support,
      ((condState s f a).measure g).map (fun q => (h a q.1, q.2)) =
        ((readLaw (condState s f a) g).map (h a)).map (fun c => (c, condState s H c)) := by
    intro a ha
    have hta := trace_classicalDensityBranch_pos_of_mem_support _ _ s.isDensityMatrix a ha
    have hbr : ∀ b, classicalDensityBranch (g ∘ Prod.fst) b (condState s f a).density =
        (classicalDensityBranch (f ∘ Prod.fst) a s.density).trace.re⁻¹ •
          classicalDensityBranch (H ∘ Prod.fst) (h a b) s.density := fun b => by
      rw [condState_density s f hta, normalizeDensity_apply, LinearMap.map_smul_of_tower, K1]
    rw [measure_eq_map, PMF.map_comp, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun b hb => ?_
    have hpos := trace_classicalDensityBranch_pos_of_mem_support _ _
      (condState s f a).isDensityMatrix b hb
    have hpos' := hpos
    rw [hbr, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at hpos'
    have hτ := (mul_pos_iff_of_pos_left (inv_pos.mpr hta)).mp hpos'
    change (h a b, condState (condState s f a) g b) = (h a b, condState s H (h a b))
    refine congrArg (fun t => (h a b, t)) (DeviceState.ext ?_ rfl)
    rw [condState_density _ g hpos, condState_density s H hτ, hbr,
      normalizeDensity_smul (inv_ne_zero hta.ne')]
  -- the law of the joint outcome
  have hC : (readLaw s f).bind (fun a => (readLaw (condState s f a) g).map (h a)) =
      readLaw s H := by
    ext c
    rw [PMF.bind_apply]
    by_cases hc : ∃ a b, c = h a b
    · obtain ⟨a₀, b₀, rfl⟩ := hc
      have hside : ∀ a, a ≠ a₀ → readLaw s f a *
          (readLaw (condState s f a) g).map (h a) (h a₀ b₀) = 0 := fun a ha =>
        mul_eq_zero_of_right _ (by
          rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun b => by
            split_ifs with e; exacts [absurd (hh _ _ _ _ e).1.symm ha, rfl])
      rw [tsum_eq_single a₀ hside]
      · rcases eq_or_ne (readLaw s f a₀) 0 with hz | hz
        · rw [hz, zero_mul]
          have hns : a₀ ∉ (readLaw s f).support := by
            rwa [PMF.mem_support_iff, not_not]
          rw [readLaw, map_measureDensity_basis_apply, ← K1,
            classicalDensityBranch_eq_zero_of_not_mem_support _ _ s.isDensityMatrix a₀ hns]
          simp
        · have hta := trace_classicalDensityBranch_pos_of_mem_support _ _ s.isDensityMatrix a₀
            ((PMF.mem_support_iff _ _).mpr hz)
          rw [PMF.map_apply, tsum_eq_single b₀ fun b hb => by
            split_ifs with e; exacts [absurd (hh _ _ _ _ e).2.symm hb, rfl],
            ite_eq_left_of_eq_true _ _ (eq_self _)]
          simp only [readLaw]
          rw [map_measureDensity_basis_apply (f ∘ Prod.fst),
            map_measureDensity_basis_apply (g ∘ Prod.fst),
            map_measureDensity_basis_apply (H ∘ Prod.fst), condState_density s f hta,
            normalizeDensity_apply, LinearMap.map_smul_of_tower, K1, Matrix.trace_smul,
            Complex.smul_re, smul_eq_mul, ← ENNReal.ofReal_mul hta.le, ← mul_assoc,
            mul_inv_cancel₀ hta.ne', one_mul]
    · have hc' : ∀ a b, c ≠ h a b := fun a b e => hc ⟨a, b, e⟩
      have hR0 : readLaw s H c = 0 := by
        rw [readLaw, map_measureDensity_basis_apply, K0 c hc']
        simp
      rw [hR0]
      refine tsum_eq_zero_iff.mpr fun a => mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun b => by
        split_ifs with e; exacts [absurd e (hc' a b), rfl]
  -- assemble
  change _ = s.measure H
  rw [measure_eq_map s f, PMF.bind_map, measure_eq_map s H, ← hC, PMF.map_bind]
  exact PMF.bind_congr_on_support _ _ _ fun a ha => inner a ha

/-- A readout with a single possible outcome changes nothing. -/
theorem measure_eq_pure_of_subsingleton {A : Type} [DecidableEq A] [Subsingleton A]
    (read : (Fin m → Bool) → A) (y : A) (s : DeviceState m κ σ) :
    s.measure read = PMF.pure (y, s) := by
  refine DeviceState.measure_eq_pure_of_branch read s y ?_
  ext i j
  rw [classicalDensityBranch_apply]
  exact ite_eq_left_iff.mpr fun hn => absurd ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ hn

end Readout

/-! ### Device requests -/

section Device

variable {m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- One single-wire measure request reads that wire. -/
theorem runWith_deviceOracle_requestBit (j : Fin m) (s : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (deviceOracle m Ref)
        (DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary (j : ℕ))) s =
      s.measure (fun x => x j) := by
  have hq : deviceOracle m Ref (.inl .measure, encUnary (j : ℕ)) s =
      (s.measure (fun x => x j)).map (fun p => ([p.1], p.2)) := by
    unfold deviceOracle
    rw [show ((.inl .measure, encUnary (j : ℕ)) : (DeviceOperation ⊕ Empty) × List Bool) =
      (DeviceRequest.measure (m := m) (Operation := Empty) j).encode from rfl,
      deviceWordHandler_encode, deviceHandler_measure]
  simp only [DeviceProgram.requestBit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    hq, PMF.map_comp]
  exact (congrArg (PMF.map · (s.measure fun x => x j)) (funext fun _ => rfl)).trans
    (PMF.map_id _)

/-- **Lowered measurement**: `k` single-wire measure requests at the positions `p` read the `k`
wires at once. -/
theorem runWith_deviceOracle_measureBits (k : ℕ) (p : Fin k → Fin m)
    (s : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (deviceOracle m Ref)
        (measureBits (Ch := Empty) k (fun i => (p i : ℕ))) s =
      s.measure (fun x => x ∘ p) := by
  induction k generalizing s with
  | zero =>
    rw [measure_eq_pure_of_subsingleton _ (Fin.elim0 : Fin 0 → Bool)]
    simp only [measureBits, ProbOracleComp.runWith_pure]
  | succ k ih =>
    simp only [measureBits, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
    rw [runWith_deviceOracle_requestBit]
    simp only [ih]
    refine Eq.trans ?_ ((measure_bind_measure (fun x => x (p 0))
      (fun x => x ∘ fun i => p i.succ) (Fin.cons (α := fun _ => Bool))
      (fun _ _ _ _ e => Fin.cons_injective2 e) s).trans ?_)
    · rfl
    · exact congrArg (fun read => s.measure read) (funext fun x => Fin.cons_self_tail (x ∘ p))

-- The word device can read a wire twice. Read the last wire first, skip the middle wire,
-- and check both the answer order and the final state.
private example :
    ProbOracleComp.runWith (deviceOracle 3 Unit)
        (measureBits (Ch := Empty) 3 ![2, 0, 0]) (basis ![false, false, true]) =
      PMF.pure (![true, false, false], basis ![false, false, true]) := by
  let p : Fin 3 → Fin 3 := ![2, 0, 0]
  have hp : ![2, 0, 0] = (fun i => (p i : ℕ)) := by
    funext i
    fin_cases i <;> rfl
  have hread : ![false, false, true] ∘ p = ![true, false, false] := by
    funext i
    fin_cases i <;> rfl
  rw [hp, runWith_deviceOracle_measureBits 3 p, measure_basis, hread]

/-- **Lowered gate**: a gate request whose code denotes `U` at the positions of `w'` applies `U`
there. -/
theorem runWith_deviceOracle_gate {k : ℕ} (c : PhaseGateCode) (w' : Fin k ↪ Fin m) (U : Gate k)
    (hc : CodeDenotes c (fun i => (w' i : ℕ)) U) (s : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (deviceOracle m Ref) (DeviceProgram.gate (Operation := Empty) c) s =
      PMF.pure ((), s.evolve (place w' U)) := by
  obtain ⟨g, hg, he⟩ := hc.exists_toPlacedGate? (m := m) fun i => (w' i).isLt
  obtain ⟨a, G, W⟩ := g
  obtain ⟨rfl, hGW⟩ := Sigma.mk.inj_iff.mp he
  obtain ⟨rfl, hW⟩ := Prod.mk.inj (eq_of_heq hGW)
  obtain rfl : W = w' := Function.Embedding.ext fun i => Fin.ext (congrFun hW i)
  have hq : deviceOracle m Ref (.inl .gate, encPhaseGateCode c) s =
      PMF.pure ([], s.evolve (place W G)) := by
    unfold deviceOracle
    rw [show ((.inl .gate, encPhaseGateCode c) : (DeviceOperation ⊕ Empty) × List Bool) =
      (DeviceRequest.gate (m := m) (Operation := Empty) c).encode from rfl,
      deviceWordHandler_encode, deviceHandler_gate, DeviceState.instruction_apply]
    change PMF.pure ([], match PhaseGateCode.toPlacedGate? m c with
      | some gate => s.evolve gate.matrix
      | none => s) = _
    rw [hg]
    rfl
  simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, hq, PMF.pure_map]
  rfl

end Device

/-! ### Idle wires -/

section Idle

open scoped ComplexOrder

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The `0/1` matrix of an injective map intertwines two matrices that agree on its image and
vanish off it. -/
private theorem mul_embedMatrix_of_image {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) (A : Matrix X X ℂ)
    (A' : Matrix Y Y ℂ) (h₁ : ∀ a b, A' (f a) (f b) = A a b)
    (h₂ : ∀ i, (∀ a, i ≠ f a) → ∀ b, A' i (f b) = 0) :
    A' * embedMatrix f = embedMatrix f * A := by
  classical
  ext i x
  simp only [embedMatrix, Matrix.mul_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]
  by_cases hi : ∃ a, i = f a
  · obtain ⟨a, rfl⟩ := hi
    simp only [hf.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, h₁]
  · push Not at hi
    rw [h₂ i hi x]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun e => absurd e (hi j)).symm

/-- Appending `b` idle wires to a basis index, with the reference. -/
private abbrev padIndex (a b : ℕ) (Ref : Type) :
    (Fin a → Bool) × Ref → (Fin (a + b) → Bool) × Ref :=
  Prod.map (zeroIndex b) id

private theorem padIndex_injective (a b : ℕ) (Ref : Type) :
    Function.Injective (padIndex a b Ref) :=
  (zeroIndex_injective b).prodMap Function.injective_id

/-- A basis index of `a + b` wires that is not an appended index has a `1` on an appended wire. -/
private theorem exists_natAdd_of_not_zeroIndex {a b : ℕ} (y : Fin (a + b) → Bool)
    (hy : ∀ x, y ≠ zeroIndex b x) : ∃ i : Fin b, y (Fin.natAdd a i) = true := by
  by_contra hn
  push Not at hn
  refine hy (fun i => y (Fin.castAdd b i)) (funext fun j => ?_)
  induction j using Fin.addCases with
  | left i => simp [zeroIndex]
  | right i => simpa [zeroIndex] using hn i

/-- Placing a gate on the first `a` of `a + b` wires, on appended indices. -/
private theorem place_castAdd_zeroIndex {a b k : ℕ} (w : Fin k ↪ Fin a) (U : Gate k)
    (x x' : Fin a → Bool) :
    (place (w.trans (Fin.castAddEmb b)) U : Matrix _ _ ℂ) (zeroIndex b x) (zeroIndex b x') =
      (place w U : Matrix _ _ ℂ) x x' := by
  rw [place_apply, place_apply]
  have hcomp : ∀ z : Fin a → Bool, zeroIndex b z ∘ (w.trans (Fin.castAddEmb b)) = z ∘ w :=
    fun z => funext fun i => by simp [zeroIndex]
  rw [hcomp, hcomp]
  refine if_congr ⟨fun h j hj => ?_, fun h j hj => ?_⟩ rfl rfl
  · have := h (Fin.castAdd b j) fun ⟨i, hi⟩ => hj ⟨i, Fin.castAdd_injective _ _ hi⟩
    simpa [zeroIndex] using this
  · induction j using Fin.addCases with
    | left i =>
      have := h i fun ⟨l, hl⟩ => hj ⟨l, by simp [hl]⟩
      simpa [zeroIndex] using this
    | right i => simp [zeroIndex]

/-- Off the appended indices, a gate on the first `a` wires has no entry into them. -/
private theorem place_castAdd_of_not_zeroIndex {a b k : ℕ} (w : Fin k ↪ Fin a) (U : Gate k)
    (y : Fin (a + b) → Bool) (hy : ∀ x, y ≠ zeroIndex b x) (x' : Fin a → Bool) :
    (place (w.trans (Fin.castAddEmb b)) U : Matrix _ _ ℂ) y (zeroIndex b x') = 0 := by
  obtain ⟨i, hi⟩ := exists_natAdd_of_not_zeroIndex y hy
  rw [place_apply]
  refine ite_eq_right_iff.mpr fun h => absurd (h (Fin.natAdd a i) ?_) ?_
  · rintro ⟨l, hl⟩
    exact Fin.castAdd_ne_natAdd _ _ hl
  · simp [zeroIndex, hi]

/-- Conjugating by the padding isometry preserves the trace. -/
private theorem trace_densityConj_padIndex {a b : ℕ}
    (M : Matrix ((Fin a → Bool) × Ref) ((Fin a → Bool) × Ref) ℂ) :
    (densityConj (embedMatrix (padIndex a b Ref)) M).trace = M.trace := by
  rw [densityConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    embedMatrix_isometry (padIndex_injective a b Ref), Matrix.one_mul]

/-- **A unitary on the register keeps idle wires idle.** -/
theorem zeroExtend_evolve_place {a k : ℕ} (b : ℕ) (w : Fin k ↪ Fin a) (U : Gate k)
    (t : DeviceState a Ref Unit) :
    zeroExtend (t.evolve (place w U)) b =
      (zeroExtend t b).evolve (place (w.trans (Fin.castAddEmb b)) U) := by
  have hcomm : ((place (w.trans (Fin.castAddEmb b)) U : Matrix _ _ ℂ) ⊗ₖ
      (1 : Matrix Ref Ref ℂ)) * embedMatrix (padIndex a b Ref) =
      embedMatrix (padIndex a b Ref) *
        ((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) := by
    refine mul_embedMatrix_of_image (padIndex_injective a b Ref) _ _ ?_ ?_
    · rintro ⟨x, r⟩ ⟨x', r'⟩
      simp only [padIndex, Prod.map_apply, id, kroneckerMap_apply, place_castAdd_zeroIndex]
    · rintro ⟨y, r⟩ hy ⟨x', r'⟩
      have hy' : ∀ x, y ≠ zeroIndex b x := fun x e => hy (x, r) (by rw [e]; rfl)
      simp only [padIndex, Prod.map_apply, id, kroneckerMap_apply,
        place_castAdd_of_not_zeroIndex w U y hy' x', zero_mul]
  exact evolve_map_of_density (place w U) (place (w.trans (Fin.castAddEmb b)) U)
    (fun M => densityConj (embedMatrix (padIndex a b Ref)) M)
    (fun M => by rw [← densityConj_mul, ← densityConj_mul, hcomm])
    (fun s => zeroExtend s b) (fun _ => rfl) (fun _ => rfl) t

/-- **A readout of the register keeps idle wires idle**, and reads the same law. -/
theorem measure_zeroExtend {a k : ℕ} (b : ℕ) (w : Fin k ↪ Fin a)
    (t : DeviceState a Ref Unit) :
    (t.measure (fun x => x ∘ w)).map (fun p => (p.1, zeroExtend p.2 b)) =
      (zeroExtend t b).measure (fun y => y ∘ (w.trans (Fin.castAddEmb b))) := by
  have hread : ∀ x : Fin a → Bool,
      zeroIndex b x ∘ (w.trans (Fin.castAddEmb b)) = x ∘ w :=
    fun x => funext fun i => by simp [zeroIndex]
  have hcomm : ∀ y : Fin k → Bool,
      outcomeProjection ((fun y => y ∘ (w.trans (Fin.castAddEmb b))) ∘ Prod.fst) y *
        embedMatrix (padIndex a b Ref) =
      embedMatrix (padIndex a b Ref) *
        outcomeProjection ((fun x => x ∘ w) ∘ Prod.fst) y := by
    intro y
    rw [outcomeProjection_eq_diagonal, outcomeProjection_eq_diagonal]
    refine mul_embedMatrix_of_image (padIndex_injective a b Ref) _ _ ?_ ?_
    · rintro ⟨x, r⟩ ⟨x', r'⟩
      simp only [diagonal_apply, padIndex, Prod.map_apply, id, Function.comp_apply, hread,
        Prod.mk.injEq, (zeroIndex_injective b).eq_iff]
    · rintro i hi ⟨x', r'⟩
      exact diagonal_apply_ne _ fun e => hi (x', r') e
  refine measure_map_of_density (fun x => x ∘ w) (fun y => y ∘ (w.trans (Fin.castAddEmb b)))
    (fun M => densityConj (embedMatrix (padIndex a b Ref)) M)
    (fun _ _ => by rw [LinearMap.map_smul_of_tower])
    (trace_densityConj_padIndex (b := b)) ?_
    (fun s => zeroExtend s b) (fun _ => rfl) (fun _ => rfl) t
  intro y M
  rw [classicalDensityBranch_eq_densityConj, classicalDensityBranch_eq_densityConj,
    ← densityConj_mul, ← densityConj_mul, hcomm y]

variable {V P : Type} [Wires V] [Wires P]

/-- The wires of `V`, inside `V ⊕ P`, are at the first positions. -/
private theorem trans_inl_wiresEquiv {k : ℕ} (w : Fin k ↪ V) :
    (w.trans (Function.Embedding.inl (β := P))).trans (Wires.equiv (W := V ⊕ P)).toEmbedding =
      (w.trans (Wires.equiv (W := V)).toEmbedding).trans (Fin.castAddEmb (Wires.card P)) := by
  ext i
  rfl

/-- **Idle wires, call by call**: an operation on `V`, with the idle wires `P` appended in `|0⟩`
afterwards, is the operation on `V ⊕ P` with them appended before. -/
theorem closedHandler_zeroExtend (op : QOp V) (t : DeviceState (Wires.card V) Ref Unit) :
    (closedHandler V (.inl op) t).map (fun x => (x.1, zeroExtend x.2 (Wires.card P))) =
      closedHandler (V ⊕ P) (.inl (op.map Function.Embedding.inl))
        (zeroExtend t (Wires.card P)) := by
  obtain ⟨k, w, a⟩ := op
  cases a with
  | unitary U =>
    change PMF.map _ (PMF.pure ((), t.evolve (place (w.trans Wires.equiv.toEmbedding) U))) =
      PMF.pure ((), (zeroExtend t (Wires.card P)).evolve
        (place ((w.trans (Function.Embedding.inl (β := P))).trans
          (Wires.equiv (W := V ⊕ P)).toEmbedding) U))
    rw [PMF.pure_map, trans_inl_wiresEquiv, zeroExtend_evolve_place]
  | measure =>
    change PMF.map _ (t.measure (fun x => x ∘ (w.trans Wires.equiv.toEmbedding))) =
      (zeroExtend t (Wires.card P)).measure (fun x => x ∘ ((w.trans
        (Function.Embedding.inl (β := P))).trans (Wires.equiv (W := V ⊕ P)).toEmbedding))
    rw [trans_inl_wiresEquiv]
    exact measure_zeroExtend _ _ t

/-- **Idle wires stay idle**: running a program on `V` and then appending the idle wires `P` in
`|0⟩` is running it on `V ⊕ P` with them appended first. -/
theorem runWith_closedHandler_zeroExtend {α : Type}
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler V) p ρ).map
        (fun x => (x.1, zeroExtend x.2 (Wires.card P))) =
      ProbOracleComp.runWith (closedHandler (V ⊕ P))
        (ProbOracleComp.simulate (wireMap Function.Embedding.inl) p)
        (zeroExtend ρ (Wires.card P)) := by
  rw [ProbOracleComp.runWith_simulate]
  refine ProbOracleComp.runWith_map_state (closedHandler V)
    (fun q => ProbOracleComp.runWith (closedHandler (V ⊕ P)) (wireMap Function.Embedding.inl q))
    (fun t => zeroExtend t (Wires.card P)) (fun q t => ?_) p ρ
  rcases q with op | ⟨g, _⟩
  · exact (closedHandler_zeroExtend op t).trans (ProbOracleComp.runWith_query _ _ _).symm
  · exact g.elim

end Idle

/-! ### The register among idle wires -/

section Pad

variable {V : Type}

/-- The register placed at `pos` on a device of `m` wires. -/
@[expose]
def posFin (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m) : V ↪ Fin m :=
  ⟨fun v => ⟨pos v, hm v⟩, fun _ _ h => pos.injective (congrArg Fin.val h)⟩

@[simp] theorem posFin_apply (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m) (v : V) :
    (posFin pos m hm v : ℕ) = pos v :=
  rfl

/-- The idle wires of a device of `m` wires carrying a register at `pos`: the positions it does
not use. -/
abbrev PadWire (pos : WirePos V) (m : ℕ) : Type :=
  {j : Fin m // (j : ℕ) ∉ Set.range pos}

/-- A placement of the idle wires (any one: the bridge does not depend on it). -/
@[expose, instance_reducible] noncomputable def padWires (pos : WirePos V) (m : ℕ) :
    Wires (PadWire pos m) :=
  ⟨Nat.card (PadWire pos m), Finite.equivFin _⟩

/-- The register and the idle wires are the device positions. -/
@[expose]
noncomputable def padEquiv (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m) :
    V ⊕ PadWire pos m ≃ Fin m :=
  Equiv.ofBijective (Sum.elim (posFin pos m hm) Subtype.val) <| by
    constructor
    · rintro (v | ⟨j, hj⟩) (v' | ⟨j', hj'⟩) h
      · exact congrArg Sum.inl ((posFin pos m hm).injective h)
      · exact absurd ⟨v, congrArg Fin.val h⟩ hj'
      · exact absurd ⟨v', (congrArg Fin.val h).symm⟩ hj
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases hj : (j : ℕ) ∈ Set.range pos
      · obtain ⟨v, hv⟩ := hj
        exact ⟨.inl v, Fin.ext hv⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩

@[simp] theorem padEquiv_inl (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m) (v : V) :
    padEquiv pos m hm (.inl v) = posFin pos m hm v :=
  rfl

variable [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The register among idle wires**: the state `ρ` of the register `V`, on a device of `m` wires
with `V` at the positions `pos` and every other position an idle wire in `|0⟩`. -/
@[expose]
noncomputable def padState (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (ρ : DeviceState (Wires.card V) Ref Unit) : DeviceState m Ref Unit :=
  letI := padWires pos m
  relabelState (V' := Fin m) (padEquiv pos m hm) (zeroExtend ρ (Wires.card (PadWire pos m)))

/-- **Appending idle wires and moving every wire, along a run**: running a program on `V`, then
appending idle wires `P` in `|0⟩` and moving the wires along `F`, is running the renamed program
from the appended and moved state. -/
private theorem runWith_closedHandler_relabelState_zeroExtend {α P : Type} [hP : Wires P]
    {m : ℕ} (F : V ⊕ P ≃ Fin m)
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler V) p ρ).map
        (fun x => (x.1, relabelState (V' := Fin m) F (zeroExtend x.2 (Wires.card P)))) =
      ProbOracleComp.runWith (closedHandler (Fin m))
        (ProbOracleComp.simulate (wireMap (Function.Embedding.inl.trans F.toEmbedding)) p)
        (relabelState (V' := Fin m) F (zeroExtend ρ (Wires.card P))) := by
  rw [← simulate_wireMap_wireMap, ← runWith_closedHandler_wireMap F,
    ← runWith_closedHandler_zeroExtend, PMF.map_comp]
  rfl

/-- **Placing the register among idle wires, along a run**: running a program on `V` and then
placing the register at `pos` is running the renamed program on the device positions from the
placed state. -/
theorem runWith_closedHandler_padState {α : Type} (pos : WirePos V) (m : ℕ)
    (hm : ∀ v, pos v < m)
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler V) p ρ).map
        (fun x => (x.1, padState pos m hm x.2)) =
      ProbOracleComp.runWith (closedHandler (Fin m))
        (ProbOracleComp.simulate (wireMap (posFin pos m hm)) p) (padState pos m hm ρ) := by
  have hpos : posFin pos m hm =
      (Function.Embedding.inl (β := PadWire pos m)).trans (padEquiv pos m hm).toEmbedding := by
    ext v
    rfl
  rw [hpos]
  exact runWith_closedHandler_relabelState_zeroExtend (hP := padWires pos m) (padEquiv pos m hm)
    p ρ

end Pad

/-! ### The closed bridge -/

section Bridge

variable {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

omit [Wires V] in
/-- One lowered elementary call on the device is the call of the closed device on the device
positions. -/
theorem runWith_deviceOracle_lowerOp (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (op : QOp V) (hop : IsElementaryReq (V := V) (LI := fun _ : Empty => Empty) (.inr (.inl op)))
    (s : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (deviceOracle m Ref) (lowerOp (Ch := Empty) pos op) s =
      closedHandler (Fin m) (.inl (op.map (posFin pos m hm))) s := by
  obtain ⟨k, w, a⟩ := op
  cases a with
  | unitary U =>
    have hU : Elementary U := hop
    rw [lowerOp_unitary pos w hU, runWith_deviceOracle_gate (gateCodeAt U (fun i => pos (w i)))
      (w.trans (posFin pos m hm)) U (codeDenotes_gateCodeAt hU (w.trans pos))]
    rfl
  | measure =>
    exact runWith_deviceOracle_measureBits k (fun i => posFin pos m hm (w i)) s

/-- **The closed device bridge, with the final register**: on a device of `m` wires, with the
register placed at `pos` and every other position an idle wire in `|0⟩`, the lowered program has
the joint law of the typed program and its final register, placed in the same way. `helem` is the
side condition that mirrors `hfit` of `ProbOracleComp.runWith_lowerWith`. -/
theorem runWith_qLowerWith_closed_state {α : Type} (pos : WirePos V) (m : ℕ)
    (hm : ∀ v, pos v < m) (limit : ℕ)
    (program : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq program)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    ProbOracleComp.runWith (deviceOracle m Ref)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim) pos limit
          program) (padState pos m hm ρ) =
      (ProbOracleComp.runWith (closedHandler V) program ρ).map
        (fun x => (x.1, padState pos m hm x.2)) := by
  refine (ProbOracleComp.runWith_simulate (deviceOracle m Ref) _ program _).trans ?_
  rw [runWith_closedHandler_padState, ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_eq_run_interpret _ _ _).trans
    (Eq.trans ?_ (ProbOracleComp.runWith_eq_run_interpret _ _ _).symm)
  congr 1
  refine OracleComp.QueriesSatisfy.interpret_congr helem fun q hq => ?_
  rcases q with n | op | ⟨g, _⟩
  · rfl
  · funext s
    exact (runWith_deviceOracle_lowerOp pos m hm op hq s).trans
      (ProbOracleComp.runWith_query _ _ _).symm
  · exact g.elim

/-- **The closed device bridge**: on a device of `m` wires, with the register placed at `pos` and
every other position an idle wire in `|0⟩`, the lowered program has the output law of the typed
program on its own register. `helem` is the side condition that mirrors `hfit` of
`ProbOracleComp.runWith_lowerWith`. -/
theorem runWith_qLowerWith_closed {α : Type} (pos : WirePos V) (m : ℕ) (hm : ∀ v, pos v < m)
    (limit : ℕ)
    (program : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq program)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    Prod.fst <$> ProbOracleComp.runWith (deviceOracle m Ref)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim) pos limit
          program) (padState pos m hm ρ) =
      Prod.fst <$> ProbOracleComp.runWith (closedHandler V) program ρ := by
  rw [runWith_qLowerWith_closed_state pos m hm limit program helem ρ, PMF.monad_map_eq_map,
    PMF.monad_map_eq_map, PMF.map_comp]
  rfl

end Bridge

/-! ### Single-operation certificates -/

section Certificates

/-- Library infrastructure (no cited result): for a fixed gate `U`, its code at positions computed
in unary polynomial time is computed in polynomial time. The reference code of `U` is a constant;
only its wires move, each to one of the positions. -/
theorem computableInPolyTime_gateCodeAt {α : Type} {input : α ↪ List Bool} {k : ℕ} (U : Gate k)
    {p : α → Fin k → ℕ} (hp : ∀ i, ComputableInPolyTime (fun a => p a i) input encUnary) :
    ComputableInPolyTime (fun a => gateCodeAt U (p a)) input encPhaseGateCode := by
  have hφ : ∀ n, ComputableInPolyTime (fun a => if h : n < k then p a ⟨n, h⟩ else 0) input
      encUnary := by
    intro n
    by_cases h : n < k
    · simpa only [h, dite_true] using hp ⟨n, h⟩
    · simpa only [h, dite_false] using
        ComputableInPolyTime.const (encIn := input) (encOut := encUnary) 0
  have hl : ∀ l : List ℕ, ComputableInPolyTime
      (fun a => l.map fun n => if h : n < k then p a ⟨n, h⟩ else 0) input (encList encUnary) := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const []
    | cons n l ih => exact (ComputableInPolyTime.cons encUnary).comp ((hφ n).prod ih)
  unfold gateCodeAt
  generalize refGateCode U = c
  obtain ⟨b, h, t, cs⟩ := c
  simp only [PhaseGateCode.relabel, GateCode.relabel]
  exact encPhaseGateCode_mk_polyTime (ComputableInPolyTime.const b)
    (encGateCode_mk_polyTime (ComputableInPolyTime.const h) (hφ t) (hl cs))

/-- Library infrastructure (no cited result): for a fixed gate `U`, the encoded code of `U` at
positions computed in unary polynomial time is computed in polynomial time, as a bit string. This
is the form of the gate payload of a device request. -/
theorem computable_gateCodeAt {α : Type} {input : α ↪ List Bool} {k : ℕ} (U : Gate k)
    {p : α → Fin k → ℕ} (hp : ∀ i, ComputableInPolyTime (fun a => p a i) input encUnary) :
    ComputableInPolyTime (fun a => encPhaseGateCode (gateCodeAt U (p a))) input encBits :=
  ComputableInPolyTime.of_enc_eq (computableInPolyTime_gateCodeAt U hp) fun _ => rfl

variable {V Ch : Type} [DecidableEq Ch] [Finite Ch]

/-- Library infrastructure (no cited result): lowering one elementary unitary, on the register
placed at the computed positions `pos a`, is uniform strict oracle PPT when the position of each of
its wires is computed in unary polynomial time. It is one gate request (`lowerOp_unitary`), whose
code is computed by `computable_gateCodeAt`; the empty acknowledgement is never read. -/
theorem isOraclePPTOn_lowerOp_unitary {α : Type} {input : α ↪ List Bool}
    {pos : α → WirePos V} {k : ℕ} (w : Fin k ↪ V) {U : Gate k} (hU : Elementary U)
    (hpos : ∀ i, ComputableInPolyTime (fun a => pos a (w i)) input encUnary) :
    IsOraclePPTOn input encUnit (fun a =>
      lowerOp (Ch := Ch) (pos a) ⟨k, w, .unitary U⟩) := by
  refine IsOraclePPTOn.of_eq ((IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ Ch)
    (.inl .gate) (computable_gateCodeAt U hpos) (.const 0)).map (.const ())) fun a => ?_
  rw [lowerOp_unitary (pos a) w hU]
  rfl

/-- Library infrastructure (no cited result): `k` single-wire measure requests at positions
computed in unary polynomial time are uniform strict oracle PPT. Each request reads one reply
bit. -/
theorem isOraclePPTOn_measureBits {α : Type} {input : α ↪ List Bool} {k : ℕ}
    {p : α → Fin k → ℕ} (hp : ∀ i, ComputableInPolyTime (fun a => p a i) input encUnary) :
    IsOraclePPTOn input (encFinite (Fin k → Bool)) (fun a =>
      measureBits (Ch := Ch) k (p a)) := by
  induction k generalizing α with
  | zero => exact (ComputableInPolyTime.const _).isOraclePPTOn
  | succ k ih =>
    have hword : ComputableInPolyTime (fun a => encUnary (p a 0)) input encBits :=
      (hp 0).of_enc_eq fun _ => rfl
    have hrest := ih (input := encProd input encBool) (p := fun x i => p x.1 i.succ)
      fun i => (hp i.succ).comp (ComputableInPolyTime.fst input encBool)
    have hcons : ComputableInPolyTime (fun x : (α × Bool) × (Fin k → Bool) =>
        (Fin.cons x.1.2 x.2 : Fin (k + 1) → Bool))
        (encProd (encProd input encBool) (encFinite (Fin k → Bool)))
        (encFinite (Fin (k + 1) → Bool)) :=
      (ComputableInPolyTime.of_finite (encIn := encProd encBool (encFinite (Fin k → Bool)))
        (fun y : Bool × (Fin k → Bool) => (Fin.cons y.1 y.2 : Fin (k + 1) → Bool))).comp
        (((ComputableInPolyTime.snd input encBool).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    refine IsOraclePPTOn.of_eq (IsOraclePPTOn.bind_with
      (second := fun a b => (fun rest => (Fin.cons b rest : Fin (k + 1) → Bool)) <$>
        measureBits (Ch := Ch) k (fun i => p a i.succ))
      (DeviceProgram.isOraclePPTOn_requestBit (Operation := Ch) input (.inl .measure) hword)
      (hrest.map_with (f := fun x rest => (Fin.cons x.2 rest : Fin (k + 1) → Bool))
        hcons)) fun a => ?_
    simp only [measureBits, bind_pure_comp]

/-- Library infrastructure (no cited result): lowering one `k`-wire measurement, on the register
placed at the computed positions `pos a`, is uniform strict oracle PPT when the position of each of
its wires is computed in unary polynomial time. -/
theorem isOraclePPTOn_lowerOp_measure {α : Type} {input : α ↪ List Bool}
    {pos : α → WirePos V} {k : ℕ} (w : Fin k ↪ V)
    (hpos : ∀ i, ComputableInPolyTime (fun a => pos a (w i)) input encUnary) :
    IsOraclePPTOn input (encFinite (Fin k → Bool)) (fun a =>
      lowerOp (Ch := Ch) (pos a) ⟨k, w, .measure⟩) :=
  isOraclePPTOn_measureBits hpos

/-- Library infrastructure (no cited result): one lowered call of an elementary unitary, on the
register placed at the computed positions `pos a`, is uniform strict oracle PPT when the position
of each of its wires is computed in unary polynomial time. The parallel of
`WordInterface.isOraclePPTOn_lowerWith_query` for a device unitary. -/
theorem isOraclePPTOn_qLowerWith_unitary {ιI α : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (limit : ℕ)
    {input : α ↪ List Bool} {pos : α → WirePos V} {k : ℕ} (w : Fin k ↪ V) {U : Gate k}
    (hU : Elementary U)
    (hpos : ∀ i, ComputableInPolyTime (fun a => pos a (w i)) input encUnary) :
    IsOraclePPTOn input encUnit (fun a => qLowerWith iI lend (pos a) limit
      (ProbOracleComp.query (spec := QPorts V LI I) (.inl ⟨k, w, .unitary U⟩))) :=
  IsOraclePPTOn.of_eq (isOraclePPTOn_lowerOp_unitary (Ch := iI.Channel) w hU hpos) fun _ =>
    (ProbOracleComp.simulate_query _ _).symm

/-- Library infrastructure (no cited result): one lowered call of a `k`-wire measurement, on the
register placed at the computed positions `pos a`, is uniform strict oracle PPT when the position
of each of its wires is computed in unary polynomial time. The parallel of
`WordInterface.isOraclePPTOn_lowerWith_query` for a device measurement. -/
theorem isOraclePPTOn_qLowerWith_measure {ιI α : Type} {LI I : ιI → Type} (iI : WordInterface I)
    {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i)) (limit : ℕ)
    {input : α ↪ List Bool} {pos : α → WirePos V} {k : ℕ} (w : Fin k ↪ V)
    (hpos : ∀ i, ComputableInPolyTime (fun a => pos a (w i)) input encUnary) :
    IsOraclePPTOn input (encFinite (Fin k → Bool)) (fun a => qLowerWith iI lend (pos a) limit
      (ProbOracleComp.query (spec := QPorts V LI I) (.inl ⟨k, w, .measure⟩))) :=
  IsOraclePPTOn.of_eq (isOraclePPTOn_lowerOp_measure (Ch := iI.Channel) w hpos) fun _ =>
    (ProbOracleComp.simulate_query _ _).symm

end Certificates

end Cslib.Crypto.Protocols.UC.Quantum
