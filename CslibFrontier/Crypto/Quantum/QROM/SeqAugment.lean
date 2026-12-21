/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleMulti

/-!
# Generic Single-Channel Coherent Sequential-Query QROM Augmentation

This module provides a generic coherent `m`-query post-processing augmentation `seqQueryAugment`
for single-channel unitary quantum random-oracle algorithms (`QuantumOracleAlg ι Y W`).

Given a `q`-query algorithm `A` and a causal query schedule
`qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι` (where slot `j` depends only on the adversary's output
register and previously accumulated oracle answers `i < j`), `seqQueryAugment` runs `A` for `q`
queries, saves its output register, and executes `m` additional coherent `addStep` oracle queries
into a fresh `Fin m → Y` accumulator. It is shared by single-channel multi-round Fiat–Shamir
(`CslibFrontier.Crypto.Quantum.QROM.FiatShamirQromAugment`) and Merkle position binding
(`CslibFrontier.Crypto.Quantum.QROM.MerkleQrom`).

**Model scope:** Applies to sequential unitary single-query algorithms (`QuantumOracleAlg`: fixed
query count, table-independent step isometries, single final measurement, no intermediate
measurements, parallel queries, or quantum advice).

## Main definitions

* `Cslib.Crypto.QROM.SeqAugWork`, `Cslib.Crypto.QROM.SeqAugReg`: extended workspace and full
  register basis carrying the saved adversary output and `Fin m → Y` answer accumulator.
* `Cslib.Crypto.QROM.seqAugOrig`, `Cslib.Crypto.QROM.seqAugAcc`: projections onto the saved
  adversary output register and the `m`-slot answer accumulator.
* `Cslib.Crypto.QROM.seqTrueAccAux`: deterministic prefix recurrence recording the first `s` true
  sequential oracle answers for schedule `qf` under oracle table `H`.
* `Cslib.Crypto.QROM.seqQueryAugment`: coherent `(q + m)`-query single-channel augmentation.

## Main results

* `Cslib.Crypto.QROM.seqTrueAcc_apply`, `Cslib.Crypto.QROM.seqTrueAccAux_eq_of_rec`:
  characterization of the completed `m`-slot accumulator for any causal query schedule `qf`.
* `Cslib.Crypto.QROM.seqQueryAugment_queries`, `Cslib.Crypto.QROM.norm_seqQueryAugment_init`:
  query count and initial-state norm preservation.
* `Cslib.Crypto.QROM.seqQueryAugment_runAt_eq`: exact pushforward state after `q + m` queries.
* `Cslib.Crypto.QROM.measureProb_seqQueryAugment_runAt_eq`,
  `Cslib.Crypto.QROM.seqQueryAugment_runAt_support`: Born-probability equivalence and support
  consistency for the accumulated oracle answers.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum

/-- Extended workspace for `seqQueryAugment`: original workspace `W`, saved copy of the adversary's
output register `ι × Y × W`, and an `m`-slot oracle answer accumulator `Fin m → Y`. -/
abbrev SeqAugWork (m : ℕ) (ι Y W : Type*) := W × (ι × Y × W) × (Fin m → Y)

/-- Full register basis type of `seqQueryAugment`. -/
abbrev SeqAugReg (m : ℕ) (ι Y W : Type*) := ι × Y × SeqAugWork m ι Y W

section SeqAugment

variable {m : ℕ} {ι Y W : Type*}

/-- Saved original adversary output register inside `SeqAugReg`. -/
@[expose] def seqAugOrig : SeqAugReg m ι Y W → ι × Y × W
  | (_, _, (_, aCopy, _)) => aCopy

/-- Accumulated `m`-slot oracle answers inside `SeqAugReg`. -/
@[expose] def seqAugAcc : SeqAugReg m ι Y W → Fin m → Y
  | (_, _, (_, _, acc)) => acc

/-- Deterministic prefix recurrence computing the first `s` sequential oracle answers for query
schedule `qf` on adversary output `a` under oracle table `H`, leaving slots `≥ s` at `0`. -/
@[expose] def seqTrueAccAux [Zero Y] (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (a : ι × Y × W) : ℕ → Fin m → Y
  | 0 => fun _ => 0
  | s + 1 =>
    let prev := seqTrueAccAux qf H a s
    if h : s < m then Function.update prev ⟨s, h⟩ (H (qf a prev ⟨s, h⟩)) else prev

/-- Slots at or beyond the current prefix index `s` remain `0` in `seqTrueAccAux`. -/
private theorem seqTrueAccAux_eq_zero_of_le [Zero Y] (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (a : ι × Y × W) (s : ℕ) (j : Fin m) (hj : s ≤ j.val) :
    seqTrueAccAux qf H a s j = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs : s < m := by omega
    simp only [seqTrueAccAux, hs, ↓reduceDIte]
    rw [Function.update_of_ne (Fin.ne_of_val_ne (show j.val ≠ s by omega)), ih (by omega)]

/-- Already populated slots `j < s` remain unchanged at all later prefixes `t ≥ s`. -/
private theorem seqTrueAccAux_stable [Zero Y] (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (a : ι × Y × W) {s t : ℕ} (hst : s ≤ t) (j : Fin m) (hj : j.val < s) :
    seqTrueAccAux qf H a t j = seqTrueAccAux qf H a s j := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · simp only [seqTrueAccAux]
      split_ifs with ht
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (show j.val ≠ t by omega)), ih (by omega)]
      · exact ih (by omega)

/-- For a causal slot schedule at `j`, the completed accumulator satisfies
`acc j = H (qf a acc j)`. -/
theorem seqTrueAcc_apply [Zero Y] (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (a : ι × Y × W) (j : Fin m)
    (hcausal : ∀ acc₁ acc₂, (∀ i : Fin m, i.val < j.val → acc₁ i = acc₂ i) →
      qf a acc₁ j = qf a acc₂ j) :
    seqTrueAccAux qf H a m j = H (qf a (seqTrueAccAux qf H a m) j) := by
  rw [seqTrueAccAux_stable qf H a j.isLt j (Nat.lt_succ_self j.val)]
  simp only [seqTrueAccAux, j.isLt, ↓reduceDIte, Function.update_self]
  exact congrArg H (hcausal _ _ fun i hi =>
    (seqTrueAccAux_stable qf H a (Nat.le_of_lt j.isLt) i hi).symm)

/-- Uniqueness of the completed accumulator: any `f : Fin m → Y` satisfying the same causal
one-round recurrence `f j = H (qf a f j)` coincides with `seqTrueAccAux qf H a m`. -/
theorem seqTrueAccAux_eq_of_rec [Zero Y] (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (a : ι × Y × W) (f : Fin m → Y)
    (hcausal : ∀ (j : Fin m) (acc₁ acc₂ : Fin m → Y),
      (∀ i : Fin m, i.val < j.val → acc₁ i = acc₂ i) → qf a acc₁ j = qf a acc₂ j)
    (hf : ∀ j : Fin m, f j = H (qf a f j)) :
    seqTrueAccAux qf H a m = f := by
  funext ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [seqTrueAcc_apply qf H a ⟨k, hk⟩ (hcausal ⟨k, hk⟩), hf ⟨k, hk⟩]
    exact congrArg H (hcausal ⟨k, hk⟩ _ _ fun i hi => ih i.val hi i.isLt)

private def seqInitEmbed [Zero Y] (x₀ : ι) (w₀ : W) : ι × Y × W → SeqAugReg m ι Y W
  | (x, y, w) => (x, y, (w, (x₀, 0, w₀), fun _ => 0))

private theorem seqInitEmbed_inj [Zero Y] (x₀ : ι) (w₀ : W) :
    Function.Injective (seqInitEmbed (m := m) (Y := Y) x₀ w₀) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩
  rfl

private def seqStageEmbed [Zero Y] (x₀ : ι) (w₀ : W)
    (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι) (H : ι → Y) (s : ℕ) :
    ι × Y × W → SeqAugReg m ι Y W :=
  fun a => (x₀, 0, (w₀, a, seqTrueAccAux qf H a s))

private theorem seqStageEmbed_inj [Zero Y] (x₀ : ι) (w₀ : W)
    (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι) (H : ι → Y) (s : ℕ) :
    Function.Injective (seqStageEmbed x₀ w₀ qf H s) :=
  fun _ _ h => congrArg seqAugOrig h

private def seqSwapAdvEquiv : Equiv.Perm (SeqAugReg m ι Y W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, (x', y', w'), acc)) => (x', y', (w', (x, y, w), acc)))
    (fun (_, _, (_, (_, _, _), _)) => rfl)

private def seqPrepEquiv [DecidableEq ι] (x₀ : ι)
    (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι) (j : Fin m) :
    Equiv.Perm (SeqAugReg m ι Y W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, aCopy, acc)) => (Equiv.swap x₀ (qf aCopy acc j) x, y, (w, aCopy, acc)))
    (fun ⟨_, _, ⟨_, _, _⟩⟩ => by simp only [Equiv.swap_apply_self])

private def seqSwapSlotEquiv (j : Fin m) : Equiv.Perm (SeqAugReg m ι Y W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, aCopy, acc)) => (x, acc j, (w, aCopy, Function.update acc j y)))
    (fun ⟨_, _, ⟨_, _, _⟩⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

private def seqPrepAt [DecidableEq ι] (x₀ : ι)
    (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι) (s : ℕ) :
    Equiv.Perm (SeqAugReg m ι Y W) :=
  if h : s < m then seqPrepEquiv x₀ qf ⟨s, h⟩ else Equiv.refl _

private def seqSaveAt [DecidableEq ι] (x₀ : ι)
    (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι) (s : ℕ) :
    Equiv.Perm (SeqAugReg m ι Y W) :=
  if h : s < m then (seqPrepEquiv x₀ qf ⟨s, h⟩).trans (seqSwapSlotEquiv ⟨s, h⟩) else Equiv.refl _

private def seqAddEquiv {W' : Type*} [AddGroup Y] (H : ι → Y) :
    Equiv.Perm (ι × Y × W') where
  toFun := fun (x, y, w) => (x, y + H x, w)
  invFun := fun (x, y, w) => (x, y - H x, w)
  left_inv := fun ⟨_, _, _⟩ => by simp only [add_sub_cancel_right]
  right_inv := fun ⟨_, _, _⟩ => by simp only [sub_add_cancel]

private theorem valueOracle_addStep_eq_piLpCongrLeft {W' : Type*}
    [Fintype ι] [Fintype Y] [Fintype W'] [AddGroup Y] (H : ι → Y) (ψ : ValueState ι Y W') :
    valueOracle addStep H ψ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (seqAddEquiv H) ψ := by
  ext ⟨x, y, w⟩
  simp [seqAddEquiv]

private def seqAugSplitEquiv :
    SeqAugReg m ι Y W ≃ (ι × Y × W) × ((ι × Y × W) × (Fin m → Y)) where
  toFun := fun (x, y, (w, aCopy, acc)) => ((x, y, w), (aCopy, acc))
  invFun := fun ((x, y, w), (aCopy, acc)) => (x, y, (w, aCopy, acc))
  left_inv := fun (_, _, (_, _, _)) => rfl
  right_inv := fun ((_, _, _), (_, _)) => rfl

private noncomputable def seqLiftOrig [Fintype ι] [Fintype Y] [Fintype W]
    (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) :
    ValueState ι Y (SeqAugWork m ι Y W) →ₗᵢ[ℂ] ValueState ι Y (SeqAugWork m ι Y W) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ seqAugSplitEquiv.symm).toLinearIsometry.comp
    (liftLeftIso U)).comp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ seqAugSplitEquiv).toLinearIsometry

private theorem seqLiftOrig_pushState [Fintype ι] [Fintype Y] [Fintype W] [Zero Y]
    (x₀ : ι) (w₀ : W) (U : ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W) (ψ : ValueState ι Y W) :
    seqLiftOrig (m := m) U (pushState (seqInitEmbed x₀ w₀) ψ) =
      pushState (seqInitEmbed x₀ w₀) (U ψ) := by
  let b₀ : (ι × Y × W) × (Fin m → Y) := ((x₀, 0, w₀), fun _ => 0)
  have hcomp : seqAugSplitEquiv ∘ seqInitEmbed (m := m) x₀ w₀ = (·, b₀) :=
    funext fun ⟨_, _, _⟩ => rfl
  have hlift : liftLeftIso U (pushState (·, b₀) ψ) = pushState (·, b₀) (U ψ) := by
    ext ⟨a, b⟩
    by_cases hb : b = b₀
    · subst hb
      rw [liftLeftIso_apply,
        show (WithLp.toLp 2 fun a' => (pushState (·, b₀) ψ).ofLp (a', b₀)) = ψ from
          PiLp.ext fun a' => pushState_apply_eq (Prod.mk_left_injective b₀) ψ a']
      exact (pushState_apply_eq (Prod.mk_left_injective b₀) (U ψ) a).symm
    · have hnot {φ : ValueState ι Y W} (a' : ι × Y × W) :
          (pushState (·, b₀) φ).ofLp (a', b) = 0 :=
        pushState_apply_of_not_mem φ fun _ h => hb (congrArg Prod.snd h).symm
      simp [hnot, show (WithLp.toLp 2 fun _ : ι × Y × W => (0 : ℂ)) = 0 from rfl]
  simp only [seqLiftOrig, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, piLpCongrLeft_pushState _ (seqInitEmbed_inj x₀ w₀),
    hcomp, hlift, piLpCongrLeft_pushState _ (Prod.mk_left_injective b₀)]
  exact congrArg (pushState · _) (funext fun ⟨_, _, _⟩ => rfl)

private theorem valueOracle_pushState_init [Fintype ι] [Fintype Y] [Fintype W] [AddGroup Y]
    (x₀ : ι) (w₀ : W) (H : ι → Y) (ψ : ValueState ι Y W) :
    valueOracle addStep H (pushState (seqInitEmbed (m := m) x₀ w₀) ψ) =
      pushState (seqInitEmbed (m := m) x₀ w₀) (valueOracle addStep H ψ) := by
  rw [show valueOracle addStep H (pushState (seqInitEmbed (m := m) x₀ w₀) ψ) =
      seqLiftOrig (valueOracle addStep H).toLinearIsometry (pushState (seqInitEmbed x₀ w₀) ψ) from
    PiLp.ext fun ⟨x, y, ⟨w, aCopy, acc⟩⟩ => by simp [seqLiftOrig, seqAugSplitEquiv],
    seqLiftOrig_pushState]
  rfl

/-- Coherent `m`-query post-processing augmentation of a single-channel quantum algorithm `A` at
query count `q`: executes `A` for `q` queries, saves its output register, and sequentially queries
slots `0, …, m - 1` of schedule `qf` into a fresh `Fin m → Y` accumulator (`q + m` queries). -/
noncomputable def seqQueryAugment [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [Zero Y]
    (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) : QuantumOracleAlg ι Y (SeqAugWork m ι Y W) where
  queries := q + m
  init := pushState (seqInitEmbed x₀ w₀) A.init
  unitary k :=
    if k < q then seqLiftOrig (A.unitary k)
    else if k = q then
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (seqSwapAdvEquiv.trans (seqPrepAt x₀ qf 0))).toLinearIsometry.comp
          (seqLiftOrig (A.unitary q))
    else
      let s := k - q - 1
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((seqSaveAt x₀ qf s).trans (seqPrepAt x₀ qf (s + 1)))).toLinearIsometry

/-- `seqQueryAugment` makes exactly `q + m` oracle queries. -/
@[simp] theorem seqQueryAugment_queries [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [Zero Y]
    (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) :
    (seqQueryAugment x₀ w₀ qf A q).queries = q + m := by rfl

/-- `seqQueryAugment` preserves the Euclidean norm of `A.init`. -/
theorem norm_seqQueryAugment_init [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [Zero Y]
    (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) :
    ‖(seqQueryAugment x₀ w₀ qf A q).init‖ = ‖A.init‖ :=
  norm_pushState (seqInitEmbed_inj x₀ w₀) A.init

private theorem seqQueryAugment_phase1 [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y) :
    ∀ t < q, (seqQueryAugment x₀ w₀ qf A q).runAt addStep H t =
      pushState (seqInitEmbed x₀ w₀) (A.runAt addStep H t) := by
  intro t ht
  induction t with
  | zero =>
    simpa only [QuantumOracleAlg.runAt, runValue, seqQueryAugment, ht, ↓reduceIte] using
      seqLiftOrig_pushState (m := m) x₀ w₀ (A.unitary 0) A.init
  | succ t ih =>
    rw [QuantumOracleAlg.runAt, runValue,
      show runValue addStep _ _ H t = _ from ih (Nat.lt_of_succ_lt ht)]
    simp [seqQueryAugment, ht, valueOracle_pushState_init, seqLiftOrig_pushState,
      QuantumOracleAlg.runAt, runValue]

private theorem seqQueryAugment_boundary [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y) :
    (seqQueryAugment x₀ w₀ qf A q).runAt addStep H q =
      pushState (seqPrepAt x₀ qf 0 ∘ seqStageEmbed x₀ w₀ qf H 0) (A.runAt addStep H q) := by
  rw [show (seqQueryAugment x₀ w₀ qf A q).runAt addStep H q =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (seqSwapAdvEquiv.trans (seqPrepAt x₀ qf 0))
        (pushState (seqInitEmbed x₀ w₀) (A.runAt addStep H q)) by
    cases q with
    | zero => simp [QuantumOracleAlg.runAt, runValue, seqQueryAugment, seqLiftOrig_pushState]
    | succ k =>
      rw [QuantumOracleAlg.runAt, runValue, show runValue addStep _ _ H k = _ from
        seqQueryAugment_phase1 x₀ w₀ qf A (k + 1) H k (Nat.lt_succ_self k)]
      simp [seqQueryAugment, valueOracle_pushState_init, seqLiftOrig_pushState,
        QuantumOracleAlg.runAt, runValue],
    piLpCongrLeft_pushState _ (seqInitEmbed_inj x₀ w₀), Equiv.coe_trans, Function.comp_assoc]
  rfl

private theorem seqQueryAugment_step_embed [DecidableEq ι] [AddGroup Y]
    (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (H : ι → Y) (s : ℕ) (hs : s < m) :
    (seqSaveAt x₀ qf s ∘ seqAddEquiv H ∘ seqPrepAt x₀ qf s) ∘ seqStageEmbed x₀ w₀ qf H s =
      seqStageEmbed x₀ w₀ qf H (s + 1) := by
  funext a
  simp [seqPrepAt, seqSaveAt, hs, seqStageEmbed, seqPrepEquiv, seqSwapSlotEquiv, seqAddEquiv,
    Function.Involutive.toPerm, seqTrueAccAux_eq_zero_of_le qf H a s ⟨s, hs⟩ le_rfl,
    seqTrueAccAux]

private theorem seqQueryAugment_phase2 [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y) :
    ∀ s ≤ m, (seqQueryAugment x₀ w₀ qf A q).runAt addStep H (q + s) =
      pushState (seqPrepAt x₀ qf s ∘ seqStageEmbed x₀ w₀ qf H s) (A.runAt addStep H q) := by
  intro s hs
  induction s with
  | zero => simpa only [add_zero] using seqQueryAugment_boundary x₀ w₀ qf A q H
  | succ s ih =>
    have hinj := (seqPrepAt x₀ qf s).injective.comp (seqStageEmbed_inj x₀ w₀ qf H s)
    rw [← Nat.add_assoc, QuantumOracleAlg.runAt, runValue,
      show runValue addStep _ _ H (q + s) = _ from ih (Nat.le_of_lt hs)]
    simp only [seqQueryAugment, show ¬ (q + s + 1 < q) by omega, show q + s + 1 ≠ q by omega,
      ↓reduceIte, show q + s + 1 - q - 1 = s by omega, LinearIsometryEquiv.coe_toLinearIsometry,
      valueOracle_addStep_eq_piLpCongrLeft, piLpCongrLeft_pushState _ hinj,
      piLpCongrLeft_pushState _ ((seqAddEquiv H).injective.comp hinj)]
    simpa only [Equiv.coe_trans, Function.comp_assoc] using
      congrArg (fun f => pushState (seqPrepAt x₀ qf (s + 1) ∘ f) (A.runAt addStep H q))
        (seqQueryAugment_step_embed x₀ w₀ qf H s hs)

/-- Exact state after running `seqQueryAugment` for `q + m` queries: pushes `A.runAt addStep H q`
forward onto the embedding recording `seqTrueAccAux qf H a m`. -/
theorem seqQueryAugment_runAt_eq [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y) :
    (seqQueryAugment x₀ w₀ qf A q).runAt addStep H (q + m) =
      pushState (fun a => (x₀, 0, (w₀, a, seqTrueAccAux qf H a m))) (A.runAt addStep H q) := by
  rw [seqQueryAugment_phase2 x₀ w₀ qf A q H m le_rfl]
  exact congrArg (pushState · _) (funext fun _ => by simp [seqPrepAt, seqStageEmbed])

/-- Born probability of a predicate on `(seqAugOrig e, seqAugAcc e)` after running `seqQueryAugment`
for `q + m` queries equals the corresponding Born probability on `A.runAt addStep H q` with the
accumulated oracle answers `seqTrueAccAux qf H a m`. -/
theorem measureProb_seqQueryAugment_runAt_eq [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y)
    (P : (ι × Y × W) → (Fin m → Y) → Prop)
    [DecidablePred fun e : SeqAugReg m ι Y W => P (seqAugOrig e) (seqAugAcc e)]
    [DecidablePred fun a : ι × Y × W => P a (seqTrueAccAux qf H a m)] :
    measureProb ((seqQueryAugment x₀ w₀ qf A q).runAt addStep H (q + m))
        (univ.filter fun e => P (seqAugOrig e) (seqAugAcc e)) =
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => P a (seqTrueAccAux qf H a m)) := by
  rw [seqQueryAugment_runAt_eq,
    measureProb_pushState (f := fun a => (x₀, 0, (w₀, a, seqTrueAccAux qf H a m)))
      fun _ _ h => congrArg seqAugOrig h]
  exact congrArg (measureProb _) (Finset.filter_congr fun _ _ => Iff.rfl)

/-- Every non-zero output branch of `seqQueryAugment` after `q + m` queries satisfies
`seqAugAcc e = seqTrueAccAux qf H (seqAugOrig e) m`. -/
theorem seqQueryAugment_runAt_support [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W]
    [AddGroup Y] (x₀ : ι) (w₀ : W) (qf : (ι × Y × W) → (Fin m → Y) → Fin m → ι)
    (A : QuantumOracleAlg ι Y W) (q : ℕ) (H : ι → Y) {e : SeqAugReg m ι Y W}
    (hnz : ((seqQueryAugment x₀ w₀ qf A q).runAt addStep H (q + m)).ofLp e ≠ 0) :
    seqAugAcc e = seqTrueAccAux qf H (seqAugOrig e) m := by
  rw [seqQueryAugment_runAt_eq] at hnz
  by_contra hne
  exact hnz (pushState_apply_of_not_mem _ fun a ha => hne (ha ▸ rfl))

end SeqAugment

end Cslib.Crypto.QROM
