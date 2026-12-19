/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Common
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases

/-!
# Shamir IBS Security: Game Hop 6 (Target Identity Slot Guessing and Challenge Embedding)

Proves `hop6_noTarget_le_dyadic_target`: guessing a uniform dyadic target slot `targetIdx` and
re-blinding the `k`-th identity unit via `shiftUnitAt k x` to embed the RSA challenge `y = x ^ e`
loses at most a multiplicative factor `Probability.dyadicSize (B + 1)` while preserving identical
execution whenever `extract` is not queried on the guessed target slot.
-/

public section

namespace Cslib.Crypto.ShamirIBS.Internal

open Cslib.Crypto.ShamirIBS Probability OracleComp Turing.MultiTapeTM
open scoped ENNReal NNReal

@[local simp]
private theorem shamirEnsureId_extractLog (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (shamirEnsureId pk banks st id).2.2.extractLog = st.extractLog := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | none => split_ifs <;> rfl
  | some _ => rfl

@[local simp]
private theorem shamirEnsureId_aborted (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (shamirEnsureId pk banks st id).2.2.aborted = st.aborted := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | none => split_ifs <;> rfl
  | some _ => rfl

@[local simp]
private theorem shamirEnsureId_used (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (shamirEnsureId pk banks st id).2.2.used = st.used := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | none => split_ifs <;> rfl
  | some _ => rfl

private theorem shamirEnsureId_mem_h1Table {pk : RSAPublicKey} {banks : ShamirForkBanks}
    {st : ShamirForkState} {id : List Bool} {e : ShamirH1Entry} (he : e ∈ st.h1Table) :
    e ∈ (shamirEnsureId pk banks st id).2.2.h1Table := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | none => by_cases h : st.used < banks.uSlots.length <;> simp [h, he]
  | some _ => exact he

private theorem typedEval_pure (w B : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (a : List Bool × List Bool × List Bool) (st : ShamirForkState)
    (cnt : ℕ) :
    typedEval w B pk banks (pure a) st cnt = shamirFinishPMF w (B + 1) pk banks a st cnt := by
  simp only [typedEval, typedRun, shamirFinishPMF, interpret_pure, StateT.run_pure,
    PFunctor.FreeM.bind_eq_bind, pure_bind]

private theorem typedEval_liftBind (w B : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (q : ShamirOracleOp × List Bool)
    (cont : List Bool → OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirForkState) (cnt : ℕ) :
    typedEval w B pk banks (OracleComp.query (spec := RawShamirSpec) q >>= cont) st cnt =
      (shamirStepPMF w pk banks q st cnt).bind fun ((res, st'), cnt') =>
        typedEval w B pk banks (cont res) st' cnt' := by
  simp only [typedEval, typedRun, shamirStepPMF, PFunctor.FreeM.bind_eq_bind, interp_norm,
    pmf_norm]
  exact congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

/-! ### Unit-vector re-blinding (`shiftUnitAt`) -/

private noncomputable def shiftUnitAt {N B : ℕ} (k : Fin (B + 1)) (x : (ZMod N)ˣ)
    (uVec : Fin (B + 1) → (ZMod N)ˣ) : Fin (B + 1) → (ZMod N)ˣ :=
  fun i => if i = k then uVec k * x⁻¹ else uVec i

private theorem iid_map_shiftUnitAt {N B : ℕ} [NeZero N] (k : Fin (B + 1)) (x : (ZMod N)ˣ) :
    (Probability.PMF.iid (PMF.uniformOfFintype (ZMod N)ˣ) (B + 1)).map (shiftUnitAt k x) =
      Probability.PMF.iid (PMF.uniformOfFintype (ZMod N)ˣ) (B + 1) := by
  rw [Probability.PMF.iid_uniformOfFintype]
  exact Probability.PMF.uniformOfFintype_map_equiv
    { toFun := shiftUnitAt k x
      invFun := shiftUnitAt k x⁻¹
      left_inv := fun u => by
        funext i
        by_cases hi : i = k <;> simp [shiftUnitAt, hi]
      right_inv := fun u => by
        funext i
        by_cases hi : i = k <;> simp [shiftUnitAt, hi] }

private theorem zmodUnitToNat_shiftUnitAt_pow_e (desc : RSADesc) {B : ℕ}
    (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (uVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (slot : ℕ) (hslot : slot < B + 1) :
    (if slot == k.val then
        (zmodUnitToNat (x ^ desc.e) * powMod desc.modulus
          (zmodUnitToNat (shiftUnitAt k x uVec ⟨slot, hslot⟩)) desc.e) % desc.modulus
      else
        powMod desc.modulus
          (zmodUnitToNat (shiftUnitAt k x uVec ⟨slot, hslot⟩)) desc.e % desc.modulus) =
      powMod desc.modulus (zmodUnitToNat (uVec ⟨slot, hslot⟩)) desc.e % desc.modulus := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  have : NeZero desc.modulus := ⟨hne0⟩
  by_cases hs : slot = k.val
  · have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) = k := Fin.ext hs
    simp only [beq_iff_eq.mpr hs, ↓reduceIte, hfin, shiftUnitAt]
    rw [← zmodUnitToNat_pow_e desc (uVec k * x⁻¹), ← zmodUnitToNat_pow_e desc (uVec k),
      Nat.mod_eq_of_lt (zmodUnitToNat_lt _)]
    have hprod : x ^ desc.e * (uVec k * x⁻¹) ^ desc.e = uVec k ^ desc.e := by
      rw [mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    have hval := congrArg (fun u : (ZMod desc.modulus)ˣ => ZMod.val (u : ZMod desc.modulus)) hprod
    simp only [Units.val_mul, ZMod.val_mul] at hval
    simpa [zmodUnitToNat, hne0] using hval
  · have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) ≠ k := fun h => hs (congrArg Fin.val h)
    simp [beq_false_of_ne hs, shiftUnitAt, hfin]

/-! ### Slot uniqueness invariant and `noSlotExtract` predicate -/

private structure ShamirSlotInv (B : ℕ) (st : ShamirForkState) : Prop where
  used_le : st.used ≤ B
  h1_slots_lt : ∀ e ∈ st.h1Table, e.slot < st.used
  h1_slot_inj : ∀ e₁ ∈ st.h1Table, ∀ e₂ ∈ st.h1Table, e₁.slot = e₂.slot → e₁.id = e₂.id
  h1_id_inj : ∀ e₁ ∈ st.h1Table, ∀ e₂ ∈ st.h1Table, e₁.id = e₂.id → e₁.slot = e₂.slot
  extract_mem : ∀ id ∈ st.extractLog, ∃ e ∈ st.h1Table, e.id = id
  not_aborted : st.aborted = false

private def noSlotExtract (k : ℕ) (st : ShamirForkState) : Prop :=
  ∀ e ∈ st.h1Table, e.slot = k → e.id ∉ st.extractLog

section FixedBanks

variable {w B : ℕ} (desc : RSADesc) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
  (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))

local notation "banksA" => banksOfVals desc 0 (B + 1) uVec rVec cVec answers
local notation "banksB(" k ", " x ")" =>
  banksOfVals desc (zmodUnitToNat (x ^ desc.e)) (Fin.val k)
    (shiftUnitAt k x uVec) rVec cVec answers

private theorem shamirEnsureId_target_eq (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (st : ShamirForkState) (hused : st.used < B + 1) (id : List Bool) :
    shamirEnsureId desc.publicKey banksA st id =
      shamirEnsureId desc.publicKey banksB(k, x) st id := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  unfold shamirEnsureId
  cases st.h1Table.find? (fun entry => entry.id == id) with
  | some _ => rfl
  | none =>
    simp only [Option.elim_none, banksOfVals,
      List.getD_ofFn_of_lt _ hused, List.length_ofFn, hused, ↓reduceIte, hne0,
      beq_false_of_ne hused.ne, Bool.false_eq_true,
      zmodUnitToNat_shiftUnitAt_pow_e desc k x uVec st.used hused]

private theorem shamirEnsureId_slotInv (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st)
    (hused : st.used < B + 1) (id : List Bool) :
    let ens := shamirEnsureId desc.publicKey banksA st id
    ens.1 < B + 1 ∧
      (∃ e ∈ ens.2.2.h1Table, e.id = id ∧ e.slot = ens.1) ∧
      (∀ e ∈ ens.2.2.h1Table, e.slot < st.used + 1) ∧
      (∀ e₁ ∈ ens.2.2.h1Table, ∀ e₂ ∈ ens.2.2.h1Table, e₁.slot = e₂.slot → e₁.id = e₂.id) ∧
      (∀ e₁ ∈ ens.2.2.h1Table, ∀ e₂ ∈ ens.2.2.h1Table, e₁.id = e₂.id → e₁.slot = e₂.slot) ∧
      (∀ id' ∈ ens.2.2.extractLog, ∃ e ∈ ens.2.2.h1Table, e.id = id') := by
  dsimp only
  unfold shamirEnsureId
  cases hf : st.h1Table.find? (fun entry => entry.id == id) with
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hid : e.id = id := beq_iff_eq.mp (List.find?_some (p := fun entry : ShamirH1Entry =>
      entry.id == id) hf)
    exact ⟨(hinv.h1_slots_lt e he).trans hused, ⟨e, he, hid, rfl⟩,
      fun e' he' => (hinv.h1_slots_lt e' he').trans (Nat.lt_succ_self _),
      hinv.h1_slot_inj, hinv.h1_id_inj, hinv.extract_mem⟩
  | none =>
    simp only [Option.elim_none, banksOfVals_uSlots, List.length_ofFn, hused, ↓reduceIte]
    have hno : ∀ e ∈ st.h1Table, e.id ≠ id := fun e he heq => by
      have := List.find?_eq_none.mp hf e he
      simp [heq] at this
    refine ⟨trivial, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun e he => ?_,
      fun e₁ he₁ e₂ he₂ hs => ?_, fun e₁ he₁ e₂ he₂ hi => ?_, fun id' hid' => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      exacts [Nat.lt_succ_self _, (hinv.h1_slots_lt e he').trans (Nat.lt_succ_self _)]
    · rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
        rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact False.elim ((hinv.h1_slots_lt e₂ he₂').ne hs.symm)
      · exact False.elim ((hinv.h1_slots_lt e₁ he₁').ne hs)
      · exact hinv.h1_slot_inj e₁ he₁' e₂ he₂' hs
    · rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
        rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact False.elim (hno e₂ he₂' hi.symm)
      · exact False.elim (hno e₁ he₁' hi)
      · exact hinv.h1_id_inj e₁ he₁' e₂ he₂' hi
    · obtain ⟨e, he, hid⟩ := hinv.extract_mem id' hid'
      exact ⟨e, List.mem_cons_of_mem _ he, hid⟩

private theorem shamirEnsureId_noSlotExtract (k : ℕ) (st : ShamirForkState)
    (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) (hnse : noSlotExtract k st)
    (id : List Bool) :
    noSlotExtract k (shamirEnsureId desc.publicKey banksA st id).2.2 := by
  intro e he hs hex
  have hex' : e.id ∈ st.extractLog := by simpa using hex
  obtain ⟨e₀, he₀, hid₀⟩ := hinv.extract_mem e.id hex'
  unfold shamirEnsureId at he
  cases hf : st.h1Table.find? (fun entry => entry.id == id) with
  | some _ =>
    rw [hf] at he
    exact hnse e he hs hex'
  | none =>
    simp only [hf, Option.elim_none, banksOfVals_uSlots, List.length_ofFn, hused, ↓reduceIte] at he
    rcases List.mem_cons.mp he with rfl | he'
    · have := List.find?_eq_none.mp hf e₀ he₀
      simp [hid₀] at this
    · exact hnse e he' hs hex'

private theorem shamirTypedStep_noTarget_slotInv (k : ℕ) (req : ShamirOracleOp × List Bool)
    (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1) {cnt : ℕ}
    {res : List Bool} {st' : ShamirForkState} {cnt' : ℕ}
    (hmem : ((res, st'), cnt') ∈ (shamirStepPMF w desc.publicKey banksA req st cnt).support) :
    ShamirSlotInv (B + 1) st' ∧ st'.used = st.used + 1 ∧
      (¬ noSlotExtract k st → ¬ noSlotExtract k st') := by
  have hkeep : ∀ (id : List Bool) (st' : ShamirForkState),
      st'.h1Table = (shamirEnsureId desc.publicKey banksA st id).2.2.h1Table →
      (∀ id' ∈ st'.extractLog, id' = id ∨ id' ∈ st.extractLog) →
      (∀ id' ∈ st.extractLog, id' ∈ st'.extractLog) →
      st'.aborted = st.aborted → st'.used = st.used + 1 →
      ShamirSlotInv (B + 1) st' ∧ st'.used = st.used + 1 ∧
        (¬ noSlotExtract k st → ¬ noSlotExtract k st') := by
    intro id st' hh1 hex hex_sub hab huse
    obtain ⟨_, ⟨e₀, he₀, hid₀, _⟩, hsl, hinj1, hinj2, hext⟩ :=
      shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused id
    refine ⟨⟨huse.trans_le hused, fun e he => by simpa [huse] using hsl e (hh1 ▸ he),
      fun e₁ he₁ e₂ he₂ => hinj1 e₁ (hh1 ▸ he₁) e₂ (hh1 ▸ he₂),
      fun e₁ he₁ e₂ he₂ => hinj2 e₁ (hh1 ▸ he₁) e₂ (hh1 ▸ he₂), fun id' hid' => ?_,
      hab.trans hinv.not_aborted⟩, huse, fun hbad hnse => hbad fun e he hs hin =>
        hnse e (hh1 ▸ shamirEnsureId_mem_h1Table he) hs (hex_sub _ hin)⟩
    rcases hex id' hid' with rfl | hid''
    · exact ⟨e₀, hh1 ▸ he₀, hid₀⟩
    · obtain ⟨e, he, hid⟩ := hext id' (by simpa using hid'')
      exact ⟨e, hh1 ▸ he, hid⟩
  rcases req with ⟨op, word⟩
  cases op <;> simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte] at hmem
  · supp_cases hmem [interp_norm, shamirForkStep, shamirStepHashId, pmf_norm]
    exact hkeep word _ rfl (fun _ h => Or.inr (by simpa using h)) (by simp)
      (shamirEnsureId_aborted ..) (by simp)
  · cases hf : (shamirEnsureId desc.publicKey banksA st (idOfHashPoint word)).2.2.h2Table.find?
        (fun entry => entry.point == word) <;> rw [hf] at hmem
    · simp only [Option.elim_none, interp_norm] at hmem
      supp_cases hmem [OracleComp.countingUniform, StateT.run, pmf_norm]
      exact hkeep (idOfHashPoint word) _ rfl (fun _ h => Or.inr (by simpa using h)) (by simp)
        (shamirEnsureId_aborted ..) (by simp)
    · supp_cases hmem [Option.elim_some, interp_norm, pmf_norm]
      exact hkeep (idOfHashPoint word) _ rfl (fun _ h => Or.inr (by simpa using h)) (by simp)
        (shamirEnsureId_aborted ..) (by simp)
  · obtain ⟨hslot, _⟩ := shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused word
    have hne : ((shamirEnsureId desc.publicKey banksA st word).1 == (banksA).targetIdx) = false :=
      beq_false_of_ne hslot.ne
    simp only [shamirForkStep, shamirStepExtract, hne, Bool.false_eq_true, ↓reduceIte,
      interp_norm, pmf_norm] at hmem
    supp_cases hmem
    exact hkeep word _ rfl (fun _ h => by simpa using h) (fun _ h => by simp [h])
      (shamirEnsureId_aborted ..) (by simp)
  · supp_cases hmem [interp_norm, shamirForkStep, shamirStepSign, pmf_norm]
    exact hkeep ((Decoder.bits.pair Decoder.bits).decode word).1 _ rfl
      (fun _ h => Or.inr (by simpa using h)) (by simp) (shamirEnsureId_aborted ..) (by simp)

private theorem shamirTypedStep_target_step_or_bad (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st)
    (hused : st.used < B + 1) (hnse : noSlotExtract k.val st) (cnt : ℕ) :
    (shamirStepPMF w desc.publicKey banksA req st cnt =
        shamirStepPMF w desc.publicKey banksB(k, x) req st cnt ∧
      ∀ p ∈ (shamirStepPMF w desc.publicKey banksA req st cnt).support, noSlotExtract k.val p.1.2) ∨
    (∀ p ∈ (shamirStepPMF w desc.publicKey banksA req st cnt).support,
      ¬ noSlotExtract k.val p.1.2) := by
  have hpres := shamirEnsureId_noSlotExtract desc uVec rVec cVec answers k.val st hinv hused hnse
  have heq_id := shamirEnsureId_target_eq desc uVec rVec cVec answers k x st hused
  rcases req with ⟨op, word⟩
  cases op
  · refine Or.inl ⟨by simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte,
      shamirForkStep, shamirStepHashId, heq_id word], fun p hp => ?_⟩
    supp_cases hp [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
      shamirStepHashId, interp_norm, pmf_norm]
    exact hpres word
  · refine Or.inl ⟨by
        simp only [shamirStepPMF, shamirTypedStep, ↓reduceIte]
        rw [heq_id _],
      fun p hp => ?_⟩
    simp only [shamirStepPMF, shamirTypedStep, ↓reduceIte] at hp
    cases hf : (shamirEnsureId desc.publicKey banksA st (idOfHashPoint word)).2.2.h2Table.find?
        (fun entry => entry.point == word) <;> rw [hf] at hp
    · simp only [Option.elim_none, interp_norm] at hp
      supp_cases hp [OracleComp.countingUniform, StateT.run, pmf_norm]
      exact hpres _
    · supp_cases hp [Option.elim_some, interp_norm, pmf_norm]
      exact hpres _
  · obtain ⟨hslot, ⟨e₀, he₀, hid₀, hs₀⟩, _, _, hinj2, _⟩ :=
      shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused word
    set slot := (shamirEnsureId desc.publicKey banksA st word).1
    have hneA : (slot == (banksA).targetIdx) = false := beq_false_of_ne hslot.ne
    by_cases hsk : slot = k.val
    · refine Or.inr fun p hp => ?_
      simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
        shamirStepExtract, slot, hneA, Bool.false_eq_true, interp_norm, pmf_norm] at hp
      supp_cases hp
      exact fun hbad => hbad e₀ he₀ (hs₀.trans hsk) (hid₀ ▸ List.mem_cons_self)
    · have hneB : ((shamirEnsureId desc.publicKey banksB(k, x) st word).1 ==
          (banksB(k, x)).targetIdx) = false := by
        rw [← heq_id word]
        exact beq_false_of_ne hsk
      have hfin : (⟨slot, hslot⟩ : Fin (B + 1)) ≠ k := fun h => hsk (congrArg Fin.val h)
      refine Or.inl ⟨?_, fun p hp => ?_⟩
      · have hneA' : ((shamirEnsureId desc.publicKey banksA st word).1 == (banksA).targetIdx) =
            false := hneA
        simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
          shamirStepExtract, hneA', hneB, Bool.false_eq_true]
        rw [← heq_id word]
        simp only [show (shamirEnsureId desc.publicKey banksA st word).1 = slot from rfl,
          banksOfVals_uSlots_getD _ _ _ _ _ _ _ hslot, shiftUnitAt, hfin, ↓reduceIte]
      · simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
          shamirStepExtract, slot, hneA, Bool.false_eq_true, interp_norm, pmf_norm] at hp
        supp_cases hp
        intro e he hs hex
        rcases List.mem_cons.mp hex with hword | hex'
        · exact hsk (hs₀.symm.trans ((hinj2 e he e₀ he₀ (hword.trans hid₀.symm)).symm.trans hs))
        · exact hpres word e he hs hex'
  · refine Or.inl ⟨by
      simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte,
        shamirForkStep, shamirStepSign, ← heq_id _]
      rfl,
      fun p hp => ?_⟩
    supp_cases hp [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
      shamirStepSign, interp_norm, pmf_norm]
    exact hpres _

/-! ### Final check properties and induction over query-bounded executions -/

private theorem shamirTypedFinish_support_fields (out : List Bool × List Bool × List Bool)
    (st : ShamirForkState) (cnt : ℕ) {run}
    (hrun : run ∈ (shamirFinishPMF w (B + 1) desc.publicKey banksA out st cnt).support) :
    let ens := shamirEnsureId desc.publicKey banksA st out.1
    run.1.2.slot = ens.1 ∧
      (0 < run.1.2.forkTag → (!ens.2.2.extractLog.contains out.1) = true) := by
  dsimp only [shamirFinishPMF, shamirTypedFinish] at hrun
  set ens := shamirEnsureId desc.publicKey banksA st out.1
  cases hf : ens.2.2.h2Table.find?
      (fun entry => entry.point == hashPoint out.1 (decodeSig out.2.2).1 out.2.1) <;>
    rw [hf] at hrun
  · simp only [Option.elim_none, interp_norm] at hrun
    supp_cases hrun [OracleComp.countingUniform, StateT.run, pmf_norm]
    refine ⟨rfl, fun hpos => ?_⟩
    by_contra hfalse
    simp_all
  · supp_cases hrun [Option.elim_some, interp_norm, pmf_norm]
    refine ⟨rfl, fun hpos => ?_⟩
    by_contra hfalse
    simp_all

private theorem shamirTypedFinish_bad_slot_zero (k : ℕ) (out : List Bool × List Bool × List Bool)
    (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st) (hused : st.used < B + 1)
    (hbad : ¬ noSlotExtract k st) (cnt : ℕ) :
    ((shamirFinishPMF w (B + 1) desc.publicKey banksA out st cnt).map
      fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k)) true = 0 := by
  obtain ⟨e₀, he₀, hs₀, hext₀⟩ : ∃ e ∈ st.h1Table, e.slot = k ∧ e.id ∈ st.extractLog := by
    by_contra hnone
    exact hbad fun e he hs hex => hnone ⟨e, he, hs, hex⟩
  obtain ⟨_, ⟨e₁, he₁, hid₁, hsl₁⟩, _, hinj1, _, _⟩ :=
    shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv hused out.1
  rw [PMF.map_apply, tsum_eq_zero_iff]
  rintro ⟨⟨tag, res⟩, c⟩
  by_cases hr : ((tag, res), c) ∈
      (shamirFinishPMF w (B + 1) desc.publicKey banksA out st cnt).support
  · obtain ⟨hslot, hpos_not⟩ :=
      shamirTypedFinish_support_fields desc uVec rVec cVec answers out st cnt hr
    have hfalse : decide (0 < res.forkTag ∧ res.slot = k) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨hpos, hsk'⟩
      have hid_eq := hinj1 e₁ he₁ e₀ (shamirEnsureId_mem_h1Table he₀)
        (hsl₁.trans ((hslot.symm.trans hsk').trans hs₀.symm))
      have hcontra := hpos_not hpos
      rw [List.contains_iff_mem.mpr (by simpa [← hid₁, hid_eq] using hext₀)] at hcontra
      simp at hcontra
    simp [hfalse]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hr
    simp [hr]

private theorem hop6_bad_run_zero {m : ℕ} (k : ℕ)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st)
    (hused : st.used + m ≤ B) (hbad : ¬ noSlotExtract k st) (cnt : ℕ) :
    ((typedEval w B desc.publicKey banksA prog st cnt).map
      fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k)) true = 0 := by
  induction hprog generalizing st cnt with
  | pure a n =>
    rw [typedEval_pure]
    exact shamirTypedFinish_bad_slot_zero desc uVec rVec cVec answers k a st hinv (by omega)
      hbad cnt
  | liftBind q cont n hc ih =>
    rw [typedEval_liftBind, PMF.map_bind, PMF.bind_apply, tsum_eq_zero_iff]
    rintro ⟨⟨res₁, st₁⟩, cnt₁⟩
    by_cases hp : ((res₁, st₁), cnt₁) ∈ (shamirStepPMF w desc.publicKey banksA q st cnt).support
    · obtain ⟨hinv₁, hu₁, hbad₁⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
        k q st hinv (by omega) hp
      rw [ih res₁ st₁ hinv₁ (by omega) (hbad₁ hbad) cnt₁, mul_zero]
    · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
      simp [hp]

private theorem hop6_fixed_slot_le {m : ℕ} (k : Fin (B + 1)) (x : (ZMod desc.modulus)ˣ)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st)
    (hused : st.used + m ≤ B) (hnse : noSlotExtract k.val st) (cnt : ℕ) :
    ((typedEval w B desc.publicKey banksA prog st cnt).map
        fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k.val)) true ≤
      ((typedEval w B desc.publicKey banksB(k, x) prog st cnt).map
        fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k.val)) true := by
  induction hprog generalizing st cnt with
  | pure a n =>
    simp only [typedEval_pure, shamirFinishPMF, shamirTypedFinish]
    rw [shamirEnsureId_target_eq desc uVec rVec cVec answers k x st (by omega) a.1]
  | liftBind q cont n hc ih =>
    rw [typedEval_liftBind, typedEval_liftBind, PMF.map_bind, PMF.map_bind]
    rcases shamirTypedStep_target_step_or_bad desc uVec rVec cVec answers k x q st hinv
        (by omega) hnse cnt with ⟨heq, hgood⟩ | hbad
    · rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun ⟨⟨res₁, st₁⟩, cnt₁⟩ => ?_
      by_cases hp : ((res₁, st₁), cnt₁) ∈ (shamirStepPMF w desc.publicKey banksA q st cnt).support
      · obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
          k.val q st hinv (by omega) hp
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih res₁ st₁ hinv₁ (by omega) (hgood _ hp) cnt₁) zero_le
      · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
        rw [← heq, hp, zero_mul, zero_mul]
    · refine le_of_eq_of_le ?_ zero_le
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      rintro ⟨⟨res₁, st₁⟩, cnt₁⟩
      by_cases hp : ((res₁, st₁), cnt₁) ∈ (shamirStepPMF w desc.publicKey banksA q st cnt).support
      · obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
          k.val q st hinv (by omega) hp
        rw [hop6_bad_run_zero desc uVec rVec cVec answers k.val (cont res₁) (hc res₁)
          st₁ hinv₁ (by omega) (hbad _ hp) cnt₁, mul_zero]
      · simp only [PMF.mem_support_iff, ne_eq, not_not] at hp
        simp [hp]

private theorem hop6_noTarget_slot_lt {m : ℕ}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog m) (st : ShamirForkState) (hinv : ShamirSlotInv (B + 1) st)
    (hused : st.used + m ≤ B) (cnt : ℕ) {run : (Option ℕ × ShamirForkResult) × ℕ}
    (hmem : run ∈ (typedEval w B desc.publicKey banksA prog st cnt).support) :
    run.1.2.slot < B + 1 := by
  induction hprog generalizing st cnt with
  | pure a n =>
    rw [typedEval_pure] at hmem
    obtain ⟨hslot, _⟩ := shamirEnsureId_slotInv desc uVec rVec cVec answers st hinv (by omega) a.1
    exact (shamirTypedFinish_support_fields desc uVec rVec cVec answers a st cnt hmem).1 ▸ hslot
  | liftBind q cont n hc ih =>
    rw [typedEval_liftBind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨⟨res₁, st₁⟩, cnt₁⟩, hp, hcont⟩
    obtain ⟨hinv₁, hu₁, _⟩ := shamirTypedStep_noTarget_slotInv desc uVec rVec cVec answers
      0 q st hinv (by omega) hp
    exact ih res₁ st₁ hinv₁ (by omega) cnt₁ hcont

end FixedBanks

private theorem pmf_map_forkTag_le_sum_slot {B : ℕ} (μ : PMF ((Option ℕ × ShamirForkResult) × ℕ))
    (hlt : ∀ run ∈ μ.support, run.1.2.slot < B + 1) :
    (μ.map fun ((_, res), _) => decide (0 < res.forkTag)) true ≤
      ∑ k : Fin (B + 1), (μ.map fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k.val))
        true := by
  simp only [PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun ⟨⟨tag, res⟩, c⟩ => ?_
  by_cases hr : ((tag, res), c) ∈ μ.support
  · by_cases htag : 0 < res.forkTag
    · let k0 : Fin (B + 1) := ⟨res.slot, hlt _ hr⟩
      simpa [htag, k0] using Finset.single_le_sum
        (f := fun k : Fin (B + 1) => if 0 < res.forkTag ∧ res.slot = k.val then μ ((tag, res), c)
          else 0) (fun _ _ => zero_le) (Finset.mem_univ k0)
    · simp [htag]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hr
    simp [hr]

private theorem sum_fin_le_dyadic_bind {m : ℕ} (f : ℕ → PMF Bool) :
    ∑ k : Fin m, f k.val true ≤
      (Probability.dyadicSize m : ℝ≥0∞) *
        ((ProbComp.eval (ProbComp.sampleDyadicIndex m)).bind f) true := by
  have hcast : ∑ k : Fin m, f k.val true ≤
      ∑ idx : Fin (Probability.dyadicSize m), f idx.val true := by
    let emb : Fin m → Fin (Probability.dyadicSize m) :=
      Fin.castLE (Probability.lt_dyadicSize m).le
    rw [show ∑ k : Fin m, f k.val true = ∑ idx ∈ Finset.univ.image emb, f idx.val true from by
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
      rfl]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine hcast.trans_eq ?_
  rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos m).ne')
      (ENNReal.natCast_ne_top _), one_mul]

/-- Game hop 6: bounds the no-target `typedEval` winning probability by
`dyadicSize (B + 1)` times the target-slot `typedEval` winning probability with `y = x ^ e`
embedded at a dyadic random target slot `targetIdx`. -/
theorem hop6_noTarget_le_dyadic_target {w B : ℕ} (desc : RSADesc) (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B)
    (rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (cVec : Fin (B + 1) → BitString w)
    (x : (ZMod desc.modulus)ˣ) :
    ((Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
      (typedEval w B desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
        prog initForkState 0).map fun ((_, res), _) => decide (0 < res.forkTag)) true ≤
      (Probability.dyadicSize (B + 1) : ℝ≥0∞) *
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
          (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
            (typedEval w B desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx
              uVec rVec cVec answers) prog initForkState 0).map
              fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = targetIdx)) true := by
  let _ : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  have hinv0 : ShamirSlotInv (B + 1) initForkState :=
    ⟨Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), rfl⟩
  let uIID := Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)
  let evalNo := fun uVec =>
    typedEval w B desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers) prog
      initForkState 0
  let fTgt : ℕ → PMF Bool := fun idx =>
    uIID.bind fun uVec =>
      (typedEval w B desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) idx
        uVec rVec cVec answers) prog initForkState 0).map
        fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = idx)
  refine (?_ : (uIID.bind fun uVec => (evalNo uVec).map fun ((_, res), _) =>
      decide (0 < res.forkTag)) true ≤ ∑ k : Fin (B + 1), fTgt k.val true).trans
    (sum_fin_le_dyadic_bind fTgt)
  rw [PMF.bind_apply]
  calc _ ≤ ∑' uVec, uIID uVec * ∑ k : Fin (B + 1),
          ((evalNo uVec).map fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k.val))
            true :=
        tsum_le_tsum fun uVec => mul_le_mul_of_nonneg_left
          (pmf_map_forkTag_le_sum_slot _ fun _ hr => hop6_noTarget_slot_lt desc uVec rVec cVec
            answers prog hprog initForkState hinv0 (by simp [initForkState]) 0 hr) zero_le
    _ = ∑ k : Fin (B + 1), (uIID.bind fun uVec =>
          (evalNo uVec).map fun ((_, res), _) =>
            decide (0 < res.forkTag ∧ res.slot = k.val)) true := by
        simp_rw [Finset.mul_sum, PMF.bind_apply]
        rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ ∑ k : Fin (B + 1), fTgt k.val true := Finset.sum_le_sum fun k _ => by
        calc _ ≤ (uIID.bind fun uVec =>
              (typedEval w B desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) k.val
                (shiftUnitAt k x uVec) rVec cVec answers) prog initForkState 0).map
                fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = k.val)) true := by
              rw [PMF.bind_apply, PMF.bind_apply]
              exact tsum_le_tsum fun uVec => mul_le_mul_of_nonneg_left
                (hop6_fixed_slot_le desc uVec rVec cVec answers k x prog hprog initForkState
                  hinv0 (by simp [initForkState]) (fun _ h => by cases h) 0) zero_le
          _ = fTgt k.val true := by
              conv_rhs =>
                dsimp only [fTgt, uIID]
                rw [← iid_map_shiftUnitAt k x]
              rw [PMF.bind_map]
              rfl

end Cslib.Crypto.ShamirIBS.Internal
