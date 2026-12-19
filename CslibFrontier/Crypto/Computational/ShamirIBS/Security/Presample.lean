/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Common
public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.SimHops
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Shamir IBS Security: Game Hop 5 (Saved-Coin Replay and Presampling)

Proves `runWith_shamir_eq_savedShamirReplay` (transitioning from an oracle-PPT program to its
guarded saved-coin replay) and `hop5_simOverwrite_eq_noTargetTyped` (presampling `H₁` units,
signing nonces, and signing challenges into `banksOfVals desc 0 (B + 1)` and matching the typed
`ShamirH2Spec` execution under `OracleComp.countingUniform`).
-/

public section

namespace Cslib.Crypto.ShamirIBS.Internal

open Cslib.Crypto.ShamirIBS Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Saved-coin replay bridge -/

/-- Running `program n pk` against `oracle` agrees with sampling `savedCoinBudget` coins and
interpreting `savedShamirReplay` against `oracle`. -/
theorem runWith_shamir_eq_savedShamirReplay {k : ℕ} {Control : Type}
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {n : ℕ} {pk : List Bool}
    (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    {Store : Type} (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool))
    (s : Store)
    (hcoins : ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
      (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
            (encProd encUnary encBits (n, pk))) s) :
    ProbOracleComp.runWith oracle (program n pk) s =
      (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
        (interpret oracle (savedShamirReplay machine
          (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
          c d keyC keyD (n, pk, coins))).run s := by
  have hmap := congrArg (PMF.map (Prod.map shamirForgeryDecoder.decode id)) hcoins
  have hid : (Prod.map shamirForgeryDecoder.decode (id : Store → Store)) ∘
      Prod.map (⇑encShamirForgery) id = id :=
    funext fun p => Prod.ext (decode_encShamirForgery p.1) rfl
  rw [ProbOracleComp.runWith_map, PMF.map_comp, hid, PMF.map_id, PMF.map_bind] at hmap
  refine hmap.trans (congrArg (PMF.bind _) (funext fun coins => ?_))
  rw [← ProbOracleComp.runWith_map]
  have hrep : (shamirForgeryDecoder.decode <$> machine.runCoins
      (fun op word => ProbOracleComp.query (spec := RawShamirSpec) (op, word))
      (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
      (encProd encUnary encBits (n, pk))) =
      savedShamirReplay machine
        (fun op word => ProbOracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, pk, coins) := by simp [savedShamirReplay, hpk]
  rw [hrep, ProbOracleComp.runWith, runWith_eq_run_interpret,
    interpret_sumHandler_savedShamirReplay]

/-! ### Trailing `H₁` query and slot-indexed presampling state -/

private def withFinishH1
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)) :
    OracleComp RawShamirSpec (List Bool × List Bool × List Bool) := do
  let out ← prog
  let _ ← OracleComp.query (spec := RawShamirSpec) (.hashId, out.1)
  pure out

private theorem isQueryBounded_withFinishH1
    {prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)} {B : ℕ}
    (hB : IsQueryBounded prog B) : IsQueryBounded (withFinishH1 prog) (B + 1) :=
  IsCostBounded.bind hB fun _ =>
    ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by simp)

private theorem simOverwrite_withFinishH1 {w : ℕ} (desc : RSADesc)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (simOverwriteOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      ((interpret (simOverwriteOracle w desc) (withFinishH1 prog)).run st).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2 := by
  simp only [withFinishH1, interp_norm, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨id, msg, sig⟩, s⟩ => ?_)
  simp only [StateT.run, Pure.pure, simOverwriteOracle, shamirSimFinishCheck, pmf_norm]
  have hrep := congrArg (fun m => m.bind fun r =>
      (realH2Query w (hashPoint id (decodeSig sig).1 msg) s.h2Table).bind fun ch =>
        PMF.pure (verifyWord desc.publicKey (zmodUnitToNat (r.1.2 ^ desc.e))
          (challengeVal ch.1) sig && !s.extractLog.contains id &&
          !s.signLog.contains (id, msg)))
    (memoize_repeat (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ) id s.h1Table)
  simpa only [realH1Query, pmf_norm] using hrep.symm

private structure ShamirSlotState (N : ℕ) where
  h1Table : List (List Bool × ℕ × (ZMod N)ˣ)
  h2Table : List ShamirForkEntry
  extractLog : List (List Bool)
  signLog : List (List Bool × List Bool)
  count : ℕ
  used : ℕ

private def slotToSimState {N : ℕ} (s : ShamirSlotState N) : ShamirOracleState N :=
  ⟨s.h1Table.map (fun e => (e.1, e.2.2)), s.h2Table.map (fun e => (e.point, e.challenge)),
    s.extractLog, s.signLog⟩

private def slotToForkState (desc : RSADesc) (s : ShamirSlotState desc.modulus) :
    ShamirForkState :=
  ⟨s.h1Table.map (fun e => ⟨e.1, e.2.1, zmodUnitToNat (e.2.2 ^ desc.e)⟩),
    s.h2Table, s.extractLog, s.signLog, false, s.count, s.used⟩

private def slotH1Step {N : ℕ} (id : List Bool) (u : (ZMod N)ˣ) (s : ShamirSlotState N) :
    (ZMod N)ˣ × ShamirSlotState N :=
  match List.find? (fun e => e.1 == id) s.h1Table with
  | some e => (e.2.2, s)
  | none => (u, { s with h1Table := (id, s.used, u) :: s.h1Table })

@[local simp]
private theorem slotH1Step_h2Table {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) : (slotH1Step k u st).2.h2Table = st.h2Table := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> rfl

@[local simp]
private theorem slotH1Step_extractLog {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) : (slotH1Step k u st).2.extractLog = st.extractLog := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> rfl

@[local simp]
private theorem slotH1Step_signLog {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) : (slotH1Step k u st).2.signLog = st.signLog := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> rfl

@[local simp]
private theorem slotH1Step_count {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) : (slotH1Step k u st).2.count = st.count := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> rfl

@[local simp]
private theorem slotH1Step_used {N : ℕ} (k : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) : (slotH1Step k u st).2.used = st.used := by
  unfold slotH1Step
  cases List.find? (fun e => e.1 == k) st.h1Table <;> rfl

private theorem lookup_map_proj {α β : Type} (k : List Bool) (f : α → List Bool) (g : α → β)
    (l : List α) :
    List.lookup k (l.map fun e => (f e, g e)) = (l.find? fun e => f e == k).map g := by
  rw [List.lookup_eq_map_find?, List.find?_map, Option.map_map]
  simp only [Function.comp_def, BEq.comm]

private theorem unif_bind_slotH1Step {N : ℕ} [NeZero N] (id : List Bool)
    (st : ShamirSlotState N) :
    ((PMF.uniformOfFintype (ZMod N)ˣ).bind fun u =>
        let p := slotH1Step id u st
        PMF.pure (p.1, p.2.h1Table.map fun e => (e.1, e.2.2))) =
      realH1Query N id (st.h1Table.map fun e => (e.1, e.2.2)) := by
  unfold slotH1Step realH1Query
  have hlook := lookup_map_proj id Prod.fst (fun e : List Bool × ℕ × (ZMod N)ˣ => e.2.2) st.h1Table
  cases hf : List.find? (fun e => e.1 == id) st.h1Table <;> rw [hf] at hlook
  · rw [memoize_of_none _ _ _ hlook]
    simp
  · rw [memoize_of_some _ _ _ _ hlook]
    simp [PMF.bind_const]

private theorem realH1Query_slotH1Step {N : ℕ} [NeZero N] (id : List Bool) (u : (ZMod N)ˣ)
    (st : ShamirSlotState N) :
    realH1Query N id ((slotH1Step id u st).2.h1Table.map fun e => (e.1, e.2.2)) =
      PMF.pure ((slotH1Step id u st).1,
        (slotH1Step id u st).2.h1Table.map fun e => (e.1, e.2.2)) := by
  unfold realH1Query slotH1Step
  have hlook := lookup_map_proj id Prod.fst (fun e : List Bool × ℕ × (ZMod N)ˣ => e.2.2) st.h1Table
  cases hf : List.find? (fun e => e.1 == id) st.h1Table <;> rw [hf] at hlook
  · simpa [hf, PMF.monad_pure_eq_pure] using
      memoize_of_some (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) id
        (((id, st.used, u) :: st.h1Table).map fun e => (e.1, e.2.2)) u (by simp)
  · simpa [hf, PMF.monad_pure_eq_pure] using
      memoize_of_some (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) id _ _ hlook

/-! ### Presampled slot oracle and i.i.d. factorization -/

private noncomputable def shamirSlotSampleSource (w : ℕ) (desc : RSADesc) :
    PMF ((ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w) :=
  (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
    (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
      (PMF.uniformOfFintype (BitString w)).bind fun c => PMF.pure (u, r, c)

private noncomputable def simPresampledSlotOracle (w : ℕ) (desc : RSADesc)
    (val : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirSlotState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId =>
      let (u, st₁) := slotH1Step req.2 val.1 st
      PMF.pure (encNat (zmodUnitToNat (u ^ desc.e)), { st₁ with used := st₁.used + 1 })
    | .hashMsg =>
      let (_, st₁) := slotH1Step (idOfHashPoint req.2) val.1 st
      match List.find? (fun e => e.point == req.2) st₁.h2Table with
      | some e => PMF.pure (e.challenge, { st₁ with used := st₁.used + 1 })
      | none =>
        PMF.map (fun ch =>
          (List.ofFn ch, { st₁ with
            h2Table := ShamirForkEntry.mk req.2 (List.ofFn ch) (st₁.count + 1) :: st₁.h2Table
            count := st₁.count + 1, used := st₁.used + 1 }))
          (PMF.uniformOfFintype (BitString w))
    | .extract =>
      let (u, st₁) := slotH1Step req.2 val.1 st
      PMF.pure (encNat (zmodUnitToNat u),
        { st₁ with extractLog := req.2 :: st₁.extractLog, used := st₁.used + 1 })
    | .sign =>
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, st₁) := slotH1Step im.1 val.1 st
      let sig := simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
        (zmodUnitToNat val.2.1) (challengeVal (List.ofFn val.2.2))
      PMF.pure (sig, { st₁ with
        h2Table := ShamirForkEntry.mk (hashPoint im.1 (decodeSig sig).1 im.2)
          (List.ofFn val.2.2) 0 :: st₁.h2Table
        signLog := im :: st₁.signLog, used := st₁.used + 1 })

private noncomputable def simSlotOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirSlotState desc.modulus) PMF (List Bool) :=
  fun st => (shamirSlotSampleSource w desc).bind fun val =>
    simPresampledSlotOracle w desc val req st

private theorem simOverwrite_eq_simSlotOracle {w : ℕ} (desc : RSADesc)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirSlotState desc.modulus) :
    ((interpret (simSlotOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2)) =
      ((interpret (simOverwriteOracle w desc) prog).run (slotToSimState st)).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2 := by
  have hstep : ∀ req (s : ShamirSlotState desc.modulus),
      ((simSlotOracle w desc req s).map fun p => (p.1, slotToSimState p.2)) =
        simOverwriteOracle w desc req (slotToSimState s) := by
    intro ⟨op, word⟩ s
    cases op <;>
      simp only [simSlotOracle, shamirSlotSampleSource, simPresampledSlotOracle,
        simOverwriteOracle, slotToSimState, slotH1Step_h2Table, slotH1Step_extractLog,
        slotH1Step_signLog, pmf_norm]
    · simp only [PMF.bind_const]
      rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ word s]
      simp only [pmf_norm]
    · simp only [PMF.bind_const, touchH1, pmf_norm]
      rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ (idOfHashPoint word) s]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      have hh2 := lookup_map_proj word ShamirForkEntry.point ShamirForkEntry.challenge s.h2Table
      rw [realH2Query]
      cases hf : List.find? (fun e => e.point == word) s.h2Table <;> rw [hf] at hh2
      · rw [memoize_of_none _ _ _ hh2]
        simp [BitString.uniformList, PMF.map, pmf_norm]
      · rw [memoize_of_some _ _ _ _ hh2]
        simp
    · simp only [PMF.bind_const]
      rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ word s]
      simp only [pmf_norm]
    · rw [← @unif_bind_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ _ s]
      simp only [BitString.uniformList, PMF.map, pmf_norm]
      rfl
  rw [← OracleComp.run_interpret_map_state (simSlotOracle w desc) (simOverwriteOracle w desc)
    slotToSimState hstep prog st, PMF.bind_map]
  rfl

private theorem uniformOfFintype_triple_eq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] :
    PMF.uniformOfFintype (α × β × γ) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b =>
        (PMF.uniformOfFintype γ).map fun c => (a, b, c) := by
  rw [← PMF.uniformOfFintype_prod α (β × γ), ← PMF.uniformOfFintype_prod β γ]
  simp only [pmf_norm]

private theorem iid_shamirSlotSampleSource_eq (w : ℕ) (desc : RSADesc) (n : ℕ) :
    Probability.PMF.iid (shamirSlotSampleSource w desc) n =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) n).bind fun rVec =>
          (PMF.uniformOfFintype (Fin n → BitString w)).map fun cVec i =>
            (uVec i, rVec i, cVec i) := by
  have hsrc : shamirSlotSampleSource w desc =
      PMF.uniformOfFintype ((ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w) := by
    simpa only [shamirSlotSampleSource, PMF.map, Function.comp_def] using
      (uniformOfFintype_triple_eq (α := (ZMod desc.modulus)ˣ) (β := (ZMod desc.modulus)ˣ)
        (γ := BitString w)).symm
  let e : ((Fin n → (ZMod desc.modulus)ˣ) × (Fin n → (ZMod desc.modulus)ˣ) ×
      (Fin n → BitString w)) ≃
      (Fin n → (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w) :=
    { toFun := fun ⟨u, r, c⟩ i => (u i, r i, c i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [hsrc, Probability.PMF.iid_uniformOfFintype, Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_map_equiv e, uniformOfFintype_triple_eq]
  simp only [pmf_norm, e, Equiv.coe_fn_mk]

/-! ### Alignment of presampled slot oracle with `shamirTypedStep` and `countingUniform` -/

private def validH1Slots {B : ℕ} (desc : RSADesc)
    (uVec : Fin (B + 1) → (ZMod desc.modulus)ˣ) (st : ShamirSlotState desc.modulus) : Prop :=
  ∀ e ∈ st.h1Table, ∃ h : e.2.1 < B + 1, e.2.2 = uVec ⟨e.2.1, h⟩

private def slotH2TagInv {N : ℕ} (st : ShamirSlotState N) : Prop :=
  st.count ≤ st.used ∧
    ∀ e ∈ st.h2Table,
      (e.tag = 0 → ∃ im ∈ st.signLog, ∃ t : ℕ, e.point = hashPoint im.1 t im.2) ∧
      (e.tag ≠ 0 → 1 ≤ e.tag ∧ e.tag ≤ st.count)

private theorem drop_ofFn_eq_cons {α : Type} {n i : ℕ} (f : Fin n → α) (hi : i < n) :
    List.drop i (List.ofFn f) = f ⟨i, hi⟩ :: List.drop (i + 1) (List.ofFn f) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_ofFn]

section PresampledSlot

variable {w B : ℕ} (desc : RSADesc) (uVec rVec : Fin (B + 1) → (ZMod desc.modulus)ˣ)
  (cVec : Fin (B + 1) → BitString w) (answers : List (List Bool))

local notation "banks0" => banksOfVals desc 0 (B + 1) uVec rVec cVec answers
local notation "samples0" => List.ofFn fun i => (uVec i, rVec i, cVec i)

private theorem shamirEnsureId_slotToForkState (st : ShamirSlotState desc.modulus)
    (hused : st.used < B + 1) (hv : validH1Slots desc uVec st) (id : List Bool) :
    let res := slotH1Step id (uVec ⟨st.used, hused⟩) st
    ∃ (slot : ℕ) (hslot : slot < B + 1),
      shamirEnsureId desc.publicKey banks0 (slotToForkState desc st) id =
        (slot, zmodUnitToNat (res.1 ^ desc.e), slotToForkState desc res.2) ∧
      res.1 = uVec ⟨slot, hslot⟩ ∧ validH1Slots desc uVec res.2 := by
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  unfold shamirEnsureId slotH1Step
  have hfind : List.find? (fun e => e.id == id) (slotToForkState desc st).h1Table =
      (List.find? (fun e => e.1 == id) st.h1Table).map
        (fun e => ⟨e.1, e.2.1, zmodUnitToNat (e.2.2 ^ desc.e)⟩) := by
    simp only [slotToForkState, List.find?_map]
    rfl
  rw [hfind]
  cases hf : List.find? (fun e => e.1 == id) st.h1Table with
  | some e =>
    obtain ⟨hsl, heq⟩ := hv e (List.mem_of_find?_eq_some hf)
    exact ⟨e.2.1, hsl, by simp [hne0, Nat.mod_eq_of_lt (zmodUnitToNat_lt _)], heq, hv⟩
  | none =>
    refine ⟨st.used, hused, ?_, rfl, fun e he => ?_⟩
    · simp only [banksOfVals_uSlots, List.getD_ofFn_of_lt _ hused,
        banksOfVals_targetIdx, List.length_ofFn, hused, ↓reduceIte, hne0, beq_false_of_ne hused.ne,
        Bool.false_eq_true, ← zmodUnitToNat_pow_e,
        Nat.mod_eq_of_lt (zmodUnitToNat_lt _), slotToForkState]
      rfl
    · rcases List.mem_cons.mp he with rfl | he'
      exacts [⟨hused, rfl⟩, hv e he']

private theorem shamirTypedStep_h1_eq_slot (st : ShamirSlotState desc.modulus)
    (hused : st.used < B + 1) (hv : validH1Slots desc uVec st) (req : ShamirOracleOp × List Bool) :
    let val := (uVec ⟨st.used, hused⟩, rVec ⟨st.used, hused⟩, cVec ⟨st.used, hused⟩)
    ((simPresampledSlotOracle w desc val req st).map fun p =>
        (p.1, slotToForkState desc p.2, p.2.count)) =
      PMF.map (fun q => (q.1.1, q.1.2, q.2))
        (shamirStepPMF w desc.publicKey banks0 req (slotToForkState desc st) st.count) := by
  rcases req with ⟨op, word⟩
  have hne0 : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  cases op
  · obtain ⟨_, _, hens, _, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv word
    simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
      shamirStepHashId, hens]
    simp only [simPresampledSlotOracle, slotToForkState, slotH1Step_h2Table, slotH1Step_extractLog,
      slotH1Step_signLog, slotH1Step_count, slotH1Step_used, interp_norm, pmf_norm]
  · obtain ⟨_, _, hens, _, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv (idOfHashPoint word)
    simp only [shamirStepPMF, shamirTypedStep, ↓reduceIte]
    rw [hens]
    simp only [simPresampledSlotOracle, slotToForkState, slotH1Step_h2Table, slotH1Step_extractLog,
      slotH1Step_signLog, slotH1Step_count, slotH1Step_used]
    cases List.find? (fun e => e.point == word) st.h2Table with
    | some _ => simp only [Option.elim_some, interp_norm, pmf_norm]
    | none =>
      simp only [Option.elim_none, interp_norm]
      simp only [OracleComp.countingUniform, StateT.run, pmf_norm]
  · obtain ⟨slot, hslot, hens, hres, _⟩ :=
      shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hused hv word
    simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
      shamirStepExtract, hens]
    simp only [banksOfVals_targetIdx, banksOfVals_uSlots_getD _ _ _ _ _ _ _ hslot,
      beq_false_of_ne hslot.ne, Bool.false_eq_true, ↓reduceIte, hne0, ← hres,
      Nat.mod_eq_of_lt (zmodUnitToNat_lt _), simPresampledSlotOracle, slotToForkState,
      slotH1Step_h2Table, slotH1Step_extractLog, slotH1Step_signLog, slotH1Step_count,
      slotH1Step_used, interp_norm, pmf_norm]
  · obtain ⟨_, _, hens, _, _⟩ := shamirEnsureId_slotToForkState desc uVec rVec cVec answers st
      hused hv ((Decoder.bits.pair Decoder.bits).decode word).1
    simp only [shamirStepPMF, shamirTypedStep, reduceCtorEq, ↓reduceIte, shamirForkStep,
      shamirStepSign, hens]
    simp only [slotToForkState, slotH1Step_h2Table, slotH1Step_extractLog, slotH1Step_signLog,
      slotH1Step_count, slotH1Step_used, banksOfVals, List.getD_ofFn_of_lt _ hused,
      Nat.mod_eq_of_lt (zmodUnitToNat_lt _), hne0, ↓reduceIte,
      simPresampledSlotOracle, interp_norm, pmf_norm]

private theorem simPresampledSlotOracle_preserves (st : ShamirSlotState desc.modulus)
    (hused : st.used < B + 1) (hv : validH1Slots desc uVec st) (hinv : slotH2TagInv st)
    (req : ShamirOracleOp × List Bool) {res : List Bool} {st' : ShamirSlotState desc.modulus}
    (hmem : (res, st') ∈ (simPresampledSlotOracle w desc
      (uVec ⟨st.used, hused⟩, rVec ⟨st.used, hused⟩, cVec ⟨st.used, hused⟩) req st).support) :
    st'.used = st.used + 1 ∧ validH1Slots desc uVec st' ∧ slotH2TagInv st' := by
  have hstep : ∀ id, validH1Slots desc uVec (slotH1Step id (uVec ⟨st.used, hused⟩) st).2 :=
    fun id => by
      unfold slotH1Step
      cases List.find? (fun e => e.1 == id) st.h1Table with
      | some _ => exact hv
      | none =>
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        exacts [⟨hused, rfl⟩, hv e he']
  have hkeep : ∀ {id} {ex : List (List Bool)},
      slotH2TagInv { (slotH1Step id (uVec ⟨st.used, hused⟩) st).2 with
        h2Table := st.h2Table, extractLog := ex,
        used := (slotH1Step id (uVec ⟨st.used, hused⟩) st).2.used + 1 } := fun {id _} =>
    ⟨Nat.le_succ_of_le (by simpa using hinv.1), fun e he => by simpa using hinv.2 e he⟩
  rcases req with ⟨op, word⟩
  cases op <;> simp only [simPresampledSlotOracle, slotH1Step_h2Table] at hmem
  · supp_cases hmem
    exact ⟨by simp, hstep word, hkeep⟩
  · cases hf : List.find? (fun e => e.point == word) st.h2Table <;> rw [hf] at hmem
    · supp_cases hmem
      refine ⟨by simp, hstep (idOfHashPoint word), by simpa using Nat.add_le_add_right hinv.1 1,
        fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨fun hz => False.elim (Nat.succ_ne_zero _ hz), fun _ => ⟨Nat.succ_pos _, le_rfl⟩⟩
      · have he'' := hinv.2 e (by simpa using he')
        exact ⟨fun hz => by simpa using he''.1 hz,
          fun hne => ⟨(he''.2 hne).1, by simpa using Nat.le_succ_of_le (he''.2 hne).2⟩⟩
    · supp_cases hmem
      exact ⟨by simp, hstep (idOfHashPoint word), hkeep⟩
  · supp_cases hmem
    exact ⟨by simp, hstep word, hkeep⟩
  · supp_cases hmem
    set im := (Decoder.bits.pair Decoder.bits).decode word
    refine ⟨by simp, hstep im.1, Nat.le_succ_of_le (by simpa using hinv.1), fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨fun _ => ⟨im, List.mem_cons_self, _, rfl⟩, fun hne => False.elim (hne rfl)⟩
    · have he'' := hinv.2 e (by simpa using he')
      refine ⟨fun hz => ?_, fun hne => by simpa using he''.2 hne⟩
      rcases he''.1 hz with ⟨im', him', t, hpt⟩
      exact ⟨im', by simp [him'], t, hpt⟩

private theorem withSampleList_simPresampled_support {m : ℕ}
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    {α : Type} (prog : OracleComp RawShamirSpec α) (hprog : IsQueryBounded prog m)
    (st : ShamirSlotState desc.modulus) (hused : st.used + m ≤ B)
    (hv : validH1Slots desc uVec st) (hinv : slotH2TagInv st)
    {a : α} {st' : ShamirSlotState desc.modulus}
    {rem' : List ((ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)}
    (hmem : (a, st', rem') ∈ ((interpret (OracleComp.withSampleList fallback
        (simPresampledSlotOracle w desc)) prog).run (st, List.drop st.used samples0)).support) :
    st'.used ≤ st.used + m ∧ rem' = List.drop st'.used samples0 ∧
      validH1Slots desc uVec st' ∧ slotH2TagInv st' := by
  induction hprog generalizing st a with
  | pure a₀ n =>
    supp_cases hmem [interp_norm, pmf_norm]
    exact ⟨Nat.le_add_right _ _, rfl, hv, hinv⟩
  | liftBind q cont n hc ih =>
    have hlt : st.used < B + 1 := by omega
    simp only [interp_norm, pmf_norm, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨b, st₁, rem₁⟩, hb, hcont⟩
    dsimp only [StateT.run, OracleComp.withSampleList] at hb
    rw [drop_ofFn_eq_cons _ hlt, List.headD_cons, List.tail_cons] at hb
    simp only [pmf_norm, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨⟨res, st₁'⟩, hstep, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ : res = b ∧ st₁' = st₁ ∧ List.drop (st.used + 1) samples0 = rem₁ := by
      simpa using heq
    obtain ⟨hu₁, hv₁, hinv₁⟩ :=
      simPresampledSlotOracle_preserves desc uVec rVec cVec st hlt hv hinv q hstep
    rw [← hu₁] at hcont
    obtain ⟨hle, hrem', hv', hinv'⟩ := ih res st₁' (by omega) hv₁ hinv₁ hcont
    exact ⟨by omega, hrem', hv', hinv'⟩

private theorem run_withSampleList_simPresampled_eq_typed {m : ℕ}
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    {α : Type} (prog : OracleComp RawShamirSpec α) (hprog : IsQueryBounded prog m)
    (st : ShamirSlotState desc.modulus) (hused : st.used + m ≤ B)
    (hv : validH1Slots desc uVec st) (hinv : slotH2TagInv st) :
    PMF.map (fun x => (x.1, slotToForkState desc x.2.1, x.2.1.count))
        ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc)) prog).run
          (st, List.drop st.used samples0)) =
      (interpret (m := StateT (ShamirForkState × ℕ) PMF) (fun req p =>
          PMF.map (fun q => (q.1.1, q.1.2, q.2))
            (shamirStepPMF w desc.publicKey banks0 req p.1 p.2))
          prog).run (slotToForkState desc st, st.count) := by
  induction hprog generalizing st with
  | pure a₀ n => simp [interp_norm, pmf_norm]
  | liftBind q cont n hc ih =>
    have hlt : st.used < B + 1 := by omega
    simp only [interp_norm, pmf_norm]
    have hstep := shamirTypedStep_h1_eq_slot desc uVec rVec cVec answers st hlt hv q
    dsimp only [StateT.run] at hstep ⊢
    rw [← hstep]
    simp only [OracleComp.withSampleList, drop_ofFn_eq_cons _ hlt, List.headD_cons,
      List.tail_cons, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    obtain ⟨hu₁, hv₁, hinv₁⟩ :=
      simPresampledSlotOracle_preserves desc uVec rVec cVec st hlt hv hinv q hp
    rw [← hu₁]
    exact ih p.1 p.2 (by omega) hv₁ hinv₁

private theorem slotH2TagInv_tag_ne_zero {N : ℕ} {st : ShamirSlotState N}
    (hinv : slotH2TagInv st) {id msg : List Bool} {t : ℕ} {e : ShamirForkEntry}
    (hf : List.find? (fun entry => entry.point == hashPoint id t msg) st.h2Table = some e)
    (hsgn : !st.signLog.contains (id, msg) = true) : e.tag ≠ 0 := fun hz => by
  rcases (hinv.2 e (List.mem_of_find?_eq_some hf)).1 hz with ⟨im, him, t', hpt⟩
  have heq_pt : e.point = hashPoint id t msg := beq_iff_eq.mp
    (List.find?_some (p := fun entry : ShamirForkEntry => entry.point == hashPoint id t msg) hf)
  have hinj := @hashPoint_injective (im.1, t', im.2) (id, t, msg) (hpt.symm.trans heq_pt)
  have him_eq : im = (id, msg) := Prod.ext (Prod.mk.inj hinj).1 (Prod.mk.inj (Prod.mk.inj hinj).2).2
  exact absurd (him_eq ▸ him) (by simpa using hsgn)

private theorem shamirSimFinish_eq_typedFinish
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (out : List Bool × List Bool × List Bool) (st : ShamirSlotState desc.modulus)
    (hused : st.used ≤ B) (hv : validH1Slots desc uVec st) (hinv : slotH2TagInv st) :
    ((OracleComp.withSampleList fallback (simPresampledSlotOracle w desc) (.hashId, out.1)
        (st, List.drop st.used samples0)).bind
        fun (_, st₂, _) => shamirSimFinishCheck w desc out (slotToSimState st₂)) =
      (shamirFinishPMF w (B + 1) desc.publicKey banks0 out (slotToForkState desc st) st.count).map
        fun ((_, res), _) => decide (0 < res.forkTag) := by
  rcases out with ⟨id, msg, sig⟩
  have hlt : st.used < B + 1 := Nat.lt_succ_of_le hused
  obtain ⟨_, _, hens, _, _⟩ :=
    shamirEnsureId_slotToForkState desc uVec rVec cVec answers st hlt hv id
  have hu := @realH1Query_slotH1Step desc.modulus ⟨desc.modulus_pos.ne'⟩ id
    (uVec ⟨st.used, hlt⟩) st
  simp only [OracleComp.withSampleList, drop_ofFn_eq_cons _ hlt, List.headD_cons, List.tail_cons,
    simPresampledSlotOracle, shamirSimFinishCheck, slotToSimState, slotH1Step_h2Table,
    slotH1Step_extractLog, slotH1Step_signLog, pmf_norm]
  rw [hu, shamirFinishPMF, shamirTypedFinish]
  dsimp only
  rw [hens]
  dsimp only
  simp only [slotToForkState, slotH1Step_h2Table, slotH1Step_extractLog, slotH1Step_signLog,
    slotH1Step_count, pmf_norm]
  set pt := hashPoint id (decodeSig sig).1 msg
  have hh2 := lookup_map_proj pt ShamirForkEntry.point ShamirForkEntry.challenge st.h2Table
  cases hf : List.find? (fun entry => entry.point == pt) st.h2Table with
  | none =>
    rw [hf] at hh2
    rw [realH2Query, memoize_of_none _ _ _ hh2]
    dsimp only [pt] at hf
    simp only [Option.elim_none, interp_norm, BitString.uniformList]
    simp only [OracleComp.countingUniform, StateT.run, PMF.map, pmf_norm, Bool.not_false,
      Bool.true_and]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    have hcntB : st.count ≤ B := hinv.1.trans hused
    generalize (verifyWord desc.publicKey
      (zmodUnitToNat ((slotH1Step id (uVec ⟨st.used, hlt⟩) st).1 ^ desc.e))
      (challengeVal (List.ofFn ch)) sig &&
      !st.extractLog.contains id && !st.signLog.contains (id, msg)) = won
    cases won <;> simp [hcntB]
  | some e =>
    rw [hf] at hh2
    rw [realH2Query, memoize_of_some _ _ _ _ hh2]
    dsimp only [pt] at hf
    simp only [Option.elim_some, interp_norm, PMF.map, pmf_norm, Bool.not_false, Bool.true_and]
    by_cases hsgn : !st.signLog.contains (id, msg) = true
    · have hne := slotH2TagInv_tag_ne_zero hinv hf hsgn
      have hbounds := (hinv.2 e (List.mem_of_find?_eq_some hf)).2 hne
      have hpos : (if e.tag = 0 then (none : Option ℕ) else some (e.tag - 1)).elim 0 (· + 1) =
          e.tag := by
        simp [hne]
        omega
      have h1 : decide (0 < e.tag) = true := decide_eq_true hbounds.1
      have hle : e.tag ≤ B + 1 := by
        have := hinv.1
        omega
      simp only [hpos, h1, decide_eq_true hle, decide_eq_true hbounds.2, Bool.and_true]
      generalize (verifyWord desc.publicKey
        (zmodUnitToNat ((slotH1Step id (uVec ⟨st.used, hlt⟩) st).1 ^ desc.e))
        (challengeVal e.challenge) sig &&
        !st.extractLog.contains id && !st.signLog.contains (id, msg)) = won
      cases won <;> simp [h1]
    · have hmem : (id, msg) ∈ st.signLog := List.contains_iff_mem.mp
        (by cases h : st.signLog.contains (id, msg) <;> simp_all)
      simp [hmem]

private theorem hop5_fixed_vals_eq_typed
    (fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) :
    ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc))
        (withFinishH1 prog)).run (⟨[], [], [], [], 0, 0⟩, samples0)).bind
      (fun p => shamirSimFinishCheck w desc p.1 (slotToSimState p.2.1)) =
      (typedEval w B desc.publicKey banks0 prog initForkState 0).map
        fun ((_, res), _) => decide (0 < res.forkTag) := by
  let st0 : ShamirSlotState desc.modulus := ⟨[], [], [], [], 0, 0⟩
  have hv0 : validH1Slots desc uVec st0 := fun _ h => by cases h
  have hinv0 : slotH2TagInv st0 := ⟨le_rfl, fun _ h => by cases h⟩
  let stepOp : ShamirOracleOp × List Bool → StateT (ShamirForkState × ℕ) PMF (List Bool) :=
    fun req p => PMF.map (fun q => (q.1.1, q.1.2, q.2))
      (shamirStepPMF w desc.publicKey banks0 req p.1 p.2)
  have hrun : PMF.map (fun x => (x.1, slotToForkState desc x.2.1, x.2.1.count))
      ((interpret (OracleComp.withSampleList fallback (simPresampledSlotOracle w desc)) prog).run
        (st0, samples0)) = (interpret stepOp prog).run (initForkState, 0) := by
    simpa only [st0, List.drop_zero, slotToForkState, initForkState, List.map_nil] using
      run_withSampleList_simPresampled_eq_typed desc uVec rVec cVec answers fallback prog hprog
        st0 (by simp [st0]) hv0 hinv0
  have hmap : (interpret OracleComp.countingUniform
        (typedRun w desc.publicKey banks0 prog initForkState)).run 0 =
      PMF.map (fun p => ((p.1, p.2.1), p.2.2))
        ((interpret stepOp prog).run (initForkState, 0)) := by
    simpa only [typedRun, shamirStepPMF, stepOp, StateT.run, pmf_norm] using
      OracleComp.run_interpret_run_interpret
        (fun req => shamirTypedStep (w := w) desc.publicKey banks0 req)
        OracleComp.countingUniform prog initForkState 0
  rw [typedEval, PFunctor.FreeM.bind_eq_bind, interpret_bind, StateT.run_bind,
    Probability.PMF.monad_bind_eq_bind, PMF.map_bind, hmap, ← hrun]
  simp only [withFinishH1, interp_norm, pmf_norm, st0]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  obtain ⟨hused, hrem, hv, hinv⟩ := withSampleList_simPresampled_support desc uVec rVec cVec
    fallback prog hprog st0 (by simp [st0]) hv0 hinv0 (by simpa [st0] using hp)
  rw [show p.2 = (p.2.1, List.drop p.2.1.used samples0) from Prod.ext rfl hrem]
  exact shamirSimFinish_eq_typedFinish desc uVec rVec cVec answers fallback p.1 p.2.1
    (by simpa [st0] using hused) hv hinv

end PresampledSlot

/-- Game hop 5: presamples `H₁` unit slots and signing randomness/challenges into `banksOfVals`
and identifies `simOverwriteOracle` with the no-target `typedEval` execution. -/
theorem hop5_simOverwrite_eq_noTargetTyped {w B : ℕ} (desc : RSADesc)
    (answers : List (List Bool))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hprog : IsQueryBounded prog B) :
    ((interpret (simOverwriteOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun rVec =>
          (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
            (typedEval w B desc.publicKey (banksOfVals desc 0 (B + 1) uVec rVec cVec answers)
              prog initForkState 0).map fun ((_, res), _) => decide (0 < res.forkTag) := by
  let st0 : ShamirSlotState desc.modulus := ⟨[], [], [], [], 0, 0⟩
  let fallback : (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ × BitString w := (1, 1, fun _ => false)
  have hpre := congrArg (fun m => m.bind fun p =>
      shamirSimFinishCheck w desc p.1 (slotToSimState p.2))
    ((isQueryBounded_withFinishH1 hprog).run_interpret_presample
      (shamirSlotSampleSource w desc) fallback (simPresampledSlotOracle w desc) st0)
  have hsim : (fun q state => (shamirSlotSampleSource w desc).bind fun value =>
      simPresampledSlotOracle w desc value q state) = simSlotOracle w desc := rfl
  rw [hsim] at hpre
  simp only [pmf_norm] at hpre
  rw [simOverwrite_withFinishH1, show (⟨[], [], [], []⟩ : ShamirOracleState desc.modulus) =
    slotToSimState st0 from rfl, ← simOverwrite_eq_simSlotOracle desc (withFinishH1 prog) st0,
    ← hpre, iid_shamirSlotSampleSource_eq w desc (B + 1)]
  simp only [pmf_norm]
  exact congrArg (PMF.bind _) (funext fun uVec => congrArg (PMF.bind _) (funext fun rVec =>
    congrArg (PMF.bind _) (funext fun cVec =>
      hop5_fixed_vals_eq_typed desc uVec rVec cVec answers fallback prog hprog)))

end Cslib.Crypto.ShamirIBS.Internal
