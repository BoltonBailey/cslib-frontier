/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Common
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Shamir IBS Security: Game Hop 7 (Target-Slot Forking Lemma and RSA Root Extraction)

Proves `hop7_ideal_toReal_le`: bounds the target-slot winning probability of `shamirTypedProgram`
against the real `rsaUnitInversionGame` success probability of `shamirToRSAInverterImpl`, using the
general forking lemma (`OracleComp.toReal_le_add_sqrt_fork_of_le`), two-pass transcript alignment
(`H2ForkInv`), algebraic RSA root extraction (`forkExtractKeyWord_pow_modEq` +
`unblind_eq_of_pow_modEq`), and statistical closeness between ideal uniform unit banks and
`sampleNonceWord` banks (`closeTo_idealRSAUnitGame_real`).
-/

public section

namespace Cslib.Crypto.ShamirIBS.Internal

open Cslib.Crypto.ShamirIBS Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### First-stage reduction state and target-slot forking program -/

/-- First-stage random state sampled before the two `H₂` answer banks in the forking reduction. -/
structure ShamirFirstState (c d keyC keyD n w : ℕ) where
  /-- Sampled RSA key description. -/
  desc : RSADesc
  /-- Random RSA unit preimage `x` with challenge `y = x ^ e`. -/
  x : (ZMod desc.modulus)ˣ
  /-- Saved random coin tape for replay. -/
  tape : List Bool
  /-- Guessed dyadic target identity slot index. -/
  targetIdx : ℕ
  /-- Presampled identity unit slots. -/
  uVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ
  /-- Presampled signing nonce units. -/
  rVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ
  /-- Presampled simulated signing challenges. -/
  cVec : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w

/-- Assemble `ShamirForkBanks` from a `ShamirFirstState` and an `H₂` answer list. -/
@[expose] def ShamirFirstState.banks {c d keyC keyD n w : ℕ}
    (s : ShamirFirstState c d keyC keyD n w) (answers : List (List Bool)) : ShamirForkBanks :=
  banksOfVals s.desc (zmodUnitToNat (s.x ^ s.desc.e)) s.targetIdx s.uVec s.rVec s.cVec answers

/-- Assemble `ShamirForkBanks` from a `ShamirFirstState` with placeholder empty `H₂` answers. -/
@[expose] def ShamirFirstState.zeroBanks {c d keyC keyD n w : ℕ}
    (s : ShamirFirstState c d keyC keyD n w) : ShamirForkBanks :=
  s.banks (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])

/-- First-stage joint distribution over RSA key, challenge preimage, replay tape, target slot,
and presampled unit/signing banks. -/
@[expose] noncomputable def shamirFirstDist (gen : RSAGen) (c d keyC keyD n : ℕ)
    (challengeWidth : ℕ → ℕ) :
    PMF (ShamirFirstState c d keyC keyD n (challengeWidth n)) := do
  let B := savedCoinBudget c d keyC keyD n
  let desc ← gen n
  let x ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let tape ← BitString.uniformList B
  let targetIdx ← ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))
  let uVec ← Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)
  let rVec ← Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)
  let cVec ← PMF.uniformOfFintype (Fin (B + 1) → BitString (challengeWidth n))
  return ⟨desc, x, tape, targetIdx, uVec, rVec, cVec⟩

private abbrev ofFnBits {m w : ℕ} (v : Fin m → BitString w) : List (List Bool) :=
  List.ofFn fun i => List.ofFn (v i)

private def withAnswers (b : ShamirForkBanks) (answers : List (List Bool)) : ShamirForkBanks :=
  ⟨b.y, b.targetIdx, b.uSlots, b.signNonces, b.signChals, answers⟩

private theorem shamirTypedStep_withAnswers {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (answers : List (List Bool)) :
    shamirTypedStep (w := w) pk (withAnswers banks answers) =
      shamirTypedStep (w := w) pk banks := by
  funext ⟨op, word⟩ st
  cases op <;>
    simp only [shamirTypedStep, shamirForkStep, shamirStepHashId, shamirStepExtract,
      shamirStepSign, withAnswers, reduceCtorEq, ↓reduceIte]
  all_goals rfl

private theorem isQueryBounded_interpret_shamirTypedStep {w B : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) {α : Type} (prog : OracleComp RawShamirSpec α)
    (hprog : OracleComp.IsQueryBounded prog B) (st : ShamirForkState) :
    OracleComp.IsQueryBounded (typedRun w pk banks prog st) B := by
  induction hprog generalizing st with
  | pure a m => exact .pure _ _
  | @liftBind q cont m _ ih =>
    simp only [typedRun, interpret_bind, interpret_query, StateT.run_bind]
    change OracleComp.IsCostBounded (fun _ => 1)
      ((shamirTypedStep (w := w) pk banks q st) >>= fun p =>
        typedRun w pk banks (cont p.1) p.2) (m + 1)
    dsimp only [shamirTypedStep]
    split_ifs with hq
    · cases ((shamirEnsureId pk banks st (idOfHashPoint q.2)).2.2.h2Table.find?
        (fun entry => entry.point == q.2)) with
      | none =>
        simp only [Option.elim, ← bind_pure_comp, bind_assoc, pure_bind]
        exact .liftBind _ _ m fun _ => ih _ _
      | some _ =>
        simp only [Option.elim, pure_bind]
        exact (ih _ _).mono (Nat.le_succ m)
    · simp only [pure_bind]
      exact (ih _ _).mono (Nat.le_succ m)

private theorem isQueryBounded_shamirTypedFinish {w : ℕ} (len : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (out : (List Bool × List Bool × List Bool) × ShamirForkState) :
    OracleComp.IsQueryBounded (shamirTypedFinish (w := w) len pk banks out) 1 := by
  rcases out with ⟨⟨id, msg, sig⟩, st⟩
  dsimp only [shamirTypedFinish]
  cases ((shamirEnsureId pk banks st id).2.2.h2Table.find? _) with
  | none =>
    simp only [Option.elim, ← bind_pure_comp]
    exact .liftBind _ _ 0 fun _ => .pure _ _
  | some _ => exact .pure _ _

section MachineProg

variable {k w : ℕ} {Control : Type}
  (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD n : ℕ)

private def shamirTargetForkProgram (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) : OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  (fun r => (if r.2.slot == banks.targetIdx then r.1 else none, r.2)) <$>
    shamirTypedProgram machine c d keyC keyD n pk banks tape

private theorem shamirTypedProgram_withAnswers (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (List Bool)) (tape : List Bool) (hlen : answers.length = banks.answers.length) :
    shamirTypedProgram (w := w) machine c d keyC keyD n pk (withAnswers banks answers) tape =
      shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape := by
  dsimp only [shamirTypedProgram]
  have hfin : shamirTypedFinish (w := w) (withAnswers banks answers).answers.length pk
      (withAnswers banks answers) = shamirTypedFinish (w := w) banks.answers.length pk banks := by
    funext ⟨⟨id, msg, sig⟩, st⟩
    simp only [shamirTypedFinish, withAnswers, hlen]
    rfl
  simp only [shamirTypedStep_withAnswers, hfin]

private theorem isQueryBounded_shamirTypedProgram (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) :
    OracleComp.IsQueryBounded
      (shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape)
      (savedCoinBudget c d keyC keyD n + 1) :=
  OracleComp.IsCostBounded.bind
    (isQueryBounded_interpret_shamirTypedStep pk banks _
      (isQueryBounded_rawSavedShamirReplay machine c d keyC keyD n (encRSAPublicKey pk) tape) _)
    (isQueryBounded_shamirTypedFinish banks.answers.length pk banks)

private theorem isQueryBounded_shamirTargetForkProgram (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (tape : List Bool) :
    OracleComp.IsQueryBounded
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n pk banks tape)
      (savedCoinBudget c d keyC keyD n + 1) := by
  rw [shamirTargetForkProgram]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_shamirTypedProgram machine c d keyC keyD n pk banks tape)

end MachineProg

/-! ### `H₁` stability and `H₂` fork-query transcript invariant -/

section ForkTranscript

variable (pk : RSAPublicKey) (banks : ShamirForkBanks)

private abbrev targetIdVal (pk : RSAPublicKey) (banks : ShamirForkBanks) : ℕ :=
  (banks.y * powMod pk.N (banks.uSlots.getD banks.targetIdx 1) pk.e) % pk.N

private def H1EntryTargetOk (e : ShamirH1Entry) : Prop :=
  (0 < pk.N → e.idVal < pk.N) ∧ e.slot < banks.uSlots.length ∧
    (e.slot = banks.targetIdx → 0 < pk.N → e.idVal = targetIdVal pk banks)

private def H1Stable (st₁ st₂ : ShamirForkState) : Prop :=
  (∀ k e, st₁.h1Table.find? (fun x => x.id == k) = some e →
    st₂.h1Table.find? (fun x => x.id == k) = some e) ∧
    st₁.used ≤ st₂.used ∧ (banks.uSlots.length ≤ st₁.used → st₂.h1Table = st₁.h1Table)

private structure ShamirEnsureSpec (st : ShamirForkState) (r : ℕ × ℕ × ShamirForkState) : Prop where
  stab : H1Stable banks st r.2.2
  h1Ok : ∀ e ∈ r.2.2.h1Table, H1EntryTargetOk pk banks e
  h2_eq : r.2.2.h2Table = st.h2Table
  count_eq : r.2.2.count = st.count
  used_eq : r.2.2.used = st.used
  slot_lt : st.used < banks.uSlots.length → r.1 < banks.uSlots.length
  target_idVal : st.used < banks.uSlots.length → r.1 = banks.targetIdx → 0 < pk.N →
    r.2.1 = targetIdVal pk banks

private theorem shamirEnsureId_h1Stable (st : ShamirForkState) (k : List Bool)
    (hok : ∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e) :
    ShamirEnsureSpec pk banks st (shamirEnsureId pk banks st k) := by
  dsimp only [shamirEnsureId]
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hfd
    refine ⟨⟨fun _ _ h => h, le_rfl, fun _ => rfl⟩, hok, rfl, rfl, rfl,
      fun _ => (hok e he_mem).2.1, fun _ hslot hN => ?_⟩
    simp only [Option.elim_some, hN.ne', ↓reduceIte, Nat.mod_eq_of_lt ((hok e he_mem).1 hN)]
    exact (hok e he_mem).2.2 hslot hN
  | none =>
    by_cases hlt : st.used < banks.uSlots.length
    · simp only [Option.elim_none, hlt, ↓reduceIte]
      let v := if pk.N = 0 then 0 else
        if st.used == banks.targetIdx then
          banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
        else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
      have hst : ∀ k' e', st.h1Table.find? (fun x => x.id == k') = some e' →
          ({ id := k, slot := st.used, idVal := v } :: st.h1Table).find?
            (fun x => x.id == k') = some e' := fun k' e' hk' => by
        have hne : (k == k') = false := by
          by_contra h
          simp only [Bool.not_eq_false, beq_iff_eq] at h
          subst h
          simp [hfd] at hk'
        simpa [List.find?_cons, hne] using hk'
      have hnew : H1EntryTargetOk pk banks ⟨k, st.used, v⟩ :=
        ⟨fun hN => by
          dsimp only [v]
          simp only [hN.ne', ↓reduceIte]
          split_ifs <;> exact Nat.mod_lt _ hN,
          hlt, fun hslot hN => by
            dsimp only at hslot
            simp [v, hN.ne', hslot, targetIdVal]⟩
      refine ⟨⟨hst, le_rfl, fun hle => absurd hlt (Nat.not_lt.mpr hle)⟩,
        fun e he => ?_, rfl, rfl, rfl, fun _ => hlt, fun _ hslot hN => ?_⟩
      · rcases List.mem_cons.mp he with rfl | hmem
        exacts [hnew, hok e hmem]
      · dsimp only at hslot
        simp [hN.ne', hslot, targetIdVal]
    · simp only [Option.elim_none, hlt, ↓reduceIte]
      exact ⟨⟨fun _ _ h => h, le_rfl, fun _ => rfl⟩, hok, rfl, rfl, rfl,
        fun h => absurd h hlt, fun h => absurd h hlt⟩

private theorem shamirEnsureId_eq_of_h1Stable {st st' : ShamirForkState} (k : List Bool)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e)
    (hstab : H1Stable banks (shamirEnsureId pk banks st k).2.2 st') :
    (shamirEnsureId pk banks st' k).1 = (shamirEnsureId pk banks st k).1 ∧
      (shamirEnsureId pk banks st' k).2.1 = (shamirEnsureId pk banks st k).2.1 := by
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some e =>
    dsimp only [shamirEnsureId] at hstab ⊢
    simp only [hfd, Option.elim_some] at hstab ⊢
    simp [hstab.1 k e hfd]
  | none =>
    by_cases hlt : st.used < banks.uSlots.length
    · let v := if pk.N = 0 then 0 else
        if (st.used == banks.targetIdx) = true then
          banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
        else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N
      have hhead : (({ id := k, slot := st.used, idVal := v } :: st.h1Table).find?
          (fun entry => entry.id == k)) = some ⟨k, st.used, v⟩ := by simp
      dsimp only [shamirEnsureId] at hstab ⊢
      simp only [hfd, Option.elim_none, hlt, ↓reduceIte] at hstab ⊢
      have hfd' := hstab.1 k _ hhead
      have hlt_val := (hok' _ (List.mem_of_find?_eq_some hfd')).1
      simp only [hfd', Option.elim_some]
      refine ⟨trivial, ?_⟩
      by_cases hN : pk.N = 0
      · simp [hN]
      · dsimp only [v] at hlt_val ⊢
        simp only [hN, ↓reduceIte] at hlt_val ⊢
        exact Nat.mod_eq_of_lt (hlt_val (Nat.pos_of_ne_zero hN))
    · dsimp only [shamirEnsureId] at hstab ⊢
      simp only [hfd, Option.elim_none, hlt, ↓reduceIte] at hstab ⊢
      have hst'_used : banks.uSlots.length ≤ st'.used := (Nat.not_lt.mp hlt).trans hstab.2.1
      simp [hstab.2.2 (Nat.not_lt.mp hlt), hfd, Nat.not_lt.mpr hst'_used]

private theorem shamirEnsureId_self_settled (st : ShamirForkState) (k : List Bool) :
    let st₁ := (shamirEnsureId pk banks st k).2.2
    (st₁.h1Table.find? (fun x => x.id == k)).isSome ∨ banks.uSlots.length ≤ st₁.used := by
  dsimp only [shamirEnsureId]
  cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
  | some _ => simp [hfd]
  | none =>
    by_cases hlt : st.used < banks.uSlots.length <;> simp only [Option.elim_none, hlt, ↓reduceIte]
    · simp
    · exact Or.inr (Nat.not_lt.mp hlt)

private theorem shamirEnsureId_eq_of_settled {st st' : ShamirForkState} (k : List Bool)
    (hset : (st.h1Table.find? (fun x => x.id == k)).isSome ∨ banks.uSlots.length ≤ st.used)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e) (hstab : H1Stable banks st st') :
    (shamirEnsureId pk banks st' k).1 = (shamirEnsureId pk banks st k).1 ∧
      (shamirEnsureId pk banks st' k).2.1 = (shamirEnsureId pk banks st k).2.1 := by
  have hnoop : (shamirEnsureId pk banks st k).2.2 = st := by
    cases hfd : st.h1Table.find? (fun entry => entry.id == k) with
    | some _ =>
      dsimp only [shamirEnsureId]
      simp [hfd]
    | none =>
      simp only [hfd, Option.isSome_none, Bool.false_eq_true, false_or] at hset
      dsimp only [shamirEnsureId]
      simp [hfd, Nat.not_lt.mpr hset]
  exact shamirEnsureId_eq_of_h1Stable pk banks k hok' (hnoop.symm ▸ hstab)

private def H2ForkInv {w : ℕ} (default : BitString w) (answers : List (BitString w))
    (st : ShamirForkState) (queries : List (List Bool × ℕ × ℕ)) : Prop :=
  st.count = queries.length ∧
    (∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e) ∧
    (∀ entry ∈ st.h2Table, entry.tag ≠ 0 →
      ∃ idx, entry.tag = idx + 1 ∧ idx < queries.length ∧
        ((st.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
          banks.uSlots.length ≤ st.used) ∧
        queries[idx]? = some (entry.point,
          (shamirEnsureId pk banks st (idOfHashPoint entry.point)).1,
          (shamirEnsureId pk banks st (idOfHashPoint entry.point)).2.1) ∧
        entry.challenge = List.ofFn (answers.getD idx default))

private theorem H2ForkInv_step_preserve {w : ℕ} (default : BitString w)
    (answers : List (BitString w)) {st st' : ShamirForkState}
    {queries qs : List (List Bool × ℕ × ℕ)}
    (hinv : H2ForkInv pk banks default answers st queries)
    (hok' : ∀ e ∈ st'.h1Table, H1EntryTargetOk pk banks e)
    (hstab : H1Stable banks st st') (hcnt : st'.count = queries.length + qs.length)
    (hh2 : ∀ entry ∈ st'.h2Table, entry.tag ≠ 0 →
      entry ∈ st.h2Table ∨
        (entry.tag = queries.length + 1 ∧ qs.length = 1 ∧
          ((st'.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
            banks.uSlots.length ≤ st'.used) ∧
          qs[0]? = some (entry.point,
            (shamirEnsureId pk banks st' (idOfHashPoint entry.point)).1,
            (shamirEnsureId pk banks st' (idOfHashPoint entry.point)).2.1) ∧
          entry.challenge = List.ofFn (answers.getD queries.length default))) :
    H2ForkInv pk banks default answers st' (queries ++ qs) := by
  refine ⟨by rw [List.length_append, hcnt], hok', fun entry hmem htag => ?_⟩
  rcases hh2 entry hmem htag with h_old | ⟨htag_eq, hqs_len, hset, hqs0, hch⟩
  · rcases hinv.2.2 entry h_old htag with ⟨idx, htag_eq, hidx_lt, hset, hq_old, hch⟩
    have hset' : (st'.h1Table.find? (fun x => x.id == idOfHashPoint entry.point)).isSome ∨
        banks.uSlots.length ≤ st'.used := by
      rcases hset with hs | hle
      · rcases Option.isSome_iff_exists.mp hs with ⟨e, he⟩
        exact Or.inl (by simp [hstab.1 _ _ he])
      · exact Or.inr (hle.trans hstab.2.1)
    have heq := shamirEnsureId_eq_of_settled pk banks (idOfHashPoint entry.point) hset hok' hstab
    refine ⟨idx, htag_eq, by rw [List.length_append]; omega, hset', ?_, hch⟩
    rw [List.getElem?_append_left hidx_lt, hq_old, heq.1, heq.2]
  · refine ⟨queries.length, htag_eq, by simp [hqs_len], hset, ?_, hch⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqs0]

private theorem runWithAnswers_query_drop {Query H : Type} (default : H)
    (q : Query) (answers : List H) (idx : ℕ) :
    OracleComp.runWithAnswers default (OracleComp.query (spec := fun _ : Query => H) q)
      (answers.drop idx) = (answers.getD idx default, [q]) := by
  rw [← bind_pure (OracleComp.query (spec := fun _ : Query => H) q),
    OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
    List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

private theorem shamirTypedStep_runWithAnswers_h2ForkInv {w : ℕ} (default : BitString w)
    (answers : List (BitString w)) (q : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (queries : List (List Bool × ℕ × ℕ)) (hinv : H2ForkInv pk banks default answers st queries) :
    let res := OracleComp.runWithAnswers default
      (shamirTypedStep (w := w) pk banks q st) (answers.drop queries.length)
    H2ForkInv pk banks default answers res.1.2 (queries ++ res.2) ∧
      res.1.2.used ≤ st.used + 1 := by
  have hnoq : ∀ (k : List Bool) {ex : List (List Bool)} {sg : List (List Bool × List Bool)}
      {ab : Bool} {h2' : List ShamirForkEntry},
      (∀ entry ∈ h2', entry.tag ≠ 0 → entry ∈ (shamirEnsureId pk banks st k).2.2.h2Table) →
      let p := shamirEnsureId pk banks st k
      let st' : ShamirForkState :=
        ⟨p.2.2.h1Table, h2', ex, sg, ab, p.2.2.count, p.2.2.used + 1⟩
      H2ForkInv pk banks default answers st' (queries ++ []) ∧ st'.used ≤ st.used + 1 := by
    intro k ex sg ab h2' hh2
    have hs := shamirEnsureId_h1Stable pk banks st k hinv.2.1
    exact ⟨H2ForkInv_step_preserve pk banks default answers hinv hs.h1Ok
      ⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩
      (by simp [hs.count_eq, hinv.1]) (fun e he hnz => Or.inl (hs.h2_eq ▸ hh2 e he hnz)),
      by simp [hs.used_eq]⟩
  rcases q with ⟨op, word⟩
  cases op <;> simp only [shamirTypedStep, reduceCtorEq, ↓reduceIte]
  · simp only [OracleComp.runWithAnswers_pure, shamirForkStep, ↓reduceIte, shamirStepHashId]
    exact hnoq word fun _ he _ => he
  · have hs := shamirEnsureId_h1Stable pk banks st (idOfHashPoint word) hinv.2.1
    set p := shamirEnsureId pk banks st (idOfHashPoint word)
    cases hfd : p.2.2.h2Table.find? (fun entry => entry.point == word) with
    | none =>
      simp only [Option.elim, OracleComp.runWithAnswers_map, runWithAnswers_query_drop]
      let st2 : ShamirForkState :=
        ⟨p.2.2.h1Table, ⟨word, List.ofFn (answers.getD queries.length default), p.2.2.count + 1⟩ ::
          p.2.2.h2Table, p.2.2.extractLog, p.2.2.signLog, p.2.2.aborted,
          p.2.2.count + 1, p.2.2.used + 1⟩
      refine ⟨H2ForkInv_step_preserve pk banks default answers hinv hs.h1Ok
        ⟨hs.stab.1, hs.stab.2.1.trans (Nat.le_succ _), hs.stab.2.2⟩
        (by simp [p, hs.count_eq, hinv.1]) fun entry he _ => ?_, by simp [p, hs.used_eq]⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · have hset' := (shamirEnsureId_self_settled pk banks st (idOfHashPoint word)).imp id
          (fun hle => hle.trans (Nat.le_succ _))
        have heq := shamirEnsureId_eq_of_h1Stable pk banks (idOfHashPoint word) hs.h1Ok
          (st' := st2) ⟨fun _ _ h => h, Nat.le_succ _, fun _ => rfl⟩
        refine Or.inr ⟨by simp [p, hs.count_eq, hinv.1], rfl, hset', ?_, rfl⟩
        rw [List.getElem?_cons_zero]
        exact congrArg some (Prod.ext rfl (Prod.ext heq.1.symm heq.2.symm))
      · exact Or.inl (hs.h2_eq ▸ hmem)
    | some _ =>
      simp only [Option.elim, OracleComp.runWithAnswers_pure]
      exact hnoq (idOfHashPoint word) fun _ he _ => he
  · simp only [OracleComp.runWithAnswers_pure, shamirForkStep, reduceCtorEq, ↓reduceIte,
      shamirStepExtract]
    split_ifs <;> exact hnoq word fun _ he _ => he
  · simp only [OracleComp.runWithAnswers_pure, shamirForkStep, reduceCtorEq, ↓reduceIte,
      shamirStepSign]
    exact hnoq ((Decoder.bits.pair Decoder.bits).decode word).1 fun entry he hnz => by
      rcases List.mem_cons.mp he with rfl | hmem
      exacts [absurd rfl hnz, hmem]

private theorem shamirTypedProgram_queries_len_and_used {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (default : BitString w) (answers : List (BitString w))
    (tape : List Bool) :
    let stepRes := OracleComp.runWithAnswers default
      (typedRun w pk banks (savedShamirReplay machine
        (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, encRSAPublicKey pk, tape)) initForkState) answers
    H2ForkInv pk banks default answers stepRes.1.2 stepRes.2 ∧
      stepRes.1.2.used ≤ savedCoinBudget c d keyC keyD n := by
  have hgen : ∀ {B : ℕ} (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
      (_ : IsQueryBounded prog B) (st : ShamirForkState) (queries : List (List Bool × ℕ × ℕ)),
      H2ForkInv pk banks default answers st queries →
      let res := OracleComp.runWithAnswers default (typedRun w pk banks prog st)
        (answers.drop queries.length)
      H2ForkInv pk banks default answers res.1.2 (queries ++ res.2) ∧
        res.1.2.used ≤ st.used + B := by
    intro B prog hprog
    induction hprog with
    | pure a m =>
      intro st queries hinv
      simp only [typedRun, interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
        List.append_nil]
      exact ⟨hinv, Nat.le_add_right _ _⟩
    | @liftBind q cont m _ ih =>
      intro st queries hinv
      simp only [typedRun, interpret_bind, interpret_query, StateT.run_bind,
        OracleComp.runWithAnswers_bind]
      have hstep : StateT.run (shamirTypedStep (w := w) pk banks q) st =
          shamirTypedStep (w := w) pk banks q st := rfl
      rw [hstep]
      let r1 := OracleComp.runWithAnswers default (shamirTypedStep (w := w) pk banks q st)
        (answers.drop queries.length)
      have h1 := shamirTypedStep_runWithAnswers_h2ForkInv pk banks default answers q st queries hinv
      have hdrop : List.drop r1.2.length (answers.drop queries.length) =
          answers.drop (queries ++ r1.2).length := by
        rw [List.drop_drop, List.length_append, add_comm]
      have h2 := ih r1.1.1 r1.1.2 (queries ++ r1.2) h1.1
      rw [← hdrop] at h2
      dsimp only [r1, typedRun] at h1 h2
      exact ⟨by simpa only [List.append_assoc] using h2.1, h2.2.trans (by omega)⟩
  simpa only [initForkState, List.nil_append, List.length_nil, List.drop_zero, zero_add] using
    hgen _ (isQueryBounded_rawSavedShamirReplay machine c d keyC keyD n (encRSAPublicKey pk) tape)
      initForkState [] ⟨rfl, by simp [initForkState], by simp [initForkState]⟩

private theorem shamirTypedFinish_checkWith_spec {w B : ℕ} (id msg sig : List Bool)
    (st : ShamirForkState) (ans : Fin (B + 1) → BitString w) (huLen : banks.uSlots.length = B + 1)
    (hst_used : st.used ≤ B) (hok : ∀ e ∈ st.h1Table, H1EntryTargetOk pk banks e)
    (chBits : List Bool) (pos : Option ℕ) (queries : ℕ) (runQs : List (List Bool × ℕ × ℕ))
    (hpos : ∀ idx, pos = some idx →
      idx < queries ∧ idx < runQs.length ∧
      (∀ h : idx < B + 1, chBits = List.ofFn (ans ⟨idx, h⟩)) ∧
      runQs[idx]? = some (hashPoint id (decodeSig sig).1 msg,
        (shamirEnsureId pk banks st id).1, (shamirEnsureId pk banks st id).2.1)) :
    let ens := shamirEnsureId pk banks st id
    let won := (!ens.2.2.aborted) && verifyWord pk ens.2.1 (challengeVal chBits) sig &&
      (!ens.2.2.extractLog.contains id) && (!ens.2.2.signLog.contains (id, msg))
    let tag := pos.elim 0 (· + 1)
    let valid := won && (0 < tag) && (tag ≤ B + 1) && (tag ≤ queries)
    let out : Option ℕ × ShamirForkResult :=
      (if won then pos else none, ⟨if valid then tag else 0, ens.1, chBits, id, msg, sig⟩)
    (∀ j : Fin (B + 1),
      (if out.2.slot == banks.targetIdx then out.1 else none) = some j.val →
      out.2.forkTag = j.val + 1 ∧ out.2.slot = banks.targetIdx ∧ out.2.slot < B + 1 ∧
        out.2.challenge = List.ofFn (ans j) ∧
        (0 < pk.N →
          verifyWord pk (targetIdVal pk banks) (challengeVal out.2.challenge) out.2.sig = true ∧
          runQs[j.val]? = some (hashPoint out.2.id (decodeSig out.2.sig).1 out.2.msg,
            banks.targetIdx, targetIdVal pk banks))) ∧
      (0 < out.2.forkTag ∧ out.2.slot = banks.targetIdx →
        ∃ j : Fin (B + 1),
          (if out.2.slot == banks.targetIdx then out.1 else none) = some j.val ∧
          j.val < runQs.length) := by
  intro ens won tag valid out
  have hlt_u : st.used < banks.uSlots.length := by
    rw [huLen]
    exact Nat.lt_succ_of_le hst_used
  have hs := shamirEnsureId_h1Stable pk banks st id hok
  have hslot_lt : ens.1 < B + 1 := huLen ▸ hs.slot_lt hlt_u
  constructor
  · intro j hj
    dsimp only [out] at hj ⊢
    split_ifs at hj with hslot hwon
    · have htarget : ens.1 = banks.targetIdx := by simpa using hslot
      obtain ⟨hj_lt_q, _, hch, hq⟩ := hpos j.val hj
      have htag : tag = j.val + 1 := by simp [tag, hj]
      have hvalid : valid = true := by
        simp only [valid, htag, hwon, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt j.isLt⟩, Nat.succ_le_of_lt hj_lt_q⟩
      refine ⟨by simp [hvalid, htag], htarget, hslot_lt, hch j.isLt, fun hN => ?_⟩
      have hidVal := hs.target_idVal hlt_u htarget hN
      simp only [won, Bool.and_eq_true] at hwon
      exact ⟨hidVal ▸ hwon.1.1.2, by rwa [← hidVal, ← htarget]⟩
  · rintro ⟨hgt, htarget⟩
    dsimp only [out] at hgt htarget ⊢
    split_ifs at hgt with hvalid
    · simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      rcases hvalid with ⟨⟨⟨hwon, _⟩, hle_B⟩, _⟩
      cases hp : pos with
      | none => simp [tag, hp] at hgt
      | some idx =>
        exact ⟨⟨idx, by simpa [tag, hp] using hle_B⟩, by simp [htarget, hwon], (hpos idx hp).2.1⟩
    · simp at hgt

private theorem shamirTargetForkProgram_run_specs {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (tape : List Bool) (default : BitString w)
    (ans : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (huLen : banks.uSlots.length = savedCoinBudget c d keyC keyD n + 1)
    (haLen : banks.answers.length = savedCoinBudget c d keyC keyD n + 1) :
    let B := savedCoinBudget c d keyC keyD n
    let run := OracleComp.runWithAnswers default
      (shamirTargetForkProgram (w := w) machine c d keyC keyD n pk banks tape) (List.ofFn ans)
    (∀ j : Fin (B + 1), run.1.1 = some j.val →
      run.1.2.forkTag = j.val + 1 ∧ run.1.2.slot = banks.targetIdx ∧ run.1.2.slot < B + 1 ∧
        run.1.2.challenge = List.ofFn (ans j) ∧
        (0 < pk.N →
          verifyWord pk (targetIdVal pk banks) (challengeVal run.1.2.challenge) run.1.2.sig = true ∧
          run.2[j.val]? = some (hashPoint run.1.2.id (decodeSig run.1.2.sig).1 run.1.2.msg,
            banks.targetIdx, targetIdVal pk banks))) ∧
      (let runTyped := OracleComp.runWithAnswers default
        (shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape) (List.ofFn ans)
      0 < runTyped.1.2.forkTag ∧ runTyped.1.2.slot = banks.targetIdx →
        ∃ j : Fin (B + 1), run.1.1 = some j.val ∧ j.val < run.2.length) := by
  intro B
  have hprogEq : shamirTypedProgram (w := w) machine c d keyC keyD n pk banks tape =
      typedRun w pk banks (savedShamirReplay machine
        (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, encRSAPublicKey pk, tape)) initForkState >>=
        shamirTypedFinish banks.answers.length pk banks := rfl
  dsimp only [B, shamirTargetForkProgram]
  rw [OracleComp.runWithAnswers_map, hprogEq, OracleComp.runWithAnswers_bind]
  have hstep := shamirTypedProgram_queries_len_and_used pk banks machine c d keyC keyD n
    default (List.ofFn ans) tape
  set stepRes := OracleComp.runWithAnswers default
    (typedRun w pk banks (savedShamirReplay machine
      (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
      c d keyC keyD (n, encRSAPublicKey pk, tape)) initForkState) (List.ofFn ans)
  rcases hstep with ⟨hstepInv, hstepUsed⟩
  rcases stepRes with ⟨⟨⟨id, msg, sig⟩, st⟩, qs⟩
  dsimp only at hstepInv hstepUsed
  have hs := shamirEnsureId_h1Stable pk banks st id hstepInv.2.1
  have hcnt_qs : (shamirEnsureId pk banks st id).2.2.count = qs.length :=
    hs.count_eq.trans hstepInv.1
  dsimp only [shamirTypedFinish]
  by_cases hnone : (shamirEnsureId pk banks st id).2.2.h2Table.find?
      (fun entry => entry.point == hashPoint id (decodeSig sig).1 msg) = none
  · simp only [hnone, Option.elim_none, haLen, OracleComp.runWithAnswers_map,
      runWithAnswers_query_drop]
    refine shamirTypedFinish_checkWith_spec pk banks id msg sig st ans huLen hstepUsed
      hstepInv.2.1 _ _ _ _ fun idx hidx => ?_
    obtain rfl : (shamirEnsureId pk banks st id).2.2.count = idx := Option.some.inj hidx
    refine ⟨Nat.lt_succ_self _, by simp [hs.count_eq, hstepInv.1],
      fun hlt => by rw [← hcnt_qs, List.getD_ofFn_of_lt _ hlt], ?_⟩
    rw [hcnt_qs, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  · obtain ⟨entry, hfind⟩ := Option.ne_none_iff_exists'.mp hnone
    simp only [hfind, Option.elim_some, haLen, OracleComp.runWithAnswers_pure, List.append_nil]
    have hmem : entry ∈ st.h2Table := hs.h2_eq ▸ List.mem_of_find?_eq_some hfind
    have hpt : entry.point = hashPoint id (decodeSig sig).1 msg := by
      simpa using List.find?_some hfind
    refine shamirTypedFinish_checkWith_spec pk banks id msg sig st ans huLen hstepUsed
      hstepInv.2.1 _ _ _ _ fun idx hidx => ?_
    split_ifs at hidx with h0
    obtain ⟨idx', htag, hlt_qs, _, hq, hch⟩ := hstepInv.2.2 entry hmem h0
    obtain rfl : idx' = idx := by have := Option.some.inj hidx; omega
    refine ⟨hcnt_qs ▸ hlt_qs, hlt_qs, fun hlt => by rw [hch, List.getD_ofFn_of_lt _ hlt], ?_⟩
    rwa [hpt, idOfHashPoint_hashPoint] at hq

end ForkTranscript

/-! ### Algebraic two-fork RSA root extraction -/

private theorem shamirFork_verify_modEq (desc : RSADesc) {idVal : ℕ}
    (hid : Nat.Coprime idVal desc.modulus) (c : ℕ) (sig : List Bool)
    (hver : verifyWord desc.publicKey idVal c sig = true) :
    Nat.Coprime (decodeSig sig).1 desc.modulus ∧ Nat.Coprime (decodeSig sig).2 desc.modulus ∧
      (decodeSig sig).2 ^ desc.e ≡ idVal * (decodeSig sig).1 ^ c [MOD desc.modulus] := by
  obtain ⟨_, _, htc, hsc, hvr⟩ :=
    (verifyWord_eq_true_iff_verify desc.publicKey desc.modulus_pos hid sig).mp hver
  have hc := congrArg (fun a : (ZMod desc.modulus)ˣ => (a : ZMod desc.modulus)) hvr
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime] at hc
  refine ⟨htc, hsc, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  exact hc

private theorem shamirFork_challengeVal_ne {k w : ℕ} {c₁ c₂ : List Bool} {j : Fin k}
    {h h' : Fin k → BitString w} (hne : h j ≠ h' j)
    (hc₁ : c₁ = List.ofFn (h j)) (hc₂ : c₂ = List.ofFn (h' j)) :
    ofBits c₁ ≠ ofBits c₂ ∧ challengeVal c₁ ≠ challengeVal c₂ := by
  have hof : ofBits c₁ ≠ ofBits c₂ := fun heq => by
    have hbits := ofBits_injective_of_length_eq (by rw [hc₁, hc₂]; simp) heq
    rw [hc₁, hc₂] at hbits
    exact hne (funext fun m => by
      simpa using congrArg (fun xs : List Bool => xs.getD m.val false) hbits)
  exact ⟨hof, fun hce => hof (by simp only [challengeVal] at hce; omega)⟩

private theorem shamirFork_commit_eq {w B : ℕ}
    (prog : OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult)) (default : BitString w)
    {j : Fin (B + 1)} {h h' : Fin (B + 1) → BitString w} {slot idVal : ℕ}
    (hq1 : (OracleComp.runWithAnswers default prog (List.ofFn h)).2[j.val]? =
      some (hashPoint (OracleComp.runWithAnswers default prog (List.ofFn h)).1.2.id
        (decodeSig (OracleComp.runWithAnswers default prog (List.ofFn h)).1.2.sig).1
        (OracleComp.runWithAnswers default prog (List.ofFn h)).1.2.msg, slot, idVal))
    (hq2 : (OracleComp.runWithAnswers default prog
        (List.ofFn (Probability.Forking.splice j h h'))).2[j.val]? =
      some (hashPoint (OracleComp.runWithAnswers default prog
          (List.ofFn (Probability.Forking.splice j h h'))).1.2.id
        (decodeSig (OracleComp.runWithAnswers default prog
          (List.ofFn (Probability.Forking.splice j h h'))).1.2.sig).1
        (OracleComp.runWithAnswers default prog
          (List.ofFn (Probability.Forking.splice j h h'))).1.2.msg, slot, idVal)) :
    (decodeSig (OracleComp.runWithAnswers default prog (List.ofFn h)).1.2.sig).1 =
      (decodeSig (OracleComp.runWithAnswers default prog
        (List.ofFn (Probability.Forking.splice j h h'))).1.2.sig).1 := by
  have htake := OracleComp.take_runWithAnswers default prog (answers := List.ofFn h)
    (answers' := List.ofFn (Probability.Forking.splice j h h')) (n := j.val)
    (by rw [Probability.Forking.ofFn_splice]; simp [j.isLt.le])
  have he1 := congrArg (fun xs : List (List Bool × ℕ × ℕ) => xs[j.val]?) htake
  simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at he1
  have hq12 := (hq1.symm.trans he1).trans hq2
  revert hq12
  generalize OracleComp.runWithAnswers default prog (List.ofFn h) = r1
  generalize OracleComp.runWithAnswers default prog
    (List.ofFn (Probability.Forking.splice j h h')) = r2
  intro hq12
  exact congrArg (fun a => a.2.1) (hashPoint_injective (a₁ := (r1.1.2.id,
    (decodeSig r1.1.2.sig).1, r1.1.2.msg)) (a₂ := (r2.1.2.id,
    (decodeSig r2.1.2.sig).1, r2.1.2.msg)) (congrArg Prod.fst (Option.some.inj hq12)))

private theorem shamirForkExtractOut_eq_of_runs {w B : ℕ} (desc : RSADesc)
    (hw : 2 ^ w < desc.e.minFac) (banks : ShamirForkBanks) (x u_unit : (ZMod desc.modulus)ˣ)
    (hy : banks.y = zmodUnitToNat (x ^ desc.e))
    (hu : banks.uSlots.getD banks.targetIdx 1 = zmodUnitToNat u_unit)
    {r1 r2 : ShamirForkResult} {j : Fin (B + 1)} {h h' : Fin (B + 1) → BitString w}
    (hne : h j ≠ h' j) (ht1 : r1.forkTag = j.val + 1) (hs1 : r1.slot = banks.targetIdx)
    (hc1 : r1.challenge = List.ofFn (h j)) (ht2 : r2.forkTag = j.val + 1)
    (hs2 : r2.slot = banks.targetIdx) (hc2 : r2.challenge = List.ofFn (h' j))
    (hv1 : verifyWord desc.publicKey (targetIdVal desc.publicKey banks)
      (challengeVal r1.challenge) r1.sig = true)
    (hv2 : verifyWord desc.publicKey (targetIdVal desc.publicKey banks)
      (challengeVal r2.challenge) r2.sig = true)
    (ht_eq : (decodeSig r1.sig).1 = (decodeSig r2.sig).1) :
    r1.forkTag = j.val + 1 ∧ r2.forkTag = j.val + 1 ∧
      shamirForkExtractOut desc.publicKey banks r1 r2 % desc.modulus =
        (desc.unitResidue x).val := by
  have hmod_cop : ∀ a : ℕ, Nat.Coprime a desc.modulus →
      Nat.Coprime (a % desc.modulus) desc.modulus := fun a ha => by
    rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hu_cop : Nat.Coprime (banks.uSlots.getD banks.targetIdx 1) desc.modulus :=
    hu ▸ ZMod.val_coe_unit_coprime u_unit
  have hid_cop : Nat.Coprime (targetIdVal desc.publicKey banks) desc.modulus := by
    rw [targetIdVal, hy, powMod_of_ne_zero desc.modulus_pos.ne']
    exact hmod_cop _ ((ZMod.val_coe_unit_coprime (x ^ desc.e)).mul_left
      (hmod_cop _ (hu_cop.pow_left desc.e)))
  have hid_eq : targetIdVal desc.publicKey banks ≡
      zmodUnitToNat (x ^ desc.e) * (banks.uSlots.getD banks.targetIdx 1) ^ desc.e
        [MOD desc.modulus] := by
    rw [targetIdVal, hy, powMod_of_ne_zero desc.modulus_pos.ne']
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_left _)
  have hy_zmod : (zmodUnitToNat (x ^ desc.e) : ZMod desc.modulus) =
      ((desc.unitResidue x : ℕ) : ZMod desc.modulus) ^ desc.e := by
    change ((x ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      ((x : ZMod desc.modulus).val : ZMod desc.modulus) ^ desc.e
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  obtain ⟨hof_ne, hch_ne⟩ := shamirFork_challengeVal_ne hne hc1 hc2
  obtain ⟨htc1, hsc1, hmod1⟩ := shamirFork_verify_modEq desc hid_cop _ _ hv1
  obtain ⟨_, hsc2, hmod2⟩ := shamirFork_verify_modEq desc hid_cop _ _ hv2
  have hsk := forkExtractKeyWord_pow_modEq desc.modulus_pos hch_ne
    (coprime_sub_challengeVal (by rw [hc1, List.length_ofFn]) (by rw [hc2, List.length_ofFn])
      hof_ne hw) htc1 hsc1 hsc2 hid_cop hmod1 (ht_eq ▸ hmod2)
  have hcond : ((0 < r1.forkTag) && (r1.forkTag == r2.forkTag) &&
      (challengeVal r1.challenge != challengeVal r2.challenge) &&
      (r1.slot == banks.targetIdx) && (r2.slot == banks.targetIdx)) = true := by
    simp only [ht1, ht2, bne_iff_ne.mpr hch_ne, hs1, hs2, Nat.zero_lt_succ, decide_true,
      beq_self_eq_true, Bool.and_self]
  refine ⟨ht1, ht2, ?_⟩
  simp only [shamirForkExtractOut, hcond, ↓reduceIte,
    Nat.mod_eq_of_lt (Nat.mod_lt _ desc.modulus_pos)]
  exact unblind_eq_of_pow_modEq desc (desc.unitResidue x).isLt hsk.1 hu_cop hy_zmod
    (hsk.2.trans hid_eq)

/-! ### Ideal RSA unit game, statistical closeness to real inverter, and forking bound -/

section Reduction

variable {k : ℕ} {Control : Type}
  (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD n : ℕ)

local notation "budget" => savedCoinBudget c d keyC keyD n

private theorem shamirForkExtract_eq_of_onTapes {w : ℕ}
    (s : ShamirFirstState c d keyC keyD n w) (hw : 2 ^ w < s.desc.e.minFac)
    (default : BitString w) {j : Fin (budget + 1)} {h h' : Fin (budget + 1) → BitString w}
    (hne : h j ≠ h' j)
    (hj1 : (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d keyC
      keyD n s.desc.publicKey s.zeroBanks s.tape) (List.ofFn h)).1.1 = some j.val)
    (hj2 : (OracleComp.runWithAnswers default (shamirTargetForkProgram (w := w) machine c d keyC
      keyD n s.desc.publicKey s.zeroBanks s.tape)
      (List.ofFn (Probability.Forking.splice j h h'))).1.1 = some j.val) :
    let prog := shamirTargetForkProgram (w := w) machine c d keyC keyD n
      s.desc.publicKey s.zeroBanks s.tape
    let out := OracleComp.runWithAnswers default prog (List.ofFn h)
    let out' :=
      OracleComp.runWithAnswers default prog (List.ofFn (Probability.Forking.splice j h h'))
    out.1.2.forkTag = j.val + 1 ∧ out'.1.2.forkTag = j.val + 1 ∧
      shamirForkExtractOut s.desc.publicKey s.zeroBanks out.1.2 out'.1.2 % s.desc.modulus =
        (s.desc.unitResidue s.x).val := by
  intro prog out out'
  dsimp only [out, out', prog]
  have hlen_u : s.zeroBanks.uSlots.length = budget + 1 := List.length_ofFn
  have hlen_a : s.zeroBanks.answers.length = budget + 1 := List.length_replicate
  obtain ⟨h1_tag, h1_slot, h1_slot_lt, h1_ch, h1_rest⟩ :=
    (shamirTargetForkProgram_run_specs s.desc.publicKey s.zeroBanks machine c d keyC keyD n
      s.tape default h hlen_u hlen_a).1 j hj1
  obtain ⟨h2_tag, h2_slot, _, h2_ch, h2_rest⟩ :=
    (shamirTargetForkProgram_run_specs s.desc.publicKey s.zeroBanks machine c d keyC keyD n
      s.tape default (Probability.Forking.splice j h h') hlen_u hlen_a).1 j hj2
  obtain ⟨hver1, hq1⟩ := h1_rest s.desc.modulus_pos
  obtain ⟨hver2, hq2⟩ := h2_rest s.desc.modulus_pos
  have hslot_lt : s.targetIdx < budget + 1 :=
    show s.zeroBanks.targetIdx < budget + 1 from h1_slot ▸ h1_slot_lt
  have hsp_j : Probability.Forking.splice j h h' j = h' j := by
    simp only [Probability.Forking.splice, lt_self_iff_false, ↓reduceIte]
  exact shamirForkExtractOut_eq_of_runs s.desc hw s.zeroBanks s.x (s.uVec ⟨s.targetIdx, hslot_lt⟩)
    rfl (banksOfVals_uSlots_getD s.desc _ s.targetIdx s.uVec s.rVec s.cVec _ hslot_lt)
    hne h1_tag h1_slot h1_ch h2_tag h2_slot (hsp_j ▸ h2_ch) hver1 hver2
    (shamirFork_commit_eq _ default hq1 hq2)

private def isUnitRoot (desc : RSADesc) (x : (ZMod desc.modulus)ˣ) (out : ℕ) : Bool :=
  decide ((⟨out % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ : Fin desc.modulus) =
    desc.unitResidue x)

private noncomputable def shamirIdealRSAUnitGame (gen : RSAGen) (challengeWidth : ℕ → ℕ) :
    Game := do
  let s ← shamirFirstDist gen c d keyC keyD n challengeWidth
  let h ← PMF.uniformOfFintype (Fin (budget + 1) → BitString (challengeWidth n))
  let h' ← PMF.uniformOfFintype (Fin (budget + 1) → BitString (challengeWidth n))
  let out ← ProbComp.eval (shamirRunFork machine c d keyC keyD
    (⟨n, s.desc.publicKey, s.tape, s.banks (ofFnBits h)⟩, ofFnBits h'))
  return isUnitRoot s.desc s.x out

private noncomputable def shamirIdealBankGameDesc (w : ℕ) (desc : RSADesc)
    (uLaw : ProbComp ℕ) : Game := do
  let x ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
  let tape ← BitString.uniformList budget
  let targetIdx ← ProbComp.eval (ProbComp.sampleDyadicIndex (budget + 1))
  let uSlots ← ProbComp.eval (OracleComp.replicate (budget + 1) uLaw)
  let signNonces ← ProbComp.eval (OracleComp.replicate (budget + 1) uLaw)
  let signChals ← ProbComp.eval (OracleComp.replicate (budget + 1) (BitString.sampleList w))
  let answers ← ProbComp.eval (OracleComp.replicate (budget + 1) (BitString.sampleList w))
  let answers' ← ProbComp.eval (OracleComp.replicate (budget + 1) (BitString.sampleList w))
  let out ← ProbComp.eval (shamirRunFork machine c d keyC keyD
    (⟨n, desc.publicKey, tape,
      ⟨zmodUnitToNat (x ^ desc.e), targetIdx, uSlots, signNonces, signChals, answers⟩⟩, answers'))
  return isUnitRoot desc x out

private theorem closeTo_idealRSAUnitGame_real (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) :
    CloseTo (shamirIdealRSAUnitGame machine c d keyC keyD n gen challengeWidth)
      (rsaUnitInversionGame gen (shamirToRSAInverterImpl machine c d keyC keyD challengeWidth) n)
      ((2 : ℝ≥0∞) * (budget + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞)) := by
  let w := challengeWidth n
  have hevalU : ∀ (desc : RSADesc),
      ProbComp.eval (OracleComp.replicate (budget + 1)
          (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ)) =
        (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (budget + 1)).map
          (fun v => List.ofFn fun i => zmodUnitToNat (v i)) := fun desc => by
    let _ : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
    rw [OracleComp.replicate_map, ProbComp.eval_map, ProbComp.eval_replicate_iid,
      ProbComp.eval_uniform, PMF.map_comp]
    congr 1
    funext v
    exact List.map_ofFn
  have hevalS : ProbComp.eval (OracleComp.replicate (budget + 1) (BitString.sampleList w)) =
      (PMF.uniformOfFintype (Fin (budget + 1) → BitString w)).map ofFnBits := by
    rw [ProbComp.eval_replicate_sampleList]
    congr 1
    funext v
    exact List.map_ofFn
  have hlhs_eq : shamirIdealRSAUnitGame machine c d keyC keyD n gen challengeWidth =
      (gen n).bind fun desc => shamirIdealBankGameDesc machine c d keyC keyD n w desc
        (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ) := by
    dsimp only [shamirIdealRSAUnitGame, shamirFirstDist, shamirIdealBankGameDesc]
    simp only [pmf_norm]
    refine congrArg (PMF.bind (gen n)) (funext fun desc => ?_)
    dsimp only [w] at hevalU hevalS
    rw [hevalU desc, hevalS]
    simp only [PMF.bind_map, Function.comp_def, ShamirFirstState.banks, banksOfVals]
  have hy_eq : ∀ (desc : RSADesc) (x : (ZMod desc.modulus)ˣ),
      (desc.publicKey.eval (desc.unitResidue x)).val = zmodUnitToNat (x ^ desc.e) := fun d x => by
    rw [RSAPublicKey.val_eval, rsaEval, ← powMod_of_ne_zero d.modulus_pos.ne']
    exact (zmodUnitToNat_pow_e d x).symm
  have hrhs_eq : rsaUnitInversionGame gen
        (shamirToRSAInverterImpl machine c d keyC keyD challengeWidth) n =
      (gen n).bind fun desc => shamirIdealBankGameDesc machine c d keyC keyD n w desc
        (sampleNonceWord n desc.modulus) := by
    rw [rsaUnitInversionGame_eq]
    refine congrArg (PMF.bind (gen n)) (funext fun desc =>
      congrArg (PMF.bind _) (funext fun x => ?_))
    simp only [shamirToRSAInverterImpl, shamirSampleBanks, hy_eq, BitString.eval_sampleList,
      isUnitRoot, pmf_norm]
    rfl
  rw [hlhs_eq, hrhs_eq]
  refine (CloseTo.bind_right_tsum (gen n) fun desc hdesc => ?_).mono
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have h5 := (closeTo_sampleNonceWord_uniform desc n (hsize desc hdesc).1 (hsize desc hdesc).2).symm
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)] at h5
  have hrep := CloseTo.eval_replicate (show CloseTo
    (ProbComp.eval (zmodUnitToNat <$> ProbComp.uniform (ZMod desc.modulus)ˣ))
    (ProbComp.eval (sampleNonceWord n desc.modulus)) (5 / 2 ^ n : ℝ≥0∞) by
    simpa only [ProbComp.eval_map, ProbComp.eval_uniform, ENNReal.coe_ofNat, ENNReal.coe_pow]
      using h5) (budget + 1)
  dsimp only [shamirIdealBankGameDesc]
  simp only [pmf_norm]
  exact CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
    CloseTo.bind_right _ fun _ _ =>
      (hrep.bind fun _ _ => hrep.bind fun _ _ => CloseTo.refl _).mono
        (by rw [add_zero, ← two_mul, mul_assoc])

private theorem shamirForkPass_eval_withAnswers {w : ℕ} (s : ShamirFirstState c d keyC keyD n w)
    (default : BitString w) (ans : Fin (budget + 1) → BitString w) :
    ProbComp.eval (shamirForkPass machine c d keyC keyD
      ⟨n, s.desc.publicKey, s.tape, s.banks (ofFnBits ans)⟩) =
      PMF.pure (OracleComp.runWithAnswers default
        (shamirTargetForkProgram (w := w) machine c d keyC keyD n s.desc.publicKey s.zeroBanks
          s.tape) (List.ofFn ans)).1.2 := by
  have hwb : s.banks (ofFnBits ans) = withAnswers s.zeroBanks (ofFnBits ans) := rfl
  rw [eval_shamirForkPass (w := w) machine c d keyC keyD n s.desc.publicKey
    (s.banks (ofFnBits ans)) s.tape ans (List.map_ofFn (f := ans) (g := List.ofFn)).symm default,
    hwb]
  have hcongr := shamirTypedProgram_withAnswers (w := w) machine c d keyC keyD n s.desc.publicKey
    s.zeroBanks (ofFnBits ans) s.tape (List.length_ofFn.trans List.length_replicate.symm)
  dsimp only [OracleComp.forkingAlgorithm, OracleComp.runWithAnswersOutput, shamirTargetForkProgram]
  rw [OracleComp.runWithAnswers_map, hcongr]

private theorem ofFnBits_splice {m w : ℕ} (j : Fin m) (h h' : Fin m → BitString w) :
    (ofFnBits h).take j.val ++ (ofFnBits h').drop j.val =
      ofFnBits (Probability.Forking.splice j h h') := by
  change List.take j.val (List.ofFn (List.ofFn ∘ h)) ++
    List.drop j.val (List.ofFn (List.ofFn ∘ h')) =
    List.ofFn (List.ofFn ∘ Probability.Forking.splice j h h')
  rw [← List.map_ofFn, ← List.map_ofFn, ← List.map_ofFn, ← List.map_take,
    ← List.map_drop, ← List.map_append, ← Probability.Forking.ofFn_splice]

private theorem onTapes_isSome_elim {S O H : Type} [DecidableEq H] {q : ℕ}
    (A : S → (Fin q → H) → Option (Fin q) × O) (s : S) (h h' : Fin q → H)
    (hsome : (Probability.Forking.onTapes A s h h').isSome = true) :
    ∃ j : Fin q, (A s h).1 = some j ∧ (A s (Probability.Forking.splice j h h')).1 = some j ∧
      h j ≠ h' j := by
  unfold Probability.Forking.onTapes at hsome
  cases h1 : (A s h).1 with
  | none => simp [h1] at hsome
  | some j =>
    simp only [h1] at hsome
    split_ifs at hsome with hcond
    · exact ⟨j, rfl, hcond.1, hcond.2⟩
    · simp at hsome

private theorem pure_isUnitRoot_eq_one {desc : RSADesc} {x : (ZMod desc.modulus)ˣ} {out : ℕ}
    (h : out % desc.modulus = (desc.unitResidue x).val) :
    (PMF.pure (isUnitRoot desc x out) : PMF Bool) true = 1 := by
  simp [isUnitRoot, h]

private theorem forkingAlgorithm_fst_eq_some {S O H Query : Type} {q : ℕ} (default : H)
    (prog : S → OracleComp (fun _ : Query => H) (Option ℕ × O)) (s : S) (h : Fin q → H)
    {j : Fin q} (hj : (OracleComp.forkingAlgorithm default q prog s h).1 = some j) :
    (OracleComp.runWithAnswers default (prog s) (List.ofFn h)).1.1 = some j.val := by
  unfold OracleComp.forkingAlgorithm at hj
  dsimp only at hj
  exact (OracleComp.validIndex_eq_some hj).1

private theorem fork_onTapes_ideal_le (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac)
    (default : BitString (challengeWidth n))
    (s : ShamirFirstState c d keyC keyD n (challengeWidth n))
    (hs : s ∈ (shamirFirstDist gen c d keyC keyD n challengeWidth).support)
    (h h' : Fin (budget + 1) → BitString (challengeWidth n))
    (hsome : (Probability.Forking.onTapes (OracleComp.forkingAlgorithm default
      (budget + 1) fun s' : ShamirFirstState c d keyC keyD n (challengeWidth n) =>
        shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n
          s'.desc.publicKey s'.zeroBanks s'.tape) s h h').isSome = true) :
    ((ProbComp.eval (shamirRunFork machine c d keyC keyD
      (⟨n, s.desc.publicKey, s.tape, s.banks (ofFnBits h)⟩, ofFnBits h'))).bind fun out =>
      PMF.pure (isUnitRoot s.desc s.x out)) true = 1 := by
  have hmem : s.desc ∈ (gen n).support := by
    simp only [shamirFirstDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
    rcases hs with ⟨desc', hdesc', _, _, _, _, _, _, _, _, _, _, _, _, heq⟩
    cases heq
    exact hdesc'
  obtain ⟨j, halg1, hcond1, hne⟩ := onTapes_isSome_elim _ s h h' hsome
  have hj1 := forkingAlgorithm_fst_eq_some _ _ s h halg1
  have hj2 := forkingAlgorithm_fst_eq_some _ _ s _ hcond1
  have hsp := shamirForkExtract_eq_of_onTapes (w := challengeWidth n) machine c d keyC keyD n
    s (hw s.desc hmem) default (j := j) (h := h) (h' := h') hne hj1 hj2
  have hpass1 := shamirForkPass_eval_withAnswers (w := challengeWidth n) machine c d keyC keyD n
    s default h
  have hpass2 := shamirForkPass_eval_withAnswers (w := challengeWidth n) machine c d keyC keyD n
    s default (Probability.Forking.splice j h h')
  have hmk : ShamirForkBanks.mk (s.banks (ofFnBits h)).y (s.banks (ofFnBits h)).targetIdx
      (s.banks (ofFnBits h)).uSlots (s.banks (ofFnBits h)).signNonces
      (s.banks (ofFnBits h)).signChals (ofFnBits (Probability.Forking.splice j h h')) =
      s.banks (ofFnBits (Probability.Forking.splice j h h')) := rfl
  have hextract_eq : ∀ r1 r2,
      shamirForkExtractOut s.desc.publicKey (s.banks (ofFnBits h)) r1 r2 =
        shamirForkExtractOut s.desc.publicKey s.zeroBanks r1 r2 := fun _ _ => rfl
  dsimp only [shamirRunFork]
  rw [ProbComp.eval_bind, hpass1, PMF.pure_bind, hsp.1, Nat.add_sub_cancel,
    show (s.banks (ofFnBits h)).answers = ofFnBits h from rfl, ofFnBits_splice, hmk,
    ProbComp.eval_bind, hpass2, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_bind, hextract_eq]
  exact pure_isUnitRoot_eq_one ((Nat.mod_mod _ s.desc.modulus).trans hsp.2.2)

private theorem fork_le_idealUnitInversion (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let w := challengeWidth n
    let default : BitString w := fun _ => false
    let first := shamirFirstDist gen c d keyC keyD n challengeWidth
    let prog := fun s : ShamirFirstState c d keyC keyD n w =>
      shamirTargetForkProgram (w := w) machine c d keyC keyD n s.desc.publicKey s.zeroBanks s.tape
    (PMF.map Option.isSome
      (Probability.Forking.fork first (OracleComp.forkingAlgorithm default (budget + 1) prog)))
        true ≤
      (rsaUnitInversionGame gen (shamirToRSAInverterImpl machine c d keyC keyD challengeWidth) n)
        true +
        (2 : ℝ≥0∞) * (budget + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) := by
  intro w default first prog
  have hle_ideal :
      (PMF.map Option.isSome
        (Probability.Forking.fork first (OracleComp.forkingAlgorithm default (budget + 1) prog)))
          true ≤
        (shamirIdealRSAUnitGame machine c d keyC keyD n gen challengeWidth) true := by
    dsimp only [Probability.Forking.fork, shamirIdealRSAUnitGame]
    simp only [pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun s hs =>
      Probability.PMF.bind_apply_mono_on_support _ true fun h _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun h' _ => ?_
    rw [PMF.pure_apply]
    by_cases hsome : (Probability.Forking.onTapes
        (OracleComp.forkingAlgorithm default (budget + 1) prog) s h h').isSome = true
    · rw [fork_onTapes_ideal_le machine c d keyC keyD n gen challengeWidth hw default s hs h h'
        hsome, hsome]
      simp
    · simp [hsome]
  have hclose := (closeTo_idealRSAUnitGame_real machine c d keyC keyD n gen challengeWidth hsize)
    {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hclose
  exact hle_ideal.trans hclose

private theorem pmf_map_pair_fst {α β γ : Type} (μ : PMF α) (f : α → β) (g : α → γ)
    (p : β → Bool) :
    ((μ.map fun a => (f a, g a)).map fun r => p r.1) = μ.bind fun a => PMF.pure (p (f a)) := by
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

private theorem pure_decide_le_pure_validIndex {q targetIdx : ℕ}
    {res : ShamirForkResult} {pos : Option ℕ} {len : ℕ}
    (h : 0 < res.forkTag ∧ res.slot = targetIdx → ∃ j : Fin q, pos = some j.val ∧ j.val < len) :
    (PMF.pure (decide (0 < res.forkTag ∧ res.slot = targetIdx)) : PMF Bool) true ≤
      (PMF.pure (OracleComp.validIndex q len pos).isSome : PMF Bool) true := by
  by_cases hP : 0 < res.forkTag ∧ res.slot = targetIdx
  · obtain ⟨j, hj1, hj2⟩ := h hP
    simp only [decide_eq_true hP, OracleComp.validIndex, hj1, Option.bind_some, j.isLt, hj2,
      and_self, ↓reduceDIte, Option.isSome_some, le_rfl]
  · simp [hP]

private theorem hop7_countingUniform_le_validIndex (gen : RSAGen) (challengeWidth : ℕ → ℕ) :
    let first := shamirFirstDist gen c d keyC keyD n challengeWidth
    (first.bind fun s =>
      ((interpret OracleComp.countingUniform
        (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
          s.zeroBanks s.tape)).run 0).map
        fun r => decide (0 < r.1.2.forkTag ∧ r.1.2.slot = s.targetIdx)) true ≤
      (first.bind fun s =>
        ((interpret OracleComp.countingUniform
          (shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n
            s.desc.publicKey s.zeroBanks s.tape)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex (budget + 1) run.2
            (OracleComp.forkNamedPosition run)).isSome) true := by
  intro first
  let default : BitString (challengeWidth n) := fun _ => false
  refine Probability.PMF.bind_apply_mono_on_support first true fun s _ => ?_
  rw [OracleComp.run_interpret_countingUniform_eq default _
      (isQueryBounded_shamirTypedProgram machine c d keyC keyD n _ _ _) 0,
    OracleComp.run_interpret_countingUniform_eq default _
      (isQueryBounded_shamirTargetForkProgram machine c d keyC keyD n _ _ _) 0,
    pmf_map_pair_fst (p := fun o : Option ℕ × ShamirForkResult =>
      decide (0 < o.2.forkTag ∧ o.2.slot = s.targetIdx)),
    PMF.bind_map]
  simp only [Function.comp_def, zero_add, OracleComp.forkNamedPosition,
    OracleComp.runWithAnswersOutput]
  have htgt : s.targetIdx = s.zeroBanks.targetIdx := rfl
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ans _ =>
    pure_decide_le_pure_validIndex fun hpos =>
      (shamirTargetForkProgram_run_specs (w := challengeWidth n) s.desc.publicKey s.zeroBanks
        machine c d keyC keyD n s.tape default ans List.length_ofFn List.length_replicate).2
        ⟨hpos.1, hpos.2.trans htgt⟩

/-- Game hop 7: applies the general forking lemma (`OracleComp.toReal_le_add_sqrt_fork_of_le`)
and RSA root extraction to bound any `p : ℝ≥0∞` dominated by `dyadicSize (B + 1)` times the
target-slot typed winning probability against `shamirToRSAInverterImpl` in
`rsaUnitInversionGame`. -/
theorem hop7_ideal_toReal_le (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) {p : ℝ≥0∞}
    (hp : p ≤
      (Probability.dyadicSize (budget + 1) : ℝ≥0∞) *
        ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
          ((interpret OracleComp.countingUniform
            (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
              s.zeroBanks s.tape)).run 0).map
            fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = s.targetIdx)) true) :
    let w := challengeWidth n
    let succ := Game.succProbability
      (rsaUnitInversionGame gen (shamirToRSAInverterImpl machine c d keyC keyD challengeWidth) n)
    p.toReal ≤ (Probability.dyadicSize (budget + 1) : ℝ) *
      (((budget + 1 : ℕ) : ℝ) / (2 ^ w : ℝ) +
        √(((budget + 1 : ℕ) : ℝ) *
          ((succ : ℝ) + 2 * ((budget + 1 : ℕ) : ℝ) * ((5 : ℝ) / (2 ^ n : ℝ))))) := by
  intro w succ
  have hmatch : ∀ t, (fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = t)) =
      (fun r : (Option ℕ × ShamirForkResult) × ℕ =>
        decide (0 < r.1.2.forkTag ∧ r.1.2.slot = t)) := fun _ => funext fun ⟨⟨_, _⟩, _⟩ => rfl
  simp_rw [hmatch] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (hop7_countingUniform_le_validIndex machine c d keyC keyD n gen challengeWidth) zero_le)
  have hfork_le : (PMF.map Option.isSome
      (Probability.Forking.fork (shamirFirstDist gen c d keyC keyD n challengeWidth)
        (OracleComp.forkingAlgorithm (fun _ : Fin (challengeWidth n) => false) (budget + 1)
          fun s : ShamirFirstState c d keyC keyD n (challengeWidth n) =>
            shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n
              s.desc.publicKey s.zeroBanks s.tape))) true ≤
      (succ : ℝ≥0∞) + (2 : ℝ≥0∞) * (budget + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) := by
    rw [Game.coe_succProbability_ennreal]
    exact fork_le_idealUnitInversion machine c d keyC keyD n gen challengeWidth hsize hw
  have hterm_ne : (2 : ℝ≥0∞) * (budget + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (pow_ne_zero _ two_ne_zero))
  have hsucc_ne : (succ : ℝ≥0∞) + (2 : ℝ≥0∞) * (budget + 1 : ℕ) * (5 / 2 ^ n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hterm_ne⟩
  have hrhs_real := OracleComp.toReal_le_add_sqrt_fork_of_le
    (shamirFirstDist gen c d keyC keyD n challengeWidth)
    (fun s : ShamirFirstState c d keyC keyD n (challengeWidth n) =>
      shamirTargetForkProgram (w := challengeWidth n) machine c d keyC keyD n
        s.desc.publicKey s.zeroBanks s.tape)
    (fun _ : Fin (challengeWidth n) => false)
    (fun s => isQueryBounded_shamirTargetForkProgram machine c d keyC keyD n _ _ _)
    (ε := 0) ENNReal.zero_ne_top (by rw [add_zero]) hfork_le hsucc_ne
  have hp'_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hp'
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hp'_real
  refine hp'_real.trans (mul_le_mul_of_nonneg_left (hrhs_real.trans_eq ?_) (Nat.cast_nonneg _))
  have hcard : (Fintype.card (BitString (challengeWidth n)) : ℝ) = (2 ^ w : ℝ) := by
    simp only [w, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [ENNReal.toReal_zero, add_zero, ENNReal.toReal_add ENNReal.coe_ne_top hterm_ne,
    ENNReal.coe_toReal, hcard]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]

end Reduction

end Cslib.Crypto.ShamirIBS.Internal
