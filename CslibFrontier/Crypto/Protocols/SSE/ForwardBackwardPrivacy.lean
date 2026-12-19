/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSE.CounterConstruction

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.LinarithCast

/-!
# Forward- and Backward-Private Dynamic SSE Separations and Witnesses

Top-level hub for dynamic forward- and backward-private Searchable Symmetric Encryption
(re-exporting `CslibFrontier.Crypto.Protocols.SSE.Core` and
`CslibFrontier.Crypto.Protocols.SSE.CounterConstruction`), paired with:
1. Checked file-injection attack separation against naive deterministic-token dynamic SSE
   (`naiveDetSSE`, `fileInjectionSameAdv`, `fileInjectionDiffAdv`; [ZhangKatzPapamanthou2016],
   [Bost2016]).
2. Checked game-level backward-privacy separation showing forward-private `counterIdealSSE` fails
   even Type-III backward privacy (`deletedDocAdversary`,
   `not_lAdaptiveSecure_bpIII_counterIdealSSE`; [BostMinaudOhrimenko2017]).
3. Concrete checked non-vacuity witnesses for `counterIdealSSE` and `counterPRFSSE`.

## Main definitions

* `Cslib.Crypto.Protocols.SSE.NaiveDetUpdateMsg`, `NaiveDetSearchMsg`, `NaiveDetServerState`,
  `naiveDetSSE`, `fileInjectionAdversary`, `fileInjectionSameAdv`, `fileInjectionDiffAdv`:
  deterministic-token dynamic SSE and concrete file-injection adversaries.
* `Cslib.Crypto.Protocols.SSE.deletedDocAdversary`: three-step deleted-document recovery adversary
  against counter-based dynamic SSE.

## Main results

* `Cslib.Crypto.Protocols.SSE.naiveDetSSE_correct`: `naiveDetSSE` is 100% functionally correct.
* `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_real_advantage`,
  `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_sum_advantage`,
  `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_max_advantage`,
  `Cslib.Crypto.Protocols.SSE.not_forwardPrivate_naiveDetSSE`,
  `Cslib.Crypto.Protocols.SSE.not_lAdaptiveSecureWithError_naiveDetSSE`: exact advantage-`1`
  real-world file-injection separation, exact sum `= 1` / max `≥ 1/2` against every forward-private
  simulator, and refutations of `ForwardPrivate` and `LAdaptiveSecureWithError` for `naiveDetSSE`.
* `Cslib.Crypto.Protocols.SSE.counterIdealSSE_deletedDoc_real_advantage`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_bpIII_sum_advantage`,
  `Cslib.Crypto.Protocols.SSE.not_lAdaptiveSecure_bpIII_counterIdealSSE`: game-level separation
  showing forward-private `counterIdealSSE` is not even Type-III backward-private.

## Checked witnesses

* `Cslib.Crypto.Protocols.SSE.counterIdealSSE_nonvacuity_witness`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_nonvacuity_witness`: concrete non-vacuity witnesses
  for ideal and PRF-instantiated counter dynamic SSE.

## Scope

* `counterPRFSSE_nonvacuity_witness` instantiates the finite-PRF key space with the full function
  space `Key := (Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2)` and `F := id` so the computationally
  unbounded query-bounded PRF premise holds at `ε = 0` (short-key PRFs cannot satisfy the
  time-unbounded premise once `q * log |Tag × Mask| > log |Key|`; uniform PPT machine-time
  certification is tracked in `#5293`).

## References

* [CurtmolaGarayKamaraOstrovsky2006] Reza Curtmola, Juan Garay, Seny Kamara, and Rafail Ostrovsky,
  *Searchable Symmetric Encryption: Improved Definitions and Efficient Constructions*, ACM CCS 2006.
* [Bost2016] Raphaël Bost, *Σoφoς: Forward Secure Searchable Encryption*, ACM CCS 2016.
* [BostMinaudOhrimenko2017] Raphaël Bost, Brice Minaud, and Olga Ohrimenko, *Forward and Backward
  Private Searchable Encryption from Constrained Cryptographic Primitives*, ACM CCS 2017.
* [ZhangKatzPapamanthou2016] Yupeng Zhang, Jonathan Katz, and Charalampos Papamanthou, *All Your
  Queries Are Belong to Us: The Power of File-Injection Attacks on Searchable Encryption*, USENIX
  Security 2016.
-/

public section

namespace Cslib.Crypto.Protocols.SSE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Checked File-Injection Attack Witness and Non-Vacuity Witness -/

/-- Server-visible update message of the naive deterministic-token SSE: leaks the deterministic
keyword token `token` alongside `(kind, docId)`. -/
@[ext]
structure NaiveDetUpdateMsg (Tag Id : Type) where
  /-- Deterministic keyword token reused across updates and searches. -/
  token : Tag
  /-- Update kind (`add` or `del`). -/
  kind : UpdateKind
  /-- Updated document identifier. -/
  docId : Id
  deriving DecidableEq, Repr

/-- Server-visible search message of the naive deterministic-token SSE: leaks the deterministic
keyword token `token`. -/
@[ext]
structure NaiveDetSearchMsg (Tag : Type) where
  /-- Deterministic keyword token queried at the server. -/
  token : Tag
  deriving DecidableEq, Repr

/-- Server state of the naive deterministic-token SSE: inverted index keyed directly by
deterministic keyword tokens `Tag`. -/
structure NaiveDetServerState (Tag Id : Type) where
  /-- Map from deterministic keyword tokens to matching document sets. -/
  index : Tag → Finset Id

/-- **Naive deterministic-token dynamic SSE (`naiveDetSSE`)**: derives a fixed deterministic token
`tok w` (for an injective token map `tok : W ↪ Tag`) and reuses `tok w` on both `update` and
`search`. Functionally exact on every initial database, yet trivially broken by file injection. -/
@[expose] noncomputable def naiveDetSSE {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) :
    DynamicSSEScheme W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) where
  ClientState := Unit
  ServerState := NaiveDetServerState Tag Id
  setup db₀ :=
    let idx : Tag → Finset Id := fun t =>
      (db₀.entries.filter fun p => tok p.1 = t).image Prod.snd
    PMF.pure ⟨(), ⟨idx⟩, ()⟩
  update _ sSt kind w ind :=
    let t := tok w
    let updated := match kind with
      | .add => insert ind (sSt.index t)
      | .del => (sSt.index t).erase ind
    PMF.pure ⟨(), ⟨Function.update sSt.index t updated⟩, ⟨t, kind, ind⟩⟩
  search _ sSt w :=
    let t := tok w
    PMF.pure ⟨sSt.index t, (), sSt, ⟨t⟩⟩

private lemma naiveDetSSE_evalOps_eq {W Id Tag : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    (db : Database W Id) (sSt : NaiveDetServerState Tag Id)
    (hinv : ∀ w, sSt.index (tok w) = db.docs w) (ops : List (SSEOp W Id)) :
    (naiveDetSSE tok).evalOps () sSt ops = PMF.pure (db.evalResults ops) := by
  induction ops generalizing db sSt with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | search w =>
      have hstep : (naiveDetSSE tok).search () sSt w =
          PMF.pure ⟨sSt.index (tok w), (), sSt, ⟨tok w⟩⟩ := rfl
      simp only [DynamicSSEScheme.evalOps, hstep, PMF.pure_bind, hinv w,
        ih db sSt hinv, PMF.pure_map, Database.evalResults_cons_search]
    | update kind w ind =>
      let sSt' : NaiveDetServerState Tag Id :=
        ⟨Function.update sSt.index (tok w)
          (match kind with
            | .add => insert ind (sSt.index (tok w))
            | .del => (sSt.index (tok w)).erase ind)⟩
      have hinv' : ∀ w', sSt'.index (tok w') = (db.applyOp (.update kind w ind)).docs w' :=
        fun w' => by
          by_cases hw : w' = w
          · subst hw
            cases kind <;> simp [sSt', Function.update, hinv w']
          · have htne : tok w' ≠ tok w := fun h => hw (tok.injective h)
            cases kind <;> simp [sSt', Function.update, htne, hw, hinv w']
      have hstep : (naiveDetSSE tok).update () sSt kind w ind =
          PMF.pure ⟨(), sSt', ⟨tok w, kind, ind⟩⟩ := rfl
      simp only [DynamicSSEScheme.evalOps, hstep, PMF.pure_bind,
        ih (db.applyOp (.update kind w ind)) sSt' hinv', PMF.pure_map,
        Database.evalResults_cons_update]

/-- `naiveDetSSE` is 100% functionally correct on every initial database `db₀`. -/
theorem naiveDetSSE_correct {W Id Tag : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) (db₀ : Database W Id) :
    (naiveDetSSE (Id := Id) tok).IsCorrectOn db₀ := by
  intro ops res hres
  have hinit : ∀ w, ((db₀.entries.filter fun p => tok p.1 = tok w).image Prod.snd) =
      db₀.docs w := fun w => by
    ext x
    simp [tok.injective.eq_iff]
  have hrun : (naiveDetSSE tok).runResults db₀ ops = PMF.pure (db₀.evalResults ops) := by
    simp only [DynamicSSEScheme.runResults, naiveDetSSE, PMF.pure_bind]
    exact naiveDetSSE_evalOps_eq tok db₀ _ hinit ops
  rw [hrun, PMF.mem_support_pure_iff] at hres
  exact hres

/-- File-injection attack adversary ([ZhangKatzPapamanthou2016], [Bost2016]): searches keyword
`wSearch`, then injects document `ind₀` under keyword `wInject`, and outputs `true` iff the update
token matches the prior search token. -/
@[expose] def fileInjectionAdversary {W Id Tag : Type} [DecidableEq Tag]
    (wSearch wInject : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) where
  initDB := Database.empty
  numSteps := 2
  nextOp _ views :=
    if views.length = 0 then .search wSearch else .add wInject ind₀
  distinguish tr :=
    pure <| match tr.stepViews with
      | [.search sMsg, .update uMsg] => decide (uMsg.token = sMsg.token)
      | _ => false

/-- File-injection adversary injecting under the same keyword `w₀` that was previously searched. -/
abbrev fileInjectionSameAdv {W Id Tag : Type} [DecidableEq Tag] (w₀ : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) :=
  fileInjectionAdversary w₀ w₀ ind₀

/-- File-injection adversary injecting under a distinct keyword `w₁ ≠ w₀` after searching `w₀`. -/
abbrev fileInjectionDiffAdv {W Id Tag : Type} [DecidableEq Tag] (w₀ w₁ : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) :=
  fileInjectionAdversary w₀ w₁ ind₀

/-- In `naiveDetSSE`, searching `w₀` then injecting under `w₀` always matches (`PMF.pure true`). -/
theorem sseRealGame_naiveDetSSE_same {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) (w₀ : W) (ind₀ : Id) :
    sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀) = PMF.pure true := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, naiveDetSSE, fileInjectionSameAdv,
    fileInjectionAdversary]

/-- In `naiveDetSSE`, searching `w₀` then injecting under `w₁ ≠ w₀` never matches
(`PMF.pure false`). -/
theorem sseRealGame_naiveDetSSE_diff {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀) = PMF.pure false := by
  have htne : tok w₁ ≠ tok w₀ := fun h => hne (tok.injective h).symm
  simp [sseRealGame, sseRealTranscript, sseRealSteps, naiveDetSSE, fileInjectionDiffAdv,
    fileInjectionAdversary, htne]

/-- **Checked file-injection real-world separation (`Game.advantage = 1`)**: `naiveDetSSE` allows
the file-injection adversary to distinguish injecting under `w₀` vs `w₁ ≠ w₀` with exact advantage
`1`. -/
theorem naiveDetSSE_fileInjection_real_advantage {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
      (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀)) = 1 := by
  rw [sseRealGame_naiveDetSSE_same, sseRealGame_naiveDetSSE_diff tok hne]
  simp [Game.succProbability]

/-- Under ANY forward-private leakage profile `L` and ANY simulator `S`, the ideal games for
`fileInjectionSameAdv w₀ ind₀` and `fileInjectionDiffAdv w₀ w₁ ind₀` are identically distributed
(because `L.lUpdate` is independent of the injected keyword). -/
theorem sseIdealGame_fileInjection_eq_of_forwardPrivate
    {W Id Tag LSetup LSearch LUpdate : Type} [DecidableEq Tag]
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    (w₀ w₁ : W) (ind₀ : Id) :
    sseIdealGame L S (fileInjectionSameAdv w₀ ind₀) =
      sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀) := by
  have hlu : L.lUpdate Database.empty [.search w₀] .add w₀ ind₀ =
      L.lUpdate Database.empty [.search w₀] .add w₁ ind₀ :=
    hfp Database.empty Database.empty [.search w₀] [.search w₀] .add w₀ w₁ ind₀
  simp only [sseIdealGame, sseIdealTranscript, sseIdealSteps, fileInjectionSameAdv,
    fileInjectionDiffAdv, fileInjectionAdversary, List.length_nil, ↓reduceIte,
    List.nil_append, List.length_singleton, Nat.one_ne_zero, hlu]

/-- **Exact simulation-advantage sum `= 1` against EVERY forward-private simulator**: for any
forward-private leakage profile `L` and any simulator `S`, the real-vs-ideal advantages on
`fileInjectionSameAdv` and `fileInjectionDiffAdv` sum to exactly `1` (hence at least one achieves
advantage `≥ 1 / 2`). -/
theorem naiveDetSSE_fileInjection_sum_advantage
    {W Id Tag LSetup LSearch LUpdate : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
        (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀)) +
      Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
        (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀)) = 1 := by
  rw [sseRealGame_naiveDetSSE_same, sseRealGame_naiveDetSSE_diff tok hne,
    ← sseIdealGame_fileInjection_eq_of_forwardPrivate hfp S w₀ w₁ ind₀,
    Game.advantage_pure_true_left, Game.advantage_pure_false_left, add_comm,
    Game.succProbability_add_failProbability]

/-- **Sharp `≥ 1 / 2` max-advantage lower bound against EVERY forward-private simulator**. -/
theorem naiveDetSSE_fileInjection_max_advantage
    {W Id Tag LSetup LSearch LUpdate : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    (1 / 2 : ℝ≥0) ≤
      max (Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
            (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀)))
          (Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
            (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀))) := by
  let a := Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
    (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀))
  let b := Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
    (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀))
  have hsum : a + b = 1 := naiveDetSSE_fileInjection_sum_advantage tok hfp S hne ind₀
  rw [← NNReal.coe_le_coe]
  change ((1 / 2 : ℝ≥0) : ℝ) ≤ (max a b : ℝ)
  cast_linarith [hsum, le_max_left a b, le_max_right a b]

/-- **Refutation of `ForwardPrivate` for `naiveDetSSE`**: no forward-private leakage profile `L`
makes `naiveDetSSE` `L`-adaptively secure against any adversary class admitting the two constant
file-injection adversary families `fileInjectionSameAdv` and `fileInjectionDiffAdv`. -/
theorem not_forwardPrivate_naiveDetSSE
    {W Id Tag LSetup LSearch LUpdate : ℕ → Type}
    [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    (tok : ∀ n, W n ↪ Tag n)
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (w₀ w₁ : ∀ n, W n) (hne : ∀ n, w₀ n ≠ w₁ n) (ind₀ : ∀ n, Id n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (NaiveDetUpdateMsg (Tag n) (Id n)) (NaiveDetSearchMsg (Tag n))) → Prop}
    (hSame : Admissible fun n => fileInjectionSameAdv (w₀ n) (ind₀ n))
    (hDiff : Admissible fun n => fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)) :
    ¬ ForwardPrivate (fun n => naiveDetSSE (tok n)) L Admissible := by
  rintro ⟨hfp, S, hS⟩
  have hneg : Negligible (fun n =>
      Game.advantage (sseRealGame (naiveDetSSE (tok n)) (fileInjectionSameAdv (w₀ n) (ind₀ n)))
        (sseIdealGame (L n) (S n) (fileInjectionSameAdv (w₀ n) (ind₀ n))) +
      Game.advantage (sseRealGame (naiveDetSSE (tok n))
        (fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)))
        (sseIdealGame (L n) (S n) (fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)))) :=
    (hS _ hSame).add (hS _ hDiff)
  have hone : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    hneg.congr fun n =>
      naiveDetSSE_fileInjection_sum_advantage (tok n) (hfp n) (S n) (hne n) (ind₀ n)
  exact not_negligible_const one_ne_zero hone

/-- **Refutation of concrete `LAdaptiveSecureWithError` for `naiveDetSSE`**: for any forward-private
leakage profile family `L` and error schedule `ε` falling strictly below `1 / 2` at some parameter,
`naiveDetSSE` cannot satisfy `LAdaptiveSecureWithError`. -/
theorem not_lAdaptiveSecureWithError_naiveDetSSE
    {W Id Tag LSetup LSearch LUpdate : ℕ → Type}
    [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    (tok : ∀ n, W n ↪ Tag n)
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (hfp : ∀ n, IsForwardPrivateLeakage (L n))
    (w₀ w₁ : ∀ n, W n) (hne : ∀ n, w₀ n ≠ w₁ n) (ind₀ : ∀ n, Id n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (NaiveDetUpdateMsg (Tag n) (Id n)) (NaiveDetSearchMsg (Tag n))) → Prop}
    (hSame : Admissible fun n => fileInjectionSameAdv (w₀ n) (ind₀ n))
    (hDiff : Admissible fun n => fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n))
    {ε : ℕ → ℝ≥0} (hε : ∃ n, ε n < 1 / 2) :
    ¬ LAdaptiveSecureWithError (fun n => naiveDetSSE (tok n)) L Admissible ε := by
  rintro ⟨S, hS⟩
  rcases hε with ⟨n, hn⟩
  have hmax := naiveDetSSE_fileInjection_max_advantage (tok n) (hfp n) (S n) (hne n) (ind₀ n)
  exact not_lt_of_ge (hmax.trans (max_le (hS _ hSame n) (hS _ hDiff n))) hn

/-! ### Game-Level Separation: Forward-Private `counterIdealSSE` Is Not Backward-Private -/

/-- Three-step backward-privacy attack adversary against counter-based SSE: inserts `indTarget`
under `w₀`, immediately deletes `indTarget` under `w₀`, searches `w₀`, and unmasks the first update
entry using the first revealed search token to test whether the deleted document was `indProbe`. -/
@[expose] def deletedDocAdversary {W Id Tag Mask : Type}
    [DecidableEq Id] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (w₀ : W) (indTarget indProbe : Id) :
    SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)) where
  initDB := Database.empty
  numSteps := 3
  nextOp _ views :=
    if views.length = 0 then .add w₀ indTarget
    else if views.length = 1 then .del w₀ indTarget
    else .search w₀
  distinguish tr :=
    pure <| match tr.stepViews with
      | [.update e₀, .update _, .search (tok₀ :: _)] =>
        decide (codec.decode (e₀.ciphertext - tok₀.mask) = (.add, indProbe))
      | _ => false

/-- In `counterIdealSSE`, searching after inserting and deleting `ind₀` reveals `ind₀` with
probability `1` (regardless of tag collisions). -/
theorem sseRealGame_counterIdealSSE_deletedDoc_match {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W) (ind₀ : Id) :
    sseRealGame (counterIdealSSE (Tag := Tag) codec) (deletedDocAdversary codec w₀ ind₀ ind₀) =
      PMF.pure true := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, counterIdealSSE, deletedDocAdversary,
    codec.decode_encode]

/-- In `counterIdealSSE`, inserting and deleting `ind₁ ≠ ind₀` yields `PMF.pure false` when probing
for `ind₀`. -/
theorem sseRealGame_counterIdealSSE_deletedDoc_mismatch {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W)
    {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    sseRealGame (counterIdealSSE (Tag := Tag) codec) (deletedDocAdversary codec w₀ ind₁ ind₀) =
      PMF.pure false := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, counterIdealSSE, deletedDocAdversary,
    codec.decode_encode, hne.symm]

/-- **Checked backward-privacy real-world separation (`Game.advantage = 1`)**: `deletedDocAdversary`
recovers deleted document identifiers in `counterIdealSSE` with exact advantage `1`. -/
theorem counterIdealSSE_deletedDoc_real_advantage {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W)
    {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₀ ind₀))
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₁ ind₀)) = 1 := by
  rw [sseRealGame_counterIdealSSE_deletedDoc_match,
    sseRealGame_counterIdealSSE_deletedDoc_mismatch codec w₀ hne]
  simp [Game.succProbability]

/-- Under Type-III backward-private leakage `bpIIILeakage`, inserting and deleting `ind₀` vs.
`ind₁` under `w₀` followed by searching `w₀` produces the exact same `(lSetup, lUpdate, lSearch)`
leakage stream, so every stateful simulator `S` yields identical ideal games. -/
theorem sseIdealGame_bpIII_deletedDoc_eq {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask)
    (S : SSESimulator ℕ (BPLeakageIII Id) UpdateKind Unit (CounterEntry Tag Mask)
      (List (CounterToken Tag Mask)))
    (w₀ : W) (ind₀ ind₁ : Id) :
    sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₀ ind₀) =
      sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₁ ind₀) := by
  have hls : (bpIIILeakage W Id).lSearch Database.empty [.add w₀ ind₀, .del w₀ ind₀] w₀ =
      (bpIIILeakage W Id).lSearch Database.empty [.add w₀ ind₁, .del w₀ ind₁] w₀ := by
    simp [bpIIILeakage, timeDB, updatesOn, delHist, trackHistory, histUpdateRecords,
      histUpdateRecordsAux, HistoryTrack.step]
  simp only [sseIdealGame, sseIdealTranscript, sseIdealSteps, deletedDocAdversary,
    List.length_nil, ↓reduceIte, List.nil_append, List.singleton_append, List.length_cons,
    Nat.reduceEqDiff, hls]
  rfl

/-- **Exact Type-III simulation-advantage sum `= 1` for `counterIdealSSE`**: against EVERY
Type-III backward-privacy simulator `S`, the real-vs-ideal advantages on `deletedDocAdversary`
for `ind₀` and `ind₁ ≠ ind₀` sum to exactly `1`. -/
theorem counterIdealSSE_bpIII_sum_advantage {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (S : SSESimulator ℕ (BPLeakageIII Id) UpdateKind Unit (CounterEntry Tag Mask)
      (List (CounterToken Tag Mask)))
    (w₀ : W) {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₀ ind₀))
        (sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₀ ind₀)) +
      Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₁ ind₀))
        (sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₁ ind₀)) = 1 := by
  rw [sseRealGame_counterIdealSSE_deletedDoc_match,
    sseRealGame_counterIdealSSE_deletedDoc_mismatch codec w₀ hne,
    ← sseIdealGame_bpIII_deletedDoc_eq codec S w₀ ind₀ ind₁,
    Game.advantage_pure_true_left, Game.advantage_pure_false_left, add_comm,
    Game.succProbability_add_failProbability]

/-- **Game-level refutation of Type-III backward privacy for `counterIdealSSE`**: although
`counterIdealSSE` is forward-private (`counterIdealSSE_forwardPrivate`), it is not
`bpIIILeakage`-adaptively secure (and hence by `LAdaptiveSecure.of_refines` not Type-II or Type-I
backward-private either) whenever `Admissible` admits the two deleted-document adversaries. -/
theorem not_lAdaptiveSecure_bpIII_counterIdealSSE {W Id Tag Mask : ℕ → Type}
    [∀ n, DecidableEq (W n)] [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    [∀ n, AddCommGroup (Mask n)] [∀ n, Fintype (Mask n)]
    (codec : ∀ n, PayloadCodec (Id n) (Mask n))
    (w₀ : ∀ n, W n) (ind₀ ind₁ : ∀ n, Id n) (hne : ∀ n, ind₀ n ≠ ind₁ n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (CounterEntry (Tag n) (Mask n)) (List (CounterToken (Tag n) (Mask n)))) → Prop}
    (hMatch : Admissible fun n => deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n))
    (hMis : Admissible fun n => deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)) :
    ¬ LAdaptiveSecure (fun n => counterIdealSSE (Tag := Tag n) (codec n))
        (fun n => bpIIILeakage (W n) (Id n)) Admissible := by
  rintro ⟨S, hS⟩
  have hneg : Negligible (fun n =>
      Game.advantage
          (sseRealGame (counterIdealSSE (Tag := Tag n) (codec n))
            (deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n)))
          (sseIdealGame (bpIIILeakage (W n) (Id n)) (S n)
            (deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n))) +
        Game.advantage
          (sseRealGame (counterIdealSSE (Tag := Tag n) (codec n))
            (deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)))
          (sseIdealGame (bpIIILeakage (W n) (Id n)) (S n)
            (deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)))) :=
    (hS _ hMatch).add (hS _ hMis)
  have hone : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    hneg.congr fun n =>
      counterIdealSSE_bpIII_sum_advantage (codec n) (S n) (w₀ n) (hne n)
  exact not_negligible_const one_ne_zero hone

/-- **Checked non-vacuity witness for dynamic SSE forward privacy**: the concrete `counterIdealSSE`
instance over `W = Bool`, `Id = ZMod 2`, `Tag = Fin 16`, `Mask = ZMod 2 × ZMod 2` achieves
probability-`1` correctness on single-update workloads and exact `Game.advantage = 0 < 1` against
every adaptive adversary, satisfying `ForwardPrivate`. -/
theorem counterIdealSSE_nonvacuity_witness :
    ForwardPrivate
      (fun _ : ℕ => counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2))
      (fun _ : ℕ => counterForwardLeakage Bool (ZMod 2))
      (fun _ => True) ∧
    (∀ A, Game.advantage
      (sseRealGame (counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)) A)
      (sseIdealGame (counterForwardLeakage Bool (ZMod 2))
        (counterSSESimulator (Tag := Fin 16) (zmodPayloadCodec 2)) A) < 1) ∧
    Pr[(counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)).correctnessGame
      Database.empty [.add false 0, .search false]] = 1 :=
  ⟨counterIdealSSE_forwardPrivate (fun _ => zmodPayloadCodec 2) (fun _ => True),
    fun A => by simp [counterIdealSSE_advantage_eq_zero],
    counterIdealSSE_correct_of_numUpdates_le_one (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)
      (by simp)⟩

/-- **Checked non-vacuity witness for `counterPRFSSE`**: instantiating the PRF key space with the
full function space `Key := (Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2)` and `F := id` (so the
computationally unbounded query-bounded PRF premise holds at exact error `ε = 0`; short-key PRFs
cannot satisfy the time-unbounded premise once `q * log |Tag × Mask| > log |Key|`, see `#5293`)
yields both `Game.advantage < 1` via `counterPRFSSE_advantage_le_of_prf_queryBound` and correctness
failure probability `< 1` via `counterPRFSSE_correctness_failure_le_of_prf_queryBound`. -/
theorem counterPRFSSE_nonvacuity_witness :
    let F : ((Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2)) →
        (Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2) := id
    (∀ A, A.numSteps ≤ 4 →
      Game.advantage
        (sseRealGame (counterPRFSSE (zmodPayloadCodec 2) 4 F) A)
        (sseIdealGame (counterForwardLeakage Bool (ZMod 2))
          (counterSSESimulator (Tag := Fin 16) (zmodPayloadCodec 2)) A) < 1) ∧
    Pr[((counterPRFSSE (zmodPayloadCodec 2) 4 F).correctnessGame Database.empty
        [.add false 0, .add true 1, .search false]).map Bool.not] < 1 := by
  intro F
  have hprf : ∀ B : PRF.Adversary (Bool × Fin 4) (Fin 16 × (ZMod 2 × ZMod 2)),
      PRF.advantage F B ≤ 0 := fun B => by
    simp [PRF.advantage, PRF.realExperiment, PRF.idealExperiment, F]
  refine ⟨fun A hA => ?_, ?_⟩
  · have hle := counterPRFSSE_advantage_le_of_prf_queryBound (zmodPayloadCodec 2) 4 F A hA
      (fun B _ => hprf B)
    exact lt_of_le_of_lt hle (by norm_num)
  · have hle := counterPRFSSE_correctness_failure_le_of_prf_queryBound (zmodPayloadCodec 2) 4 F
      [.add false 0, .add true 1, .search false] (by simp) (fun B _ => hprf B)
    exact lt_of_le_of_lt hle (by norm_num [numUpdates])

end Cslib.Crypto.Protocols.SSE
