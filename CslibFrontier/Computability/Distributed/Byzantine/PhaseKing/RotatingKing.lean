/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Foundations.Data.Finset.UniqueElem
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.EquivFin

/-!
# Unique threshold extraction and the two-round rotating-king protocol (`phaseKing`)

Defines `Cslib.Distributed.Byzantine.uniqueAboveOn` together with its uniqueness and strict-majority
characterizations (`uniqueAboveOn_eq_some_iff`, `uniqueAboveOn_eq_some_iff_of_lt_two_mul`,
`card_filter_le_of_eqOn_sdiff`, `card_filter_le_sdiff_add`), and formalizes the 2-round-per-phase
rotating-king synchronous protocol step (`PhaseKingState`, `phaseKing`, `phaseKing_persists`,
`phaseKing_converges_of_notMem`, `phaseKing_solvesByzantineAgreement`,
`exists_polyMsg_solvesByzantineAgreement`) along with the `Fin 4, t = 1` tightness counterexample
(`phaseKing_fails_four_one`), matching [BermanGaray1989]. Isolates `Mathlib.Data.Fintype.EquivFin`
from the multivalued-to-binary reduction.
-/

public section

namespace Cslib.Distributed.Byzantine

open Finset
open Cslib.ForMathlib.Finset (uniqueElem? uniqueElem?_eq_some_iff)

/-! ### Unique threshold extraction -/

/-- Return `some v` when `v` is the unique value in `dom.image f` whose multiplicity on `dom` is
at least `k`, and `none` otherwise. -/
@[expose] def uniqueAboveOn {P V : Type*} [DecidableEq V] (dom : Finset P) (k : ℕ) (f : P → V) :
    Option V :=
  uniqueElem? ((dom.image f).filter fun v => k ≤ (dom.filter fun p => f p = v).card)

/-- For `1 ≤ k`, `uniqueAboveOn dom k f = some v` if and only if `v` appears at least `k` times on
`dom` and every value appearing at least `k` times on `dom` equals `v`. -/
theorem uniqueAboveOn_eq_some_iff {P V : Type*} [DecidableEq V] {dom : Finset P} {k : ℕ}
    (hk : 1 ≤ k) {f : P → V} {v : V} :
    uniqueAboveOn dom k f = some v ↔
      k ≤ (dom.filter fun p => f p = v).card ∧
        ∀ w, k ≤ (dom.filter fun p => f p = w).card → w = v := by
  have hmem (w : V) :
      w ∈ (dom.image f).filter (fun w => k ≤ (dom.filter fun p => f p = w).card) ↔
        k ≤ (dom.filter fun p => f p = w).card := by
    simp only [Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
    exact fun hw => (Finset.card_pos.1 (lt_of_lt_of_le hk hw)).imp fun _ => Finset.mem_filter.1
  rw [uniqueAboveOn, uniqueElem?_eq_some_iff, Finset.ext_iff]
  simp only [hmem, Finset.mem_singleton]
  exact ⟨fun h => ⟨(h v).2 rfl, fun w hw => (h w).1 hw⟩,
    fun ⟨hv, huniq⟩ w => ⟨huniq w, fun hw => hw ▸ hv⟩⟩

/-- When `dom.card < 2 * k`, at most one value can appear `k` times on `dom`, so
`uniqueAboveOn dom k f = some v` holds precisely when `v` has multiplicity at least `k`. -/
theorem uniqueAboveOn_eq_some_iff_of_lt_two_mul {P V : Type*} [DecidableEq V] {dom : Finset P}
    {k : ℕ} (hdom : dom.card < 2 * k) {f : P → V} {v : V} :
    uniqueAboveOn dom k f = some v ↔ k ≤ (dom.filter fun p => f p = v).card := by
  classical
  rw [uniqueAboveOn_eq_some_iff (by omega)]
  exact ⟨And.left, fun hv => ⟨hv, fun w hw => by finset_card⟩⟩

/-- If `m` agrees with `g` outside `F`, the occurrences of `v` under `g` on `univ \ F` are bounded
by its occurrences under `m` on `univ`. -/
theorem card_filter_le_of_eqOn_sdiff {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {F : Finset P} {m g : P → V} (h : ∀ j ∉ F, m j = g j) (v : V) :
    ((univ \ F).filter fun j => g j = v).card ≤ (univ.filter fun j => m j = v).card :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
    exact ⟨hj.1.1, (h j hj.1.2).trans hj.2⟩

/-- If `m` agrees with `g` outside `F`, the occurrences of `v` under `m` on `univ` are bounded by
its occurrences under `g` on `univ \ F` plus `F.card`. -/
theorem card_filter_le_sdiff_add {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {F : Finset P} {m g : P → V} (h : ∀ j ∉ F, m j = g j) (v : V) :
    (univ.filter fun j => m j = v).card ≤
      ((univ \ F).filter fun j => g j = v).card + F.card := by
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hu, hmj⟩ := Finset.mem_filter.1 hj
  exact if hjF : j ∈ F then Finset.mem_union_right _ hjF else
    Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hu, hjF⟩, (h j hjF).symm.trans hmj⟩)

/-! ### Two-round rotating-king protocol step (`4 * t < n`) -/

/-- Local state of a process in the 2-round-per-phase `phaseKing` protocol: its current estimate
`est`, the tie-break value `kingProposal` it would broadcast as phase king in the second round of
the current phase, and the `overwhelming` value (if any) seen with multiplicity at least `n - t` in
the first round of the current phase. -/
structure PhaseKingState (V : Type*) where
  /-- Current decision estimate. -/
  est : V
  /-- Value proposed as phase king in round `2 * k + 1` (`multiplicity ≥ n - 2 * t`, else `est`). -/
  kingProposal : V
  /-- Unique value received at least `n - t` times in round `2 * k`, if any. -/
  overwhelming : Option V
  deriving @[expose] DecidableEq

section PhaseKing

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Two-round-per-phase rotating-king protocol step toward `#7210` (after
[Berman and Garay][BermanGaray1989]; primary-source locator verification and the 3-round-per-phase
`3 * t < n` extension of [Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`).

Runs `t + 1` two-round phases indexed by `kings : Fin (t + 1) ↪ P`, with every point-to-point
message a single element of `V`:
* **Round `2 * k` (`r % 2 = 0`, `r / 2 = k < t + 1`):** every process broadcasts `s.est`, sets
  `kingProposal` to the unique value of multiplicity `≥ n - 2 * t` (defaulting to `s.est`), and
  sets `overwhelming` to the unique value of multiplicity `≥ n - t` (if any).
* **Round `2 * k + 1` (`r % 2 = 1`, `r / 2 = k < t + 1`):** `kings ⟨k, hk⟩` broadcasts
  `s.kingProposal` (other processes send `s.est`), and every process sets `est` to
  `s.overwhelming.getD (m (kings ⟨k, hk⟩))`.
* **Rounds `≥ 2 * (t + 1)`:** local states freeze. -/
@[expose] def phaseKing (t : ℕ) (kings : Fin (t + 1) ↪ P) :
    SyncProtocol P V V (PhaseKingState V) V where
  init _ v := ⟨v, v, none⟩
  send r i s _ :=
    if hk : r / 2 < t + 1 then
      if r % 2 = 0 then s.est
      else if i = kings ⟨r / 2, hk⟩ then s.kingProposal else s.est
    else s.est
  update r _ s m :=
    if hk : r / 2 < t + 1 then
      if r % 2 = 0 then
        { est := s.est
          kingProposal := (uniqueAboveOn univ (Fintype.card P - 2 * t) m).getD s.est
          overwhelming := uniqueAboveOn univ (Fintype.card P - t) m }
      else
        { s with est := s.overwhelming.getD (m (kings ⟨r / 2, hk⟩)) }
    else s
  output _ s := s.est

private theorem phaseKing_step_even {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1) (i : P) :
    (phaseKing t kings).state F adv x (2 * k + 1) i =
      let s := (phaseKing t kings).state F adv x (2 * k) i
      let m : P → V := fun j =>
        if j ∈ F then adv (2 * k) j i else ((phaseKing t kings).state F adv x (2 * k) j).est
      { est := s.est
        kingProposal := (uniqueAboveOn univ (Fintype.card P - 2 * t) m).getD s.est
        overwhelming := uniqueAboveOn univ (Fintype.card P - t) m } := by
  simp only [SyncProtocol.state, phaseKing, Nat.mul_div_right _ Nat.zero_lt_two, hk,
    ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte]

private theorem phaseKing_step_odd {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1) (i : P) :
    ((phaseKing t kings).state F adv x (2 * (k + 1)) i).est =
      let s := (phaseKing t kings).state F adv x (2 * k + 1) i
      let king := kings ⟨k, hk⟩
      s.overwhelming.getD (if king ∈ F then adv (2 * k + 1) king i
        else ((phaseKing t kings).state F adv x (2 * k + 1) king).kingProposal) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  simp only [SyncProtocol.state, phaseKing, show (2 * k + 1) / 2 = k by omega, hk,
    ↓reduceDIte, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]

/-- Unanimity persistence for `phaseKing`: across any phase `k < t + 1` (even when
`kings ⟨k, hk⟩ ∈ F` equivocates arbitrarily), if `F.card ≤ t`, `2 * t < Fintype.card P`, and all
correct processes enter phase `k` with `est = v`, then all correct processes finish phase `k` with
`est = v`. -/
theorem phaseKing_persists {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P} (hF : F.card ≤ t)
    (hn : 2 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V) {k : ℕ} (hk : k < t + 1)
    {v : V} (huniv : ∀ p ∉ F, ((phaseKing t kings).state F adv x (2 * k) p).est = v) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * (k + 1)) i).est = v := by
  intro i _
  rw [phaseKing_step_odd kings F adv x hk i, phaseKing_step_even kings F adv x hk i]
  dsimp only
  set m : P → V := fun j =>
    if j ∈ F then adv (2 * k) j i else ((phaseKing t kings).state F adv x (2 * k) j).est
  have hover : uniqueAboveOn univ (Fintype.card P - t) m = some v := by
    rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)]
    have hsub : univ \ F ⊆ univ.filter (fun j => m j = v) := fun j hj => by
      simp [m, (Finset.mem_sdiff.1 hj).2, huniv j (Finset.mem_sdiff.1 hj).2]
    finset_card
  rw [hover, Option.getD_some]

/-- Honest-king convergence for `phaseKing`: if `F.card ≤ t`, `4 * t < Fintype.card P`, and the
king `kings k` of phase `k` is correct (`kings k ∉ F`), then all correct processes end phase `k`
with the same estimate (namely `kings k`'s `kingProposal` from round `2 * k`). -/
theorem phaseKing_converges_of_notMem {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P}
    (hF : F.card ≤ t) (hn : 4 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V)
    (k : Fin (t + 1)) (hking : kings k ∉ F) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * (k.val + 1)) i).est =
      ((phaseKing t kings).state F adv x (2 * k.val + 1) (kings k)).kingProposal := by
  intro i _
  rw [phaseKing_step_odd kings F adv x k.isLt i, phaseKing_step_even kings F adv x k.isLt i]
  simp only [Fin.eta, hking, ↓reduceIte]
  set mi : P → V := fun j =>
    if j ∈ F then adv (2 * k.val) j i
    else ((phaseKing t kings).state F adv x (2 * k.val) j).est
  cases hover : uniqueAboveOn univ (Fintype.card P - t) mi with
  | none => rfl
  | some v =>
    rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)] at hover
    -- At least `n - 2 * t` correct processes broadcast `v`, so the correct king sees `≥ n - 2 * t`.
    rw [Option.getD_some, phaseKing_step_even kings F adv x k.isLt (kings k)]
    dsimp only
    set mk : P → V := fun j =>
      if j ∈ F then adv (2 * k.val) j (kings k)
      else ((phaseKing t kings).state F adv x (2 * k.val) j).est
    have hmi := card_filter_le_sdiff_add (F := F) (m := mi)
      (g := fun j => ((phaseKing t kings).state F adv x (2 * k.val) j).est)
      (fun j hj => by simp only [mi, hj, ↓reduceIte]) v
    have hmk := card_filter_le_of_eqOn_sdiff (F := F) (m := mk)
      (g := fun j => ((phaseKing t kings).state F adv x (2 * k.val) j).est)
      (fun j hj => by simp only [mk, hj, ↓reduceIte]) v
    have hk_over : uniqueAboveOn univ (Fintype.card P - 2 * t) mk = some v := by
      rw [uniqueAboveOn_eq_some_iff_of_lt_two_mul (by finset_card)]
      omega
    rw [hk_over, Option.getD_some]

private theorem phaseKing_persists_from {t : ℕ} (kings : Fin (t + 1) ↪ P) {F : Finset P}
    (hF : F.card ≤ t) (hn : 2 * t < Fintype.card P) (adv : ℕ → P → P → V) (x : P → V) {v : V}
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ t + 1)
    (huniv : ∀ p ∉ F, ((phaseKing t kings).state F adv x (2 * k) p).est = v) :
    ∀ i ∉ F, ((phaseKing t kings).state F adv x (2 * m) i).est = v := by
  induction m, hkm using Nat.le_induction with
  | base => exact huniv
  | succ m _ ih => exact phaseKing_persists kings hF hn adv x (by omega) (ih (by omega))

/-- `phaseKing` freezes local states once all `t + 1` two-round phases have completed
(`2 * (t + 1) ≤ R`). -/
theorem phaseKing_state_eq_of_le {t : ℕ} (kings : Fin (t + 1) ↪ P) (F : Finset P)
    (adv : ℕ → P → P → V) (x : P → V) {R : ℕ} (hR : 2 * (t + 1) ≤ R) :
    (phaseKing t kings).state F adv x R = (phaseKing t kings).state F adv x (2 * (t + 1)) := by
  induction R, hR using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    funext i
    simpa only [SyncProtocol.state, phaseKing, show ¬r / 2 < t + 1 by omega,
      ↓reduceDIte] using congrFun ih i

/-- Protocol-correctness step toward `#7210` (after [Berman and Garay][BermanGaray1989];
primary-source check, inventory registration, and the 3-round-per-phase `3 * t < n` extension of
[Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`): whenever
`4 * t < Fintype.card P` and `2 * (t + 1) ≤ R`, `phaseKing t kings` solves multivalued Byzantine
agreement against at most `t` faults in `R` rounds with single-value messages (`Msg = V`). -/
theorem phaseKing_solvesByzantineAgreement {t : ℕ} (kings : Fin (t + 1) ↪ P)
    (hn : 4 * t < Fintype.card P) {R : ℕ} (hR : 2 * (t + 1) ≤ R) :
    (phaseKing t kings (V := V)).SolvesByzantineAgreement t R where
  agreement F hF adv x i hi j hj := by
    rw [SyncProtocol.decision, SyncProtocol.decision,
      phaseKing_state_eq_of_le kings F adv x hR]
    change ((phaseKing t kings).state F adv x (2 * (t + 1)) i).est =
      ((phaseKing t kings).state F adv x (2 * (t + 1)) j).est
    -- Among `t + 1` distinct kings, at least one lies outside `F` (`F.card ≤ t`).
    obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), kings k ∉ F := by
      by_contra! hall
      have hsub : univ.map kings ⊆ F := fun p hp =>
        (Finset.mem_map.1 hp).elim fun k ⟨_, hk⟩ => hk ▸ hall k
      finset_card
    have hconv := phaseKing_converges_of_notMem kings hF hn adv x k hk
    have hpers := phaseKing_persists_from kings hF (by omega) adv x
      (Nat.succ_le_of_lt k.isLt) le_rfl hconv
    exact (hpers i hi).trans (hpers j hj).symm
  validity F hF adv x v hv i hi := by
    rw [SyncProtocol.decision, phaseKing_state_eq_of_le kings F adv x hR]
    exact phaseKing_persists_from kings hF (by omega) adv x (Nat.zero_le (t + 1)) le_rfl hv i hi

end PhaseKing

/-- Single-value-message existence step toward `#7210` (after [Berman and Garay][BermanGaray1989];
primary-source check and the 3-round-per-phase `3 * t < n` extension of
[Berman, Garay and Perry][BermanGarayPerry1989] remain open under `#7210`): whenever
`4 * t < Fintype.card P` and `2 * (t + 1) ≤ R`, there exists a synchronous protocol over `V` with
constant-field local state `PhaseKingState V` and message alphabet `V` itself
(`2 * (t + 1) * (|P| - |F|) * |P|` honest point-to-point transmissions across the `2 * (t + 1)`
active rounds) solving `t`-resilient Byzantine agreement in `R` rounds. -/
theorem exists_polyMsg_solvesByzantineAgreement {P : Type*} [Fintype P] [DecidableEq P]
    (V : Type*) {t R : ℕ} (hn : 4 * t < Fintype.card P) (hR : 2 * (t + 1) ≤ R) :
    ∃ π : SyncProtocol P V V (PhaseKingState V) V, π.SolvesByzantineAgreement t R := by
  classical
  let kings : Fin (t + 1) ↪ P :=
    (Fin.castLEEmb (by omega)).trans (Fintype.equivFin P).symm.toEmbedding
  exact ⟨phaseKing t kings, phaseKing_solvesByzantineAgreement kings hn hR⟩

/-! ### Sharpness of `4 * t < n` for 2-round Phase-King (`Fin 4, t = 1`) -/

private def mkTwoKings (k₀ k₁ : Fin 4) (h : k₀ ≠ k₁) : Fin 2 ↪ Fin 4 where
  toFun i := if i = 0 then k₀ else k₁
  inj' := by
    revert k₀ k₁ h
    decide

private def thirdHonest (k₀ k₁ : Fin 4) : Fin 4 :=
  if k₀ ≠ 0 ∧ k₁ ≠ 0 then 0
  else if k₀ ≠ 1 ∧ k₁ ≠ 1 then 1
  else 2

/-- Sharpness of `4 * t < n` for two-round `phaseKing`: on `Fin 4` with `t = 1` (`4 * t = n`,
contrasting with `om1` and `om`, which succeed on `Fin 4` using 2-round relay vectors/trees),
`phaseKing 1 kings` fails to solve 1-fault Byzantine agreement for **every** king schedule
`kings : Fin 2 ↪ Fin 4` and **every** round bound `R`.

In phase 0, faulty `kings 1` creates a `2`-versus-`2` tie (`multiplicity = n - 2 * t = 2`) at the
honest king `kings 0` while giving another honest process `p` multiplicity `n - t = 3` for the
opposite bit; in phase 1, `kings 1` is the phase king and equivocates to split `kings 0` and `p`. -/
theorem phaseKing_fails_four_one (kings : Fin 2 ↪ Fin 4) (R : ℕ) :
    ¬ (phaseKing 1 kings (V := Bool)).SolvesByzantineAgreement 1 R := by
  intro hsolves
  have hne : kings 0 ≠ kings 1 := kings.injective.ne (by decide)
  have hkings : kings = mkTwoKings (kings 0) (kings 1) hne := by
    ext ⟨_ | _ | _, h⟩
    exacts [rfl, rfl, absurd h (by omega)]
  let p := thirdHonest (kings 0) (kings 1)
  let F : Finset (Fin 4) := {kings 1}
  let x : Fin 4 → Bool := fun i => decide (i ≠ kings 0)
  let adv : ℕ → Fin 4 → Fin 4 → Bool := fun r _ i => if r = 2 then true else decide (i = p)
  have hmin (i : Fin 4) : (phaseKing 1 kings).decision F adv x R i =
      (phaseKing 1 kings).decision F adv x (min R 4) i := by
    rcases le_or_gt 4 R with hR | hR
    · simp [SyncProtocol.decision, Nat.min_eq_right hR,
        phaseKing_state_eq_of_le kings F adv x hR, phaseKing_state_eq_of_le kings F adv x le_rfl]
    · rw [Nat.min_eq_left hR.le]
  let r' : Fin 5 := ⟨min R 4, by omega⟩
  have hsuff : ∀ (k₀ k₁ : Fin 4) (h : k₀ ≠ k₁) (r : Fin 5),
      ({k₁} : Finset (Fin 4)).card ≤ 1 ∧ k₀ ∉ ({k₁} : Finset (Fin 4)) ∧
      thirdHonest k₀ k₁ ∉ ({k₁} : Finset (Fin 4)) ∧
      (phaseKing 1 (mkTwoKings k₀ k₁ h)).decision {k₁}
        (fun rd _ i => if rd = 2 then true else decide (i = thirdHonest k₀ k₁))
        (fun i => decide (i ≠ k₀)) r.val k₀ ≠
      (phaseKing 1 (mkTwoKings k₀ k₁ h)).decision {k₁}
        (fun rd _ i => if rd = 2 then true else decide (i = thirdHonest k₀ k₁))
        (fun i => decide (i ≠ k₀)) r.val (thirdHonest k₀ k₁) := by
    decide
  obtain ⟨hF, hk₀, hp, hdis⟩ := hsuff (kings 0) (kings 1) hne r'
  rw [← hkings] at hdis
  exact hdis (hmin (kings 0) ▸ hmin p ▸ hsolves.agreement F hF adv x (kings 0) hk₀ p hp)

end Cslib.Distributed.Byzantine
