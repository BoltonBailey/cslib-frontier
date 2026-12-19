/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing.Basic
public import CslibFrontier.GameTheory.Strategic.Payoff
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bounded-Round Impossibility and Geometric Stage Game

Halpern–Teague bounded-round `IDoWDS` impossibility for single-round simultaneous `(t, n)` share
broadcast, `T`-round gradual-release / uniform-ramp protocols, and `T`-round known-final-round
protocols, together with the one-shot stage game of the randomized geometric-termination protocol
([HalpernTeague2004]; [AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2).

## Main definitions

* `ReconstructionGame.simultaneousGame`, `ReconstructionGame.gradualReleaseGame`,
  `ReconstructionGame.uniformRampGame`, `ReconstructionGame.knownHorizonGame`: single-round and
  `T`-round cutoff reconstruction games.
* `ReconstructionGame.geometricStageGame`: single-stage randomized geometric-termination game.

## Main results

* `ReconstructionGame.withhold_weaklyDominates_broadcast`,
  `ReconstructionGame.idowdsIter_simultaneousGame_one`: single-round dominance and `IDoWDS`.
* `ReconstructionGame.hasBackwardInductionDominance_gradualReleaseGame`,
  `ReconstructionGame.idowdsIter_gradualReleaseGame`,
  `ReconstructionGame.hasBackwardInductionDominance_uniformRampGame`,
  `ReconstructionGame.idowdsIter_uniformRampGame`: `T`-round gradual-release `IDoWDS` collapse.
* `ReconstructionGame.payoff_knownHorizonGame_eq_uMinus_of_mem_idowdsIter_one`: known-horizon
  collapse after one `IDoWDS` step.
* `ReconstructionGame.honest_isPureNash_geometricStageGame`,
  `ReconstructionGame.honest_isStrictPureNash_geometricStageGame`,
  `ReconstructionGame.honest_isPureNash_geometricStageGame_iff`,
  `ReconstructionGame.broadcast_weaklyDominates_withhold_geometricStageGame`,
  `ReconstructionGame.idowdsIter_geometricStageGame_one`: stage Nash threshold and `IDoWDS`.
-/

public section

namespace Cslib.GameTheory.RationalCrypto.ReconstructionGame

private theorem idowdsIter_bool_one_eq_singleton {ι : Type*} [DecidableEq ι]
    (G : PayoffGame ι (fun _ => Bool)) (kept : Bool)
    (hdom : ∀ i, G.WeaklyDominatesOn (fun _ => Set.univ) i kept (!kept)) :
    G.idowdsIter 1 = fun _ => {kept} := by
  funext i
  ext b
  rcases eq_or_ne b kept with rfl | hne
  · simp only [PayoffGame.mem_idowdsIter_succ_iff, PayoffGame.idowdsIter_zero, Set.mem_univ,
      true_and, Set.mem_singleton_iff, iff_true]
    rintro ⟨a, _, ha⟩
    rcases eq_or_ne a b with rfl | hne'
    · exact G.not_weaklyDominatesOn_self _ i a ha
    · obtain ⟨_, s, _, hlt⟩ := hdom i
      have hab : a = !b := by cases a <;> cases b <;> simp_all
      exact (hab ▸ ha.1 s fun _ => trivial).not_gt hlt
  · have hbk : b = !kept := by cases b <;> cases kept <;> simp_all
    simp only [PayoffGame.mem_idowdsIter_succ_iff, PayoffGame.idowdsIter_zero, Set.mem_univ,
      true_and, Set.mem_singleton_iff, hne, iff_false, not_not]
    exact ⟨kept, trivial, hbk ▸ hdom i⟩

section Broadcast

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ReconstructionGame ι)

/-- Exact utility of a non-broadcaster `i ∉ S` given broadcast set `S`: `uAll` if `S` already meets
the threshold, `uPlus` if `i` is pivotal (`S.card + 1 = threshold`), and `uMinus` otherwise. -/
private theorem outcomeUtility_of_notMem_broadcast {S : Finset ι} {i : ι} (hi : i ∉ S) :
    R.prefs.outcomeUtility (R.learnedSet S) i =
      if R.threshold ≤ S.card then R.prefs.uAll
      else if S.card + 1 = R.threshold then R.prefs.uPlus
      else R.prefs.uMinus := by
  have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
  split_ifs with hge heq
  · rw [R.learnedSet_eq_univ_of_threshold_le hge, SecretSharingPrefs.outcomeUtility_univ]
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by linarith [R.two_le_threshold] : 0 < S.card)
    have himem : i ∈ R.learnedSet S := by
      rw [mem_learnedSet_iff, hcard]
      omega
    have hjnot : j ∉ R.learnedSet S := by
      rw [mem_learnedSet_iff, Finset.insert_eq_of_mem hj]
      omega
    exact R.prefs.outcomeUtility_of_mem_of_ne_univ himem fun h => hjnot (h ▸ Finset.mem_univ j)
  · refine R.prefs.outcomeUtility_of_not_mem ?_
    rw [mem_learnedSet_iff, hcard]
    omega

omit [DecidableEq ι] in
/-- Existence of a pivotal opponent subset `S ⊆ univ.erase i` of cardinality `threshold - 1`. -/
private theorem exists_pivotal_opponents (i : ι) :
    ∃ S : Finset ι, i ∉ S ∧ S.card + 1 = R.threshold := by
  classical
  have h2 := R.two_le_threshold
  have hle : R.threshold - 1 ≤ (Finset.univ.erase i).card := by
    have := R.threshold_le_card
    finset_card
  obtain ⟨S, hSub, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, fun hiS => Finset.notMem_erase i Finset.univ (hSub hiS), by omega⟩

/-! ### Theorem 1: Halpern–Teague deterministic bounded-round impossibility -/

/-- The **simultaneous `(t, n)` share-broadcast game** ([HalpernTeague2004]; [DodisRabin2007],
Section 8.5.2(a)): each player chooses `true` (broadcast share) or `false` (withhold share). -/
def simultaneousGame : PayoffGame ι (fun _ => Bool) where
  payoff i s := R.prefs.outcomeUtility (R.learnedSet (broadcastSet s)) i

@[simp]
theorem simultaneousGame_payoff (i : ι) (s : ι → Bool) :
    R.simultaneousGame.payoff i s = R.prefs.outcomeUtility (R.learnedSet (broadcastSet s)) i := by
  rfl

private theorem broadcastSet_update_false (s : ι → Bool) (i : ι) :
    broadcastSet (Function.update s i false) = (broadcastSet s).erase i := by
  ext j
  by_cases hne : j = i <;> simp [hne]

private theorem broadcastSet_update_true (s : ι → Bool) (i : ι) :
    broadcastSet (Function.update s i true) = insert i ((broadcastSet s).erase i) := by
  ext j
  by_cases hne : j = i <;> simp [hne]

/-- **Halpern–Teague single-round / final-round weak dominance** ([HalpernTeague2004];
[DodisRabin2007], Section 8.5.2(a)): in any `(t, n)` reconstruction game (`2 ≤ t ≤ n`),
withholding (`false`) weakly dominates broadcasting (`true`) for every player. -/
theorem withhold_weaklyDominates_broadcast (i : ι) :
    R.simultaneousGame.WeaklyDominatesOn (fun _ => Set.univ) i false true := by
  refine ⟨fun s _ => ?_, ?_⟩
  · set S := (broadcastSet s).erase i
    have hi : i ∉ S := Finset.notMem_erase i _
    simp only [simultaneousGame, broadcastSet_update_false, broadcastSet_update_true]
    rw [R.outcomeUtility_of_notMem_broadcast hi,
      R.outcomeUtility_of_mem_broadcast (insert i S) (Finset.mem_insert_self i S),
      Finset.card_insert_of_notMem hi]
    split_ifs <;> first | exact le_rfl | exact R.prefs.uAll_lt_uPlus.le | omega
  · obtain ⟨S, hiS, hScard⟩ := R.exists_pivotal_opponents i
    refine ⟨fun j => decide (j ∈ S), fun _ => trivial, ?_⟩
    have hBS : (broadcastSet fun j => decide (j ∈ S)).erase i = S := by
      have hB : broadcastSet (fun j => decide (j ∈ S)) = S := by
        ext j
        simp
      rw [hB, Finset.erase_eq_of_notMem hiS]
    simp only [simultaneousGame, broadcastSet_update_false, broadcastSet_update_true, hBS]
    rw [R.outcomeUtility_of_notMem_broadcast hiS,
      R.outcomeUtility_of_mem_broadcast (insert i S) (Finset.mem_insert_self i S),
      Finset.card_insert_of_notMem hiS]
    split_ifs <;> first | exact R.prefs.uAll_lt_uPlus | omega

/-- **Halpern–Teague single-round `IDoWDS` collapse**: in simultaneous `(t, n)` share broadcast,
one round of `IDoWDS` eliminates `true` (`broadcast`) and leaves only `{false}` (`"never
broadcast"`), yielding `learnedSet = ∅` and utility `uMinus` for every player. -/
theorem idowdsIter_simultaneousGame_one :
    R.simultaneousGame.idowdsIter 1 = fun _ => {false} :=
  idowdsIter_bool_one_eq_singleton R.simultaneousGame false R.withhold_weaklyDominates_broadcast

/-! #### Multi-round gradual-release, uniform-ramp, and known-horizon games -/

omit [DecidableEq ι] in
/-- Active broadcasters at round `m` under cutoff profile `s : ι → Fin (T + 1)`: players choosing
cutoff strictly greater than `m`. -/
private def roundActive {T : ℕ} (s : ι → Fin (T + 1)) (m : ℕ) : Finset ι :=
  Finset.univ.filter fun j => m < (s j).val

omit [DecidableEq ι] in
@[local simp]
private theorem mem_roundActive_iff {T : ℕ} {s : ι → Fin (T + 1)} {m : ℕ} {j : ι} :
    j ∈ roundActive s m ↔ m < (s j).val := by
  simp [roundActive]

omit [DecidableEq ι] in
private theorem roundActive_antitone {T : ℕ} (s : ι → Fin (T + 1)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    roundActive s m₂ ⊆ roundActive s m₁ :=
  Finset.monotone_filter_right _ fun _ _ hm => lt_of_le_of_lt h hm

private theorem roundActive_update {T : ℕ} (s : ι → Fin (T + 1)) (i : ι) (a : Fin (T + 1))
    (r : ℕ) :
    roundActive (Function.update s i a) r =
      if r < a.val then insert i ((roundActive s r).erase i) else (roundActive s r).erase i := by
  ext j
  by_cases hji : j = i <;> split_ifs with h <;> simp [hji, h]

omit [DecidableEq ι] in
/-- Exact stopping round of a `T`-round cutoff profile `s`: the number of initial rounds `< T` in
which at least `R.threshold` players broadcast. Because `m ↦ (roundActive s m).card` is antitone,
passing rounds form `Finset.range (R.stopRound s)`. -/
private def stopRound (R : ReconstructionGame ι) {T : ℕ} (s : ι → Fin (T + 1)) : ℕ :=
  ((Finset.range T).filter fun m => R.threshold ≤ (roundActive s m).card).card

omit [DecidableEq ι] in
private theorem threshold_le_of_lt_stopRound {T : ℕ} {s : ι → Fin (T + 1)} {m : ℕ}
    (hm : m < R.stopRound s) : R.threshold ≤ (roundActive s m).card := by
  by_contra hfail
  have hsub : ((Finset.range T).filter fun x => R.threshold ≤ (roundActive s x).card) ⊆
      Finset.range m := fun x hx =>
    Finset.mem_range.mpr (lt_of_not_ge fun hmx =>
      hfail ((Finset.mem_filter.mp hx).2.trans (Finset.card_le_card (roundActive_antitone s hmx))))
  exact hm.not_ge ((Finset.card_le_card hsub).trans_eq (Finset.card_range m))

omit [DecidableEq ι] in
private theorem not_threshold_le_stopRound {T : ℕ} {s : ι → Fin (T + 1)}
    (hlt : R.stopRound s < T) : ¬ R.threshold ≤ (roundActive s (R.stopRound s)).card := by
  intro hpass
  have hsub : Finset.range (R.stopRound s + 1) ⊆
      (Finset.range T).filter fun x => R.threshold ≤ (roundActive s x).card := fun x hx => by
    have hxk : x ≤ R.stopRound s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hxk hlt),
      hpass.trans (Finset.card_le_card (roundActive_antitone s hxk))⟩
  exact Nat.not_succ_le_self _ ((Finset.card_range _).symm.trans_le (Finset.card_le_card hsub))

omit [DecidableEq ι] in
private theorem stopRound_eq_of {T : ℕ} {s : ι → Fin (T + 1)} {k : ℕ} (hk : k ≤ T)
    (hpass : ∀ m < k, R.threshold ≤ (roundActive s m).card)
    (hfail : k < T → ¬ R.threshold ≤ (roundActive s k).card) :
    R.stopRound s = k := by
  have hleT : R.stopRound s ≤ T := (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)
  apply le_antisymm
  · by_contra hgt
    exact hfail (by omega) (R.threshold_le_of_lt_stopRound (by omega))
  · by_contra hlt
    exact R.not_threshold_le_stopRound (by omega) (hpass _ (by omega))

/-- The **`T`-round `(t, n)` gradual-release / ramp reconstruction game** ([HalpernTeague2004];
[DodisRabin2007], Section 8.5.2(a)): player `i` chooses how many rounds `s i : Fin (T + 1)` to
broadcast honestly (`0` = never broadcast, `T` = broadcast in all `T` rounds), with round-`m`
reconstruction weight `q m`. -/
def gradualReleaseGame (R : ReconstructionGame ι) (T : ℕ) (q : Fin T → ℝ) :
    PayoffGame ι (fun _ => Fin (T + 1)) where
  payoff i s :=
    if hk : R.stopRound s < T then
      q ⟨R.stopRound s, hk⟩ *
          R.prefs.outcomeUtility (R.learnedSet (roundActive s (R.stopRound s))) i +
        (1 - q ⟨R.stopRound s, hk⟩) * R.prefs.uMinus
    else
      R.prefs.uAll

private theorem payoff_gradualReleaseGame_of_stopRound_empty {T : ℕ} (q : Fin T → ℝ)
    {s : ι → Fin (T + 1)} (i : ι) {k : ℕ} (hk : R.stopRound s = k)
    (hemp : roundActive s k = ∅) :
    (R.gradualReleaseGame T q).payoff i s = if k < T then R.prefs.uMinus else R.prefs.uAll := by
  simp only [gradualReleaseGame, hk]
  split_ifs with hlt
  · rw [hemp, learnedSet_empty, SecretSharingPrefs.outcomeUtility_empty]
    ring
  · rfl

/-- Canonical `T`-round uniform-ramp reconstruction game with strictly increasing round weights
`q m = (m + 1) / T`. -/
noncomputable def uniformRampGame (R : ReconstructionGame ι) (T : ℕ) :
    PayoffGame ι (fun _ => Fin (T + 1)) :=
  R.gradualReleaseGame T fun m => ((m.val : ℝ) + 1) / (T : ℝ)

/-- The **`T`-round known-final-round `(t, n)` reconstruction game** ([DodisRabin2007],
Section 8.5.2(a)): rounds `< T - 1` are pure dummy check rounds (`q m = 0`) and round `T - 1`
carries the genuine `(t, n)` secret shares (`q (T - 1) = 1`). -/
def knownHorizonGame (R : ReconstructionGame ι) (T : ℕ) :
    PayoffGame ι (fun _ => Fin (T + 1)) :=
  R.gradualReleaseGame T fun m => if m.val + 1 = T then 1 else 0

/-- Construct an opponent cutoff profile where every `j ∈ S` plays `val` and all others play `0`,
overwriting `i` later via `Function.update`. -/
private def pivotalCutoffProfile {T : ℕ} (S : Finset ι) (val : Fin (T + 1)) :
    ι → Fin (T + 1) :=
  fun j => if j ∈ S then val else 0

/-- Exact payoff of `Function.update (pivotalCutoffProfile S val) i a` for any cutoff `a` and
pivotal opponent set `S` (`i ∉ S`, `S.card + 1 = threshold`): `stopRound = min a.val val.val`,
yielding pivotal exclusivity if `a < val` and `uMinus`/`uAll` otherwise. -/
private theorem payoff_gradualReleaseGame_pivotal {T : ℕ} (q : Fin T → ℝ)
    {S : Finset ι} {i : ι} (hiS : i ∉ S) (hScard : S.card + 1 = R.threshold)
    (val a : Fin (T + 1)) :
    (R.gradualReleaseGame T q).payoff i (Function.update (pivotalCutoffProfile S val) i a) =
      if h : a.val < val.val then
        q ⟨a.val, by omega⟩ * R.prefs.uPlus + (1 - q ⟨a.val, by omega⟩) * R.prefs.uMinus
      else
        if val.val < T then R.prefs.uMinus else R.prefs.uAll := by
  set s := Function.update (pivotalCutoffProfile S val) i a
  have hlt (r : ℕ) (hrv : r < val.val) :
      roundActive s r = if r < a.val then insert i S else S := by
    ext j
    by_cases hji : j = i
    · subst hji
      split_ifs with hra <;> simp [s, hra, hiS]
    · by_cases hj : j ∈ S <;> split_ifs with hra <;>
        simp [s, hji, pivotalCutoffProfile, hj, hrv]
  have hpass (r : ℕ) (hra : r < a.val) (hrv : r < val.val) :
      R.threshold ≤ (roundActive s r).card := by
    rw [hlt r hrv, ite_eq_left hra, Finset.card_insert_of_notMem hiS]
    omega
  have hge : insert i (roundActive s val.val) ⊆ {i} :=
    Finset.insert_subset (Finset.mem_singleton_self i) fun j hj => by
      by_cases hji : j = i
      · exact Finset.mem_singleton.mpr hji
      · simp only [s, mem_roundActive_iff, Function.update_of_ne hji, pivotalCutoffProfile] at hj
        by_cases hjS : j ∈ S <;> simp [hjS] at hj
  have h2 := R.two_le_threshold
  split_ifs with hav hvT
  · have hstop : R.stopRound s = a.val := R.stopRound_eq_of (by omega)
      (fun r hr => hpass r hr (hr.trans hav)) fun _ => by
        rw [hlt a.val hav, ite_eq_right (lt_irrefl _)]
        omega
    have haT : a.val < T := by omega
    simp only [gradualReleaseGame, hstop, haT, ↓reduceDIte, hlt a.val hav, lt_irrefl, ↓reduceIte,
      R.outcomeUtility_of_notMem_broadcast hiS]
    split_ifs <;> first | rfl | omega
  · have hstop : R.stopRound s = val.val := R.stopRound_eq_of (by omega)
      (fun r hr => hpass r (by omega) hr) (fun _ => by finset_card)
    have hnot : i ∉ R.learnedSet (roundActive s val.val) := by
      rw [mem_learnedSet_iff]
      finset_card
    simp only [gradualReleaseGame, hstop, hvT, ↓reduceDIte,
      R.prefs.outcomeUtility_of_not_mem hnot]
    ring
  · have hstop : R.stopRound s = val.val := R.stopRound_eq_of (by omega)
      (fun r hr => hpass r (by omega) hr) (fun h => absurd h hvT)
    simp [gradualReleaseGame, hstop, hvT]

/-- Core one-step backward-induction weak dominance: on cutoffs bounded by `m + 1` (`m < T`),
stopping at `m` weakly dominates continuing to `m + 1` whenever the pivotal round-`m` withholding
payoff strictly exceeds the post-round-`m` continuation payoff (`uMinus` or `uAll`). -/
private theorem cutoff_weaklyDominates_succ {T : ℕ} (q : Fin T → ℝ) {m : ℕ} (hm : m < T)
    (hpiv : (if m + 1 < T then R.prefs.uMinus else R.prefs.uAll) <
      q ⟨m, hm⟩ * R.prefs.uPlus + (1 - q ⟨m, hm⟩) * R.prefs.uMinus) (i : ι) :
    (R.gradualReleaseGame T q).WeaklyDominatesOn
      (fun _ => { r : Fin (T + 1) | r.val ≤ m + 1 }) i ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
  let mFin : Fin (T + 1) := ⟨m, by omega⟩
  let mSucc : Fin (T + 1) := ⟨m + 1, by omega⟩
  refine ⟨fun s hs => ?_, ?_⟩
  · set s₀ := Function.update s i mFin
    set s₁ := Function.update s i mSucc
    set S := (roundActive s m).erase i
    have hiS : i ∉ S := Finset.notMem_erase i _
    have hact0 : roundActive s₀ m = S := by simp [s₀, S, roundActive_update, mFin]
    have hact1 : roundActive s₁ m = insert i S := by simp [s₁, S, roundActive_update, mSucc]
    have hdiff (r : ℕ) (hr : r ≠ m) : roundActive s₀ r = roundActive s₁ r := by
      simp only [s₀, s₁, roundActive_update, mFin, mSucc, show (r < m ↔ r < m + 1) by omega]
    by_cases hp : S.card + 1 = R.threshold
    · have hempty : roundActive s₁ (m + 1) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun j => by
          by_cases hji : j = i <;> simp [s₁, mSucc, hji, Nat.not_lt.mpr (hs j)]
      have hpass1 (r : ℕ) (hr : r < m + 1) : R.threshold ≤ (roundActive s₁ r).card := by
        have hsub : insert i S ⊆ roundActive s₁ r := hact1 ▸ roundActive_antitone s₁ (by omega)
        finset_card
      have hst0 : R.stopRound s₀ = m := R.stopRound_eq_of (by omega)
        (fun r hr => hdiff r (by omega) ▸ hpass1 r (by omega)) fun _ => by
          rw [hact0]
          omega
      have hst1 : R.stopRound s₁ = m + 1 := R.stopRound_eq_of (by omega) hpass1 fun _ => by
        have := R.two_le_threshold
        finset_card
      rw [R.payoff_gradualReleaseGame_of_stopRound_empty q i hst1 hempty]
      simp only [gradualReleaseGame, hst0, hm, ↓reduceDIte, hact0,
        R.outcomeUtility_of_notMem_broadcast hiS,
        ite_eq_right (show ¬ R.threshold ≤ S.card by omega), ite_eq_left hp]
      exact hpiv.le
    · have hst : R.stopRound s₀ = R.stopRound s₁ := congrArg Finset.card <|
        Finset.filter_congr fun r _ => by
          by_cases hr : r = m
          · subst hr
            rw [hact0, hact1, Finset.card_insert_of_notMem hiS]
            omega
          · rw [hdiff r hr]
      by_cases hsm : R.stopRound s₀ = m
      · have hfail0 : ¬ R.threshold ≤ S.card := by
          simpa [hsm, hact0] using R.not_threshold_le_stopRound (s := s₀) (by omega)
        simp only [gradualReleaseGame, ← hst, hsm, hm, ↓reduceDIte, hact0, hact1,
          R.outcomeUtility_of_notMem_broadcast hiS,
          R.outcomeUtility_of_mem_broadcast (insert i S) (Finset.mem_insert_self i S),
          Finset.card_insert_of_notMem hiS, ite_eq_right hfail0, ite_eq_right hp,
          ite_eq_right (show ¬ R.threshold ≤ S.card + 1 by omega), le_refl]
      · simp only [gradualReleaseGame, ← hst, hdiff _ hsm, le_refl]
  · obtain ⟨S, hiS, hScard⟩ := R.exists_pivotal_opponents i
    refine ⟨pivotalCutoffProfile S mSucc, fun j => by
      by_cases hj : j ∈ S <;> simp [pivotalCutoffProfile, hj, mSucc], ?_⟩
    rw [R.payoff_gradualReleaseGame_pivotal q hiS hScard mSucc mFin,
      R.payoff_gradualReleaseGame_pivotal q hiS hScard mSucc mSucc]
    simpa [mFin, mSucc] using hpiv

/-- **Backward-induction dominance for `gradualReleaseGame`**: whenever `q` has positive, strictly
increasing round weights ending at `1`, the `T`-round `(t, n)` gradual-release game satisfies
`PayoffGame.HasBackwardInductionDominance`. -/
theorem hasBackwardInductionDominance_gradualReleaseGame (R : ReconstructionGame ι) {T : ℕ}
    {q : Fin T → ℝ} (hq_pos : ∀ m : Fin T, 0 < q m) (hq_mono : StrictMono q)
    (hq_last : ∀ hT : 0 < T, q ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ = 1) :
    (R.gradualReleaseGame T q).HasBackwardInductionDominance := by
  intro m hm
  have hpiv (m' : ℕ) (hm' : m' < T) : (if m' + 1 < T then R.prefs.uMinus else R.prefs.uAll) <
      q ⟨m', hm'⟩ * R.prefs.uPlus + (1 - q ⟨m', hm'⟩) * R.prefs.uMinus := by
    split_ifs with hm1
    · nlinarith [R.prefs.uMinus_lt_uPlus, hq_pos ⟨m', hm'⟩]
    · have hT0 : 0 < T := by omega
      have hmeq : (⟨m', hm'⟩ : Fin T) = ⟨T - 1, Nat.sub_lt hT0 zero_lt_one⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hmeq, hq_last hT0]
      linarith [R.prefs.uAll_lt_uPlus]
  refine ⟨fun i => R.cutoff_weaklyDominates_succ q hm (hpiv m hm) i, fun i r hr => ?_⟩
  rintro ⟨r', _, hdom⟩
  obtain ⟨S, hiS, hScard⟩ := R.exists_pivotal_opponents i
  have hrT : r.val < T := by omega
  let rSucc : Fin (T + 1) := ⟨r.val + 1, by omega⟩
  have hcmp := hdom.1 (pivotalCutoffProfile S rSucc) fun j => by
    simp only [pivotalCutoffProfile, Set.mem_ofPred_eq]
    split_ifs <;> dsimp [rSucc] <;> omega
  rw [R.payoff_gradualReleaseGame_pivotal q hiS hScard rSucc r,
    R.payoff_gradualReleaseGame_pivotal q hiS hScard rSucc r'] at hcmp
  rcases lt_trichotomy r'.val r.val with hlt | heq | hgt
  · have hq_lt : q ⟨r'.val, by omega⟩ < q ⟨r.val, hrT⟩ := hq_mono hlt
    simp only [rSucc, show r.val < r.val + 1 by omega, show r'.val < r.val + 1 by omega,
      ↓reduceDIte] at hcmp
    nlinarith [R.prefs.uMinus_lt_uPlus]
  · obtain rfl := Fin.ext heq
    exact (R.gradualReleaseGame T q).not_weaklyDominatesOn_self _ i r' hdom
  · simp only [rSucc, show r.val < r.val + 1 by omega, show ¬ r'.val < r.val + 1 by omega,
      ↓reduceDIte] at hcmp
    linarith [hpiv r.val hrT]

/-- **Halpern–Teague bounded-round `IDoWDS` impossibility (`T`-round gradual release)**
([HalpernTeague2004]; [DodisRabin2007], Section 8.5.2(a)): in any `T`-round `(t, n)`
gradual-release reconstruction game with positive strictly increasing round weights ending at `1`,
`T` rounds of `IDoWDS` eliminate every positive participation horizon and leave only `{0}`
(`"never broadcast"`). -/
theorem idowdsIter_gradualReleaseGame (R : ReconstructionGame ι) {T : ℕ} {q : Fin T → ℝ}
    (hq_pos : ∀ m : Fin T, 0 < q m) (hq_mono : StrictMono q)
    (hq_last : ∀ hT : 0 < T, q ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ = 1) :
    (R.gradualReleaseGame T q).idowdsIter T = fun _ => {0} :=
  PayoffGame.idowdsIter_eq_singleton_zero
    (R.hasBackwardInductionDominance_gradualReleaseGame hq_pos hq_mono hq_last)

/-- **Backward-induction dominance for `uniformRampGame`**: for every `T : ℕ` and every `(t, n)`
reconstruction game (`2 ≤ t ≤ n`), `R.uniformRampGame T` satisfies
`PayoffGame.HasBackwardInductionDominance`. -/
theorem hasBackwardInductionDominance_uniformRampGame (R : ReconstructionGame ι) (T : ℕ) :
    (R.uniformRampGame T).HasBackwardInductionDominance := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact fun _ hm => absurd hm (Nat.not_lt_zero _)
  · refine R.hasBackwardInductionDominance_gradualReleaseGame (fun _ => by positivity)
      (fun a b hab => div_lt_div_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr hab) 1)
        (Nat.cast_pos.mpr hT)) fun _ => ?_
    have hcast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast Nat.sub_add_cancel hT
    rw [hcast, div_self (Nat.cast_ne_zero.mpr hT.ne')]

/-- **Unconditional `T`-round `IDoWDS` collapse for `uniformRampGame`**: for every `T : ℕ` and
every `(t, n)` reconstruction game (`2 ≤ t ≤ n`), `(R.uniformRampGame T).idowdsIter T = fun _ =>
{0}`. -/
theorem idowdsIter_uniformRampGame (R : ReconstructionGame ι) (T : ℕ) :
    (R.uniformRampGame T).idowdsIter T = fun _ => {0} :=
  PayoffGame.idowdsIter_eq_singleton_zero (R.hasBackwardInductionDominance_uniformRampGame T)

/-- In the **`T`-round known-final-round protocol** (`1 ≤ T`, pure dummy rounds `< T - 1` and
genuine round `T - 1`), withholding in the final round (`T - 1`) weakly dominates honest
participation through round `T`, so one round of `IDoWDS` eliminates `Fin.last T` and every
surviving profile gives every player `uMinus` (failure to learn the secret). -/
theorem payoff_knownHorizonGame_eq_uMinus_of_mem_idowdsIter_one (R : ReconstructionGame ι)
    {T : ℕ} (hT : 1 ≤ T)
    {s : ι → Fin (T + 1)} (hs : ∀ j, s j ∈ (R.knownHorizonGame T).idowdsIter 1 j) (i : ι) :
    (R.knownHorizonGame T).payoff i s = R.prefs.uMinus := by
  let qK : Fin T → ℝ := fun m => if m.val + 1 = T then 1 else 0
  have hm : T - 1 < T := by omega
  have hnot_last (j : ι) : (s j).val ≤ T - 1 := by
    have huniv : (fun _ : ι => { r : Fin (T + 1) | r.val ≤ T - 1 + 1 }) = fun _ => Set.univ :=
      funext fun _ => Set.eq_univ_of_forall fun r => by dsimp; omega
    have hlast : (⟨T - 1 + 1, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simp; omega)
    have hdom : (R.knownHorizonGame T).WeaklyDominatesOn (fun _ => Set.univ) j
        ⟨T - 1, by omega⟩ (Fin.last T) := by
      simpa only [knownHorizonGame, huniv, hlast] using R.cutoff_weaklyDominates_succ qK hm (by
        rw [ite_eq_right (by omega), show qK ⟨T - 1, hm⟩ = 1 from ite_eq_left (by dsimp; omega)]
        linarith [R.prefs.uAll_lt_uPlus]) j
    by_contra hgt
    have hj : s j = Fin.last T := Fin.ext (by simp; omega)
    refine ((PayoffGame.mem_idowdsIter_succ_iff (G := R.knownHorizonGame T) (k := 0)).mp (hs j)).2
      ⟨⟨T - 1, by omega⟩, by simp, ?_⟩
    rw [PayoffGame.idowdsIter_zero, hj]
    exact hdom
  have hempty : roundActive s (T - 1) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j => by simp [hnot_last j]
  have hstop_le : R.stopRound s ≤ T - 1 := by
    by_contra hgt
    have := R.threshold_le_of_lt_stopRound (s := s) (m := T - 1) (by omega)
    rw [hempty, Finset.card_empty] at this
    linarith [R.two_le_threshold]
  rcases eq_or_lt_of_le hstop_le with hst | hlt
  · simpa [knownHorizonGame, hm] using
      R.payoff_gradualReleaseGame_of_stopRound_empty qK i hst hempty
  · have hstop_lt : R.stopRound s < T := by omega
    have hne : ¬ R.stopRound s + 1 = T := by omega
    simp only [knownHorizonGame, gradualReleaseGame, hstop_lt, ↓reduceDIte, hne, ↓reduceIte]
    ring

/-! ### Stage analysis of the randomized geometric-termination protocol -/

/-- Single-stage game at an active round of the **randomized geometric-termination protocol** with
stopping parameter `p ∈ (0, 1)` ([HalpernTeague2004]; [AbrahamDolevGonenHalpern2006];
[DodisRabin2007], Section 8.5.2(b)): if every player broadcasts (`∀ j, s j = true`), play either
reconstructs the secret (`p`) or continues to an identical subgame with equilibrium value `uAll`
(`1 - p`), giving `uAll`; if any player withholds, the round yields `learnedSet (broadcastSet s)`
when genuine (`p`) and triggers grim-abort `uMinus` when dummy (`1 - p`). -/
def geometricStageGame (p : ℝ) : PayoffGame ι (fun _ => Bool) where
  payoff i s :=
    if ∀ j, s j = true then
      R.prefs.uAll
    else
      p * R.prefs.outcomeUtility (R.learnedSet (broadcastSet s)) i +
        (1 - p) * R.prefs.uMinus

@[simp]
theorem geometricStageGame_payoff (p : ℝ) (i : ι) (s : ι → Bool) :
    (R.geometricStageGame p).payoff i s =
      if ∀ j, s j = true then
        R.prefs.uAll
      else
        p * R.prefs.outcomeUtility (R.learnedSet (broadcastSet s)) i +
          (1 - p) * R.prefs.uMinus := by rfl

omit [Fintype ι] in
private theorem not_forall_update_false (s : ι → Bool) (i : ι) :
    ¬ ∀ j, Function.update s i false j = true :=
  fun h => Bool.false_ne_true (by simpa using h i)

private theorem geometricStageGame_update_false_le (p : ℝ) (hp0 : 0 ≤ p) (i : ι) :
    (R.geometricStageGame p).payoff i (Function.update (fun _ : ι => true) i false) ≤
      p * R.prefs.uPlus + (1 - p) * R.prefs.uMinus := by
  rw [geometricStageGame_payoff, ite_eq_right (not_forall_update_false _ i)]
  nlinarith [R.prefs.outcomeUtility_le_uPlus
    (R.learnedSet (broadcastSet (Function.update (fun _ : ι => true) i false))) i]

/-- For `0 ≤ p ≤ criticalStoppingProb`, honest simultaneous broadcast (`fun _ => true`) is a
**pure Nash equilibrium** of `R.geometricStageGame p` for every `(t, n)` reconstruction game
(`2 ≤ t ≤ n`). -/
theorem honest_isPureNash_geometricStageGame {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ R.prefs.criticalStoppingProb) :
    (R.geometricStageGame p).IsPureNash (fun _ => true) := by
  intro i b
  cases b
  · simpa only [geometricStageGame_payoff, implies_true, ↓reduceIte] using
      (R.geometricStageGame_update_false_le p hp0 i).trans (R.prefs.temptation_le_uAll_iff.mpr hp)
  · simp [Function.update_eq_self]

/-- For `0 ≤ p < criticalStoppingProb`, honest simultaneous broadcast (`fun _ => true`) is a
**strict pure Nash equilibrium** of `R.geometricStageGame p` for every `(t, n)` reconstruction
game (`2 ≤ t ≤ n`). -/
theorem honest_isStrictPureNash_geometricStageGame {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < R.prefs.criticalStoppingProb) :
    (R.geometricStageGame p).IsStrictPureNash (fun _ => true) := by
  intro i b hb
  cases b
  · simpa only [geometricStageGame_payoff, implies_true, ↓reduceIte] using
      (R.geometricStageGame_update_false_le p hp0 i).trans_lt
        (R.prefs.temptation_lt_uAll_iff.mpr hp)
  · exact absurd rfl hb

/-- **Exact stage Nash characterization for `n`-out-of-`n`**: when `R.threshold = Fintype.card ι`
and `0 ≤ p`, honest simultaneous broadcast is a pure Nash equilibrium of `R.geometricStageGame p`
if and only if `p ≤ criticalStoppingProb`. -/
theorem honest_isPureNash_geometricStageGame_iff {p : ℝ} (hp0 : 0 ≤ p)
    (hfull : R.threshold = Fintype.card ι) [Nonempty ι] :
    (R.geometricStageGame p).IsPureNash (fun _ => true) ↔
      p ≤ R.prefs.criticalStoppingProb := by
  refine ⟨fun h => ?_, R.honest_isPureNash_geometricStageGame hp0⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hcard : (Finset.univ.erase i).card + 1 = R.threshold := by
    have := R.two_le_threshold
    finset_card
  have hu := R.outcomeUtility_of_notMem_broadcast (Finset.notMem_erase i Finset.univ)
  simp only [show ¬ R.threshold ≤ (Finset.univ.erase i).card by omega, ↓reduceIte, hcard] at hu
  simpa only [geometricStageGame_payoff, implies_true, not_forall_update_false, ↓reduceIte,
    broadcastSet_update_false, broadcastSet_const_true, hu, R.prefs.temptation_le_uAll_iff] using
    h i false

/-- **Stage weak dominance for `n`-out-of-`n`**: when `R.threshold = Fintype.card ι` and `0 ≤ p <
criticalStoppingProb`, honest broadcast (`true`) weakly dominates withholding (`false`) in
`R.geometricStageGame p` (reversing the deterministic `p = 1` dominance direction). -/
theorem broadcast_weaklyDominates_withhold_geometricStageGame {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < R.prefs.criticalStoppingProb) (hfull : R.threshold = Fintype.card ι) (i : ι) :
    (R.geometricStageGame p).WeaklyDominatesOn (fun _ => Set.univ) i true false := by
  refine ⟨fun s _ => ?_, ⟨fun _ => true, fun _ => trivial, ?_⟩⟩
  · by_cases hall : ∀ j ≠ i, s j = true
    · have h1 : Function.update s i true = fun _ => true :=
        funext fun j => by by_cases h : j = i <;> simp [h, hall]
      have h0 : Function.update s i false = Function.update (fun _ => true) i false :=
        funext fun j => by by_cases h : j = i <;> simp [h, hall]
      rw [h1, h0]
      exact (R.honest_isStrictPureNash_geometricStageGame hp0 hp i false Bool.false_ne_true).le
    · push Not at hall
      obtain ⟨j, hji, hjf⟩ := hall
      have hj_false : s j = false := Bool.eq_false_iff.mpr hjf
      have hpay (b : Bool) : (R.geometricStageGame p).payoff i (Function.update s i b) =
          p * R.prefs.uMinus + (1 - p) * R.prefs.uMinus := by
        have hnot_b : ¬ ∀ l, Function.update s i b l = true := fun h => by
          simpa [Function.update_of_ne hji, hj_false] using h j
        have hsub : insert i (broadcastSet (Function.update s i b)) ⊆ Finset.univ.erase j :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ _, by simp [hji, hj_false]⟩
        have := R.two_le_threshold
        have hnot : i ∉ R.learnedSet (broadcastSet (Function.update s i b)) := by
          rw [mem_learnedSet_iff]
          finset_card
        rw [geometricStageGame_payoff, ite_eq_right hnot_b,
          R.prefs.outcomeUtility_of_not_mem hnot]
      rw [hpay true, hpay false]
  · simpa only [Function.update_eq_self] using
      R.honest_isStrictPureNash_geometricStageGame hp0 hp i false Bool.false_ne_true

/-- **Stage `IDoWDS` survival for `n`-out-of-`n`**: when `0 ≤ p < criticalStoppingProb`, one round
of `IDoWDS` on `R.geometricStageGame p` eliminates withholding and leaves only `{true}`
(`"honest broadcast"`, matching [DodisRabin2007], Theorem 8.9's one-shot stage argument; the
multi-round `k < n/2` and `k < n/3` variants are outside this module's scope). -/
theorem idowdsIter_geometricStageGame_one {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < R.prefs.criticalStoppingProb) (hfull : R.threshold = Fintype.card ι) :
    (R.geometricStageGame p).idowdsIter 1 = fun _ => {true} :=
  idowdsIter_bool_one_eq_singleton (R.geometricStageGame p) true
    (R.broadcast_weaklyDominates_withhold_geometricStageGame hp0 hp hfull)

end Broadcast

end Cslib.GameTheory.RationalCrypto.ReconstructionGame
