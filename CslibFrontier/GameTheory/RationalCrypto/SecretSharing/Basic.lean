/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
import Mathlib.Tactic.Linarith

/-!
# Rational Secret-Sharing Preferences and Reconstruction Model

Core utility preferences (`SecretSharingPrefs`, `U⁺ > U > U⁻`) and `(t, n)` reconstruction model
(`ReconstructionGame`) for rational secret sharing ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2).

## Main definitions

* `Cslib.GameTheory.RationalCrypto.SecretSharingPrefs`: utility levels `uMinus < uAll < uPlus`,
  `outcomeUtility`, and `criticalStoppingProb = (uAll - uMinus) / (uPlus - uMinus)`.
* `Cslib.GameTheory.RationalCrypto.ReconstructionGame`, `ReconstructionGame.allOfAll`: `(t, n)`
  and `(n, n)` reconstruction parameters, `accessStructure`, `broadcastSet`, and `learnedSet`.

## Main results

* `Cslib.GameTheory.RationalCrypto.SecretSharingPrefs.temptation_le_uAll_iff`,
  `Cslib.GameTheory.RationalCrypto.SecretSharingPrefs.temptation_lt_uAll_iff`: equivalence between
  `p * uPlus + (1 - p) * uMinus ≤/< uAll` and `p ≤/< criticalStoppingProb`.
* `Cslib.GameTheory.RationalCrypto.ReconstructionGame.outcomeUtility_of_mem_broadcast`:
  no-exclusivity lemma for broadcasters.
-/

public section

namespace Cslib.GameTheory.RationalCrypto

open Cslib.Crypto.Protocols.SecretSharing

/-! ### Rational secret-sharing preferences (`U⁺ > U > U⁻`) -/

/-- Utility levels of a rational secret-sharing player ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2), satisfying `U⁺ > U > U⁻`:
learning the secret while at least one other party fails (`uPlus`) is strictly preferred to
everyone learning (`uAll`), which is strictly preferred to failing to learn (`uMinus`). -/
structure SecretSharingPrefs where
  /-- Payoff `U⁺` when the player learns the secret and at least one other player does not. -/
  uPlus : ℝ
  /-- Payoff `U` when all players learn the secret. -/
  uAll : ℝ
  /-- Payoff `U⁻` when the player fails to learn the secret. -/
  uMinus : ℝ
  /-- Correctness preference: all learning strictly beats failing to learn (`U⁻ < U`). -/
  uMinus_lt_uAll : uMinus < uAll
  /-- Exclusivity preference: learning while denying another beats all learning (`U < U⁺`). -/
  uAll_lt_uPlus : uAll < uPlus

namespace SecretSharingPrefs

/-- Transitive strict preference `U⁻ < U⁺`. -/
theorem uMinus_lt_uPlus (prefs : SecretSharingPrefs) : prefs.uMinus < prefs.uPlus :=
  prefs.uMinus_lt_uAll.trans prefs.uAll_lt_uPlus

section OutcomeUtility

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (prefs : SecretSharingPrefs)

/-- Payoff of player `i` when `learned : Finset ι` is the set of players who reconstruct the
secret: `uAll` if everyone learns, `uPlus` if `i` learns and some player does not, and `uMinus` if
`i` fails to learn. -/
def outcomeUtility (learned : Finset ι) (i : ι) : ℝ :=
  if i ∈ learned then
    if learned = Finset.univ then prefs.uAll else prefs.uPlus
  else
    prefs.uMinus

@[simp]
theorem outcomeUtility_univ (i : ι) :
    prefs.outcomeUtility (Finset.univ : Finset ι) i = prefs.uAll := by
  simp [outcomeUtility]

@[simp]
theorem outcomeUtility_empty (i : ι) :
    prefs.outcomeUtility (∅ : Finset ι) i = prefs.uMinus := by
  simp [outcomeUtility]

theorem outcomeUtility_of_not_mem {learned : Finset ι} {i : ι} (hi : i ∉ learned) :
    prefs.outcomeUtility learned i = prefs.uMinus := by
  simp [outcomeUtility, hi]

theorem outcomeUtility_of_mem_of_ne_univ {learned : Finset ι} {i : ι}
    (hi : i ∈ learned) (hne : learned ≠ Finset.univ) :
    prefs.outcomeUtility learned i = prefs.uPlus := by
  simp [outcomeUtility, hi, hne]

/-- Every outcome gives player `i` utility at most `uPlus`. -/
theorem outcomeUtility_le_uPlus (learned : Finset ι) (i : ι) :
    prefs.outcomeUtility learned i ≤ prefs.uPlus := by
  unfold outcomeUtility
  split_ifs <;> linarith [prefs.uAll_lt_uPlus, prefs.uMinus_lt_uAll]

/-- Every outcome gives player `i` utility at least `uMinus`. -/
theorem uMinus_le_outcomeUtility (learned : Finset ι) (i : ι) :
    prefs.uMinus ≤ prefs.outcomeUtility learned i := by
  unfold outcomeUtility
  split_ifs <;> linarith [prefs.uAll_lt_uPlus, prefs.uMinus_lt_uAll]

end OutcomeUtility

/-- The **critical stopping probability** `(U - U⁻) / (U⁺ - U⁻) ∈ (0, 1)` governing incentive
compatibility in randomized geometric-termination secret-sharing protocols ([HalpernTeague2004];
[AbrahamDolevGonenHalpern2006]; [DodisRabin2007], Section 8.5.2(b)). -/
noncomputable def criticalStoppingProb (prefs : SecretSharingPrefs) : ℝ :=
  (prefs.uAll - prefs.uMinus) / (prefs.uPlus - prefs.uMinus)

theorem criticalStoppingProb_eq (prefs : SecretSharingPrefs) :
    prefs.criticalStoppingProb = (prefs.uAll - prefs.uMinus) / (prefs.uPlus - prefs.uMinus) := by
  rfl

theorem criticalStoppingProb_pos (prefs : SecretSharingPrefs) :
    0 < prefs.criticalStoppingProb :=
  div_pos (sub_pos.mpr prefs.uMinus_lt_uAll) (sub_pos.mpr prefs.uMinus_lt_uPlus)

theorem criticalStoppingProb_lt_one (prefs : SecretSharingPrefs) :
    prefs.criticalStoppingProb < 1 :=
  (div_lt_one (sub_pos.mpr prefs.uMinus_lt_uPlus)).mpr (by linarith [prefs.uAll_lt_uPlus])

/-- Withholding in a round with genuine-share probability `p` yields at most `uAll` (`p U⁺ +
(1 - p) U⁻ ≤ U`) if and only if `p ≤ criticalStoppingProb`. -/
theorem temptation_le_uAll_iff (prefs : SecretSharingPrefs) {p : ℝ} :
    p * prefs.uPlus + (1 - p) * prefs.uMinus ≤ prefs.uAll ↔
      p ≤ prefs.criticalStoppingProb := by
  rw [criticalStoppingProb, le_div_iff₀ (sub_pos.mpr prefs.uMinus_lt_uPlus)]
  constructor <;> intro h <;> linarith

/-- Withholding in a round with genuine-share probability `p` yields strictly less than `uAll`
(`p U⁺ + (1 - p) U⁻ < U`) if and only if `p < criticalStoppingProb`. -/
theorem temptation_lt_uAll_iff (prefs : SecretSharingPrefs) {p : ℝ} :
    p * prefs.uPlus + (1 - p) * prefs.uMinus < prefs.uAll ↔
      p < prefs.criticalStoppingProb := by
  rw [criticalStoppingProb, lt_div_iff₀ (sub_pos.mpr prefs.uMinus_lt_uPlus)]
  constructor <;> intro h <;> linarith

end SecretSharingPrefs

/-! ### `(t, n)` reconstruction model -/

/-- Parameters of a **`t`-out-of-`n` rational secret-sharing reconstruction game** on a finite
player set `ι` (`2 ≤ t ≤ Fintype.card ι`), with specialization `ReconstructionGame.allOfAll` for
`n`-out-of-`n` sharing ([HalpernTeague2004]; [DodisRabin2007], Section 8.5.2). -/
structure ReconstructionGame (ι : Type*) [Fintype ι] where
  /-- Player preference parameters `U⁺ > U > U⁻`. -/
  prefs : SecretSharingPrefs
  /-- Reconstruction threshold `t` (minimum number of shares needed to recover the secret). -/
  threshold : ℕ
  /-- At least two shares are required, so no single party knows the secret a priori. -/
  two_le_threshold : 2 ≤ threshold
  /-- The grand coalition of all parties can reconstruct the secret. -/
  threshold_le_card : threshold ≤ Fintype.card ι

namespace ReconstructionGame

section Model

variable {ι : Type*} [Fintype ι]

/-- Canonical **`n`-out-of-`n` rational secret-sharing reconstruction game**, where every party's
share is required (`threshold = Fintype.card ι`). -/
def allOfAll (ι : Type*) [Fintype ι] (prefs : SecretSharingPrefs)
    (hcard : 2 ≤ Fintype.card ι) : ReconstructionGame ι where
  prefs := prefs
  threshold := Fintype.card ι
  two_le_threshold := hcard
  threshold_le_card := le_rfl

@[simp]
theorem allOfAll_prefs (prefs : SecretSharingPrefs) (hcard : 2 ≤ Fintype.card ι) :
    (allOfAll ι prefs hcard).prefs = prefs := by rfl

@[simp]
theorem allOfAll_threshold (prefs : SecretSharingPrefs) (hcard : 2 ≤ Fintype.card ι) :
    (allOfAll ι prefs hcard).threshold = Fintype.card ι := by rfl

/-- The underlying `(threshold, n)` monotone `AccessStructure` of `R`. -/
def accessStructure (R : ReconstructionGame ι) : AccessStructure ι :=
  AccessStructure.threshold ι R.threshold

@[simp]
theorem accessStructure_authorized_iff (R : ReconstructionGame ι) (s : Finset ι) :
    R.accessStructure.authorized s ↔ R.threshold ≤ s.card := by rfl

/-- When `R.threshold = Fintype.card ι` (`n`-out-of-`n`), `R.accessStructure` coincides with
`AccessStructure.all ι`. -/
theorem accessStructure_eq_all_of_threshold_eq_card (R : ReconstructionGame ι)
    (hfull : R.threshold = Fintype.card ι) :
    R.accessStructure = AccessStructure.all ι := by
  rw [accessStructure, hfull, AccessStructure.all_eq_threshold]

/-- The set of parties whose share is broadcast under Boolean action profile `s : ι → Bool`. -/
def broadcastSet (s : ι → Bool) : Finset ι :=
  Finset.univ.filter fun j => s j = true

@[simp]
theorem mem_broadcastSet_iff {s : ι → Bool} {j : ι} :
    j ∈ broadcastSet s ↔ s j = true := by
  simp [broadcastSet]

@[simp]
theorem broadcastSet_const_true : broadcastSet (fun _ : ι => true) = Finset.univ := by
  simp [broadcastSet]

@[simp]
theorem broadcastSet_const_false : broadcastSet (fun _ : ι => false) = ∅ := by
  simp [broadcastSet]

section Broadcast

variable [DecidableEq ι] (R : ReconstructionGame ι)

/-- The set of players who reconstruct the secret when `B : Finset ι` is the set of publicly
broadcast shares: player `j` holds `insert j B`, so `j` learns iff `threshold ≤ (insert j B).card`.
-/
def learnedSet (B : Finset ι) : Finset ι :=
  Finset.univ.filter fun j => R.threshold ≤ (insert j B).card

@[simp]
theorem mem_learnedSet_iff {B : Finset ι} {j : ι} :
    j ∈ R.learnedSet B ↔ R.threshold ≤ (insert j B).card := by
  simp [learnedSet]

/-- Compatibility with `AccessScheme`: for any secret-sharing scheme with `(t, n)` threshold access
structure, `j ∈ R.learnedSet B` iff `insert j B` is an authorized coalition. -/
theorem mem_learnedSet_iff_authorized {Secret Key : Type*} {Share : ι → Type*}
    (scheme : AccessScheme Secret Key ι Share)
    (hacc : scheme.access = R.accessStructure) (B : Finset ι) (j : ι) :
    j ∈ R.learnedSet B ↔ scheme.access.authorized (insert j B) := by
  rw [mem_learnedSet_iff, hacc, accessStructure_authorized_iff]

@[simp]
theorem learnedSet_empty : R.learnedSet ∅ = ∅ := by
  ext j
  simp only [mem_learnedSet_iff, Finset.insert_empty, Finset.card_singleton,
    Finset.notMem_empty, iff_false]
  linarith [R.two_le_threshold]

theorem learnedSet_eq_univ_of_threshold_le {B : Finset ι} (hB : R.threshold ≤ B.card) :
    R.learnedSet B = Finset.univ := by
  ext j
  simp only [mem_learnedSet_iff, Finset.mem_univ, iff_true]
  exact hB.trans (Finset.card_le_card (Finset.subset_insert j B))

@[simp]
theorem learnedSet_univ : R.learnedSet Finset.univ = Finset.univ :=
  R.learnedSet_eq_univ_of_threshold_le R.threshold_le_card

/-- **No-exclusivity lemma for broadcasters**: any player `i` who broadcasts its share (`i ∈ B`)
can never obtain `uPlus`; its payoff is `uAll` if `threshold ≤ B.card` and `uMinus` otherwise. -/
theorem outcomeUtility_of_mem_broadcast (B : Finset ι) {i : ι} (hi : i ∈ B) :
    R.prefs.outcomeUtility (R.learnedSet B) i =
      if R.threshold ≤ B.card then R.prefs.uAll else R.prefs.uMinus := by
  split_ifs with hB
  · rw [R.learnedSet_eq_univ_of_threshold_le hB, SecretSharingPrefs.outcomeUtility_univ]
  · refine R.prefs.outcomeUtility_of_not_mem ?_
    rw [mem_learnedSet_iff, Finset.insert_eq_of_mem hi]
    exact hB

end Broadcast

end Model

end ReconstructionGame

end Cslib.GameTheory.RationalCrypto
