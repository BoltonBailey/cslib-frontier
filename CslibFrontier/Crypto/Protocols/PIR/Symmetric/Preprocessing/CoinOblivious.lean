/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Preprocessing

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Toy
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap

/-!
# Approximate-privacy leakage bounds and tightness witnesses for preprocessing SPIR

This module extends
`Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing` ([HooverPersianoYeo2026]) with concrete
`(δ, γ)` approximate-privacy leakage bounds and sharp separating/tightness witnesses:

* **Approximate privacy notions (`RandomizedScheme.IsPrivateWith`,
  `RandomizedScheme.IsDataPrivateWith`)**: `RandomizedScheme` analogues of `Scheme.IsPrivateWith`
  and `Scheme.IsDataPrivateWith` against every unbounded `Experiment` distinguisher.
* **Additive leakage bounds
  (`RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt`,
  `RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith`)**:
  proves `ε ≤ |St| / 2 ^ k + δ + γ` when `k < n`, and `ε ≤ |St| / 2 ^ k + 2 δ + 2 γ` when
  `2 ≤ n` and `k ≤ n`, with no assumption on `Ω`.
* **Deterministic-client specializations (`Scheme.toRandomized`,
  `Scheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt`,
  `Scheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith`)**: activates
  `Scheme.IsPrivateWith δ` and `Scheme.IsDataPrivateWith γ` for deterministic clients.
* **Tightness & vacuity (`revealMix`, `queryRevealMix`, `revealMix_sandwich`,
  `queryRevealMix_sandwich`)**: shows the additive `δ` and `γ` leakage terms are sharp up to
  `p / 2 ^ k`, while the naive `|St| · |Ω| / 2 ^ k` coin-factor bound is vacuous (`≥ 1`) once
  `2 ^ k ≤ N`.

## Main definitions

* `RandomizedScheme.IsPrivateWith`: `δ`-privacy for `RandomizedScheme`.
* `RandomizedScheme.IsDataPrivateWith`: `γ`-data privacy for `RandomizedScheme`.
* `Scheme.toRandomized`: lifts deterministic-online-client schemes into `RandomizedScheme` with
  trivial `Unit` online coins.
* `revealMix`, `queryRevealMix`: database-leakage and query-leakage mixture schemes for sharpness
  and vacuity witnesses.

## Main results

* `RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt`,
  `RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith`: additive
  `(δ, γ)` coin-oblivious storage bounds (`|St| / 2 ^ k + δ + γ` for `k < n`;
  `|St| / 2 ^ k + 2 δ + 2 γ` for `2 ≤ n, k ≤ n`).
* `Scheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt`,
  `Scheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith`: deterministic-client
  counterparts.
* `revealMix_sandwich`, `queryRevealMix_sandwich`: tightness of the additive `δ` and `γ` terms up
  to `p / 2 ^ k` and vacuity of the `|St| · |Ω| / 2 ^ k` bound.

## References

* A. Hoover, G. Persiano, and K. Yeo, *Lower Bounds for PIR with Preprocessing from Blackbox
  Cryptography*, FOCS 2026 (full version arXiv:2607.06451v3 / IACR ePrint 2026/1384)
  [HooverPersianoYeo2026].
-/

public section

open Cslib.Probability
open scoped Cslib.Crypto ENNReal NNReal

namespace Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing

namespace RandomizedScheme

variable {n k : ℕ} {R St Ω Toff Tu Td : Type}
variable (P : RandomizedScheme n k R St Ω Toff Tu Td)

/-! ### Approximate privacy notions -/

/-- **Novel to this library:** `δ`-privacy against every server distinguisher, the
`RandomizedScheme` counterpart of `Scheme.IsPrivateWith` (closest source:
[HooverPersianoYeo2026], Definition 6.1, pp. 50–51, lifted to concrete unbounded `Experiment`
distinguishers without RO access). Extends `Scheme.IsPrivateWith` by allowing ephemeral online
randomness `ω : Ω` hidden from `serverView`; strictly stronger than PPT-restricted computational
privacy at fixed `(n, k)`. Plausible: implied at `δ = 0` by `RandomizedScheme.IsPerfectlyPrivate`,
inherited from `Scheme.IsPrivateWith` via `Scheme.toRandomized`, and realized non-trivially by
`queryRevealMix`. -/
@[expose] def IsPrivateWith (δ : ℝ≥0) : Prop :=
  ∀ (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) (adv : (R × Toff × Tu × Td) → Experiment),
    Adv[P.serverView D Q₀ >>= adv, P.serverView D Q₁ >>= adv] ≤ δ

/-- **Novel to this library:** `γ`-data privacy against every client distinguisher on databases
that agree at `Q`, the `RandomizedScheme` counterpart of `Scheme.IsDataPrivateWith` (closest source:
[HooverPersianoYeo2026], Definition 6.1, pp. 50–51, lifted to concrete unbounded `Experiment`
distinguishers without RO access). Extends `Scheme.IsDataPrivateWith` with ephemeral online
randomness `ω : Ω` hidden from `clientView`; strictly stronger than PPT-restricted computational
data privacy at fixed `(n, k)`. Plausible: implied at `γ = 0` by
`RandomizedScheme.IsPerfectlyDataPrivate`, inherited via `Scheme.toRandomized`, and realized
non-trivially by `revealMix`. -/
@[expose] def IsDataPrivateWith (γ : ℝ≥0) : Prop :=
  ∀ (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n),
    D₀ ∘ Q = D₁ ∘ Q →
      ∀ (adv : (St × Toff × Tu × Td) → Experiment),
        Adv[P.clientView D₀ Q >>= adv, P.clientView D₁ Q >>= adv] ≤ γ

variable {P} in
theorem IsPerfectlyPrivate.isPrivateWith_zero (h : P.IsPerfectlyPrivate) : P.IsPrivateWith 0 :=
  fun D Q₀ Q₁ adv => le_of_eq (distAdvantage_eq_zero_of_eval_eq (h D Q₀ Q₁) adv)

variable {P} in
theorem IsPerfectlyDataPrivate.isDataPrivateWith_zero (h : P.IsPerfectlyDataPrivate) :
    P.IsDataPrivateWith 0 :=
  fun D₀ D₁ Q hD adv => le_of_eq (distAdvantage_eq_zero_of_eval_eq (h D₀ D₁ Q hD) adv)

/-! ### Set-event bounds from approximate privacy -/

private theorem closeTo_of_forall_adv {V : Type} (v₀ v₁ : ProbComp V) {δ : ℝ≥0}
    (h : ∀ adv : V → Experiment, Adv[v₀ >>= adv, v₁ >>= adv] ≤ δ) :
    CloseTo (ProbComp.eval v₀) (ProbComp.eval v₁) δ :=
  Game.closeTo_iff_forall_advantage_map_le.mpr fun f => by
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def] using
      h (fun x => pure (f x))

variable {P}

private theorem closeTo_onlineTranscript_of_isPrivateWith {δ : ℝ≥0} (hpriv : P.IsPrivateWith δ)
    (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    CloseTo (ProbComp.eval (P.onlineTranscript D Q₀))
      (ProbComp.eval (P.onlineTranscript D Q₁)) δ := by
  rw [eval_onlineTranscript_eq_map_serverView, eval_onlineTranscript_eq_map_serverView]
  exact (closeTo_of_forall_adv (P.serverView D Q₀) (P.serverView D Q₁) (hpriv D Q₀ Q₁)).map _

private theorem closeTo_onlineTranscript_of_isDataPrivateWith {γ : ℝ≥0}
    (hdpriv : P.IsDataPrivateWith γ) {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n}
    (hD : D₀ ∘ Q = D₁ ∘ Q) :
    CloseTo (ProbComp.eval (P.onlineTranscript D₀ Q))
      (ProbComp.eval (P.onlineTranscript D₁ Q)) γ := by
  rw [eval_onlineTranscript_eq_map_clientView, eval_onlineTranscript_eq_map_clientView]
  exact (closeTo_of_forall_adv (P.clientView D₀ Q) (P.clientView D₁ Q) (hdpriv D₀ D₁ Q hD)).map _

/-- Set events of the online transcript move by at most `δ` when the query tuple changes. -/
theorem toOuterMeasure_le_of_isPrivateWith {δ : ℝ≥0} (hpriv : P.IsPrivateWith δ)
    (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) (A : Set (Tu × Td)) :
    (ProbComp.eval (P.onlineTranscript D Q₀)).toOuterMeasure A ≤
      (ProbComp.eval (P.onlineTranscript D Q₁)).toOuterMeasure A + δ :=
  closeTo_onlineTranscript_of_isPrivateWith hpriv D Q₀ Q₁ A

/-- Set events of the online transcript move by at most `γ` when the database changes outside the
queried entries. -/
theorem toOuterMeasure_le_of_isDataPrivateWith {γ : ℝ≥0} (hdpriv : P.IsDataPrivateWith γ)
    {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n} (hD : D₀ ∘ Q = D₁ ∘ Q) (A : Set (Tu × Td)) :
    (ProbComp.eval (P.onlineTranscript D₀ Q)).toOuterMeasure A ≤
      (ProbComp.eval (P.onlineTranscript D₁ Q)).toOuterMeasure A + γ :=
  closeTo_onlineTranscript_of_isDataPrivateWith hdpriv hD A

/-! ### Approximate-privacy storage bounds -/

private def padDB {n k : ℕ} (y : Fin k → Bool) : Fin n → Bool :=
  fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else false

private theorem padDB_comp_castLE {n k : ℕ} (hkn : k ≤ n) (y : Fin k → Bool) :
    padDB (n := n) y ∘ Fin.castLE hkn = y := by
  funext j
  simp [padDB, Fin.castLE]

/-- Approximate-privacy additive leakage bound when `k < n`: for every online coin space `Ω`
(finite or not), a `δ`-private (`IsPrivateWith δ`), `γ`-data-private (`IsDataPrivateWith γ`),
`ε`-correct scheme satisfies `ε ≤ |St| / 2 ^ k + δ + γ`. -/
theorem correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt [Fintype St]
    {δ γ : ℝ≥0} {ε : ℝ} (hkn : k < n) (hpriv : P.IsPrivateWith δ)
    (hdpriv : P.IsDataPrivateWith γ) (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + (δ : ℝ) + (γ : ℝ) := by
  set j₀ : Fin n := ⟨k, hkn⟩
  have h := P.correct_le_of_reference (Fin.castLE hkn.le) padDB (padDB_comp_castLE hkn.le)
    (ProbComp.eval (P.onlineTranscript (fun _ => false) fun _ => j₀)) (δ + γ) (fun y => by
      rw [ENNReal.coe_add]
      exact (closeTo_onlineTranscript_of_isPrivateWith hpriv (padDB y) (Fin.castLE hkn.le)
          (fun _ => j₀)).trans
        (closeTo_onlineTranscript_of_isDataPrivateWith hdpriv (D₀ := padDB y)
          (D₁ := fun _ => false) (Q := fun _ => j₀) (funext fun _ => by simp [padDB, j₀])))
    hcorr
  cast_linarith [h]

/-- Approximate-privacy additive leakage bound when `2 ≤ n` and `k ≤ n`: for every online coin
space `Ω` (finite or not), a `δ`-private (`IsPrivateWith δ`), `γ`-data-private
(`IsDataPrivateWith γ`), `ε`-correct scheme satisfies `ε ≤ |St| / 2 ^ k + 2 δ + 2 γ`. -/
theorem correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith [Fintype St]
    {δ γ : ℝ≥0} {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n) (hpriv : P.IsPrivateWith δ)
    (hdpriv : P.IsDataPrivateWith γ) (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + 2 * (δ : ℝ) + 2 * (γ : ℝ) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne (Fin n)
  have h := P.correct_le_of_reference (Fin.castLE hkn) padDB (padDB_comp_castLE hkn)
    (ProbComp.eval (P.onlineTranscript (fun _ => false) fun _ => j₁)) (2 * δ + 2 * γ)
    (fun y => by
      set e : Fin n → Bool := Function.update (fun _ => false) j₀ (padDB y j₀)
      have h12 := (closeTo_onlineTranscript_of_isPrivateWith hpriv (padDB y) (Fin.castLE hkn)
          (fun _ => j₀)).trans
        (closeTo_onlineTranscript_of_isDataPrivateWith hdpriv (D₀ := padDB y) (D₁ := e)
          (Q := fun _ => j₀) (funext fun _ => by simp [e]))
      have h34 := (closeTo_onlineTranscript_of_isPrivateWith hpriv e (fun _ => j₀)
          (fun _ => j₁)).trans
        (closeTo_onlineTranscript_of_isDataPrivateWith hdpriv (D₀ := e) (D₁ := fun _ => false)
          (Q := fun _ => j₁) (funext fun _ => by simp [e, Function.update_of_ne hj.symm]))
      rw [show ((2 * δ + 2 * γ : ℝ≥0) : ℝ≥0∞) = ((δ : ℝ≥0∞) + γ) + (δ + γ) by
        push_cast
        ring]
      exact h12.trans h34) hcorr
  cast_linarith [h]

end RandomizedScheme

/-! ### Deterministic online clients -/

namespace Scheme

variable {n k : ℕ} {R St Toff Tu Td : Type}
variable (P : Scheme n k R St Toff Tu Td)

/-- A deterministic-online-client scheme viewed as a randomized one with trivial online coins. -/
@[expose] def toRandomized : RandomizedScheme n k R St Unit Toff Tu Td where
  rLaw := P.rLaw
  ωLaw := pure ()
  setup := P.setup
  query st _ Q := P.query st Q
  answer := P.answer
  reconstruct st _ Q τd := P.reconstruct st Q τd

@[simp] theorem run_toRandomized (D : Fin n → Bool) (Q : Fin k → Fin n) :
    P.toRandomized.run D Q = P.run D Q := by
  simp only [toRandomized, RandomizedScheme.run, run, runAt, pure_bind]

@[simp] theorem serverView_toRandomized (D : Fin n → Bool) (Q : Fin k → Fin n) :
    P.toRandomized.serverView D Q = P.serverView D Q := by
  simp only [toRandomized, RandomizedScheme.serverView, serverView, serverViewAt, pure_bind]

@[simp] theorem clientView_toRandomized (D : Fin n → Bool) (Q : Fin k → Fin n) :
    P.toRandomized.clientView D Q = P.clientView D Q := by
  simp only [toRandomized, RandomizedScheme.clientView, clientView, clientViewAt, pure_bind]

variable {P}

theorem IsPrivateWith.toRandomized {δ : ℝ≥0} (h : P.IsPrivateWith δ) :
    P.toRandomized.IsPrivateWith δ := fun D Q₀ Q₁ adv => by
  rw [serverView_toRandomized, serverView_toRandomized]
  have h' := h D Q₀ Q₁ adv
  rwa [advantage_privacyGame_eq_distAdvantage] at h'

theorem IsDataPrivateWith.toRandomized {γ : ℝ≥0} (h : P.IsDataPrivateWith γ) :
    P.toRandomized.IsDataPrivateWith γ := fun D₀ D₁ Q hD adv => by
  rw [clientView_toRandomized, clientView_toRandomized]
  have h' := h D₀ D₁ Q hD adv
  rwa [advantage_dataPrivacyGame_eq_distAdvantage] at h'

theorem IsCorrectWith.toRandomized {ε : ℝ} (h : P.IsCorrectWith ε) :
    P.toRandomized.IsCorrectWith ε := fun D Q => by
  simpa using h D Q

/-- Deterministic-client approximate-privacy storage bound for `k < n` under `IsPrivateWith δ`
and `IsDataPrivateWith γ`. -/
theorem correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt [Fintype St]
    {δ γ : ℝ≥0} {ε : ℝ} (hkn : k < n) (hpriv : P.IsPrivateWith δ)
    (hdpriv : P.IsDataPrivateWith γ) (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + (δ : ℝ) + (γ : ℝ) :=
  RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith_of_lt hkn
    hpriv.toRandomized hdpriv.toRandomized hcorr.toRandomized

/-- Deterministic-client approximate-privacy storage bound for `2 ≤ n` and `k ≤ n` under
`IsPrivateWith δ` and `IsDataPrivateWith γ`. -/
theorem correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith [Fintype St]
    {δ γ : ℝ≥0} {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n) (hpriv : P.IsPrivateWith δ)
    (hdpriv : P.IsDataPrivateWith γ) (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + 2 * (δ : ℝ) + 2 * (γ : ℝ) :=
  RandomizedScheme.correct_le_card_div_two_pow_add_of_isPrivateWith_isDataPrivateWith hn hkn
    hpriv.toRandomized hdpriv.toRandomized hcorr.toRandomized

end Scheme

/-! ### Tightness witnesses -/

section Witnesses

variable {N : ℕ} [NeZero N]

/-- Mixing a fixed answer `y` (with probability `a / N`) with a uniform guess. -/
private theorem uniform_mix_apply {G : Type} [Fintype G] [Nonempty G] (a : ℕ) (ha : a ≤ N)
    (y : G) :
    ((PMF.uniformOfFintype (Fin N)).bind fun b =>
        (PMF.uniformOfFintype G).bind fun g => PMF.pure (if b.val < a then y else g)) y =
      ((a : ℝ≥0∞) + (N - a : ℕ) * (Fintype.card G : ℝ≥0∞)⁻¹) / N := by
  classical
  have hin : ∀ b : Fin N, ((PMF.uniformOfFintype G).bind fun g =>
      PMF.pure (if b.val < a then y else g)) y =
        if b.val < a then 1 else (Fintype.card G : ℝ≥0∞)⁻¹ := by
    intro b
    by_cases hb : b.val < a
    · simp only [hb, ↓reduceIte, PMF.bind_const, PMF.pure_apply]
    · simp only [hb, ↓reduceIte, PMF.bind_pure, PMF.uniformOfFintype_apply]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [hin, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    Fin.card_filter_val_lt_of_le ha, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt_of_le ha, nsmul_eq_mul, nsmul_eq_mul, mul_one, ENNReal.div_eq_inv_mul]

variable (n k : ℕ)

/-- **Leak-the-database mixture.** With probability `a / N` the server sends the whole database;
otherwise it sends a uniform guess. No client state and no online coins. -/
noncomputable def revealMix (a : ℕ) :
    RandomizedScheme n k (Fin N × (Fin k → Bool)) Unit Unit Unit Unit
      ((Fin n → Bool) ⊕ (Fin k → Bool)) where
  rLaw := do
    let b ← $ᵗ (Fin N)
    let g ← $ᵗ (Fin k → Bool)
    pure (b, g)
  ωLaw := pure ()
  setup _ _ := pure ((), ())
  query _ _ _ := ()
  answer D r _ := if r.1.val < a then Sum.inl D else Sum.inr r.2
  reconstruct _ _ Q τd := Sum.elim (fun D => D ∘ Q) id τd

/-- **Leak-the-query mixture.** With probability `a / N` (using `N` online coins) the client sends
its batch in the clear and the server answers it; otherwise the server sends a uniform guess. -/
noncomputable def queryRevealMix (a : ℕ) :
    RandomizedScheme n k (Fin k → Bool) Unit (Fin N) Unit (Option (Fin k → Fin n))
      (Fin k → Bool) where
  rLaw := $ᵗ (Fin k → Bool)
  ωLaw := $ᵗ (Fin N)
  setup _ _ := pure ((), ())
  query _ ω Q := if ω.val < a then some Q else none
  answer D g τu := Option.elim τu g (fun Q => D ∘ Q)
  reconstruct _ _ _ τd := τd

end Witnesses

/-! ### Properties of the witnesses -/

section WitnessTheorems

variable {N : ℕ} [NeZero N] {n k : ℕ}

private noncomputable def mixSuccess (N a k : ℕ) : ℝ≥0∞ :=
  ((a : ℝ≥0∞) + (N - a : ℕ) * ((2 : ℝ≥0∞) ^ k)⁻¹) / N

omit [NeZero N] in
private theorem mixSuccess_toReal (a : ℕ) (ha : a ≤ N) (hN : 0 < N) :
    (mixSuccess N a k).toReal = (a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k := by
  unfold mixSuccess
  ennreal_to_real
  rw [Nat.cast_sub ha]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem revealMix_isPerfectlyPrivate (a : ℕ) : (revealMix (N := N) n k a).IsPerfectlyPrivate :=
  fun _ _ _ => rfl

private theorem eval_run_revealMix (a : ℕ) (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval ((revealMix (N := N) n k a).run D Q) =
      (PMF.uniformOfFintype (Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun g =>
          PMF.pure (if b.val < a then D ∘ Q else g) := by
  simp only [RandomizedScheme.run, revealMix, pmf_norm, ProbComp.eval_uniform]
  congr 1 with b
  congr 1 with g
  split_ifs <;> rfl

private theorem eval_clientView_bind_revealMix (a : ℕ) (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : Unit × Unit × Unit × ((Fin n → Bool) ⊕ (Fin k → Bool)) → Experiment) :
    ProbComp.eval ((revealMix (N := N) n k a).clientView D Q >>= adv) =
      (PMF.uniformOfFintype (Fin N)).bind fun b =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun g =>
          ProbComp.eval (adv ((), (), (), if b.val < a then Sum.inl D else Sum.inr g)) := by
  simp only [RandomizedScheme.clientView, revealMix, pmf_norm, ProbComp.eval_uniform]

private theorem advantage_bind_uniform_lt_le (a : ℕ) (ha : a ≤ N)
    (μ₁ μ₂ : Fin N → Game) (hid : ∀ b : Fin N, ¬ b.val < a → μ₁ b = μ₂ b) :
    Adv[(PMF.uniformOfFintype (Fin N)).bind μ₁, (PMF.uniformOfFintype (Fin N)).bind μ₂] ≤
      (a : ℝ≥0) / N := by
  simpa only [Fin.card_filter_val_lt_of_le ha, Fintype.card_fin] using
    Game.advantage_bind_uniformOfFintype_of_notMem_le
      (Finset.univ.filter fun b : Fin N => b.val < a) μ₁ μ₂
      fun b hb => hid b (by simpa using hb)

/-- `revealMix` is `a / N`-data private. -/
theorem revealMix_isDataPrivateWith (a : ℕ) (ha : a ≤ N) :
    (revealMix (N := N) n k a).IsDataPrivateWith ((a : ℝ≥0) / N) := fun _ _ _ _ adv => by
  simp only [eval_clientView_bind_revealMix]
  exact advantage_bind_uniform_lt_le a ha _ _ fun b hb => by simp only [hb, ↓reduceIte]

/-- `revealMix` succeeds with probability `(a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k`. -/
theorem revealMix_isCorrectWith (a : ℕ) (ha : a ≤ N) :
    (revealMix (N := N) n k a).IsCorrectWith ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) :=
  fun D Q => by
    rw [eval_run_revealMix, uniform_mix_apply a ha,
      ← mixSuccess_toReal (N := N) (k := k) a ha (Nat.pos_of_ne_zero (NeZero.ne N))]
    simp [mixSuccess]

theorem queryRevealMix_isPerfectlyDataPrivate (a : ℕ) :
    (queryRevealMix (N := N) n k a).IsPerfectlyDataPrivate := by
  intro D₀ D₁ Q hD
  have key : ∀ (D : Fin n → Bool) (ω : Fin N) (g : Fin k → Bool),
      Option.elim (if ω.val < a then some Q else none) g (fun Q => D ∘ Q) =
        if ω.val < a then D ∘ Q else g := fun D ω g => by
    split_ifs <;> rfl
  simp only [RandomizedScheme.clientView, queryRevealMix, key, hD]

private theorem eval_serverView_bind_queryRevealMix (a : ℕ) (D : Fin n → Bool)
    (Q : Fin k → Fin n)
    (adv : (Fin k → Bool) × Unit × Option (Fin k → Fin n) × (Fin k → Bool) → Experiment) :
    ProbComp.eval ((queryRevealMix (N := N) n k a).serverView D Q >>= adv) =
      (PMF.uniformOfFintype (Fin N)).bind fun ω =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun g =>
          ProbComp.eval (adv (g, (), if ω.val < a then some Q else none,
            if ω.val < a then D ∘ Q else g)) := by
  simp only [RandomizedScheme.serverView, queryRevealMix, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with ω g
  split_ifs <;> rfl

/-- `queryRevealMix` is `a / N`-private. -/
theorem queryRevealMix_isPrivateWith (a : ℕ) (ha : a ≤ N) :
    (queryRevealMix (N := N) n k a).IsPrivateWith ((a : ℝ≥0) / N) := fun _ _ _ adv => by
  simp only [eval_serverView_bind_queryRevealMix]
  exact advantage_bind_uniform_lt_le a ha _ _ fun ω hω => by simp only [hω, ↓reduceIte]

private theorem eval_run_queryRevealMix (a : ℕ) (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval ((queryRevealMix (N := N) n k a).run D Q) =
      (PMF.uniformOfFintype (Fin N)).bind fun ω =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun g =>
          PMF.pure (if ω.val < a then D ∘ Q else g) := by
  simp only [RandomizedScheme.run, queryRevealMix, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with ω g
  split_ifs <;> rfl

/-- `queryRevealMix` succeeds with probability `(a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k`. -/
theorem queryRevealMix_isCorrectWith (a : ℕ) (ha : a ≤ N) :
    (queryRevealMix (N := N) n k a).IsCorrectWith ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) :=
  fun D Q => by
    rw [eval_run_queryRevealMix, uniform_mix_apply a ha,
      ← mixSuccess_toReal (N := N) (k := k) a ha (Nat.pos_of_ne_zero (NeZero.ne N))]
    simp [mixSuccess]

/-- Tightness of the `γ` term: `revealMix` has `|St| = 1`, `δ = 0`, `γ = a / N`, and success
probability `p + (1 - p) / 2 ^ k` for `p = a / N`, while the `k < n` additive bound gives
`1 / 2 ^ k + p`, exceeding the true success probability by `p / 2 ^ k`. -/
theorem revealMix_sandwich (a : ℕ) (ha : a ≤ N) :
    (revealMix (N := N) n k a).IsPerfectlyPrivate ∧
      (revealMix (N := N) n k a).IsDataPrivateWith ((a : ℝ≥0) / N) ∧
      (revealMix (N := N) n k a).IsCorrectWith ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) ∧
      (a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k ≤ 1 / 2 ^ k + (a : ℝ) / N ∧
      1 / 2 ^ k + (a : ℝ) / N - ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) =
        (a : ℝ) / N / 2 ^ k := by
  have hsub : 1 / (2 : ℝ) ^ k + (a : ℝ) / N - ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) =
      (a : ℝ) / N / 2 ^ k := by ring
  exact ⟨revealMix_isPerfectlyPrivate a, revealMix_isDataPrivateWith a ha,
    revealMix_isCorrectWith a ha, by linarith [show (0 : ℝ) ≤ (a : ℝ) / N / 2 ^ k by positivity],
    hsub⟩

/-- Tightness of the `δ` term and vacuity of the `|St| · |Ω| / 2 ^ k` coin-factor bound:
`queryRevealMix` has `|St| = 1`, `|Ω| = N`, `δ = a / N`, `γ = 0`, and success probability
`p + (1 - p) / 2 ^ k` for `p = a / N`, while `|St| · |Ω| / 2 ^ k ≥ 1` once `2 ^ k ≤ N`. -/
theorem queryRevealMix_sandwich (a : ℕ) (ha : a ≤ N) :
    (queryRevealMix (N := N) n k a).IsPrivateWith ((a : ℝ≥0) / N) ∧
      (queryRevealMix (N := N) n k a).IsPerfectlyDataPrivate ∧
      (queryRevealMix (N := N) n k a).IsCorrectWith ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) ∧
      (a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k ≤ 1 / 2 ^ k + (a : ℝ) / N ∧
      1 / 2 ^ k + (a : ℝ) / N - ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) =
        (a : ℝ) / N / 2 ^ k ∧
      (2 ^ k ≤ N → (1 : ℝ) ≤ (Fintype.card Unit * Fintype.card (Fin N) : ℝ) / 2 ^ k) := by
  have hsub : 1 / (2 : ℝ) ^ k + (a : ℝ) / N - ((a : ℝ) / N + (1 - (a : ℝ) / N) / 2 ^ k) =
      (a : ℝ) / N / 2 ^ k := by ring
  refine ⟨queryRevealMix_isPrivateWith a ha, queryRevealMix_isPerfectlyDataPrivate a,
    queryRevealMix_isCorrectWith a ha,
    by linarith [show (0 : ℝ) ≤ (a : ℝ) / N / 2 ^ k by positivity], hsub, fun hk => ?_⟩
  rw [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, one_mul, le_div_iff₀ (by positivity),
    one_mul]
  exact_mod_cast hk

end WitnessTheorems

/- Non-vacuous witness at `n = 2`, `k = 1`, `N = 4`, `a = 1`:
`p = 1 / 4`, success probability `5 / 8 ≤ 1 / 2 + 1 / 4 = 3 / 4 < 1` with `1 / 8` slack, while the
coin-factor bound `|Unit| · |Fin 4| / 2 ^ 1 = 2 ≥ 1` is already vacuous, and `parallelToyScheme`
simultaneously satisfies `δ = γ = 0` and `ε = 1`. -/
private example :
    (revealMix (N := 4) 2 1 1).IsDataPrivateWith (1 / 4 : ℝ≥0) ∧
      (queryRevealMix (N := 4) 2 1 1).IsPrivateWith (1 / 4 : ℝ≥0) ∧
      (revealMix (N := 4) 2 1 1).IsCorrectWith (5 / 8) ∧
      (queryRevealMix (N := 4) 2 1 1).IsCorrectWith (5 / 8) ∧
      (5 / 8 : ℝ) ≤ 1 / 2 ^ 1 + (1 : ℝ) / 4 ∧
      1 / 2 ^ 1 + (1 : ℝ) / 4 < (1 : ℝ) ∧
      (1 : ℝ) ≤ (Fintype.card Unit * Fintype.card (Fin 4) : ℝ) / 2 ^ 1 ∧
      (parallelToyScheme 2 1).toRandomized.IsPrivateWith 0 ∧
      (parallelToyScheme 2 1).toRandomized.IsDataPrivateWith 0 ∧
      (parallelToyScheme 2 1).toRandomized.IsCorrectWith 1 := by
  obtain ⟨_, hrdp, hrc, _, _⟩ := revealMix_sandwich (N := 4) (n := 2) (k := 1) 1 (by omega)
  obtain ⟨hqp, _, hqc, _, _, hq₃⟩ := queryRevealMix_sandwich (N := 4) (n := 2) (k := 1) 1 (by omega)
  have h58 : ((1 : ℕ) : ℝ) / (4 : ℕ) + (1 - ((1 : ℕ) : ℝ) / (4 : ℕ)) / 2 ^ 1 = 5 / 8 := by norm_num
  refine ⟨by simpa using hrdp, by simpa using hqp, h58 ▸ hrc,
    h58 ▸ hqc, by norm_num, by norm_num, hq₃ (by omega),
    (parallelToyScheme_isPerfectlyPrivate 2 1).isPrivateWith_zero.toRandomized,
    (parallelToyScheme_isPerfectlyDataPrivate 2 1).isDataPrivateWith_zero.toRandomized,
    (parallelToyScheme_isCorrect 2 1).isCorrectWith_one.toRandomized⟩

end Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
