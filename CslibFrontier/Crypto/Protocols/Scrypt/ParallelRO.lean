/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model
import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Compression
import CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `Ω(N² w)` Parallel-ROM Cumulative Memory-Hardness of RFC 7914 `ROMix`

This module combines the single-vertex guessing and lockstep multi-copy compression bounds from
`CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Compression` with the causal prefix martingale
and geometric-doubling overlap arguments from `CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC`
to prove the tight `Ω(N² w)` cumulative memory-hardness lower bound for RFC 7914 `ROMix` in the
parallel random oracle model (Alwen–Chen–Pietrzak–Reyzin–Tessaro, EUROCRYPT 2017):

* Every deterministic `pROM` adversary `A` making at most `q` total oracle queries with cumulative
  state `640 * A.cumulativeState < h * N²` succeeds in `romixEvalGame` with probability at most
  `(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`
  (`romix_prom_evalGame_prob_le`), matching the honest `O(N² w)` upper bound
  (`honestROMixPROMAdversary_cumulativeState_le`) up to constants.
* Every randomized `pROM` adversary `R` over a finite coin space `Ω` inherits both the uniform tail
  bound (`randomized_romix_prom_evalGame_prob_le`) and an `Ω(ε · h · N²)` expected cumulative
  memory complexity lower bound whenever its success probability is at least `ε`
  (`randomized_romix_prom_expected_cmc_ge`).

## Model boundaries

The theorems proved here hold in the formalized `ROMixParallelROAdversary` / `ROMixOracle` model
defined in `CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model`:

1. **Domain-separated oracle with random initial seed:** `ROMixOracle` separates fill-phase
   queries (`fillChainDAG N`) and mix-phase queries (`Fin (N + 1) × BitString w`) by phase and
   step index, with random initial table seed `V[0] = H.fill (0, ![])`, rather than a single
   untagged random oracle shared across all `scryptBlockMix` calls.
2. **Fixed round count and non-adaptive state schedule:** each `ROMixParallelROAdversary` (and
   each coin-fixed `R.adv ω` of a `RandomizedROMixParallelROAdversary`) fixes its round count
   `rounds` and per-round state bit-lengths `stateBits : Fin rounds → ℕ` independently of oracle
   answers; the randomized theorems additionally require uniform per-coin bounds `R_max` on rounds
   and `q` on total queries.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.RandomizedROMixParallelROAdversary`
* `Cslib.Crypto.Protocols.Scrypt.RandomizedROMixParallelROAdversary.expectedCumulativeState`
* `Cslib.Crypto.Protocols.Scrypt.randomizedRomixEvalGame`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.randomizedRomixEvalGame_prob_eq`
* `Cslib.Crypto.Protocols.Scrypt.romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.randomized_romix_prom_evalGame_prob_le`
* `Cslib.Crypto.Protocols.Scrypt.randomized_romix_prom_expected_cmc_ge`

## References

* [C. Percival and S. Josefsson, *The scrypt Password-Based Key Derivation Function*,
  RFC 7914][RFC7914], Section 5.
* [J. Alwen, B. Chen, K. Pietrzak, L. Reyzin, and S. Tessaro, *Scrypt is Maximally
  Memory-Hard*][AlwenChenPietrzakReyzinTessaro2017] (background provenance; internal locators not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.Scrypt

open Cslib.Crypto Cslib.Crypto.MemoryHard Cslib.Probability

/-! ## First mixing-query rounds and state-floor bounds -/

section MixRounds

/-- Earliest round `r < A.rounds` at which `A` submits `romixMixQuery hN idx H t` on oracle `H`,
or `A.rounds` if that query is never submitted. -/
private noncomputable def firstMixRound {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w)
    (t : Fin (N + 1)) : ℕ :=
  open Classical in
  if h : ∃ j : Fin A.rounds, Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H j then
    Nat.find (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ r : ℕ, ∃ hr : r < A.rounds,
        Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H ⟨r, hr⟩)
  else A.rounds

/-- `firstMixRound` is always bounded above by `A.rounds`. -/
private theorem firstMixRound_le {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1)) :
    firstMixRound A hN idx H t ≤ A.rounds := by
  classical
  unfold firstMixRound
  split_ifs with h
  · exact le_of_lt (Nat.find_spec (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ r : ℕ, ∃ hr : r < A.rounds,
        Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H ⟨r, hr⟩)).1
  · exact le_rfl

/-- `A` never submits `romixMixQuery hN idx H t` strictly before `firstMixRound A hN idx H t`. -/
private theorem not_mem_before_firstMixRound {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    {j : Fin A.rounds} (hj : j.val < firstMixRound A hN idx H t) :
    Sum.inr (romixMixQuery hN idx H t) ∉ A.queryBatch H j := by
  classical
  unfold firstMixRound at hj
  split_ifs at hj with h
  · intro hmem
    exact Nat.find_min (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ r : ℕ, ∃ hr : r < A.rounds,
        Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H ⟨r, hr⟩) hj ⟨j.isLt, hmem⟩
  · intro hmem; exact h ⟨j, hmem⟩

/-- Whenever `firstMixRound A hN idx H t < A.rounds`, the query is submitted at that round. -/
private theorem mem_firstMixRound_of_lt {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    (hlt : firstMixRound A hN idx H t < A.rounds) :
    Sum.inr (romixMixQuery hN idx H t) ∈
      A.queryBatch H ⟨firstMixRound A hN idx H t, hlt⟩ := by
  classical
  unfold firstMixRound at hlt ⊢
  split_ifs with h
  · exact (Nat.find_spec (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ r : ℕ, ∃ hr : r < A.rounds,
        Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H ⟨r, hr⟩)).2
  · simp [h] at hlt

/-- Submitting `romixMixQuery hN idx H t` in round `j` implies `firstMixRound ≤ j.val`. -/
private theorem firstMixRound_le_of_mem {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    {j : Fin A.rounds} (hmem : Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H j) :
    firstMixRound A hN idx H t ≤ j.val :=
  le_of_not_gt fun hlt => not_mem_before_firstMixRound A hN idx H t hlt hmem

/-- Under `A.succeeds hN idx H ∧ ¬ BadSingleGuess A hN idx h H`, every mixing spine query
`t : Fin (N + 1)` is submitted strictly before `A.rounds`, at a round `≥ N + t.val`, and
strictly after all earlier mixing queries
(`firstMixRound ... i.castSucc < firstMixRound ... i.succ`). -/
private theorem firstMixRound_spec_of_not_badSingleGuess {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {H : ROMixOracle N w} (hsuc : A.succeeds hN idx H)
    (hsg : ¬ BadSingleGuess A hN idx h H) :
    (∀ t : Fin (N + 1), firstMixRound A hN idx H t < A.rounds ∧
      N + t.val ≤ firstMixRound A hN idx H t) ∧
    ∀ i : Fin N, firstMixRound A hN idx H i.castSucc < firstMixRound A hN idx H i.succ := by
  have hst0 : A.stateLen 0 < h := by change 0 < h; omega
  have hstep : ∀ i : Fin N, firstMixRound A hN idx H i.succ < A.rounds →
      firstMixRound A hN idx H i.castSucc < firstMixRound A hN idx H i.succ := fun i hi => by
    by_contra hge
    apply hsg
    refine ⟨0, hst0, .mix i.castSucc, ?_⟩
    simp only [SingleGuess, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_zero, Nat.zero_le,
      true_and]
    refine ⟨⟨firstMixRound A hN idx H i.succ, hi⟩, ?_, fun j' _ hj' =>
      not_mem_before_firstMixRound A hN idx H i.castSucc (by dsimp only at hj'; omega)⟩
    have heq : (⟨i.val + 1, by omega⟩ : Fin (N + 1)) = i.succ := Fin.ext rfl
    rw [heq]; exact mem_firstMixRound_of_lt A hN idx H i.succ hi
  have hlast : firstMixRound A hN idx H (Fin.last N) < A.rounds := by
    by_contra hge
    have hle := firstMixRound_le A hN idx H (Fin.last N)
    apply hsg
    refine ⟨0, hst0, .mix (Fin.last N), ?_⟩
    simp only [SingleGuess, Fin.val_last, lt_irrefl N, ↓reduceDIte]
    exact ⟨hsuc, fun j _ => not_mem_before_firstMixRound A hN idx H (Fin.last N) (by omega)⟩
  have hlt_all : ∀ k ≤ N, firstMixRound A hN idx H ⟨N - k, by omega⟩ < A.rounds := fun k => by
    induction k with
    | zero => intro _; simpa [Fin.last] using hlast
    | succ m ih =>
      intro hm
      let i : Fin N := ⟨N - (m + 1), by omega⟩
      have hsucc_eq : i.succ = ⟨N - m, by omega⟩ := Fin.ext (by simp only [Fin.val_succ, i]; omega)
      have hlt_s := hstep i (by rw [hsucc_eq]; exact ih (by omega))
      exact lt_trans hlt_s (by rw [hsucc_eq]; exact ih (by omega))
  have hlt : ∀ t : Fin (N + 1), firstMixRound A hN idx H t < A.rounds := fun t => by
    have heq : (⟨N - (N - t.val), by omega⟩ : Fin (N + 1)) = t := Fin.ext (by dsimp only; omega)
    simpa [heq] using hlt_all (N - t.val) (by omega)
  refine ⟨fun t => ⟨hlt t, ?_⟩, fun i => hstep i (hlt i.succ)⟩
  by_contra hshort
  have heq : (ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩ = .mix t := by
    simp [ChainNode.equivFin, show ¬ (N + t.val < N) by omega]
  have hmem : chainNodeQuery hN idx H ((ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩) ∈
      A.queryBatch H ⟨firstMixRound A hN idx H t, hlt t⟩ := by
    rw [heq]; exact mem_firstMixRound_of_lt A hN idx H t (hlt t)
  obtain ⟨u, hu⟩ := exists_singleGuess_of_short_delay hN idx A H 0 (N + t.val) (by omega)
    ⟨firstMixRound A hN idx H t, hlt t⟩ (Nat.zero_le _) (by dsimp only; omega) hmem
  exact hsg ⟨0, hst0, u, hu⟩

/-- Monotonicity of `firstMixRound` along the mixing spine when `¬ BadSingleGuess`. -/
private theorem firstMixRound_mono_of_not_badSingleGuess {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {H : ROMixOracle N w} (hsuc : A.succeeds hN idx H)
    (hsg : ¬ BadSingleGuess A hN idx h H) {a b : Fin (N + 1)} (hab : a ≤ b) :
    firstMixRound A hN idx H a ≤ firstMixRound A hN idx H b := by
  have hstep := (firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg).2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction d generalizing b with
  | zero => exact (Fin.ext (by omega) : a = b) ▸ le_rfl
  | succ m ih =>
    let j : Fin N := ⟨a.val + m, by omega⟩
    have hprev := ih (b := j.castSucc) (Fin.le_iff_val_le_val.mpr (by simp [j])) (by simp [j])
    have hb_eq : j.succ = b := Fin.ext (by simp [j]; omega)
    rw [← hb_eq]; exact le_trans hprev (le_of_lt (hstep j))

/-- State-floor bound near any mixing spine query: if `r ≤ firstMixRound ... t` and
`firstMixRound ... t - r < N + t.val`, then `¬ BadSingleGuess` forces `h ≤ A.stateLen r`. -/
private theorem stateLen_ge_of_near_mixRound {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {h : ℕ} {H : ROMixOracle N w}
    (hsg : ¬ BadSingleGuess A hN idx h H) (t : Fin (N + 1))
    (hlt : firstMixRound A hN idx H t < A.rounds) (r : Fin (A.rounds + 1))
    (hle : r.val ≤ firstMixRound A hN idx H t)
    (hnear : firstMixRound A hN idx H t - r.val < N + t.val) :
    h ≤ A.stateLen r := by
  by_contra hst
  have heq : (ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩ = .mix t := by
    simp [ChainNode.equivFin, show ¬ (N + t.val < N) by omega]
  have hmem : chainNodeQuery hN idx H ((ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩) ∈
      A.queryBatch H ⟨firstMixRound A hN idx H t, hlt⟩ := by
    rw [heq]; exact mem_firstMixRound_of_lt A hN idx H t hlt
  obtain ⟨u, hu⟩ := exists_singleGuess_of_short_delay hN idx A H r (N + t.val) (by omega)
    ⟨firstMixRound A hN idx H t, hlt⟩ hle hnear hmem
  exact hsg ⟨r, by omega, u, hu⟩

end MixRounds

/-! ## Coupling `reparamOracle` to `prefixBaseOracle` -/

section Coupling

/-- Round-`0` specialization of `stateAt_eq_of_agree_window` for oracles sharing the same fill
oracle: if `H₁.mix` and `H₂.mix` agree on every mix query submitted in rounds `< k`, then
`A.stateAt H₁ k = A.stateAt H₂ k`. -/
private theorem stateAt_eq_of_agree_before {N w : ℕ} (A : ROMixParallelROAdversary N w)
    {H₁ H₂ : ROMixOracle N w} (hfill : H₁.fill = H₂.fill) (k : ℕ) (hk : k ≤ A.rounds)
    (hagree : ∀ j : Fin A.rounds, j.val < k →
      ∀ mq : MixQuery N w, Sum.inr mq ∈ A.queryBatch H₁ j → H₁.mix mq = H₂.mix mq) :
    A.stateAt H₁ ⟨k, by omega⟩ = A.stateAt H₂ ⟨k, by omega⟩ := by
  have heq : (⟨(0 : Fin (A.rounds + 1)).val + k, by simp; omega⟩ : Fin (A.rounds + 1)) =
      ⟨k, by omega⟩ := Fin.ext (Nat.zero_add k)
  exact heq ▸ stateAt_eq_of_agree_window A (H₁ := H₁) (H₂ := H₂) (r := 0) rfl k (by simp; omega)
    fun j _ hj qry hqry => by
      cases qry with
      | inl fq => exact congrFun hfill fq
      | inr mq => exact hagree j (by simpa using hj) mq hqry

/-- Coupling `reparamOracle` and `prefixBaseOracle`: under `A.succeeds` and `¬ BadSingleGuess`,
at every mixing step `i : Fin N`:
1. `firstMixRound` on `prefixBaseOracle hN idx s i` at `i.castSucc` equals `firstMixRound` on
   `reparamOracle hN idx s` at `i.castSucc`;
2. any short delay `r_{i+1} < r_i + Δ` implies `SolvableWithin` on `prefixBaseOracle hN idx s i`
   for `s.mixOut i.castSucc`. -/
private theorem prefixBaseOracle_firstMixRound_and_solvable {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    (s : ReparamSample N w)
    (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s)) (i : Fin N) :
    let H := reparamOracle hN idx s
    let H_base := prefixBaseOracle hN idx s i
    let r_i := firstMixRound A hN idx H i.castSucc
    let r_next := firstMixRound A hN idx H i.succ
    firstMixRound A hN idx H_base i.castSucc = r_i ∧
      (∀ Δ : ℕ, r_next < r_i + Δ →
        SolvableWithin A hN idx H_base i r_i Δ (s.mixOut i.castSucc)) := by
  intro H H_base r_i r_next
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  have hri_lt : r_i < A.rounds := (hspec.1 i.castSucc).1
  have hrn_lt : r_next < A.rounds := (hspec.1 i.succ).1
  have hstep_lt : r_i < r_next := hspec.2 i
  have hqi_eq : romixMixQuery hN idx H i.castSucc = romixMixQuery hN idx H_base i.castSucc :=
    (romixMixQuery_reparamOracle hN idx s i.castSucc).trans
      (romixMixQuery_prefixBaseOracle_eq hN idx s i).symm
  have hne_ge : ∀ (t : Fin (N + 1)) (j : Fin A.rounds) (mq : MixQuery N w),
      j.val < firstMixRound A hN idx H t → t ≤ mq.1 → Sum.inr mq ∈ A.queryBatch H j →
      mq.2 ≠ mixInputFromY hN idx s.fill s.mixOut mq.1 := fun t j mq hj hle hmem heq => by
    have hmq_eq : mq = romixMixQuery hN idx H mq.1 := by
      rw [romixMixQuery_reparamOracle]; exact Prod.ext rfl heq
    have hmono := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg hle
    exact not_mem_before_firstMixRound A hN idx H mq.1 (lt_of_lt_of_le hj hmono) (hmq_eq ▸ hmem)
  have hst_base : ∀ (k : ℕ) (hk : k ≤ r_i),
      A.stateAt H ⟨k, by omega⟩ = A.stateAt H_base ⟨k, by omega⟩ := fun k hk =>
    stateAt_eq_of_agree_before A (H₁ := H) (H₂ := H_base) rfl k (by omega) fun j hj mq hqry => by
      dsimp only [H, H_base, reparamOracle, prefixBaseOracle]
      by_cases hlt : mq.1.val < i.val
      · simp [hlt]
      · have hne := hne_ge i.castSucc j mq (by omega)
          (Fin.le_iff_val_le_val.mpr (by simp; omega)) hqry
        simp [hlt, hne]
  have hbatch_base : ∀ j : Fin A.rounds, j.val ≤ r_i → A.queryBatch H j = A.queryBatch H_base j :=
    fun j hj => congrArg (A.queries j) (hst_base j.val hj)
  have hr_eq : firstMixRound A hN idx H_base i.castSucc = r_i := by
    refine le_antisymm ?_ ?_
    · refine firstMixRound_le_of_mem A hN idx H_base i.castSucc (j := ⟨r_i, hri_lt⟩) ?_
      rw [← hbatch_base ⟨r_i, hri_lt⟩ le_rfl, ← hqi_eq]
      exact mem_firstMixRound_of_lt A hN idx H i.castSucc hri_lt
    · refine le_of_not_gt fun hlt => ?_
      have hlt_a : firstMixRound A hN idx H_base i.castSucc < A.rounds := lt_trans hlt hri_lt
      have hmem := mem_firstMixRound_of_lt A hN idx H_base i.castSucc hlt_a
      rw [← hbatch_base _ (le_of_lt hlt), ← hqi_eq] at hmem
      exact not_mem_before_firstMixRound A hN idx H i.castSucc hlt hmem
  refine ⟨hr_eq, fun Δ hΔ => ?_⟩
  let H_pat : ROMixOracle N w :=
    ⟨H_base.fill, Function.update H_base.mix (romixMixQuery hN idx H_base i.castSucc)
      (s.mixOut i.castSucc)⟩
  have hst_pat : A.stateAt H ⟨r_next, by omega⟩ = A.stateAt H_pat ⟨r_next, by omega⟩ :=
    stateAt_eq_of_agree_before A (H₁ := H) (H₂ := H_pat) rfl r_next (by omega)
      fun j hj mq hqry => by
      dsimp only [H_pat]
      rw [romixMixQuery_prefixBaseOracle_eq]
      dsimp only [H, H_base, reparamOracle, prefixBaseOracle]
      by_cases hlt : mq.1.val < i.val
      · have hne : mq ≠ (i.castSucc, mixInputFromY hN idx s.fill s.mixOut i.castSucc) :=
          fun heq => by
            have h1v := congrArg (fun x : MixQuery N w => x.1.val) heq
            simp only [Fin.val_castSucc] at h1v; omega
        rw [Function.update_of_ne hne]; simp [hlt]
      · by_cases heqi : mq.1 = i.castSucc
        · by_cases hmq : mq = (i.castSucc, mixInputFromY hN idx s.fill s.mixOut i.castSucc)
          · subst hmq; simp
          · rw [Function.update_of_ne hmq]
            have hne2 : mq.2 ≠ mixInputFromY hN idx s.fill s.mixOut mq.1 := fun h2 =>
              hmq (Prod.ext heqi (heqi ▸ h2))
            simp [hlt, hne2]
        · have hge : i.succ ≤ mq.1 := Fin.le_iff_val_le_val.mpr (by
            have : mq.1.val ≠ i.val := fun h1 => heqi (Fin.ext h1)
            simp; omega)
          have hne2 := hne_ge i.succ j mq hj hge hqry
          have hne : mq ≠ (i.castSucc, mixInputFromY hN idx s.fill s.mixOut i.castSucc) :=
            fun heq => heqi (congrArg Prod.fst heq)
          rw [Function.update_of_ne hne]; simp [hlt, hne2]
  have hmem_rn : Sum.inr (romixMixQuery hN idx H i.succ) ∈
      A.queryBatch H_pat ⟨r_next, hrn_lt⟩ := by
    rw [show A.queryBatch H_pat ⟨r_next, hrn_lt⟩ = A.queryBatch H ⟨r_next, hrn_lt⟩ from
      (congrArg (A.queries ⟨r_next, hrn_lt⟩) hst_pat).symm]
    exact mem_firstMixRound_of_lt A hN idx H i.succ hrn_lt
  rw [romixMixQuery_reparamOracle] at hmem_rn
  exact ⟨⟨r_next, hrn_lt⟩, le_of_lt hstep_lt, hΔ, hmem_rn⟩

end Coupling

/-! ## Dyadic scales, good steps, and the causal martingale bound -/

section GoodSteps

/-- Largest dyadic exponent `k ≤ N` for which at most `N / 2` buckets lie in
`FastAt A hN idx H_base i r (2 ^ k)` (defaulting to `0` when already exceeded at `k = 0`). -/
private noncomputable def promDyadicScale {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H_base : ROMixOracle N w) (i : Fin N)
    (r : ℕ) : ℕ :=
  open Classical in
  ((Finset.range (N + 1)).filter fun k =>
    2 * (FastAt A hN idx H_base i r (2 ^ k)).card ≤ N).sup id

/-- Specification of `promDyadicScale`: whenever `2 * |FastAt ... 1| ≤ N`, `k := promDyadicScale`
satisfies `k ≤ N`, `2 * |FastAt ... (2 ^ k)| ≤ N`, and if `k < N` then
`N < 2 * |FastAt ... (2 ^ (k + 1))|`. -/
private theorem promDyadicScale_spec {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H_base : ROMixOracle N w) (i : Fin N) (r : ℕ)
    (hlow : 2 * (FastAt A hN idx H_base i r 1).card ≤ N) :
    let k := promDyadicScale A hN idx H_base i r
    k ≤ N ∧ 2 * (FastAt A hN idx H_base i r (2 ^ k)).card ≤ N ∧
      (k < N → N < 2 * (FastAt A hN idx H_base i r (2 ^ (k + 1))).card) := by
  classical
  let S := (Finset.range (N + 1)).filter fun k =>
    2 * (FastAt A hN idx H_base i r (2 ^ k)).card ≤ N
  have h0 : 0 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa using hlow⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  have hsup_eq : promDyadicScale A hN idx H_base i r = S.max' hne := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun a ha => Finset.le_max' S a ha
    · exact Finset.le_sup (f := id) hmax_mem
  rw [hsup_eq]
  have hmem := Finset.mem_filter.mp hmax_mem
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1), hmem.2, fun hlt => ?_⟩
  by_contra hle
  have hsucc_mem : S.max' hne + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩
  have := Finset.le_max' S _ hsucc_mem
  omega

/-- Mixing step `i` is *good* for `s : ReparamSample N w` when either `A` never submits `q_i` on
`H_base`, `FastAt ... 1` already exceeds `N / 2`, or the challenge output `s.mixOut i.castSucc`
is not solvable within `2 ^ k_i` rounds from `r_i`. -/
private def StepGood {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (i : Fin N) : Prop :=
  let H_base := prefixBaseOracle hN idx s i
  let r_i := firstMixRound A hN idx H_base i.castSucc
  let k_i := promDyadicScale A hN idx H_base i r_i
  r_i = A.rounds ∨
    N < 2 * (FastAt A hN idx H_base i r_i 1).card ∨
    ¬ SolvableWithin A hN idx H_base i r_i (2 ^ k_i) (s.mixOut i.castSucc)

/-- At least a `3 / 8` fraction of outputs `x : BitString w` satisfy `¬ SolvableWithin ... Δ`
whenever `2 * |FastAt ... Δ| ≤ N`. -/
private theorem card_nonSolvable_ge {N w : ℕ} (hN : 1 ≤ N) {idx : Cslib.BitString w → Fin N}
    (hidx : IsUniformIndex idx) (A : ROMixParallelROAdversary N w) (H_base : ROMixOracle N w)
    (i : Fin N) (r Δ : ℕ) (hfast : 2 * (FastAt A hN idx H_base i r Δ).card ≤ N) :
    open Classical in
    3 * 2 ^ w ≤ 8 * (Finset.univ.filter fun x : Cslib.BitString w =>
      ¬ SolvableWithin A hN idx H_base i r Δ x).card := by
  classical
  let F := FastAt A hN idx H_base i r Δ
  let M := 2 ^ w / N
  have hNM : N * M = 2 ^ w := Nat.mul_div_cancel' ⟨_, (hidx ⟨0, by omega⟩).symm⟩
  have hsolv_part : (Finset.univ.filter fun x : Cslib.BitString w =>
        SolvableWithin A hN idx H_base i r Δ x).card =
      ∑ v : Fin N, (Finset.univ.filter fun x : Cslib.BitString w =>
        idx x = v ∧ SolvableWithin A hN idx H_base i r Δ x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := idx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => congrArg Finset.card (by ext x; simp [and_comm])
  have h4solv : 4 * (Finset.univ.filter fun x : Cslib.BitString w =>
      SolvableWithin A hN idx H_base i r Δ x).card ≤ (3 * F.card + N) * M := by
    rw [hsolv_part, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := (· ∈ F))]
    have hF_le : ∑ v ∈ Finset.univ.filter (· ∈ F),
        4 * (Finset.univ.filter fun x : Cslib.BitString w =>
          idx x = v ∧ SolvableWithin A hN idx H_base i r Δ x).card ≤ F.card * (4 * M) := by
      calc _ ≤ ∑ _ ∈ Finset.univ.filter (· ∈ F), 4 * M := Finset.sum_le_sum fun v _ => by
            have hsub := Finset.card_le_card (show (Finset.univ.filter fun x =>
                idx x = v ∧ SolvableWithin A hN idx H_base i r Δ x) ⊆
              Finset.univ.filter fun x => idx x = v from fun x hx =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            rw [card_fiber_of_isUniformIndex hidx v] at hsub; omega
        _ = F.card * (4 * M) := by simp
    have hNF_le : ∑ v ∈ Finset.univ.filter (· ∉ F),
        4 * (Finset.univ.filter fun x : Cslib.BitString w =>
          idx x = v ∧ SolvableWithin A hN idx H_base i r Δ x).card ≤ (N - F.card) * M := by
      calc _ ≤ ∑ _ ∈ Finset.univ.filter (· ∉ F), M := Finset.sum_le_sum fun v hv => by
            have hv_not : v ∉ F := (Finset.mem_filter.mp hv).2
            have hlt : 4 * (Finset.univ.filter fun x : Cslib.BitString w =>
                idx x = v ∧ SolvableWithin A hN idx H_base i r Δ x).card < M := by
              have hfib := card_fiber_of_isUniformIndex hidx v
              simpa [F, FastAt, hfib] using hv_not
            omega
        _ = (Finset.univ.filter (· ∉ F)).card * M := by simp
        _ = (N - F.card) * M := by
            congr 1
            have : (Finset.univ.filter (· ∉ F)).card + F.card = N := by
              have hcardN : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
              rw [show (Finset.univ.filter (· ∉ F)) = Finset.univ \ F by ext x; simp,
                Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F), hcardN]
            omega
    have hFleN : F.card ≤ N := (Finset.card_le_univ F).trans_eq (Fintype.card_fin N)
    calc _ ≤ F.card * (4 * M) + (N - F.card) * M := Nat.add_le_add hF_le hNF_le
      _ = (3 * F.card + N) * M := by
          have : 3 * F.card + N = 4 * F.card + (N - F.card) := by omega
          rw [this, Nat.add_mul]; ring
  have h8solv : 8 * (Finset.univ.filter fun x : Cslib.BitString w =>
      SolvableWithin A hN idx H_base i r Δ x).card ≤ 5 * 2 ^ w := by
    calc 8 * (Finset.univ.filter fun x : Cslib.BitString w =>
            SolvableWithin A hN idx H_base i r Δ x).card
        = 2 * (4 * (Finset.univ.filter fun x : Cslib.BitString w =>
            SolvableWithin A hN idx H_base i r Δ x).card) := by ring
      _ ≤ 2 * ((3 * F.card + N) * M) := Nat.mul_le_mul_left 2 h4solv
      _ = (6 * F.card + 2 * N) * M := by ring
      _ ≤ (3 * N + 2 * N) * M := Nat.mul_le_mul_right M (by dsimp only [F]; omega)
      _ = 5 * (N * M) := by ring
      _ = 5 * 2 ^ w := by rw [hNM]
  have hcardW : (Finset.univ : Finset (Cslib.BitString w)).card = 2 ^ w := by
    rw [Finset.card_univ, Cslib.BitString.card]
  finset_card [h8solv, hcardW]

/-- Fixed-prefix martingale bound: for any fixed `(fill, bg, yLast)`, at most a `(9 / 10) ^ N`
fraction of challenge vectors `y : Fin N → BitString w` have fewer than `N / 8` good steps. -/
private theorem prob_lowGoodSteps_fixedPrefix_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) (fill : Oracle (fillChainDAG N) w) (bg : MixOracle N w)
    (yLast : Cslib.BitString w) :
    open Classical in
    ((Finset.univ.filter fun y : Fin N → Cslib.BitString w =>
        8 * (Finset.univ.filter (StepGood A hN idx ⟨fill, bg, Fin.snoc y yLast⟩)).card < N).card :
        ℝ) ≤
      (9 / 10 : ℝ) ^ N * (Fintype.card (Fin N → Cslib.BitString w) : ℝ) := by
  classical
  let mkS (y : Fin N → Cslib.BitString w) : ReparamSample N w := ⟨fill, bg, Fin.snoc y yLast⟩
  have hmart := prefix_martingale_half_sum_le (p := (3 / 8 : ℝ))
    (fun y i => StepGood A hN idx (mkS y) i)
    (fun y₁ y₂ i j hji hag => by
      have hbase : prefixBaseOracle hN idx (mkS y₁) j = prefixBaseOracle hN idx (mkS y₂) j :=
        prefixBaseOracle_congr hN idx j rfl rfl fun t ht => by
          let l : Fin N := ⟨t.val, by omega⟩
          have ht_eq : t = l.castSucc := Fin.ext rfl
          rw [ht_eq]
          simp [mkS, hag l (Fin.lt_def.mpr (by dsimp only [l]; omega))]
      have hyj : (mkS y₁).mixOut j.castSucc = (mkS y₂).mixOut j.castSucc := by
        simpa [mkS] using hag j hji
      simp [StepGood, hbase, hyj])
    (fun i y => by
      have hbase_eq : ∀ x : Cslib.BitString w,
          prefixBaseOracle hN idx (mkS (Function.update y i x)) i =
            prefixBaseOracle hN idx (mkS y) i := fun x =>
        prefixBaseOracle_congr hN idx i rfl rfl fun t ht => by
          let l : Fin N := ⟨t.val, by omega⟩
          have ht_eq : t = l.castSucc := Fin.ext rfl
          rw [ht_eq]
          simp [mkS, Function.update_of_ne (show l ≠ i from Fin.ne_of_lt ht)]
      let H_base := prefixBaseOracle hN idx (mkS y) i
      let r_i := firstMixRound A hN idx H_base i.castSucc
      let k_i := promDyadicScale A hN idx H_base i r_i
      by_cases htriv : r_i = A.rounds ∨ N < 2 * (FastAt A hN idx H_base i r_i 1).card
      · have hall : (Finset.univ.filter fun x : Cslib.BitString w =>
            StepGood A hN idx (mkS (Function.update y i x)) i) = Finset.univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, StepGood, hbase_eq]
          rcases htriv with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        rw [hall, Finset.card_univ]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Cslib.BitString w))]
      · push Not at htriv
        have hks := promDyadicScale_spec A hN idx H_base i r_i htriv.2
        have hns := card_nonSolvable_ge hN hidx A H_base i r_i (2 ^ k_i) hks.2.1
        have hsub : (Finset.univ.filter fun x : Cslib.BitString w =>
              ¬ SolvableWithin A hN idx H_base i r_i (2 ^ k_i) x) ⊆
            Finset.univ.filter fun x : Cslib.BitString w =>
              StepGood A hN idx (mkS (Function.update y i x)) i := fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepGood, hbase_eq] at hx ⊢
          exact Or.inr (Or.inr (by simpa [mkS] using hx))
        have hnat : 3 * Fintype.card (Cslib.BitString w) ≤
            8 * (Finset.univ.filter fun x : Cslib.BitString w =>
              StepGood A hN idx (mkS (Function.update y i x)) i).card := by
          rw [Cslib.BitString.card]
          exact hns.trans (Nat.mul_le_mul_left 8 (Finset.card_le_card hsub))
        have hreal : (3 : ℝ) * (Fintype.card (Cslib.BitString w) : ℝ) ≤
            8 * ((Finset.univ.filter fun x : Cslib.BitString w =>
              StepGood A hN idx (mkS (Function.update y i x)) i).card : ℝ) := by
          exact_mod_cast hnat
        linarith)
  have h1316 : (1 : ℝ) - (3 / 8 : ℝ) / 2 = 13 / 16 := by norm_num
  rw [h1316] at hmart
  exact card_low_of_half_sum_le
    (fun y => (Finset.univ.filter (StepGood A hN idx (mkS y))).card)
    hmart (by norm_num) (by norm_num) (by norm_num)

/-- **Exponential Tail Bound on Good Steps in the `pROM`**: the fraction of reparameterized
samples `s : ReparamSample N w` with fewer than `N / 8` good mixing steps is at most
`(9 / 10) ^ N`. -/
private theorem prob_lowGoodSteps_prom_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) :
    open Classical in
    ((Finset.univ.filter fun s : ReparamSample N w =>
        8 * (Finset.univ.filter (StepGood A hN idx s)).card < N).card : ℝ) /
        (Fintype.card (ReparamSample N w) : ℝ) ≤
      (9 / 10 : ℝ) ^ N := by
  classical
  let PrefixSpace := Oracle (fillChainDAG N) w × MixOracle N w × Cslib.BitString w
  let mkS (p : PrefixSpace) (y : Fin N → Cslib.BitString w) : ReparamSample N w :=
    ⟨p.1, p.2.1, Fin.snoc y p.2.2⟩
  let eS : ReparamSample N w ≃ PrefixSpace × (Fin N → Cslib.BitString w) :=
    { toFun := fun s => ((s.fill, s.bg, s.mixOut (Fin.last N)), fun i => s.mixOut i.castSucc)
      invFun := fun q => mkS q.1 q.2
      left_inv := fun s => by
        refine ReparamSample.ext rfl rfl (funext fun t => ?_)
        refine Fin.lastCases ?_ ?_ t <;> simp [mkS]
      right_inv := fun ⟨⟨f, b, yL⟩, y⟩ => by
        ext1
        · simp [mkS]
        · funext i; simp [mkS] }
  have hcard_eq : (Finset.univ.filter fun s : ReparamSample N w =>
        8 * (Finset.univ.filter (StepGood A hN idx s)).card < N).card =
      ∑ p : PrefixSpace, (Finset.univ.filter fun y : Fin N → Cslib.BitString w =>
        8 * (Finset.univ.filter (StepGood A hN idx (mkS p y))).card < N).card := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.subtypeEquiv eS fun s => by
        rw [show mkS (eS s).1 (eS s).2 = s from eS.left_inv s]) :
        {s : ReparamSample N w // 8 * (Finset.univ.filter (StepGood A hN idx s)).card < N} ≃
        {q : PrefixSpace × (Fin N → Cslib.BitString w) //
          8 * (Finset.univ.filter (StepGood A hN idx (mkS q.1 q.2))).card < N}),
      Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
      show (Finset.univ : Finset (PrefixSpace × (Fin N → Cslib.BitString w))) =
        Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have htot : Fintype.card (ReparamSample N w) =
      Fintype.card PrefixSpace * Fintype.card (Fin N → Cslib.BitString w) := by
    rw [Fintype.card_congr eS, Fintype.card_prod]
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), hcard_eq, Nat.cast_sum, htot, Nat.cast_mul]
  calc ∑ p : PrefixSpace, ((Finset.univ.filter fun y : Fin N → Cslib.BitString w =>
          8 * (Finset.univ.filter (StepGood A hN idx (mkS p y))).card < N).card : ℝ)
      ≤ ∑ _ : PrefixSpace,
          (9 / 10 : ℝ) ^ N * (Fintype.card (Fin N → Cslib.BitString w) : ℝ) :=
          Finset.sum_le_sum fun p _ => prob_lowGoodSteps_fixedPrefix_le hN hidx A p.1 p.2.1 p.2.2
    _ = (9 / 10 : ℝ) ^ N * ((Fintype.card PrefixSpace : ℝ) *
          (Fintype.card (Fin N → Cslib.BitString w) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end GoodSteps

/-! ## Multi-copy compression union bound -/

section CompressionUnion

/-- Global multi-copy compression bad event across all steps `i : Fin N`, checkpoint rounds
`r : Fin (A.rounds + 1)`, and scales `Δ ∈ {1} ∪ {3 * 2 ^ k | k < N}`. -/
private def BadCompress {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (h : ℕ) (s : ReparamSample N w) : Prop :=
  ∃ i : Fin N, ∃ r : Fin (A.rounds + 1),
    BadCompressAt A hN idx h r i 1 (prefixBaseOracle hN idx s i) ∨
      ∃ k : Fin N, BadCompressAt A hN idx h r i (3 * 2 ^ k.val) (prefixBaseOracle hN idx s i)

/-- Union bound on `BadCompress`: at most `(A.rounds + 1) * N * (N + 1) * q / 2 ^ r_sec`. -/
private theorem prob_badCompress_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ} (hh : 1 ≤ h) (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b) (hw : h + r_sec + b ≤ w) :
    open Classical in
    ((Finset.univ.filter (BadCompress A hN idx h)).card : ℝ) /
        (Fintype.card (ReparamSample N w) : ℝ) ≤
      ((A.rounds + 1 : ℕ) * N * (N + 1) * q : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  let Idx := Fin N × Fin (A.rounds + 1) × Option (Fin N)
  let scaleOf : Option (Fin N) → ℕ := fun o => o.elim 1 (fun k => 3 * 2 ^ k.val)
  let Ev (p : Idx) : Finset (ReparamSample N w) :=
    Finset.univ.filter fun s =>
      BadCompressAt A hN idx h p.2.1 p.1 (scaleOf p.2.2) (prefixBaseOracle hN idx s p.1)
  have hsub : Finset.univ.filter (BadCompress A hN idx h) ⊆
      (Finset.univ : Finset Idx).biUnion Ev := by
    intro s hs
    obtain ⟨i, r, h1 | ⟨k, hk⟩⟩ := (Finset.mem_filter.mp hs).2
    · exact Finset.mem_biUnion.mpr ⟨(i, r, none), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, r, some k), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have htot_pos : (0 : ℝ) < (Fintype.card (ReparamSample N w) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc ((Finset.univ.filter (BadCompress A hN idx h)).card : ℝ) /
          (Fintype.card (ReparamSample N w) : ℝ)
      ≤ ((∑ p : Idx, (Ev p).card : ℕ) : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) := by
          gcongr
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ p : Idx, ((Ev p).card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _ : Idx, (q : ℝ) / (2 : ℝ) ^ r_sec := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [prob_prefixBaseOracle_eq hN idx p.1
            (BadCompressAt A hN idx h p.2.1 p.1 (scaleOf p.2.2))]
          exact prob_badCompressAt_le hN hidx A hh hq hb hw p.2.1 p.1 (scaleOf p.2.2)
    _ = ((A.rounds + 1 : ℕ) * N * (N + 1) * q : ℝ) / (2 : ℝ) ^ r_sec := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          ring

end CompressionUnion

/-! ## Deterministic `pROM` cumulative-memory lower bound -/

section DeterministicCMC

/-- Per-step direct-interval CMC bound for a high-fast or large-scale good mixing step `i`:
`h * N ≤ 16 * ∑ r ∈ [r_i, r_{i+1}), stateLen r`. -/
private theorem direct_step_cmc_ge_prom {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {s : ReparamSample N w} (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s))
    (hbc : ¬ BadCompress A hN idx h s) {i : Fin N}
    (hgood : StepGood A hN idx s i)
    (hcase : N < 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) 1).card ∨
      N < 16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc)) :
    let H := reparamOracle hN idx s
    h * N ≤ 16 * ∑ r ∈ Finset.Ico (firstMixRound A hN idx H i.castSucc)
        (firstMixRound A hN idx H i.succ),
      if hr : r ≤ A.rounds then A.stateLen ⟨r, by omega⟩ else 0 := by
  classical
  intro H
  let I := Finset.Ico (firstMixRound A hN idx H i.castSucc) (firstMixRound A hN idx H i.succ)
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then A.stateLen ⟨r, by omega⟩ else 0
  change h * N ≤ 16 * ∑ r ∈ I, stAt r
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  let H_base := prefixBaseOracle hN idx s i
  obtain ⟨hr_eq, hsolv⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
  have hri_lt : firstMixRound A hN idx H i.castSucc < A.rounds := (hspec.1 i.castSucc).1
  have hrn_lt : firstMixRound A hN idx H i.succ < A.rounds := (hspec.1 i.succ).1
  by_cases hhigh : N < 2 * (FastAt A hN idx H_base i (firstMixRound A hN idx H i.castSucc) 1).card
  · let r0 : Fin (A.rounds + 1) := ⟨firstMixRound A hN idx H i.castSucc, by omega⟩
    have hst_ge : h ≤ A.stateLen r0 := stateLen_ge_of_near_mixRound hN idx A hsg i.castSucc
      hri_lt r0 le_rfl (by dsimp only [r0, H]; omega)
    have hfast_lt :
        (FastAt A hN idx H_base i r0.val 1).card < (A.stateLen r0 / h + 1) * 2 + 1 := by
      by_contra hge
      obtain ⟨S, hSsub, hScard, hSsep⟩ :=
        exists_separated_subset (FastAt A hN idx H_base i r0.val 1) 1 (A.stateLen r0 / h + 1)
          (not_lt.mp hge)
      have hmin1 : min 1 (A.rounds - r0.val) = 1 := by
        dsimp only [r0]
        omega
      refine hbc ⟨i, r0, Or.inl ⟨?_, ?_, S, hScard, hSsep, by rwa [hmin1]⟩⟩
      · intro j hj
        exact not_mem_before_firstMixRound A hN idx H_base i.castSucc (by
          dsimp only [r0, H_base, H] at hj ⊢
          omega)
      · refine ⟨⟨r0.val, hri_lt⟩, le_rfl, by dsimp only [r0]; omega, ?_⟩
        have hr0_eq : r0.val = firstMixRound A hN idx H_base i.castSucc := hr_eq.symm
        simpa [hr0_eq] using mem_firstMixRound_of_lt A hN idx H_base i.castSucc (by
          dsimp only [H_base, H] at *
          omega)
    have hdiv_ge : 1 ≤ A.stateLen r0 / h := Nat.div_pos hst_ge (by omega)
    have hmul_le : (A.stateLen r0 / h) * h ≤ A.stateLen r0 := Nat.div_mul_le_self _ _
    have hsing : A.stateLen r0 ≤ ∑ r ∈ I, stAt r := by
      simpa [stAt, show r0.val ≤ A.rounds by omega] using
        Finset.single_le_sum (f := stAt) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨le_rfl, hspec.2 i⟩ : r0.val ∈ I)
    have hN_le : N ≤ 8 * (A.stateLen r0 / h) := by
      dsimp only [r0] at hfast_lt hdiv_ge ⊢
      omega
    nlinarith
  · have hlarge : N < 16 * 2 ^ promDyadicScale A hN idx H_base i
        (firstMixRound A hN idx H i.castSucc) := hcase.resolve_left hhigh
    have hnot_solv : ¬ SolvableWithin A hN idx H_base i (firstMixRound A hN idx H i.castSucc)
        (2 ^ promDyadicScale A hN idx H_base i (firstMixRound A hN idx H i.castSucc))
        (s.mixOut i.castSucc) := by
      simp only [StepGood, hr_eq] at hgood
      exact (hgood.resolve_left (ne_of_lt hri_lt)).resolve_left hhigh
    have hdelay : 2 ^ promDyadicScale A hN idx H_base i (firstMixRound A hN idx H i.castSucc) ≤
        firstMixRound A hN idx H i.succ - firstMixRound A hN idx H i.castSucc := by
      by_contra hlt
      exact hnot_solv (hsolv _ (by
        dsimp only [H] at hlt ⊢
        omega))
    let L := min (firstMixRound A hN idx H i.succ - firstMixRound A hN idx H i.castSucc) N
    let Tail := Finset.Ico (firstMixRound A hN idx H i.succ - L) (firstMixRound A hN idx H i.succ)
    have hTail_sub : Tail ⊆ I := fun r hr => by
      rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
      exact Finset.mem_Ico.mpr ⟨by
        dsimp only [L] at h1
        omega, h2⟩
    have hTail_sum : h * L ≤ ∑ r ∈ Tail, stAt r := by
      calc h * L = ∑ _ ∈ Tail, h := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
            congr 1
            dsimp only [L]
            omega
        _ ≤ ∑ r ∈ Tail, stAt r := Finset.sum_le_sum fun r hr => by
            rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
            have hleA : r ≤ A.rounds := by omega
            simp only [stAt, hleA, ↓reduceDIte]
            exact stateLen_ge_of_near_mixRound hN idx A hsg i.succ hrn_lt ⟨r, by omega⟩
              (le_of_lt h2) (by
                simp only [Fin.val_succ, H, L] at h1 h2 ⊢
                omega)
    have hNL : N ≤ 16 * L := by
      rcases min_cases (firstMixRound A hN idx H i.succ - firstMixRound A hN idx H i.castSucc) N
        with ⟨hL, _⟩ | ⟨hL, _⟩ <;> omega
    have hsum_le : ∑ r ∈ Tail, stAt r ≤ ∑ r ∈ I, stAt r :=
      Finset.sum_le_sum_of_subset hTail_sub
    nlinarith

/-- Direct-interval CMC bound for high-fast or large-scale good steps (`Gdir`) in the `pROM`:
`h * N * Gdir.card ≤ 16 * A.cumulativeState`. -/
private theorem cmc_ge_direct_goodSteps_prom {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {s : ReparamSample N w} (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s))
    (hbc : ¬ BadCompress A hN idx h s) :
    open Classical in
    let H := reparamOracle hN idx s
    let Gdir := Finset.univ.filter fun i : Fin N =>
      StepGood A hN idx s i ∧
        (N < 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
            (firstMixRound A hN idx H i.castSucc) 1).card ∨
          N < 16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
            (firstMixRound A hN idx H i.castSucc))
    h * N * Gdir.card ≤ 16 * A.cumulativeState := by
  classical
  intro H Gdir
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  let I (i : Fin N) :=
    Finset.Ico (firstMixRound A hN idx H i.castSucc) (firstMixRound A hN idx H i.succ)
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then A.stateLen ⟨r, by omega⟩ else 0
  have hstep_bound : ∀ i ∈ Gdir, h * N ≤ 16 * ∑ r ∈ I i, stAt r := fun i hi => by
    obtain ⟨hgood, hcase⟩ := (Finset.mem_filter.mp hi).2
    exact direct_step_cmc_ge_prom hN idx A hh hsuc hsg hbc hgood hcase
  have hdisj : Set.PairwiseDisjoint (Gdir : Set (Fin N)) I := fun a _ b _ hne => by
    change Disjoint (I a) (I b)
    rw [Finset.disjoint_left]
    intro r hra hrb
    rcases Finset.mem_Ico.mp hra with ⟨ha1, ha2⟩
    rcases Finset.mem_Ico.mp hrb with ⟨hb1, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show a.succ ≤ b.castSucc from Fin.le_iff_val_le_val.mpr hlt)
      dsimp only [H] at ha1 ha2 hb1 hb2
      omega
    · have := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show b.succ ≤ a.castSucc from Fin.le_iff_val_le_val.mpr hgt)
      dsimp only [H] at ha1 ha2 hb1 hb2
      omega
  have hsub : Gdir.biUnion I ⊆ Finset.Icc 1 A.rounds := fun r hr => by
    rcases Finset.mem_biUnion.mp hr with ⟨i, -, hri⟩
    rcases Finset.mem_Ico.mp hri with ⟨h1, h2⟩
    have := hspec.1 i.castSucc
    have := hspec.1 i.succ
    dsimp only [H] at h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc h * N * Gdir.card
      = ∑ _ ∈ Gdir, h * N := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Gdir, 16 * ∑ r ∈ I i, stAt r := Finset.sum_le_sum hstep_bound
    _ = 16 * ∑ i ∈ Gdir, ∑ r ∈ I i, stAt r := (Finset.mul_sum _ _ _).symm
    _ = 16 * ∑ r ∈ Gdir.biUnion I, stAt r := by rw [Finset.sum_biUnion hdisj]
    _ ≤ 16 * ∑ r ∈ Finset.Icc 1 A.rounds, stAt r :=
          Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset hsub)
    _ = 16 * A.cumulativeState := by rw [ROMixParallelROAdversary.cumulativeState_eq_sum_Icc]

/-- Per-round state-size lower bound inside the backward window `(r_i - 2 ^ k_i, r_i]` of a
small-scale mixing step: `h * N < 32 * A.stateLen rFin * 2 ^ k_i`. -/
private theorem backward_window_stateLen_gt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h) {s : ReparamSample N w}
    (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s))
    (hbc : ¬ BadCompress A hN idx h s) {i : Fin N}
    (hlow : 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
      (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) 1).card ≤ N)
    (hsmall : 16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
      (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) ≤ N)
    {r : ℕ} (hr_le : r ≤ A.rounds)
    (hri1 : firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc -
      2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) < r)
    (hri2 : r ≤ firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) :
    h * N < 32 * A.stateLen ⟨r, by omega⟩ *
      2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) := by
  classical
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  obtain ⟨hr_eq, _⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
  let H_base := prefixBaseOracle hN idx s i
  set r0 := firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc
  set ki := promDyadicScale A hN idx H_base i r0
  have hki_lt : ki < N := by
    by_contra hge
    have : N < 2 ^ N := Nat.lt_two_pow_self
    have : 2 ^ N ≤ 2 ^ ki := Nat.pow_le_pow_right (by decide) (not_lt.mp hge)
    omega
  have hfast_big : N < 2 * (FastAt A hN idx H_base i r0 (2 ^ (ki + 1))).card :=
    (promDyadicScale_spec A hN idx H_base i r0 hlow).2.2 hki_lt
  let rFin : Fin (A.rounds + 1) := ⟨r, by omega⟩
  set Δ := 3 * 2 ^ ki
  set Δ' := min Δ (A.rounds - r)
  have hfast_sub : FastAt A hN idx H_base i r0 (2 ^ (ki + 1)) ⊆
      FastAt A hN idx H_base i r Δ' := by
    have h1 := fastAt_subset_of_window_le A hN idx H_base i (r₁ := r0) (Δ₁ := 2 ^ (ki + 1))
      (r₂ := r) (Δ₂ := Δ) hri2 (by
        rw [pow_succ]
        omega)
    refine h1.trans fun v hv => ?_
    simp only [FastAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine hv.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card fun y hy => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨j, hj1, hj2, hmem⟩ := hy.2
    exact ⟨hy.1, ⟨j, hj1, by omega, hmem⟩⟩
  have hcard_lt : (FastAt A hN idx H_base i r Δ').card <
      (A.stateLen rFin / h + 1) * (Δ + 1) + Δ := by
    by_contra hge
    obtain ⟨S, hSsub, hScard, hSsep⟩ := exists_separated_subset
      (FastAt A hN idx H_base i r Δ') Δ (A.stateLen rFin / h + 1) (not_lt.mp hge)
    apply hbc
    refine ⟨i, rFin, Or.inr ⟨⟨ki, hki_lt⟩, ?_, ?_, S, hScard, hSsep, hSsub⟩⟩
    · intro j hj
      exact not_mem_before_firstMixRound A hN idx H_base i.castSucc (by
        dsimp only [rFin, H_base] at hj ⊢
        omega)
    · refine ⟨⟨r0, (hspec.1 i.castSucc).1⟩, hri2, ?_, ?_⟩
      · dsimp only [rFin]
        have := (hspec.1 i.castSucc).1
        omega
      · have hr0_eq : r0 = firstMixRound A hN idx H_base i.castSucc := hr_eq.symm
        simpa [hr0_eq] using mem_firstMixRound_of_lt A hN idx H_base i.castSucc (by
          have := (hspec.1 i.castSucc).1
          dsimp only [H_base]
          omega)
  have hcard_big : N < 2 * (FastAt A hN idx H_base i r Δ').card :=
    lt_of_lt_of_le hfast_big (Nat.mul_le_mul_left 2 (Finset.card_le_card hfast_sub))
  set m := A.stateLen rFin / h
  have hpow_pos : 1 ≤ 2 ^ ki := Nat.one_le_two_pow
  have hΔ_eq : Δ = 3 * 2 ^ ki := rfl
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', hΔ_eq] at hcard_lt
    nlinarith
  have hN_lt : N < 32 * m * 2 ^ ki := by
    have hstep1 : (m + 1) * (Δ + 1) + Δ ≤ 16 * m * 2 ^ ki := by
      rw [hΔ_eq]
      nlinarith
    linarith
  have hmul : m * h ≤ A.stateLen rFin := Nat.div_mul_le_self _ _
  nlinarith

/-- Backward-window CMC bound for small-scale good steps (`Gbw`) in the `pROM` via
`geometric_doubling_sum_le`: `h * N * Gbw.card ≤ 64 * A.cumulativeState`. -/
private theorem cmc_ge_backward_goodSteps_prom {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {s : ReparamSample N w} (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s))
    (hbc : ¬ BadCompress A hN idx h s) :
    open Classical in
    let H := reparamOracle hN idx s
    let Gbw := Finset.univ.filter fun i : Fin N =>
      StepGood A hN idx s i ∧
        2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
            (firstMixRound A hN idx H i.castSucc) 1).card ≤ N ∧
        16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
            (firstMixRound A hN idx H i.castSucc) ≤ N
    h * N * Gbw.card ≤ 64 * A.cumulativeState := by
  classical
  intro H Gbw
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  let k (i : Fin N) :=
    promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i (firstMixRound A hN idx H i.castSucc)
  let W (i : Fin N) :=
    Finset.Ioc (firstMixRound A hN idx H i.castSucc - 2 ^ k i) (firstMixRound A hN idx H i.castSucc)
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then A.stateLen ⟨r, by omega⟩ else 0
  have hW_sub : ∀ i ∈ Gbw, W i ⊆ Finset.Icc 1 A.rounds := fun i hi r hr => by
    have hsmall := (Finset.mem_filter.mp hi).2.2.2
    have hri := hspec.1 i.castSucc
    rcases Finset.mem_Ioc.mp hr with ⟨h1, h2⟩
    dsimp only [k, H] at h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hround : ∀ r ∈ Finset.Icc 1 A.rounds,
      ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) ≤
        2 * (stAt r : ℝ) := fun r hr => by
    have hr_le : r ≤ A.rounds := (Finset.mem_Icc.mp hr).2
    refine geometric_doubling_sum_le (Gbw.filter fun i => r ∈ W i) k
      (by norm_num) (Nat.cast_nonneg _) ?_ ?_
    · intro i hi j hj hij
      obtain ⟨hi1, hri⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hrj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hgood, hlow, _⟩ := (Finset.mem_filter.mp hi1).2
      obtain ⟨hr_eq, hsolv⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
      have hri_lt : firstMixRound A hN idx H i.castSucc < A.rounds := (hspec.1 i.castSucc).1
      have hnot_solv : ¬ SolvableWithin A hN idx (prefixBaseOracle hN idx s i) i
          (firstMixRound A hN idx H i.castSucc) (2 ^ k i) (s.mixOut i.castSucc) := by
        dsimp only [StepGood] at hgood
        rw [hr_eq] at hgood
        exact (hgood.resolve_left (ne_of_lt hri_lt)).resolve_left (not_lt.mpr hlow)
      have hdelay : 2 ^ k i ≤
          firstMixRound A hN idx H i.succ - firstMixRound A hN idx H i.castSucc := by
        by_contra hlt
        exact hnot_solv (hsolv _ (by
          dsimp only [k, H] at hlt ⊢
          omega))
      have hmono := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show i.succ ≤ j.castSucc from Fin.le_iff_val_le_val.mpr hij)
      have hpow_lt : 2 ^ k i < 2 ^ k j := by
        simp only [W, k, H, Finset.mem_Ioc] at hri hrj hdelay ⊢
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    · intro i hi
      obtain ⟨hi1, hri⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hlow, hsmall⟩ := (Finset.mem_filter.mp hi1).2
      obtain ⟨hri1, hri2⟩ := Finset.mem_Ioc.mp hri
      have hnat := backward_window_stateLen_gt hN idx A hh hsuc hsg hbc hlow hsmall hr_le hri1 hri2
      have hst_eq : stAt r = A.stateLen ⟨r, by omega⟩ := by simp [stAt, hr_le]
      rw [div_le_iff₀ (by positivity), hst_eq]
      have hreal : ((h * N : ℕ) : ℝ) < 32 * (A.stateLen ⟨r, by omega⟩ : ℝ) * (2 : ℝ) ^ (k i) := by
        exact_mod_cast hnat
      linarith
  have hreal_bound : ((h * N : ℕ) : ℝ) * (Gbw.card : ℝ) ≤ 64 * (A.cumulativeState : ℝ) := by
    have hsum1 : ∑ r ∈ Finset.Icc 1 A.rounds,
        ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) ≤
        2 * (A.cumulativeState : ℝ) := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 A.rounds, 2 * (stAt r : ℝ) := Finset.sum_le_sum hround
        _ = 2 * ∑ r ∈ Finset.Icc 1 A.rounds, (stAt r : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (A.cumulativeState : ℝ) := by
            rw [ROMixParallelROAdversary.cumulativeState_eq_sum_Icc, Nat.cast_sum]
    have hswap : ∑ r ∈ Finset.Icc 1 A.rounds,
        ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) =
        ∑ _ ∈ Gbw, ((h * N : ℕ) : ℝ) / 32 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      have hfilt' : (Finset.Icc 1 A.rounds).filter (fun r => r ∈ W i) = W i := by
        ext r
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hr => hW_sub i hi hr
      have hcardW : (W i).card = 2 ^ k i := by
        have hsmall := (Finset.mem_filter.mp hi).2.2.2
        have hri := hspec.1 i.castSucc
        rw [Nat.card_Ioc]
        dsimp only [k, H] at hsmall ⊢
        omega
      rw [hfilt', Finset.sum_const, nsmul_eq_mul, hcardW, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hswap, Finset.sum_const, nsmul_eq_mul] at hsum1
    linarith
  exact_mod_cast hreal_bound

/-- **Tight `Ω(N² w)` Parallel-ROM Cumulative Memory-Hardness Lower Bound for `ROMix`**
(Alwen–Chen–Pietrzak–Reyzin–Tessaro, EUROCRYPT 2017):
for the domain-separated `ROMixOracle` (with random initial table seed `V[0] = H.fill (0, ![])`),
every deterministic `pROM` adversary `A` with fixed round count and fixed non-adaptive per-round
state schedule `A.stateBits` making at most `q` total queries with cumulative state
`640 * A.cumulativeState < h * N²` succeeds in `romixEvalGame` with probability at most
`(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`. -/
theorem romix_prom_evalGame_prob_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w)
    (hcmc : 640 * A.cumulativeState < h * N ^ 2) :
    Pr[romixEvalGame hN idx A] ≤
      (9 / 10 : ℝ) ^ N +
        ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  have hh : 1 ≤ h := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hcmc
  rw [romixEvalGame_prob_eq, ← prob_reparamOracle_eq hN idx (A.succeeds hN idx)]
  let GoodS := Finset.univ.filter fun s : ReparamSample N w =>
    A.succeeds hN idx (reparamOracle hN idx s)
  let LowG := Finset.univ.filter fun s : ReparamSample N w =>
    8 * (Finset.univ.filter (StepGood A hN idx s)).card < N
  let BadSG := Finset.univ.filter fun s : ReparamSample N w =>
    BadSingleGuess A hN idx h (reparamOracle hN idx s)
  let BadC := Finset.univ.filter (BadCompress A hN idx h)
  have hcover : GoodS ⊆ LowG ∪ BadSG ∪ BadC := by
    intro s hs
    by_cases hsg : BadSingleGuess A hN idx h (reparamOracle hN idx s)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsg⟩))
    · by_cases hbc : BadCompress A hN idx h s
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        have hsuc : A.succeeds hN idx (reparamOracle hN idx s) := (Finset.mem_filter.mp hs).2
        have hdir := cmc_ge_direct_goodSteps_prom hN idx A hh hsuc hsg hbc
        have hbw := cmc_ge_backward_goodSteps_prom hN idx A hh hsuc hsg hbc
        let H := reparamOracle hN idx s
        let G := Finset.univ.filter (StepGood A hN idx s)
        let Gdir := Finset.univ.filter fun i : Fin N =>
          StepGood A hN idx s i ∧
            (N < 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
                (firstMixRound A hN idx H i.castSucc) 1).card ∨
              N < 16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
                (firstMixRound A hN idx H i.castSucc))
        let Gbw := Finset.univ.filter fun i : Fin N =>
          StepGood A hN idx s i ∧
            2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
                (firstMixRound A hN idx H i.castSucc) 1).card ≤ N ∧
            16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
                (firstMixRound A hN idx H i.castSucc) ≤ N
        have hGsub : G ⊆ Gdir ∪ Gbw := fun i hi => by
          have hg := (Finset.mem_filter.mp hi).2
          by_cases h1 : N < 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
              (firstMixRound A hN idx H i.castSucc) 1).card
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, Or.inl h1⟩)
          · by_cases h2 : N < 16 * 2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
                (firstMixRound A hN idx H i.castSucc)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, Or.inr h2⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, not_lt.mp h1, not_lt.mp h2⟩)
        have hGcard : G.card ≤ Gdir.card + Gbw.card :=
          (Finset.card_le_card hGsub).trans (Finset.card_union_le _ _)
        change h * N * Gdir.card ≤ 16 * A.cumulativeState at hdir
        change h * N * Gbw.card ≤ 64 * A.cumulativeState at hbw
        have h80 : h * N * G.card ≤ 80 * A.cumulativeState := by nlinarith
        have hmul_lt : 8 * G.card * (h * N) < N * (h * N) := by nlinarith [sq N]
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hcard_le : GoodS.card ≤ LowG.card + BadSG.card + BadC.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hSpos : (0 : ℝ) < (Fintype.card (ReparamSample N w) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h1 := prob_lowGoodSteps_prom_le hN hidx A
  have h2 : (BadSG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) ≤
      ((A.rounds + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r_sec := by
    rw [prob_reparamOracle_eq hN idx (BadSingleGuess A hN idx h)]
    exact prob_badSingleGuess_le hN idx A hq hb hw
  have h3 := prob_badCompress_le hN hidx A hh hq hb hw
  have hsplit : (GoodS.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) ≤
      (LowG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) +
      (BadSG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) +
      (BadC.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) := by
    rw [← add_div, ← add_div]
    gcongr
    exact_mod_cast hcard_le
  have hrhs : ((A.rounds + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r_sec +
      ((A.rounds + 1 : ℕ) * N * (N + 1) * q : ℝ) / (2 : ℝ) ^ r_sec =
      ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
    rw [← add_div]; congr 1; push_cast; ring
  linarith

end DeterministicCMC

/-! ## Randomized `pROM` adversaries and expected cumulative memory complexity -/

section RandomizedPROM

/-- A randomized `pROM` adversary for `ROMix` over a finite uniform random-coin space `Ω`: each
coin realization `ω : Ω` fixes a deterministic `ROMixParallelROAdversary N w`. -/
structure RandomizedROMixParallelROAdversary (N w : ℕ) (Ω : Type) [Fintype Ω] [Nonempty Ω] where
  /-- Deterministic `pROM` adversary executed on coin tape `ω`. -/
  adv : Ω → ROMixParallelROAdversary N w

/-- Expected cumulative state (in bits) of a randomized `pROM` adversary over uniform coins `Ω`. -/
@[expose] noncomputable def RandomizedROMixParallelROAdversary.expectedCumulativeState {N w : ℕ}
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (R : RandomizedROMixParallelROAdversary N w Ω) : ℝ :=
  (∑ ω : Ω, ((R.adv ω).cumulativeState : ℝ)) / (Fintype.card Ω : ℝ)

/-- Randomized `ROMix` evaluation game: sample coins `ω` uniformly from `Ω` and run
`romixEvalGame hN idx (R.adv ω)`. -/
noncomputable def randomizedRomixEvalGame {N w : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (R : RandomizedROMixParallelROAdversary N w Ω) : Game := do
  let ω ← PMF.uniformOfFintype Ω
  romixEvalGame hN idx (R.adv ω)

/-- Success probability of `randomizedRomixEvalGame` equals the uniform average of per-coin
deterministic success probabilities. -/
theorem randomizedRomixEvalGame_prob_eq {N w : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (R : RandomizedROMixParallelROAdversary N w Ω) :
    Pr[randomizedRomixEvalGame hN idx R] =
      (∑ ω : Ω, Pr[romixEvalGame hN idx (R.adv ω)]) / (Fintype.card Ω : ℝ) :=
  Cslib.Probability.PMF.uniformOfFintype_bind_apply_toReal
    (fun ω => romixEvalGame hN idx (R.adv ω)) true

/-- **Randomized `pROM` Tail Bound for `ROMix`**: averaging `romix_prom_evalGame_prob_le` over
uniform coins `Ω` for the domain-separated `ROMixOracle` (with random seed `V[0] = H.fill (0, ![])`)
and coin-fixed adversaries `R.adv ω` having fixed non-adaptive `stateBits` schedules and uniform
per-coin bounds `R_max` on rounds and `q` on total queries. -/
theorem randomized_romix_prom_evalGame_prob_le {N w : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hN : 1 ≤ N) {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (R : RandomizedROMixParallelROAdversary N w Ω) {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w)
    (hcmc : ∀ ω : Ω, 640 * (R.adv ω).cumulativeState < h * N ^ 2) :
    Pr[randomizedRomixEvalGame hN idx R] ≤
      (9 / 10 : ℝ) ^ N +
        ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  rw [randomizedRomixEvalGame_prob_eq,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ ω : Ω, Pr[romixEvalGame hN idx (R.adv ω)]
      ≤ ∑ _ : Ω, ((9 / 10 : ℝ) ^ N +
          ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have hω := romix_prom_evalGame_prob_le hN hidx (R.adv ω) (hq ω) hb hw (hcmc ω)
        have hr : (((R.adv ω).rounds + 1 : ℕ) : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (hrounds ω) 1
        have hstep : (((R.adv ω).rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤
            ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
          gcongr
        linarith
    _ = ((9 / 10 : ℝ) ^ N +
          ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec) *
          (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Expected Cumulative Memory Complexity Lower Bound (`Ω(ε · h · N²)`)**: for the
domain-separated `ROMixOracle` (with random seed `V[0] = H.fill (0, ![])`), any randomized `pROM`
adversary over uniform coins `Ω` whose coin-fixed realizations `R.adv ω` have fixed non-adaptive
`stateBits` schedules and uniform per-coin round/query bounds `(R_max, q)` and which solves `ROMix`
with probability at least `ε` (where the error budget is at most `ε / 2`) incurs expected cumulative
state at least `ε * h * N² / 1280`. -/
theorem randomized_romix_prom_expected_cmc_ge {N w : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hN : 1 ≤ N) {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (R : RandomizedROMixParallelROAdversary N w Ω) {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w)
    {ε : ℝ}
    (herr : (9 / 10 : ℝ) ^ N +
      ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤ ε / 2)
    (hwin : ε ≤ Pr[randomizedRomixEvalGame hN idx R]) :
    ε * (h : ℝ) * (N : ℝ) ^ 2 / 1280 ≤ R.expectedCumulativeState := by
  classical
  have hε : 0 ≤ ε := by
    have hpos : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ N +
        ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by positivity
    linarith
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let High := Finset.univ.filter fun ω : Ω => h * N ^ 2 ≤ 640 * (R.adv ω).cumulativeState
  let Low := Finset.univ.filter fun ω : Ω => ¬ h * N ^ 2 ≤ 640 * (R.adv ω).cumulativeState
  have hsum_win : ε * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, Pr[romixEvalGame hN idx (R.adv ω)] := by
    rwa [randomizedRomixEvalGame_prob_eq, le_div_iff₀ hΩ_pos] at hwin
  have hsplit : ∑ ω : Ω, Pr[romixEvalGame hN idx (R.adv ω)] =
      ∑ ω ∈ High, Pr[romixEvalGame hN idx (R.adv ω)] +
      ∑ ω ∈ Low, Pr[romixEvalGame hN idx (R.adv ω)] :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hHigh_le : ∑ ω ∈ High, Pr[romixEvalGame hN idx (R.adv ω)] ≤ (High.card : ℝ) := by
    calc _ ≤ ∑ _ ∈ High, (1 : ℝ) := Finset.sum_le_sum fun ω _ => by
            change (romixEvalGame hN idx (R.adv ω) true).toReal ≤ 1
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
      _ = (High.card : ℝ) := by simp
  have hLow_le :
      ∑ ω ∈ Low, Pr[romixEvalGame hN idx (R.adv ω)] ≤ (Fintype.card Ω : ℝ) * (ε / 2) := by
    calc _ ≤ ∑ _ ∈ Low, (ε / 2) := Finset.sum_le_sum fun ω hω => by
            have hlt : 640 * (R.adv ω).cumulativeState < h * N ^ 2 :=
              not_le.mp (Finset.mem_filter.mp hω).2
            have hωb := romix_prom_evalGame_prob_le hN hidx (R.adv ω) (hq ω) hb hw hlt
            have hr : (((R.adv ω).rounds + 1 : ℕ) : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right (hrounds ω) 1
            have hstep :
                (((R.adv ω).rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤
                  ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by gcongr
            linarith
      _ = (Low.card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Ω : ℝ) * (ε / 2) := by
            have hle : (Low.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
              exact_mod_cast (Finset.card_le_univ Low)
            gcongr
  have hHigh_ge : (ε / 2) * (Fintype.card Ω : ℝ) ≤ (High.card : ℝ) := by linarith
  have hcmc_sum : (High.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2) ≤
      640 * ∑ ω : Ω, ((R.adv ω).cumulativeState : ℝ) := by
    calc (High.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2)
        = ∑ _ ∈ High, ((h : ℝ) * (N : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ High, 640 * ((R.adv ω).cumulativeState : ℝ) := Finset.sum_le_sum fun ω hω => by
            exact_mod_cast (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, 640 * ((R.adv ω).cumulativeState : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ High)
              fun _ _ _ => by positivity
      _ = 640 * ∑ ω : Ω, ((R.adv ω).cumulativeState : ℝ) := (Finset.mul_sum _ _ _).symm
  have hprod_ge : ((ε / 2) * (Fintype.card Ω : ℝ)) * ((h : ℝ) * (N : ℝ) ^ 2) ≤
      (High.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hHigh_ge (by positivity)
  rw [RandomizedROMixParallelROAdversary.expectedCumulativeState, le_div_iff₀ hΩ_pos]
  linarith

end RandomizedPROM

end Cslib.Crypto.Protocols.Scrypt
