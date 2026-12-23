/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model
import CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Compression
import CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.FinsetCard

/-!
# Domain-Separated Parallel-ROM Cumulative Memory-Hardness Step for `ROMix`

This module combines the single-vertex guessing and lockstep multi-copy compression bounds from
`CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Compression` with the causal prefix martingale
and geometric-doubling overlap arguments from `CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC`
to prove an `Ω(N² w)` cumulative memory-hardness lower-bound step for the domain-separated
`ROMixOracle` model (after [AlwenChenPietrzakReyzinTessaro2017], EUROCRYPT 2017; background
provenance, internal locators not verified). These theorems fall short of the untagged
single-random-oracle result for RFC 7914 `scryptROMix` / `scrypt`:

* Every deterministic `pROM` adversary `A` (with oracle-adaptive variable-length `List Bool`
  states and finite round horizon `A.rounds`) making at most `q` total oracle queries succeeds on
  an oracle `H` while satisfying `640 * A.cumulativeStateOn H < h * N²` with probability at most
  `(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`
  (`romix_prom_lowCMC_prob_le`). In particular, if `640 * A.cumulativeStateOn H < h * N²` holds for
  every `H`, then `Pr[romixEvalGame hN idx A]` satisfies the same upper bound
  (`romix_prom_evalGame_prob_le`), matching the honest `O(N² w)` upper bound
  (`honestROMixPROMAdversary_cumulativeStateOn_le`) up to constants.
* Every randomized `pROM` adversary `R` over a finite coin space `Ω` with uniform per-coin round
  horizon `R_max` and query bound `q` inherits both the worst-case tail bound
  (`randomized_romix_prom_evalGame_prob_le`) and an `Ω(ε · h · N²)` lower bound on its joint
  expected cumulative state `R.expectedCumulativeState` over uniform `(ω, H) : Ω × ROMixOracle N w`
  whenever its success probability is at least `ε` (`randomized_romix_prom_expected_cmc_ge`).

## Model boundaries

The theorems proved here hold in the idealized `ROMixParallelROAdversary` / `ROMixOracle` model
defined in `CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO.Model`, and fall short of an untagged
single-random-oracle bound for concrete `scryptROMix` / `scrypt`:

1. **Domain-separated `ROMixOracle` (`2 * N + 1` independent slices) with random initial seed:**
   `ROMixOracle` separates fill-phase queries (`fillChainDAG N`, keyed per vertex `v : Fin N` with
   `1` nullary random initial seed `V[0] = H.fill (0, ![])` and `N - 1` unary fill oracles) and
   mix-phase queries (`Fin (N + 1) × BitString w`, `N + 1` step-tagged unary mix oracles), rather
   than a single untagged random oracle shared across all `scryptBlockMix` calls on an
   adversary-chosen input `B` (and without modeling `Salsa20/8`, `PBKDF2-HMAC-SHA256`, or `p`).
2. **Oracle-adaptive state lengths under a finite round horizon:** each `ROMixParallelROAdversary`
   retains variable-length `List Bool` states whose per-round bit-lengths
   `(A.stateAt H i.succ).length` depend adaptively on prior oracle answers (and
   `expectedCumulativeState` averages `cumulativeStateOn` jointly over uniform
   `Ω × ROMixOracle N w`), while executing over a finite per-coin round horizon `rounds ≤ R_max`
   and total query cap `q` where `output` reads the round-`rounds` state.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.RandomizedROMixParallelROAdversary`
* `Cslib.Crypto.Protocols.Scrypt.RandomizedROMixParallelROAdversary.expectedCumulativeState`
* `Cslib.Crypto.Protocols.Scrypt.randomizedRomixEvalGame`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.randomizedRomixEvalGame_prob_eq`
* `Cslib.Crypto.Protocols.Scrypt.romix_prom_lowCMC_prob_le`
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
  if h : ∃ r : ℕ, ∃ hr : r < A.rounds,
      Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H ⟨r, hr⟩ then
    Nat.find h
  else A.rounds

/-- `firstMixRound` is always bounded above by `A.rounds`. -/
private theorem firstMixRound_le {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1)) :
    firstMixRound A hN idx H t ≤ A.rounds := by
  classical
  dsimp only [firstMixRound]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

/-- `A` never submits `romixMixQuery hN idx H t` strictly before `firstMixRound A hN idx H t`. -/
private theorem not_mem_before_firstMixRound {N w : ℕ} (A : ROMixParallelROAdversary N w)
    (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    {j : Fin A.rounds} (hj : j.val < firstMixRound A hN idx H t) :
    Sum.inr (romixMixQuery hN idx H t) ∉ A.queryBatch H j := by
  classical
  dsimp only [firstMixRound] at hj
  split_ifs at hj with h
  · exact fun hmem => Nat.find_min h hj ⟨j.isLt, hmem⟩
  · exact fun hmem => h ⟨j.val, j.isLt, hmem⟩

/-- Whenever `firstMixRound A hN idx H t < A.rounds`, the query is submitted at that round. -/
private theorem mem_firstMixRound_of_lt {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    (hlt : firstMixRound A hN idx H t < A.rounds) :
    Sum.inr (romixMixQuery hN idx H t) ∈
      A.queryBatch H ⟨firstMixRound A hN idx H t, hlt⟩ := by
  classical
  dsimp only [firstMixRound] at hlt ⊢
  split_ifs with h
  · exact (Nat.find_spec h).2
  · simp [h] at hlt

/-- Submitting `romixMixQuery hN idx H t` in round `j` implies `firstMixRound ≤ j.val`. -/
private theorem firstMixRound_le_of_mem {N w : ℕ} (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1))
    {j : Fin A.rounds} (hmem : Sum.inr (romixMixQuery hN idx H t) ∈ A.queryBatch H j) :
    firstMixRound A hN idx H t ≤ j.val :=
  le_of_not_gt fun hlt => not_mem_before_firstMixRound A hN idx H t hlt hmem

/-- State-floor bound near any mixing spine query: if `r ≤ firstMixRound ... t` and
`firstMixRound ... t - r < N + t.val`, then `¬ BadSingleGuess` forces
`h ≤ (A.stateAt H r).length`. -/
private theorem stateLen_ge_of_near_mixRound {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) {h : ℕ} {H : ROMixOracle N w}
    (hsg : ¬ BadSingleGuess A hN idx h H) (t : Fin (N + 1))
    (hlt : firstMixRound A hN idx H t < A.rounds) (r : Fin (A.rounds + 1))
    (hle : r.val ≤ firstMixRound A hN idx H t)
    (hnear : firstMixRound A hN idx H t - r.val < N + t.val) :
    h ≤ (A.stateAt H r).length := by
  by_contra hst
  have heq : (ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩ = .mix t := by
    simp [ChainNode.equivFin, show ¬ (N + t.val < N) by omega]
  have hmem : chainNodeQuery hN idx H ((ChainNode.equivFin N).symm ⟨N + t.val, by omega⟩) ∈
      A.queryBatch H ⟨firstMixRound A hN idx H t, hlt⟩ := by
    rw [heq]
    exact mem_firstMixRound_of_lt A hN idx H t hlt
  obtain ⟨u, hu⟩ := exists_singleGuess_of_short_delay hN idx A H r (N + t.val) (by omega)
    ⟨firstMixRound A hN idx H t, hlt⟩ hle hnear hmem
  exact hsg ⟨r, by omega, u, hu⟩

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
  have hst0 : (A.stateAt H 0).length < h := by simp; omega
  have hstep : ∀ i : Fin N, firstMixRound A hN idx H i.succ < A.rounds →
      firstMixRound A hN idx H i.castSucc < firstMixRound A hN idx H i.succ := fun i hi => by
    by_contra hge
    apply hsg
    refine ⟨0, hst0, .mix i.castSucc, ?_⟩
    simp only [SingleGuess, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.val_zero, Nat.zero_le,
      true_and]
    refine ⟨⟨firstMixRound A hN idx H i.succ, hi⟩, ?_, fun j' _ hj' =>
      not_mem_before_firstMixRound A hN idx H i.castSucc (by grind)⟩
    have heq : (⟨i.val + 1, by omega⟩ : Fin (N + 1)) = i.succ := Fin.ext rfl
    rw [heq]
    exact mem_firstMixRound_of_lt A hN idx H i.succ hi
  have hlast : firstMixRound A hN idx H (Fin.last N) < A.rounds := by
    by_contra hge
    have hle := firstMixRound_le A hN idx H (Fin.last N)
    apply hsg
    refine ⟨0, hst0, .mix (Fin.last N), ?_⟩
    simp only [SingleGuess, Fin.val_last, lt_irrefl N, ↓reduceDIte]
    exact ⟨hsuc, fun j _ => not_mem_before_firstMixRound A hN idx H (Fin.last N) (by omega)⟩
  have hlt_all : ∀ k ≤ N, firstMixRound A hN idx H ⟨N - k, by omega⟩ < A.rounds := fun k => by
    induction k with
    | zero => exact fun _ => hlast
    | succ m ih =>
      intro hm
      let i : Fin N := ⟨N - (m + 1), by omega⟩
      have hsucc_eq : i.succ = ⟨N - m, by omega⟩ := Fin.ext (by grind)
      have hih : firstMixRound A hN idx H i.succ < A.rounds := hsucc_eq ▸ ih (by omega)
      exact lt_trans (hstep i hih) hih
  have hlt : ∀ t : Fin (N + 1), firstMixRound A hN idx H t < A.rounds := fun t => by
    have heq : (⟨N - (N - t.val), by omega⟩ : Fin (N + 1)) = t := Fin.ext (by grind)
    simpa [heq] using hlt_all (N - t.val) (by omega)
  refine ⟨fun t => ⟨hlt t, ?_⟩, fun i => hstep i (hlt i.succ)⟩
  by_contra hshort
  have := stateLen_ge_of_near_mixRound hN idx A hsg t (hlt t) 0 (Nat.zero_le _) (by omega)
  omega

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
    have hb_eq : j.succ = b := Fin.ext (by grind)
    rw [← hb_eq]
    exact le_trans hprev (le_of_lt (hstep j))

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
  have heq : (⟨(0 : Fin (A.rounds + 1)).val + k, by grind⟩ : Fin (A.rounds + 1)) =
      ⟨k, by omega⟩ := Fin.ext (Nat.zero_add k)
  exact heq ▸ stateAt_eq_of_agree_window A (H₁ := H₁) (H₂ := H₂) (r := 0) rfl k (by grind)
    fun j _ hj qry hqry => by
      cases qry with
      | inl fq => exact congrFun hfill fq
      | inr mq => exact hagree j (by simpa using hj) mq hqry

/-- Up to `firstMixRound ... i.castSucc`, `A`'s state on `reparamOracle hN idx s` agrees
identically with `A`'s state on `prefixBaseOracle hN idx s i`. -/
private theorem prefixBaseOracle_stateAt_eq_of_le {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    (s : ReparamSample N w)
    (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s)) (i : Fin N)
    {k : ℕ} (hk : k ≤ firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc)
    (hkA : k ≤ A.rounds) :
    A.stateAt (reparamOracle hN idx s) ⟨k, by omega⟩ =
      A.stateAt (prefixBaseOracle hN idx s i) ⟨k, by omega⟩ :=
  stateAt_eq_of_agree_before A
    (show (reparamOracle hN idx s).fill = (prefixBaseOracle hN idx s i).fill from rfl)
    k hkA fun j' hj' mq hqry => by
    dsimp only [reparamOracle, prefixBaseOracle]
    by_cases hlt : mq.1.val < i.val
    · simp only [hlt, ↓reduceIte]
    · have hne : mq.2 ≠ mixInputFromY hN idx s.fill s.mixOut mq.1 := fun heq => by
        have hmq_eq : mq = romixMixQuery hN idx (reparamOracle hN idx s) mq.1 :=
          (romixMixQuery_reparamOracle hN idx s mq.1).symm ▸ Prod.ext rfl heq
        have hmono := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
          (Fin.le_iff_val_le_val.mpr (by grind : i.castSucc.val ≤ mq.1.val))
        exact not_mem_before_firstMixRound A hN idx (reparamOracle hN idx s) mq.1
          (lt_of_lt_of_le (lt_of_lt_of_le hj' hk) hmono) (hmq_eq ▸ hqry)
      simp only [hlt, ↓reduceIte, hne]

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
  obtain ⟨hspec1, hspec2⟩ := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  have hri_lt : r_i < A.rounds := (hspec1 i.castSucc).1
  have hrn_lt : r_next < A.rounds := (hspec1 i.succ).1
  have hqi_eq : romixMixQuery hN idx H i.castSucc = romixMixQuery hN idx H_base i.castSucc :=
    (romixMixQuery_reparamOracle hN idx s i.castSucc).trans
      (romixMixQuery_prefixBaseOracle_eq hN idx s i).symm
  have hne_ge : ∀ (t : Fin (N + 1)) (j : Fin A.rounds) (mq : MixQuery N w),
      j.val < firstMixRound A hN idx H t → t ≤ mq.1 → Sum.inr mq ∈ A.queryBatch H j →
      mq.2 ≠ mixInputFromY hN idx s.fill s.mixOut mq.1 := fun t j mq hj hle hmem heq => by
    have hmq_eq : mq = romixMixQuery hN idx H mq.1 :=
      (romixMixQuery_reparamOracle hN idx s mq.1).symm ▸ Prod.ext rfl heq
    have hmono := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg hle
    exact not_mem_before_firstMixRound A hN idx H mq.1 (lt_of_lt_of_le hj hmono) (hmq_eq ▸ hmem)
  have hbatch_base : ∀ j : Fin A.rounds, j.val ≤ r_i → A.queryBatch H j = A.queryBatch H_base j :=
    fun j hj => congrArg (A.queries j)
      (prefixBaseOracle_stateAt_eq_of_le hN idx A hh s hsuc hsg i hj j.isLt.le)
  have hr_eq : firstMixRound A hN idx H_base i.castSucc = r_i := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt => ?_)
    · refine firstMixRound_le_of_mem A hN idx H_base i.castSucc (j := ⟨r_i, hri_lt⟩) ?_
      rw [← hbatch_base ⟨r_i, hri_lt⟩ le_rfl, ← hqi_eq]
      exact mem_firstMixRound_of_lt A hN idx H i.castSucc hri_lt
    · have hmem := mem_firstMixRound_of_lt A hN idx H_base i.castSucc (lt_trans hlt hri_lt)
      rw [← hbatch_base _ (le_of_lt hlt), ← hqi_eq] at hmem
      exact not_mem_before_firstMixRound A hN idx H i.castSucc hlt hmem
  refine ⟨hr_eq, fun Δ hΔ => ?_⟩
  let H_pat : ROMixOracle N w :=
    ⟨H_base.fill, Function.update H_base.mix (romixMixQuery hN idx H_base i.castSucc)
      (s.mixOut i.castSucc)⟩
  have hst_pat : A.stateAt H ⟨r_next, by omega⟩ = A.stateAt H_pat ⟨r_next, by omega⟩ :=
    stateAt_eq_of_agree_before A (H₁ := H) (H₂ := H_pat) rfl r_next hrn_lt.le
      fun j hj mq hqry => by
      dsimp only [H_pat]
      rw [romixMixQuery_prefixBaseOracle_eq]
      dsimp only [H, H_base, reparamOracle, prefixBaseOracle]
      by_cases hmq : mq = (i.castSucc, mixInputFromY hN idx s.fill s.mixOut i.castSucc)
      · simp [hmq]
      · rw [Function.update_of_ne hmq]
        by_cases hlt : mq.1.val < i.val
        · simp [hlt]
        · have hne2 : mq.2 ≠ mixInputFromY hN idx s.fill s.mixOut mq.1 := by
            by_cases heqi : mq.1 = i.castSucc
            · exact fun h2 => hmq (Prod.ext heqi (heqi ▸ h2))
            · exact hne_ge i.succ j mq hj (Fin.le_iff_val_le_val.mpr
                (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hlt) fun h1 =>
                  heqi (Fin.ext h1.symm)))) hqry
          simp [hlt, hne2]
  have hmem_rn : Sum.inr (romixMixQuery hN idx H i.succ) ∈
      A.queryBatch H_pat ⟨r_next, hrn_lt⟩ := by
    rw [show A.queryBatch H_pat ⟨r_next, hrn_lt⟩ = A.queryBatch H ⟨r_next, hrn_lt⟩ from
      (congrArg (A.queries ⟨r_next, hrn_lt⟩) hst_pat).symm]
    exact mem_firstMixRound_of_lt A hN idx H i.succ hrn_lt
  exact ⟨⟨r_next, hrn_lt⟩, (hspec2 i).le, hΔ,
    romixMixQuery_reparamOracle hN idx s i.succ ▸ hmem_rn⟩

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
  have hne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa using hlow⟩⟩
  have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
  have hsup_eq : promDyadicScale A hN idx H_base i r = S.max' hne :=
    le_antisymm (Finset.sup_le fun a ha => Finset.le_max' S a ha) (Finset.le_sup (f := id) hmax_mem)
  rw [hsup_eq]
  obtain ⟨hrng, hcard⟩ := Finset.mem_filter.mp hmax_mem
  refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng), hcard, fun hlt => ?_⟩
  by_contra hle
  have := Finset.le_max' S (S.max' hne + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩)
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
  let P (x : Cslib.BitString w) := SolvableWithin A hN idx H_base i r Δ x
  have hNM : N * M = 2 ^ w := Nat.mul_div_cancel' ⟨_, (hidx ⟨0, by omega⟩).symm⟩
  have hsolv_part : (Finset.univ.filter P).card =
      ∑ v : Fin N, (Finset.univ.filter fun x => idx x = v ∧ P x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := idx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
    ext x
    simp [P, and_comm]
  have h4solv : 4 * (Finset.univ.filter P).card ≤ (3 * F.card + N) * M := by
    rw [hsolv_part, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := (· ∈ F))]
    have hF_le : ∑ v ∈ Finset.univ.filter (· ∈ F),
        4 * (Finset.univ.filter fun x => idx x = v ∧ P x).card ≤ F.card * (4 * M) := by
      calc _ ≤ ∑ _ ∈ Finset.univ.filter (· ∈ F), 4 * M := Finset.sum_le_sum fun v _ => by
            have hsub : (Finset.univ.filter fun x => idx x = v ∧ P x).card ≤
                (Finset.univ.filter fun x => idx x = v).card :=
              Finset.card_le_card fun x hx => by
                obtain ⟨_, hxv, _⟩ := Finset.mem_filter.mp hx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩
            have hfib : (Finset.univ.filter fun x => idx x = v).card = M :=
              card_fiber_of_isUniformIndex hidx v
            omega
        _ = F.card * (4 * M) := by simp
    have hNF_le : ∑ v ∈ Finset.univ.filter (· ∉ F),
        4 * (Finset.univ.filter fun x => idx x = v ∧ P x).card ≤ (N - F.card) * M := by
      calc _ ≤ ∑ _ ∈ Finset.univ.filter (· ∉ F), M := Finset.sum_le_sum fun v hv => by
            have hv_not : v ∉ F := (Finset.mem_filter.mp hv).2
            have hlt : 4 * (Finset.univ.filter fun x => idx x = v ∧ P x).card < M := by
              simpa [F, FastAt, P, card_fiber_of_isUniformIndex hidx v] using hv_not
            omega
        _ = (Finset.univ.filter (· ∉ F)).card * M := by simp
        _ = (N - F.card) * M := by
            congr 1
            have hcompl : Finset.univ.filter (· ∉ F) = Fᶜ := by
              ext x
              simp
            rw [hcompl, Finset.card_compl, Fintype.card_fin]
    have hFleN : F.card ≤ N := (Finset.card_le_univ F).trans_eq (Fintype.card_fin N)
    have hlin : F.card * (4 * M) + (N - F.card) * M = (3 * F.card + N) * M := by
      have : 3 * F.card + N = 4 * F.card + (N - F.card) := by omega
      rw [this, Nat.add_mul]
      ring
    exact (Nat.add_le_add hF_le hNF_le).trans_eq hlin
  have h8solv : 8 * (Finset.univ.filter P).card ≤ 5 * 2 ^ w := by
    have : 2 * ((3 * F.card + N) * M) ≤ 5 * (N * M) := by
      have : 2 * (3 * F.card + N) ≤ 5 * N := by grind
      calc 2 * ((3 * F.card + N) * M) = (2 * (3 * F.card + N)) * M := by ring
        _ ≤ (5 * N) * M := Nat.mul_le_mul_right M this
        _ = 5 * (N * M) := by ring
    omega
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
          rw [show t = l.castSucc from Fin.ext rfl]
          have hli : l < i := Fin.lt_def.mpr (by grind)
          simp [mkS, hag l hli]
      have hyj : (mkS y₁).mixOut j.castSucc = (mkS y₂).mixOut j.castSucc := by
        simpa [mkS] using hag j hji
      simp [StepGood, hbase, hyj])
    (fun i y => by
      have hbase_eq : ∀ x : Cslib.BitString w,
          prefixBaseOracle hN idx (mkS (Function.update y i x)) i =
            prefixBaseOracle hN idx (mkS y) i := fun x =>
        prefixBaseOracle_congr hN idx i rfl rfl fun t ht => by
          let l : Fin N := ⟨t.val, by omega⟩
          rw [show t = l.castSucc from Fin.ext rfl]
          simp [mkS, Function.update_of_ne (show l ≠ i from Fin.ne_of_lt ht)]
      let H_base := prefixBaseOracle hN idx (mkS y) i
      let r_i := firstMixRound A hN idx H_base i.castSucc
      let k_i := promDyadicScale A hN idx H_base i r_i
      by_cases htriv : r_i = A.rounds ∨ N < 2 * (FastAt A hN idx H_base i r_i 1).card
      · have hall : (Finset.univ.filter fun x : Cslib.BitString w =>
            StepGood A hN idx (mkS (Function.update y i x)) i) = Finset.univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, StepGood, hbase_eq]
          exact htriv.imp id Or.inl
        rw [hall, Finset.card_univ]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Cslib.BitString w))]
      · push Not at htriv
        obtain ⟨_, hfast_k, _⟩ := promDyadicScale_spec A hN idx H_base i r_i htriv.2
        have hns := card_nonSolvable_ge hN hidx A H_base i r_i (2 ^ k_i) hfast_k
        have hsub : (Finset.univ.filter fun x : Cslib.BitString w =>
              ¬ SolvableWithin A hN idx H_base i r_i (2 ^ k_i) x) ⊆
            Finset.univ.filter fun x : Cslib.BitString w =>
              StepGood A hN idx (mkS (Function.update y i x)) i := fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepGood, hbase_eq] at hx ⊢
          exact Or.inr (Or.inr (by simpa [mkS] using hx))
        have hreal : (3 : ℝ) * (Fintype.card (Cslib.BitString w) : ℝ) ≤
            8 * ((Finset.univ.filter fun x : Cslib.BitString w =>
              StepGood A hN idx (mkS (Function.update y i x)) i).card : ℝ) := by
          exact_mod_cast (by
            rw [Cslib.BitString.card]
            exact hns.trans (Nat.mul_le_mul_left 8 (Finset.card_le_card hsub)))
        linarith)
  rw [show (1 : ℝ) - (3 / 8 : ℝ) / 2 = 13 / 16 by norm_num] at hmart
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
  let mkS : PrefixSpace → (Fin N → Cslib.BitString w) → ReparamSample N w
    | (f, b, yL), y => ⟨f, b, Fin.snoc y yL⟩
  let eS : ReparamSample N w ≃ PrefixSpace × (Fin N → Cslib.BitString w) :=
    { toFun := fun s => ((s.fill, s.bg, s.mixOut (Fin.last N)), fun i => s.mixOut i.castSucc)
      invFun := fun (p, y) => mkS p y
      left_inv := fun s => by
        refine ReparamSample.ext rfl rfl (funext fun t => ?_)
        refine Fin.lastCases ?_ ?_ t <;> simp [mkS]
      right_inv := fun ⟨⟨f, b, yL⟩, y⟩ =>
        Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp [mkS])))
          (funext fun i => by simp [mkS]) }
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
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), hcard_eq, Nat.cast_sum,
    Fintype.card_congr eS, Fintype.card_prod, Nat.cast_mul]
  calc ∑ p : PrefixSpace, ((Finset.univ.filter fun y : Fin N → Cslib.BitString w =>
          8 * (Finset.univ.filter (StepGood A hN idx (mkS p y))).card < N).card : ℝ)
      ≤ ∑ _ : PrefixSpace,
          (9 / 10 : ℝ) ^ N * (Fintype.card (Fin N → Cslib.BitString w) : ℝ) :=
          Finset.sum_le_sum fun ⟨f, b, yL⟩ _ => prob_lowGoodSteps_fixedPrefix_le hN hidx A f b yL
    _ = (9 / 10 : ℝ) ^ N * ((Fintype.card PrefixSpace : ℝ) *
          (Fintype.card (Fin N → Cslib.BitString w) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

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
  let Ev : Idx → Finset (ReparamSample N w)
    | (i, r, o) => Finset.univ.filter fun s =>
        BadCompressAt A hN idx h r i (scaleOf o) (prefixBaseOracle hN idx s i)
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
          refine Finset.sum_le_sum fun ⟨i, r, o⟩ _ => ?_
          rw [prob_prefixBaseOracle_eq hN idx i (BadCompressAt A hN idx h r i (scaleOf o))]
          exact prob_badCompressAt_le hN hidx A hh hq hb hw r i (scaleOf o)
    _ = ((A.rounds + 1 : ℕ) * N * (N + 1) * q : ℝ) / (2 : ℝ) ^ r_sec := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          ring

end CompressionUnion

/-! ## Deterministic `pROM` cumulative-memory lower bound -/

section DeterministicCMC

/-- A good low-fast mixing step `i` incurs delay at least `2 ^ k_i` rounds before step `i + 1`. -/
private theorem goodStep_delay_ge_pow_scale {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (A : ROMixParallelROAdversary N w) {h : ℕ} (hh : 1 ≤ h)
    {s : ReparamSample N w} (hsuc : A.succeeds hN idx (reparamOracle hN idx s))
    (hsg : ¬ BadSingleGuess A hN idx h (reparamOracle hN idx s)) {i : Fin N}
    (hgood : StepGood A hN idx s i)
    (hlow : 2 * (FastAt A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) 1).card ≤ N) :
    let H := reparamOracle hN idx s
    2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx H i.castSucc) ≤
      firstMixRound A hN idx H i.succ - firstMixRound A hN idx H i.castSucc := by
  intro H
  have hri_lt := ((firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg).1 i.castSucc).1
  obtain ⟨hr_eq, hsolv⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
  have hnot_solv : ¬ SolvableWithin A hN idx (prefixBaseOracle hN idx s i) i
      (firstMixRound A hN idx H i.castSucc)
      (2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx H i.castSucc))
      (s.mixOut i.castSucc) := by
    simp only [StepGood, hr_eq] at hgood
    exact (hgood.resolve_left (ne_of_lt hri_lt)).resolve_left (not_lt.mpr hlow)
  by_contra hlt
  exact hnot_solv (hsolv _ (by grind))

/-- Per-step direct-interval CMC bound for a high-fast or large-scale good mixing step `i`:
`h * N ≤ 16 * ∑ r ∈ [r_i, r_{i+1}), (A.stateAt H r).length`. -/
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
      if hr : r ≤ A.rounds then (A.stateAt H ⟨r, by omega⟩).length else 0 := by
  classical
  intro H
  set H_base := prefixBaseOracle hN idx s i
  set r_i := firstMixRound A hN idx H i.castSucc
  set r_next := firstMixRound A hN idx H i.succ
  let I := Finset.Ico r_i r_next
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then (A.stateAt H ⟨r, by omega⟩).length else 0
  change h * N ≤ 16 * ∑ r ∈ I, stAt r
  obtain ⟨hspec1, hspec2⟩ := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  obtain ⟨hr_eq, _⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
  obtain ⟨hri_lt, hrn_lt⟩ := (⟨(hspec1 i.castSucc).1, (hspec1 i.succ).1⟩ : r_i < _ ∧ r_next < _)
  by_cases hhigh : N < 2 * (FastAt A hN idx H_base i r_i 1).card
  · let r0 : Fin (A.rounds + 1) := ⟨r_i, by omega⟩
    have hst_ge : h ≤ (A.stateAt H r0).length :=
      stateLen_ge_of_near_mixRound hN idx A hsg i.castSucc hri_lt r0 le_rfl (by grind)
    have hst_base : A.stateAt H r0 = A.stateAt H_base r0 :=
      prefixBaseOracle_stateAt_eq_of_le hN idx A hh s hsuc hsg i le_rfl hri_lt.le
    have hfast_lt : (FastAt A hN idx H_base i r0.val 1).card <
        ((A.stateAt H r0).length / h + 1) * 2 + 1 := by
      by_contra hge
      rw [hst_base] at hge
      obtain ⟨S, hSsub, hScard, hSsep⟩ := exists_separated_subset
        (FastAt A hN idx H_base i r0.val 1) 1 ((A.stateAt H_base r0).length / h + 1) (not_lt.mp hge)
      refine hbc ⟨i, r0, Or.inl ⟨fun j hj => not_mem_before_firstMixRound A hN idx H_base
        i.castSucc (by grind), ⟨⟨r_i, hri_lt⟩, le_rfl, by grind, ?_⟩,
        S, hScard, hSsep, by rwa [show min 1 (A.rounds - r0.val) = 1 by grind]⟩⟩
      exact (Fin.ext hr_eq.symm : (⟨r_i, hri_lt⟩ : Fin A.rounds) =
        ⟨firstMixRound A hN idx H_base i.castSucc, by grind⟩) ▸
        mem_firstMixRound_of_lt A hN idx H_base i.castSucc (by grind)
    have hdiv_ge : 1 ≤ (A.stateAt H r0).length / h := Nat.div_pos hst_ge hh
    have hsing : (A.stateAt H r0).length ≤ ∑ r ∈ I, stAt r := by
      simpa [stAt, r0, hri_lt.le] using Finset.single_le_sum (f := stAt)
        (fun _ _ => Nat.zero_le _) (a := r_i) (Finset.mem_Ico.mpr ⟨le_rfl, hspec2 i⟩)
    have hN_le : N ≤ 8 * ((A.stateAt H r0).length / h) := by grind
    nlinarith [Nat.div_mul_le_self (A.stateAt H r0).length h]
  · have hlarge := hcase.resolve_left hhigh
    have hdelay := goodStep_delay_ge_pow_scale hN idx A hh hsuc hsg hgood (not_lt.mp hhigh)
    let L := min (r_next - r_i) N
    let Tail := Finset.Ico (r_next - L) r_next
    have hTail_sub : Tail ⊆ I := Finset.Ico_subset_Ico (by grind) le_rfl
    have hTail_sum : h * L ≤ ∑ r ∈ Tail, stAt r := by
      calc h * L = ∑ _ ∈ Tail, h := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm,
              show r_next - (r_next - L) = L by grind]
        _ ≤ ∑ r ∈ Tail, stAt r := Finset.sum_le_sum fun r hr => by
            obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hr
            simp only [stAt, show r ≤ A.rounds by omega, ↓reduceDIte]
            exact stateLen_ge_of_near_mixRound hN idx A hsg i.succ hrn_lt
              ⟨r, by omega⟩ h2.le (by grind)
    have hNL : N ≤ 16 * L := by rcases min_cases (r_next - r_i) N with ⟨_, _⟩ | ⟨_, _⟩ <;> grind
    nlinarith [Finset.sum_le_sum_of_subset (f := stAt) hTail_sub]

/-- Direct-interval CMC bound for high-fast or large-scale good steps (`Gdir`) in the `pROM`:
`h * N * Gdir.card ≤ 16 * A.cumulativeStateOn H`. -/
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
    h * N * Gdir.card ≤ 16 * A.cumulativeStateOn H := by
  classical
  intro H Gdir
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  let I (i : Fin N) :=
    Finset.Ico (firstMixRound A hN idx H i.castSucc) (firstMixRound A hN idx H i.succ)
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then (A.stateAt H ⟨r, by omega⟩).length else 0
  have hstep_bound : ∀ i ∈ Gdir, h * N ≤ 16 * ∑ r ∈ I i, stAt r := fun i hi => by
    obtain ⟨hgood, hcase⟩ := (Finset.mem_filter.mp hi).2
    exact direct_step_cmc_ge_prom hN idx A hh hsuc hsg hbc hgood hcase
  have hdisj : Set.PairwiseDisjoint (Gdir : Set (Fin N)) I := fun a _ b _ hne => by
    change Disjoint (I a) (I b)
    rw [Finset.disjoint_left]
    intro r hra hrb
    obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp hra
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hrb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show a.succ ≤ b.castSucc from Fin.le_iff_val_le_val.mpr hlt)
      grind
    · have := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show b.succ ≤ a.castSucc from Fin.le_iff_val_le_val.mpr hgt)
      grind
  have hsub : Gdir.biUnion I ⊆ Finset.Icc 1 A.rounds := fun r hr => by
    obtain ⟨i, -, hri⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hri
    have := hspec.1 i.castSucc
    have := hspec.1 i.succ
    exact Finset.mem_Icc.mpr ⟨by grind, by grind⟩
  calc h * N * Gdir.card
      = ∑ _ ∈ Gdir, h * N := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Gdir, 16 * ∑ r ∈ I i, stAt r := Finset.sum_le_sum hstep_bound
    _ = 16 * ∑ i ∈ Gdir, ∑ r ∈ I i, stAt r := (Finset.mul_sum _ _ _).symm
    _ = 16 * ∑ r ∈ Gdir.biUnion I, stAt r := by rw [Finset.sum_biUnion hdisj]
    _ ≤ 16 * ∑ r ∈ Finset.Icc 1 A.rounds, stAt r :=
          Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset hsub)
    _ = 16 * A.cumulativeStateOn H := by rw [ROMixParallelROAdversary.cumulativeStateOn_eq_sum_Icc]

/-- Per-round state-size lower bound inside the backward window `(r_i - 2 ^ k_i, r_i]` of a
small-scale mixing step: `h * N < 32 * (A.stateAt H rFin).length * 2 ^ k_i`. -/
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
    h * N < 32 * (A.stateAt (reparamOracle hN idx s) ⟨r, by omega⟩).length *
      2 ^ promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i
        (firstMixRound A hN idx (reparamOracle hN idx s) i.castSucc) := by
  classical
  have hri_lt := ((firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg).1 i.castSucc).1
  obtain ⟨hr_eq, _⟩ := prefixBaseOracle_firstMixRound_and_solvable hN idx A hh s hsuc hsg i
  let H := reparamOracle hN idx s
  let H_base := prefixBaseOracle hN idx s i
  set r0 := firstMixRound A hN idx H i.castSucc
  set ki := promDyadicScale A hN idx H_base i r0
  have hki_lt : ki < N :=
    by_contra fun hge => not_le_of_gt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hge))) (by omega)
  obtain ⟨_, _, hfast_succ⟩ := promDyadicScale_spec A hN idx H_base i r0 hlow
  have hfast_big : N < 2 * (FastAt A hN idx H_base i r0 (2 ^ (ki + 1))).card := hfast_succ hki_lt
  let rFin : Fin (A.rounds + 1) := ⟨r, by omega⟩
  set Δ := 3 * 2 ^ ki with hΔ_eq
  set Δ' := min Δ (A.rounds - r)
  have hfast_sub : FastAt A hN idx H_base i r0 (2 ^ (ki + 1)) ⊆
      FastAt A hN idx H_base i r Δ' := by
    have hpow : 2 ^ (ki + 1) = 2 ^ ki * 2 := pow_succ 2 ki
    have h1 := fastAt_subset_of_window_le A hN idx H_base i (r₁ := r0) (Δ₁ := 2 ^ (ki + 1))
      (r₂ := r) (Δ₂ := Δ) hri2 (by omega)
    refine h1.trans fun v hv => ?_
    simp only [FastAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine hv.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card fun y hy => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨j, hj1, hj2, hmem⟩ := hy.2
    exact ⟨hy.1, ⟨j, hj1, by omega, hmem⟩⟩
  have hst_base : A.stateAt H rFin = A.stateAt H_base rFin :=
    prefixBaseOracle_stateAt_eq_of_le hN idx A hh s hsuc hsg i hri2 hr_le
  have hcard_lt : (FastAt A hN idx H_base i r Δ').card <
      ((A.stateAt H rFin).length / h + 1) * (Δ + 1) + Δ := by
    by_contra hge
    rw [hst_base] at hge
    obtain ⟨S, hSsub, hScard, hSsep⟩ := exists_separated_subset
      (FastAt A hN idx H_base i r Δ') Δ ((A.stateAt H_base rFin).length / h + 1) (not_lt.mp hge)
    refine hbc ⟨i, rFin, Or.inr ⟨⟨ki, hki_lt⟩, fun j hj =>
      not_mem_before_firstMixRound A hN idx H_base i.castSucc (by grind),
      ⟨⟨r0, hri_lt⟩, hri2, by grind, ?_⟩, S, hScard, hSsep, hSsub⟩⟩
    exact (Fin.ext hr_eq.symm : (⟨r0, hri_lt⟩ : Fin A.rounds) =
      ⟨firstMixRound A hN idx H_base i.castSucc, by grind⟩) ▸
      mem_firstMixRound_of_lt A hN idx H_base i.castSucc (by grind)
  have hcard_big : N < 2 * (FastAt A hN idx H_base i r Δ').card :=
    lt_of_lt_of_le hfast_big (Nat.mul_le_mul_left 2 (Finset.card_le_card hfast_sub))
  set m := (A.stateAt H rFin).length / h
  have hpow_pos : 1 ≤ 2 ^ ki := Nat.one_le_two_pow
  have hm_pos : 1 ≤ m := by_contra fun hm0 =>
    not_le_of_gt hcard_lt (by nlinarith [Nat.eq_zero_of_not_pos hm0])
  have hN_lt : N < 32 * m * 2 ^ ki := by nlinarith
  calc h * N < h * (32 * m * 2 ^ ki) := Nat.mul_lt_mul_of_pos_left hN_lt hh
    _ = 32 * (m * h) * 2 ^ ki := by ring
    _ ≤ 32 * (A.stateAt H rFin).length * 2 ^ ki := by
        gcongr
        exact Nat.div_mul_le_self _ _

/-- Backward-window CMC bound for small-scale good steps (`Gbw`) in the `pROM` via
`geometric_doubling_sum_le`: `h * N * Gbw.card ≤ 64 * A.cumulativeStateOn H`. -/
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
    h * N * Gbw.card ≤ 64 * A.cumulativeStateOn H := by
  classical
  intro H Gbw
  have hspec := firstMixRound_spec_of_not_badSingleGuess hN idx A hh hsuc hsg
  let k (i : Fin N) :=
    promDyadicScale A hN idx (prefixBaseOracle hN idx s i) i (firstMixRound A hN idx H i.castSucc)
  let W (i : Fin N) :=
    Finset.Ioc (firstMixRound A hN idx H i.castSucc - 2 ^ k i) (firstMixRound A hN idx H i.castSucc)
  let stAt (r : ℕ) := if hr : r ≤ A.rounds then (A.stateAt H ⟨r, by omega⟩).length else 0
  have hW_sub : ∀ i ∈ Gbw, W i ⊆ Finset.Icc 1 A.rounds := fun i _ r hr => by
    have hri := hspec.1 i.castSucc
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hr
    exact Finset.mem_Icc.mpr ⟨by omega, by grind⟩
  have hround : ∀ r ∈ Finset.Icc 1 A.rounds,
      ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) ≤
        2 * (stAt r : ℝ) := by
    intro r hr
    have hr_le : r ≤ A.rounds := (Finset.mem_Icc.mp hr).2
    refine geometric_doubling_sum_le (Gbw.filter fun i => r ∈ W i) k
      (by norm_num) (Nat.cast_nonneg _) ?_ ?_
    · intro i hi j hj hij
      obtain ⟨hi1, hri⟩ := Finset.mem_filter.mp hi
      obtain ⟨hgood, hlow, _⟩ := (Finset.mem_filter.mp hi1).2
      have hdelay := goodStep_delay_ge_pow_scale hN idx A hh hsuc hsg hgood hlow
      have hmono := firstMixRound_mono_of_not_badSingleGuess hN idx A hh hsuc hsg
        (show i.succ ≤ j.castSucc from Fin.le_iff_val_le_val.mpr hij)
      have hrj := (Finset.mem_filter.mp hj).2
      rw [← Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
      simp only [W, k, H, Finset.mem_Ioc] at hri hrj hdelay ⊢
      omega
    · intro i hi
      obtain ⟨_, hlow, hsmall⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      obtain ⟨hri1, hri2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).2
      have hreal : ((h * N : ℕ) : ℝ) < 32 * (stAt r : ℝ) * (2 : ℝ) ^ (k i) := by
        simp only [stAt, hr_le, ↓reduceDIte]
        exact_mod_cast
          backward_window_stateLen_gt hN idx A hh hsuc hsg hbc hlow hsmall hr_le hri1 hri2
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hsum1 : ∑ r ∈ Finset.Icc 1 A.rounds,
      ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) ≤
      2 * (A.cumulativeStateOn H : ℝ) :=
    (Finset.sum_le_sum hround).trans_eq <| by
      rw [← Finset.mul_sum, ROMixParallelROAdversary.cumulativeStateOn_eq_sum_Icc, Nat.cast_sum]
  have hswap : ∑ r ∈ Finset.Icc 1 A.rounds,
      ∑ i ∈ Gbw.filter (fun i => r ∈ W i), ((h * N : ℕ) : ℝ) / (32 * (2 : ℝ) ^ (k i)) =
      (Gbw.card : ℝ) * (((h * N : ℕ) : ℝ) / 32) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_, _, _, hsmall⟩ := Finset.mem_filter.mp hi
    have hri := hspec.1 i.castSucc
    have hcardW : (W i).card = 2 ^ k i := (Nat.card_Ioc _ _).trans (by grind)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hW_sub i hi),
      Finset.sum_const, nsmul_eq_mul, hcardW, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  exact_mod_cast
    (by linarith : ((h * N : ℕ) : ℝ) * (Gbw.card : ℝ) ≤ 64 * (A.cumulativeStateOn H : ℝ))

/-- Domain-separated `ROMixOracle` low-cumulative-memory probability step (after
[AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged single-RO bound for
`scryptROMix`): for any deterministic `pROM` adversary `A` with variable-length `List Bool` states
and finite round horizon `A.rounds` making at most `q` total queries, the fraction of oracles `H`
on which `A` succeeds while incurring cumulative state `640 * A.cumulativeStateOn H < h * N²` is at
most `(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`. -/
theorem romix_prom_lowCMC_prob_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w) :
    open Classical in
    ((Finset.univ.filter fun H : ROMixOracle N w =>
        A.succeeds hN idx H ∧ 640 * A.cumulativeStateOn H < h * N ^ 2).card : ℝ) /
      (Fintype.card (ROMixOracle N w) : ℝ) ≤
      (9 / 10 : ℝ) ^ N +
        ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa using (by positivity : (0 : ℝ) ≤ _)
  · let GoodS := Finset.univ.filter fun s : ReparamSample N w =>
      A.succeeds hN idx (reparamOracle hN idx s) ∧
        640 * A.cumulativeStateOn (reparamOracle hN idx s) < h * N ^ 2
    have hrep : (GoodS.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) =
        ((Finset.univ.filter fun H : ROMixOracle N w =>
          A.succeeds hN idx H ∧ 640 * A.cumulativeStateOn H < h * N ^ 2).card : ℝ) /
        (Fintype.card (ROMixOracle N w) : ℝ) := by
      convert prob_reparamOracle_eq hN idx
        (fun H => A.succeeds hN idx H ∧ 640 * A.cumulativeStateOn H < h * N ^ 2)
    rw [← hrep]
    let LowG := Finset.univ.filter fun s : ReparamSample N w =>
      8 * (Finset.univ.filter (StepGood A hN idx s)).card < N
    let BadSG := Finset.univ.filter fun s : ReparamSample N w =>
      BadSingleGuess A hN idx h (reparamOracle hN idx s)
    let BadC := Finset.univ.filter (BadCompress A hN idx h)
    have hcover : GoodS ⊆ LowG ∪ BadSG ∪ BadC := fun s hs => by
      simp only [GoodS, LowG, BadSG, BadC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hs ⊢
      obtain ⟨hsuc, hcmc⟩ := hs
      by_cases hsg : BadSingleGuess A hN idx h (reparamOracle hN idx s)
      · exact Or.inl (Or.inr hsg)
      · by_cases hbc : BadCompress A hN idx h s
        · exact Or.inr hbc
        · refine Or.inl (Or.inl ?_)
          have hadd := Nat.add_le_add (cmc_ge_direct_goodSteps_prom hN idx A hh hsuc hsg hbc)
            (cmc_ge_backward_goodSteps_prom hN idx A hh hsuc hsg hbc)
          rw [← Nat.mul_add] at hadd
          have h80 : h * N * (Finset.univ.filter (StepGood A hN idx s)).card ≤
              80 * A.cumulativeStateOn (reparamOracle hN idx s) := by
            refine le_trans (Nat.mul_le_mul_left _ ((Finset.card_le_card fun i hi => ?_).trans
              (Finset.card_union_le _ _))) (hadd.trans (by omega))
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            grind
          exact Nat.lt_of_mul_lt_mul_right (a := h * N) (by nlinarith [sq N])
    have hcard_le : GoodS.card ≤ LowG.card + BadSG.card + BadC.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h1 := prob_lowGoodSteps_prom_le hN hidx A
    have h2 : (BadSG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) ≤
        ((A.rounds + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r_sec :=
      (prob_reparamOracle_eq hN idx (BadSingleGuess A hN idx h)).trans_le
        (prob_badSingleGuess_le hN idx A hq hb hw)
    have h3 := prob_badCompress_le hN hidx A hh hq hb hw
    calc (GoodS.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ)
        ≤ (LowG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) +
            (BadSG.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) +
            (BadC.card : ℝ) / (Fintype.card (ReparamSample N w) : ℝ) := by
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
      _ ≤ (9 / 10 : ℝ) ^ N + ((A.rounds + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r_sec +
            ((A.rounds + 1 : ℕ) * N * (N + 1) * q : ℝ) / (2 : ℝ) ^ r_sec := by linarith
      _ = (9 / 10 : ℝ) ^ N +
            ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
          push_cast
          ring

/-- Domain-separated `ROMixOracle` deterministic `pROM` lower-bound step (after
[AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged single-RO bound for
`scryptROMix`): for `ROMixOracle` (`2 * N + 1` independent domain-separated oracle slices with
random initial seed `V[0] = H.fill (0, ![])`), every deterministic variable-length-state `pROM`
adversary `A` making at most `q` total queries whose worst-case cumulative state satisfies
`∀ H, 640 * A.cumulativeStateOn H < h * N²` succeeds in `romixEvalGame` with probability at most
`(9 / 10) ^ N + (A.rounds + 1) * (N * (N + 1) * q + 1) / 2 ^ r_sec`. -/
theorem romix_prom_evalGame_prob_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {q b h r_sec : ℕ}
    (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w)
    (hcmc : ∀ H : ROMixOracle N w, 640 * A.cumulativeStateOn H < h * N ^ 2) :
    Pr[romixEvalGame hN idx A] ≤
      (9 / 10 : ℝ) ^ N +
        ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  rw [romixEvalGame_prob_eq]
  have heq : Finset.univ.filter (A.succeeds hN idx) =
      Finset.univ.filter (fun H : ROMixOracle N w =>
        A.succeeds hN idx H ∧ 640 * A.cumulativeStateOn H < h * N ^ 2) := by
    ext H
    simp [hcmc H]
  rw [heq]
  exact romix_prom_lowCMC_prob_le hN hidx A hq hb hw

end DeterministicCMC

/-! ## Randomized `pROM` adversaries and joint `(ω, H)` expected cumulative memory -/

section RandomizedPROM

/-- A randomized `pROM` adversary for `ROMix` over a finite uniform random-coin space `Ω`: each
coin realization `ω : Ω` fixes a deterministic variable-length-state
`ROMixParallelROAdversary N w`. -/
structure RandomizedROMixParallelROAdversary (N w : ℕ) (Ω : Type) [Fintype Ω] [Nonempty Ω] where
  /-- Deterministic `pROM` adversary executed on coin tape `ω`. -/
  adv : Ω → ROMixParallelROAdversary N w

/-- Expected cumulative state (in bits) of a randomized `pROM` adversary averaged jointly over
uniform coins `ω : Ω` and a uniform oracle `H : ROMixOracle N w`. -/
@[expose] noncomputable def RandomizedROMixParallelROAdversary.expectedCumulativeState {N w : ℕ}
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (R : RandomizedROMixParallelROAdversary N w Ω) : ℝ :=
  (∑ p : Ω × ROMixOracle N w, ((R.adv p.1).cumulativeStateOn p.2 : ℝ)) /
    (Fintype.card (Ω × ROMixOracle N w) : ℝ)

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

/-- Per-coin low-CMC probability bound lifted to a uniform round cap `R_max`. -/
private theorem romix_prom_lowCMC_prob_le_of_rounds_le {N w : ℕ} (hN : 1 ≤ N)
    {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (A : ROMixParallelROAdversary N w) {R_max q b h r_sec : ℕ}
    (hrounds : A.rounds ≤ R_max) (hq : A.IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b) (hw : h + r_sec + b ≤ w) :
    open Classical in
    ((Finset.univ.filter fun H : ROMixOracle N w =>
        A.succeeds hN idx H ∧ 640 * A.cumulativeStateOn H < h * N ^ 2).card : ℝ) /
      (Fintype.card (ROMixOracle N w) : ℝ) ≤
      (9 / 10 : ℝ) ^ N +
        ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  have hA := romix_prom_lowCMC_prob_le (h := h) hN hidx A hq hb hw
  have hr : ((A.rounds + 1 : ℕ) : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hrounds 1
  have hstep : ((A.rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤
      ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
    gcongr
  linarith

/-- Domain-separated `ROMixOracle` randomized `pROM` worst-case tail-bound step (after
[AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged single-RO bound for
`scryptROMix`): averages `romix_prom_evalGame_prob_le` over uniform coins `Ω` when every `(ω, H)`
satisfies `640 * (R.adv ω).cumulativeStateOn H < h * N²` under uniform round horizon `R_max` and
query cap `q`. -/
theorem randomized_romix_prom_evalGame_prob_le {N w : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (hN : 1 ≤ N) {idx : Cslib.BitString w → Fin N} (hidx : IsUniformIndex idx)
    (R : RandomizedROMixParallelROAdversary N w Ω) {R_max q b h r_sec : ℕ}
    (hrounds : ∀ ω : Ω, (R.adv ω).rounds ≤ R_max)
    (hq : ∀ ω : Ω, (R.adv ω).IsQueryBounded q)
    (hb : 4 * N ^ 2 * (q + 1) * (N * q + 1) ^ 2 ≤ 2 ^ b)
    (hw : h + r_sec + b ≤ w)
    (hcmc : ∀ (ω : Ω) (H : ROMixOracle N w), 640 * (R.adv ω).cumulativeStateOn H < h * N ^ 2) :
    Pr[randomizedRomixEvalGame hN idx R] ≤
      (9 / 10 : ℝ) ^ N +
        ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by
  classical
  rw [randomizedRomixEvalGame_prob_eq,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ ω : Ω, Pr[romixEvalGame hN idx (R.adv ω)]
      ≤ ∑ _ : Ω, ((9 / 10 : ℝ) ^ N +
          ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec) :=
        Finset.sum_le_sum fun ω _ => by
          have h1 := romix_prom_evalGame_prob_le hN hidx (R.adv ω) (hq ω) hb hw (hcmc ω)
          have hr : (((R.adv ω).rounds + 1 : ℕ) : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (hrounds ω) 1
          have hstep :
              (((R.adv ω).rounds + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec ≤
                ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec := by gcongr
          linarith
    _ = ((9 / 10 : ℝ) ^ N +
          ((R_max + 1 : ℕ) * (N * (N + 1) * q + 1) : ℝ) / (2 : ℝ) ^ r_sec) *
          (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (Q : α × β → Prop) :
    open Classical in
    ((Finset.univ : Finset (α × β)).filter Q).card =
      ∑ a : α, ((Finset.univ : Finset β).filter (fun b => Q (a, b))).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter,
    show (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ from rfl,
    Finset.sum_product]

/-- Domain-separated `ROMixOracle` joint-expected cumulative memory lower-bound step
(`Ω(ε · h · N²)`; after [AlwenChenPietrzakReyzinTessaro2017]; falls short of an untagged single-RO
bound for `scryptROMix`): for `ROMixOracle` (`2 * N + 1` independent domain-separated oracle slices
with random seed `V[0] = H.fill (0, ![])`), any randomized variable-length-state `pROM` adversary
`R` over uniform coins `Ω` with uniform per-coin round horizon `R_max` and query cap `q` that
solves `ROMix` with probability at least `ε` (where the error budget is at most `ε / 2`) incurs
joint expected cumulative state `E_{ω, H}[(R.adv ω).cumulativeStateOn H] ≥ ε * h * N² / 1280`. -/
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
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hO_pos : (0 : ℝ) < (Fintype.card (ROMixOracle N w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hP_pos : (0 : ℝ) < (Fintype.card (Ω × ROMixOracle N w) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hP_card : (Fintype.card (Ω × ROMixOracle N w) : ℝ) =
      (Fintype.card Ω : ℝ) * (Fintype.card (ROMixOracle N w) : ℝ) := by simp [Fintype.card_prod]
  let Win := (Finset.univ : Finset (Ω × ROMixOracle N w)).filter
    fun p => (R.adv p.1).succeeds hN idx p.2
  let WinHigh := Win.filter fun p => h * N ^ 2 ≤ 640 * (R.adv p.1).cumulativeStateOn p.2
  let WinLow := Win.filter fun p => ¬ h * N ^ 2 ≤ 640 * (R.adv p.1).cumulativeStateOn p.2
  have hWin_card : (Win.card : ℝ) =
      Pr[randomizedRomixEvalGame hN idx R] * (Fintype.card (Ω × ROMixOracle N w) : ℝ) := by
    rw [randomizedRomixEvalGame_prob_eq, hP_card, ← mul_assoc, div_mul_cancel₀ _ hΩ_pos.ne',
      Finset.sum_mul]
    simp_rw [romixEvalGame_prob_eq, div_mul_cancel₀ _ hO_pos.ne']
    have hcard : Win.card = ∑ ω : Ω, (Finset.univ.filter ((R.adv ω).succeeds hN idx)).card := by
      convert card_filter_prod_eq_sum (fun p : Ω × ROMixOracle N w =>
        (R.adv p.1).succeeds hN idx p.2)
    exact_mod_cast hcard
  have hWin_split : (Win.card : ℝ) = (WinHigh.card : ℝ) + (WinLow.card : ℝ) := by
    have hnat : WinHigh.card + WinLow.card = Win.card := by
      dsimp only [WinHigh, WinLow]
      finset_card
    exact_mod_cast hnat.symm
  have hLow_le : (WinLow.card : ℝ) ≤ (Fintype.card (Ω × ROMixOracle N w) : ℝ) * (ε / 2) := by
    have hLow_eq : WinLow.card = ∑ ω : Ω,
        (Finset.univ.filter fun H : ROMixOracle N w =>
          (R.adv ω).succeeds hN idx H ∧ 640 * (R.adv ω).cumulativeStateOn H < h * N ^ 2).card := by
      simp only [WinLow, Win, Finset.filter_filter, not_le]
      convert card_filter_prod_eq_sum (fun p : Ω × ROMixOracle N w =>
        (R.adv p.1).succeeds hN idx p.2 ∧ 640 * (R.adv p.1).cumulativeStateOn p.2 < h * N ^ 2)
    rw [hLow_eq, Nat.cast_sum, hP_card, mul_assoc]
    refine (Finset.sum_le_sum fun ω _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact (div_le_iff₀ hO_pos).mp
      ((romix_prom_lowCMC_prob_le_of_rounds_le hN hidx (R.adv ω) (hrounds ω)
        (hq ω) hb hw).trans herr) |>.trans_eq (mul_comm _ _)
  have hcmc_sum : (WinHigh.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2) ≤
      640 * ∑ p : Ω × ROMixOracle N w, ((R.adv p.1).cumulativeStateOn p.2 : ℝ) := by
    calc (WinHigh.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2)
        = ∑ _ ∈ WinHigh, ((h : ℝ) * (N : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ WinHigh, 640 * ((R.adv p.1).cumulativeStateOn p.2 : ℝ) :=
          Finset.sum_le_sum fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : Ω × ROMixOracle N w, 640 * ((R.adv p.1).cumulativeStateOn p.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ WinHigh) fun _ _ _ => by
            positivity
      _ = 640 * ∑ p : Ω × ROMixOracle N w, ((R.adv p.1).cumulativeStateOn p.2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
  have hwin_mul : ε * (Fintype.card (Ω × ROMixOracle N w) : ℝ) ≤ (Win.card : ℝ) :=
    hWin_card ▸ mul_le_mul_of_nonneg_right hwin hP_pos.le
  have hprod_ge : ((ε / 2) * (Fintype.card (Ω × ROMixOracle N w) : ℝ)) * ((h : ℝ) * (N : ℝ) ^ 2) ≤
      (WinHigh.card : ℝ) * ((h : ℝ) * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [RandomizedROMixParallelROAdversary.expectedCumulativeState, le_div_iff₀ hP_pos]
  linarith

end RandomizedPROM

end Cslib.Crypto.Protocols.Scrypt
