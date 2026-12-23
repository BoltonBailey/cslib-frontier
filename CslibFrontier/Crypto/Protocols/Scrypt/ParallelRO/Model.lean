/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO.Model
import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Domain-separated parallel random oracle model and honest evaluator for `ROMix`

This module defines a domain-separated parallel random oracle model (`pROM`) step for `ROMix`
([RFC7914], Section 5; after [AlwenChenPietrzakReyzinTessaro2017], background provenance; internal
locators not verified), together with:

1. **Uniform index extractors (`IsUniformIndex`, `lowBitsIndex`):** proving
   `isUniformIndex_lowBitsIndex` for every power-of-2 table size `2 ^ k ≤ 2 ^ w` via
   `Cslib.BitString.equivFin`.
2. **Domain-separated `ROMix` oracle (`fillChainDAG`, `ROMixOracle`, `romixFillLabel`,
   `romixMixLabel`, `romixEval`):** `2 * N + 1` independent random-oracle slices consisting of
   `1` nullary random initial seed `V[0] = H.fill (0, ![])`, `N - 1` per-vertex fill-chain random
   oracles `H.fill (v, ![x])`, and `N + 1` per-step mixing random oracles `H.mix (t, z)` computing
   `Y_0 = H.mix (0, V[N - 1])` and `Y_{i+1} = H.mix (i + 1, Y_i + V[idx Y_i])` (using canonical
   `Cslib.BitString` bitwise XOR `+`), rather than a single untagged random oracle on an
   adversary-chosen input block `B`.
3. **Variable-length-state adversaries, honest upper bound, and early-aborting witness
   (`ROMixParallelROAdversary`, `ROMixParallelROAdversary.cumulativeStateOn`, `romixEvalGame`,
   `honestROMixPROMAdversary`, `halfHonestROMixPROMAdversary`):** each `ROMixParallelROAdversary`
   executes over a finite round horizon `rounds` while retaining oracle-adaptive variable-length
   states `List Bool` (`cumulativeStateOn A H = ∑ i, (A.stateAt H i.succ).length`). The honest
   evaluator succeeds with probability `1` in `2 * N + 1` rounds, `2 * N + 1` queries, and
   cumulative state at most `(2 * N² + 3 * N + 1) * w` on every oracle `H`, while
   `halfHonestROMixPROMAdversary` wins with probability at least `1 / 2` and uses `0` cumulative
   state bits on the `V[0]_0 = true` half of the oracle space.
4. **Exact constant-fiber reparameterization (`ReparamSample`, `reparamOracle`,
   `prefixBaseOracle`):** decoupling each mixing output `Y_i` as an independent uniform `w`-bit
   string while preserving probabilities identically (`prob_reparamOracle_eq`,
   `prob_prefixBaseOracle_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.IsUniformIndex`, `Cslib.Crypto.Protocols.Scrypt.lowBitsIndex`
* `Cslib.Crypto.Protocols.Scrypt.fillChainDAG`, `Cslib.Crypto.Protocols.Scrypt.MixQuery`,
  `Cslib.Crypto.Protocols.Scrypt.MixOracle`, `Cslib.Crypto.Protocols.Scrypt.ROMixQuery`,
  `Cslib.Crypto.Protocols.Scrypt.ROMixOracle`, `Cslib.Crypto.Protocols.Scrypt.romixFillLabel`,
  `Cslib.Crypto.Protocols.Scrypt.romixMixLabel`, `Cslib.Crypto.Protocols.Scrypt.romixMixQuery`,
  `Cslib.Crypto.Protocols.Scrypt.romixEval`
* `Cslib.Crypto.Protocols.Scrypt.ROMixParallelROAdversary`,
  `Cslib.Crypto.Protocols.Scrypt.ROMixParallelROAdversary.cumulativeStateOn`,
  `Cslib.Crypto.Protocols.Scrypt.romixEvalGame`,
  `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary`,
  `Cslib.Crypto.Protocols.Scrypt.halfHonestROMixPROMAdversary`
* `Cslib.Crypto.Protocols.Scrypt.ReparamSample`, `Cslib.Crypto.Protocols.Scrypt.reparamOracle`,
  `Cslib.Crypto.Protocols.Scrypt.prefixBaseOracle`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.isUniformIndex_lowBitsIndex`
* `Cslib.Crypto.Protocols.Scrypt.romixEvalGame_prob_eq`
* `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary_rounds`,
  `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary_isQueryBounded`,
  `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary_cumulativeStateOn_le`,
  `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary_succeeds`,
  `Cslib.Crypto.Protocols.Scrypt.honestROMixPROMAdversary_evalGame_prob`,
  `Cslib.Crypto.Protocols.Scrypt.halfHonestROMixPROMAdversary_evalGame_prob_ge`,
  `Cslib.Crypto.Protocols.Scrypt.halfHonestROMixPROMAdversary_cumulativeStateOn_of_true`
* `Cslib.Crypto.Protocols.Scrypt.prob_reparamOracle_eq`,
  `Cslib.Crypto.Protocols.Scrypt.prob_prefixBaseOracle_eq`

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
open scoped NNReal

/-! ## Uniform index extractors -/

section IndexExtractors

/-- An index extractor `idx : Cslib.BitString w → Fin N` is uniform when every index `j : Fin N`
has the exact same number of preimages (`N * |idx⁻¹(j)| = 2 ^ w`). -/
@[expose] def IsUniformIndex {N w : ℕ} (idx : Cslib.BitString w → Fin N) : Prop :=
  ∀ j : Fin N, N * (Finset.univ.filter fun y : Cslib.BitString w => idx y = j).card = 2 ^ w

/-- Little-endian low-`k`-bit index extractor `Cslib.BitString w → Fin (2 ^ k)` (matching RFC 7914
`Integerify(X) mod 2^k`), defined via `Cslib.BitString.equivFin`. -/
@[expose] def lowBitsIndex (k w : ℕ) (hk : k ≤ w) (x : Cslib.BitString w) : Fin (2 ^ k) :=
  Cslib.BitString.equivFin k fun i => x ⟨i.val, by omega⟩

/-- `lowBitsIndex k w hk` is a uniform index extractor onto `Fin (2 ^ k)`. -/
theorem isUniformIndex_lowBitsIndex (k w : ℕ) (hk : k ≤ w) :
    IsUniformIndex (lowBitsIndex k w hk) := by
  intro j
  let fib := Finset.univ.filter fun y : Cslib.BitString w => lowBitsIndex k w hk y = j
  let e : {y : Cslib.BitString w // y ∈ fib} ≃ Cslib.BitString (w - k) :=
    { toFun := fun y i => y.val ⟨k + i.val, by omega⟩
      invFun := fun tail =>
        ⟨fun i => if hi : i.val < k then (Cslib.BitString.equivFin k).symm j ⟨i.val, hi⟩
          else tail ⟨i.val - k, by omega⟩, by
          have hpre : (fun m : Fin k =>
              if hi : m.val < k then (Cslib.BitString.equivFin k).symm j ⟨m.val, hi⟩
              else tail ⟨m.val - k, by omega⟩) = (Cslib.BitString.equivFin k).symm j := by
            funext m; simp [m.isLt]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change Cslib.BitString.equivFin k _ = j
            rw [hpre]; exact (Cslib.BitString.equivFin k).apply_symm_apply j⟩⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext i
        have hyj : (fun m : Fin k => y ⟨m.val, by omega⟩) =
            (Cslib.BitString.equivFin k).symm j :=
          (Cslib.BitString.equivFin k).injective (by
            simpa [fib, lowBitsIndex] using (Finset.mem_filter.mp hy).2)
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          exact (congrFun hyj ⟨i.val, hi⟩).symm
        · simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun tail => by
        funext i
        simp only [show ¬ (k + i.val < k) by omega, ↓reduceDIte]
        congr 1; ext; dsimp only; omega }
  have hcard : fib.card = 2 ^ (w - k) := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Cslib.BitString.card]
  rw [hcard, ← pow_add, Nat.add_sub_cancel' hk]

end IndexExtractors

/-! ## `ROMix` parallel random oracle model -/

section PROMModel

/-- The `N`-vertex sequential fill-chain DAG `0 → 1 → ⋯ → N - 1` (`OrderedDAG (Fin N)`). -/
@[expose] def fillChainDAG (N : ℕ) : OrderedDAG (Fin N) where
  preds v := if h : v.val = 0 then [] else [⟨v.val - 1, by omega⟩]
  preds_nodup v := by split_ifs <;> simp
  wf := Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun {u v} h => by
      split_ifs at h with hv
      · cases h
      · rcases List.mem_singleton.mp h with rfl
        change v.val - 1 < v.val; omega)
    (InvImage.wf _ wellFounded_lt)

/-- A domain-separated mixing oracle query `(tag, z)` with `tag : Fin (N + 1)` and `w`-bit input. -/
abbrev MixQuery (N w : ℕ) := Fin (N + 1) × Cslib.BitString w

/-- The mixing-phase random oracle table `MixQuery N w → BitString w`. -/
abbrev MixOracle (N w : ℕ) := MixQuery N w → Cslib.BitString w

/-- Combined query type for the `ROMix` parallel random oracle: either a fill-chain `NodeQuery`
or a domain-separated `MixQuery`. -/
abbrev ROMixQuery (N w : ℕ) := NodeQuery (fillChainDAG N) w ⊕ MixQuery N w

/-- A `ROMix` parallel random oracle consisting of an independent fill-chain oracle `fill` and
domain-separated mixing oracle `mix`. -/
@[ext]
structure ROMixOracle (N w : ℕ) : Type where
  /-- Fill-chain random oracle computing `V[0], …, V[N - 1]`. -/
  fill : Oracle (fillChainDAG N) w
  /-- Domain-separated mixing random oracle computing `Y_0, …, Y_N`. -/
  mix : MixOracle N w

/-- Equivalence `ROMixOracle N w ≃ Oracle (fillChainDAG N) w × MixOracle N w`. -/
@[expose] def ROMixOracle.equivProd (N w : ℕ) :
    ROMixOracle N w ≃ Oracle (fillChainDAG N) w × MixOracle N w where
  toFun H := (H.fill, H.mix)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeROMixOracle (N w : ℕ) : Fintype (ROMixOracle N w) :=
  Fintype.ofEquiv _ (ROMixOracle.equivProd N w).symm

instance instNonemptyROMixOracle (N w : ℕ) : Nonempty (ROMixOracle N w) :=
  ⟨⟨fun _ _ => false, fun _ _ => false⟩⟩

/-- Evaluate a `ROMixQuery` against a `ROMixOracle`. -/
@[expose] def ROMixOracle.eval {N w : ℕ} (H : ROMixOracle N w) :
    ROMixQuery N w → Cslib.BitString w
  | Sum.inl q => H.fill q
  | Sum.inr q => H.mix q

/-- Fill-table entry `V[k] = graphLabel (fillChainDAG N) H_fill k` for `k : Fin N`. -/
@[expose] noncomputable def romixFillLabel {N w : ℕ} (H_fill : Oracle (fillChainDAG N) w)
    (k : Fin N) : Cslib.BitString w :=
  graphLabel (fillChainDAG N) H_fill k

/-- Iterative mixing-state evaluation `Y_0, …, Y_N` of `ROMix` under oracle `H` and index extractor
`idx`: `Y_0 = H.mix (0, V[N - 1])` and `Y_{i+1} = H.mix (i + 1, Y_i + V[idx Y_i])`. -/
@[expose] noncomputable def romixMixLabel {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) : Fin (N + 1) → Cslib.BitString w :=
  Fin.induction
    (H.mix (0, romixFillLabel H.fill ⟨N - 1, by omega⟩))
    (fun i yPrev => H.mix (i.succ, yPrev + romixFillLabel H.fill (idx yPrev)))

@[simp] theorem romixMixLabel_zero {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) :
    romixMixLabel hN idx H 0 = H.mix (0, romixFillLabel H.fill ⟨N - 1, by omega⟩) :=
  Fin.induction_zero _ _

@[simp] theorem romixMixLabel_succ {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (i : Fin N) :
    romixMixLabel hN idx H i.succ =
      H.mix (i.succ, romixMixLabel hN idx H i.castSucc +
        romixFillLabel H.fill (idx (romixMixLabel hN idx H i.castSucc))) :=
  Fin.induction_succ _ _ i

/-- The correct mixing query `q_t` whose answer is `Y_t = romixMixLabel hN idx H t`. -/
@[expose] noncomputable def romixMixQuery {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1)) : MixQuery N w :=
  Fin.cases
    (0, romixFillLabel H.fill ⟨N - 1, by omega⟩)
    (fun i => (i.succ, romixMixLabel hN idx H i.castSucc +
      romixFillLabel H.fill (idx (romixMixLabel hN idx H i.castSucc))))
    t

@[simp] theorem romixMixQuery_fst {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1)) :
    (romixMixQuery hN idx H t).1 = t := by
  refine Fin.cases rfl (fun _ => rfl) t

/-- Evaluating `H.mix` on `romixMixQuery hN idx H t` returns `romixMixLabel hN idx H t`. -/
theorem apply_romixMixQuery {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (t : Fin (N + 1)) :
    H.mix (romixMixQuery hN idx H t) = romixMixLabel hN idx H t := by
  refine Fin.cases (by simp [romixMixQuery]) (fun i => by simp [romixMixQuery]) t

/-- Final `w`-bit output `Y_N` of `ROMix` on oracle `H`. -/
@[expose] noncomputable def romixEval {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) : Cslib.BitString w :=
  romixMixLabel hN idx H (Fin.last N)

/-- A deterministic parallel random oracle adversary for `ROMix` at cost parameter `N` and label
width `w`, executing over `rounds` parallel query rounds with oracle-adaptive variable-length
states (`List Bool`, starting from the empty state `[]`). -/
structure ROMixParallelROAdversary (N w : ℕ) where
  /-- Number of parallel oracle query rounds. -/
  rounds : ℕ
  /-- Parallel query batch submitted in round `i` from the incoming variable-length state. -/
  queries : (i : Fin rounds) → List Bool → List (ROMixQuery N w)
  /-- Variable-length state update at round `i` from incoming state and oracle responses. -/
  next : (i : Fin rounds) → List Bool → List (Cslib.BitString w) → List Bool
  /-- Final `w`-bit output extraction after the last round. -/
  output : List Bool → Cslib.BitString w

namespace ROMixParallelROAdversary

variable {N w : ℕ}

/-- Adversary state (`List Bool`) after the first `r` rounds on oracle `H` (`[]` at `r = 0`). -/
@[expose] def stateAt (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) :
    Fin (A.rounds + 1) → List Bool :=
  Fin.induction [] fun i st =>
    A.next i st ((A.queries i st).map H.eval)

@[simp] theorem stateAt_zero (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) :
    A.stateAt H 0 = [] :=
  Fin.induction_zero _ _

@[simp] theorem stateAt_succ (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w)
    (i : Fin A.rounds) :
    A.stateAt H i.succ =
      A.next i (A.stateAt H i.castSucc) ((A.queries i (A.stateAt H i.castSucc)).map H.eval) :=
  Fin.induction_succ _ _ i

/-- Oracle-dependent cumulative state complexity `∑ i, (A.stateAt H i.succ).length` in bits on
oracle `H`. -/
@[expose] def cumulativeStateOn (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) : ℕ :=
  ∑ i : Fin A.rounds, (A.stateAt H i.succ).length

/-- Query batch submitted by `A` in round `i` on oracle `H`. -/
@[expose] def queryBatch (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w)
    (i : Fin A.rounds) : List (ROMixQuery N w) :=
  A.queries i (A.stateAt H i.castSucc)

/-- Total number of oracle queries submitted by `A` across all rounds on `H`. -/
@[expose] def totalQueries (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) : ℕ :=
  ∑ i : Fin A.rounds, (A.queryBatch H i).length

/-- Adversary `A` makes at most `q` total oracle queries on every oracle `H`. -/
@[expose] def IsQueryBounded (A : ROMixParallelROAdversary N w) (q : ℕ) : Prop :=
  ∀ H : ROMixOracle N w, A.totalQueries H ≤ q

/-- Final `w`-bit output produced by `A` on oracle `H`. -/
@[expose] def evalOutput (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) :
    Cslib.BitString w :=
  A.output (A.stateAt H (Fin.last A.rounds))

/-- Adversary `A` succeeds on oracle `H` when its output equals `romixEval hN idx H`. -/
@[expose] def succeeds (A : ROMixParallelROAdversary N w) (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) : Prop :=
  A.evalOutput H = romixEval hN idx H

/-- Express `cumulativeStateOn` as an indexed sum over `r ∈ Finset.Icc 1 A.rounds`. -/
theorem cumulativeStateOn_eq_sum_Icc (A : ROMixParallelROAdversary N w) (H : ROMixOracle N w) :
    A.cumulativeStateOn H =
      ∑ r ∈ Finset.Icc 1 A.rounds,
        if hr : r ≤ A.rounds then (A.stateAt H ⟨r, by omega⟩).length else 0 := by
  rw [cumulativeStateOn]
  refine Finset.sum_nbij (fun i : Fin A.rounds => i.val + 1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
    exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    have hle : i.val + 1 ≤ A.rounds := i.isLt
    simp only [hle, ↓reduceDIte]
    rfl

end ROMixParallelROAdversary

/-- The `ROMix` parallel random oracle evaluation game: sample `H` uniformly from `ROMixOracle N w`
and test whether `A` outputs `romixEval hN idx H`. -/
noncomputable def romixEvalGame {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) : Game :=
  open Classical in do
    let H ← PMF.uniformOfFintype (ROMixOracle N w)
    return decide (A.succeeds hN idx H)

/-- Real-valued success probability of `romixEvalGame` as the fraction of succeeding oracles. -/
theorem romixEvalGame_prob_eq {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (A : ROMixParallelROAdversary N w) :
    open Classical in
    Pr[romixEvalGame hN idx A] =
      ((Finset.univ.filter (A.succeeds hN idx)).card : ℝ) /
        (Fintype.card (ROMixOracle N w) : ℝ) := by
  classical
  have hmass :
      romixEvalGame hN idx A true =
        ((Finset.univ.filter (A.succeeds hN idx)).card : ENNReal) /
          (Fintype.card (ROMixOracle N w) : ENNReal) := by
    simp only [romixEvalGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
      eq_comm (a := true), decide_eq_true_eq]
    rw [div_eq_mul_inv, ← Finset.sum_boole, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : A.succeeds hN idx H <;> simp [hH]
  change (romixEvalGame hN idx A true).toReal = _
  rw [hmass, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end PROMModel

/-! ## Honest `pROM` evaluator for `ROMix` (matching `O(N² w)` upper bound) -/

section HonestPROM

/-- Number of `w`-bit blocks stored after round `i : Fin (2 * N + 1)` by the honest evaluator:
`i + 1` during Phase 1 (`i < N`), `N + 1` during Phase 2 (`N ≤ i < 2 * N`), and `1` at the final
round `2 * N`. -/
private def honestBlockCount (N : ℕ) (i : Fin (2 * N + 1)) : ℕ :=
  if i.val < N then i.val + 1
  else if i.val < 2 * N then N + 1
  else 1

/-- Number of `w`-bit blocks entering step `r : Fin (2 * N + 2)` in the honest evaluator. -/
private def honestInBlocks (N : ℕ) (r : Fin (2 * N + 2)) : ℕ :=
  Fin.cases 0 (fun i => honestBlockCount N i) r

/-- Pack `k` `w`-bit blocks into a `List Bool` of exact length `k * w`. -/
private def honestPack {w : ℕ} (k : ℕ) (vec : Fin k → Cslib.BitString w) : List Bool :=
  List.ofFn (Cslib.BitString.blocksEquiv.symm vec)

/-- Unpack the state entering step `r` of `honestROMixPROMAdversary` from `List Bool`. -/
private def honestUnpack {N w : ℕ} (r : Fin (2 * N + 2)) (st : List Bool) :
    Fin (honestInBlocks N r) → Cslib.BitString w :=
  Cslib.BitString.block fun idx : Fin (honestInBlocks N r * w) => st.getD idx.val false

private theorem length_honestPack {w : ℕ} (k : ℕ) (vec : Fin k → Cslib.BitString w) :
    (honestPack k vec).length = k * w :=
  List.length_ofFn

private theorem honestUnpack_succ_honestPack {N w : ℕ} (i : Fin (2 * N + 1))
    (vec : Fin (honestBlockCount N i) → Cslib.BitString w) :
    honestUnpack i.succ (honestPack (honestBlockCount N i) vec) = vec := by
  funext k
  have hb : (fun idx : Fin (honestBlockCount N i * w) =>
      (honestPack (honestBlockCount N i) vec).getD idx.val false) =
      Cslib.BitString.blocksEquiv.symm vec := by
    funext idx
    simp only [honestPack, List.getD_eq_getElem?_getD, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
      Option.getD_some]
  change Cslib.BitString.block (fun idx : Fin (honestBlockCount N i * w) =>
    (honestPack (honestBlockCount N i) vec).getD idx.val false) k = vec k
  rw [hb, Cslib.BitString.block_blocksEquiv_symm]

private theorem honestInBlocks_pred_lt {N : ℕ} {i : Fin (2 * N + 1)} (hi0 : i.val ≠ 0) :
    honestInBlocks N i.castSucc = honestBlockCount N ⟨i.val - 1, by omega⟩ := by
  have heq : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin (2 * N + 1)).succ :=
    Fin.ext (by simp; omega)
  rw [heq]; rfl

/-- The standard honest `pROM` evaluator for `ROMix`: runs `N` fill-chain rounds storing `V[0..k]`,
one transition round computing `Y_0 = H.mix (0, V[N - 1])`, and `N` mixing rounds computing
`Y_{i+1} = H.mix (i + 1, Y_i + V[idx Y_i])` while holding `V[0..N-1]` and `Y_i`. -/
def honestROMixPROMAdversary {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) : ROMixParallelROAdversary N w where
  rounds := 2 * N + 1
  queries := fun i st =>
    let vec := honestUnpack (N := N) (w := w) i.castSucc st
    if hi : i.val < N then
      [Sum.inl ⟨⟨i.val, hi⟩, fun _ =>
        if hi0 : i.val = 0 then fun _ => false
        else vec ⟨i.val - 1, by
          rw [honestInBlocks_pred_lt hi0]
          simp [honestBlockCount, show i.val - 1 < N by omega]⟩⟩]
    else if hi2 : i.val = N then
      [Sum.inr (0, vec ⟨N - 1, by
        rw [honestInBlocks_pred_lt (by omega)]
        simp [honestBlockCount, hi2, show N - 1 < N by omega]⟩)]
    else
      have hprev : honestInBlocks N i.castSucc = N + 1 := by
        rw [honestInBlocks_pred_lt (by omega)]
        simp [honestBlockCount, show ¬ (i.val - 1 < N) by omega, show i.val - 1 < 2 * N by omega]
      let yCur := vec ⟨N, by omega⟩
      let vIdx := vec ⟨(idx yCur).val, by omega⟩
      [Sum.inr (⟨i.val - N, by omega⟩, yCur + vIdx)]
  next := fun i st ans =>
    let vec := honestUnpack (N := N) (w := w) i.castSucc st
    let yNew := ans.headD (fun _ => false)
    honestPack (honestBlockCount N i) fun k : Fin (honestBlockCount N i) =>
      if hi : i.val < N then
        if hk : k.val < i.val then
          vec ⟨k.val, by
            rw [honestInBlocks_pred_lt (by omega)]
            simp [honestBlockCount, show i.val - 1 < N by omega]; omega⟩
        else yNew
      else if hi2 : i.val < 2 * N then
        if hk : k.val < N then
          vec ⟨k.val, by
            rw [honestInBlocks_pred_lt (by omega)]
            have h2 : i.val - 1 < 2 * N := by omega
            by_cases h1 : i.val - 1 < N <;> simp [honestBlockCount, h1, h2] <;> omega⟩
        else yNew
      else yNew
  output := fun st =>
    let vec := honestUnpack (N := N) (w := w) (Fin.last (2 * N + 1)) st
    vec ⟨0, by
      have : Fin.last (2 * N + 1) = (⟨2 * N, by omega⟩ : Fin (2 * N + 1)).succ := Fin.ext (by simp)
      rw [this]; change 0 < honestBlockCount N ⟨2 * N, by omega⟩
      simp [honestBlockCount, show ¬ (2 * N < N) by omega]⟩

/-- The honest `ROMix` `pROM` evaluator runs in `2 * N + 1` rounds. -/
@[simp] theorem honestROMixPROMAdversary_rounds {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) :
    (honestROMixPROMAdversary hN idx).rounds = 2 * N + 1 := by rfl

/-- The honest `ROMix` `pROM` evaluator makes at most `2 * N + 1` total queries. -/
theorem honestROMixPROMAdversary_isQueryBounded {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) :
    (honestROMixPROMAdversary hN idx).IsQueryBounded (2 * N + 1) := by
  intro H
  rw [ROMixParallelROAdversary.totalQueries]
  change ∑ i : Fin (2 * N + 1), ((honestROMixPROMAdversary hN idx).queryBatch H i).length ≤
    2 * N + 1
  have h1 : ∀ i : Fin (2 * N + 1),
      ((honestROMixPROMAdversary hN idx).queryBatch H i).length = 1 := fun i => by
    simp only [ROMixParallelROAdversary.queryBatch, honestROMixPROMAdversary]
    split_ifs <;> rfl
  simp [h1]

private theorem honestROMix_stateAt_succ_length {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (i : Fin (2 * N + 1)) :
    ((honestROMixPROMAdversary hN idx).stateAt H i.succ).length = honestBlockCount N i * w :=
  (congrArg List.length
    (ROMixParallelROAdversary.stateAt_succ (honestROMixPROMAdversary hN idx) H i)).trans
    (length_honestPack _ _)

/-- The honest `ROMix` `pROM` evaluator uses cumulative state at most `(2 * N² + 3 * N + 1) * w`
on every oracle `H`. -/
theorem honestROMixPROMAdversary_cumulativeStateOn_le {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) :
    (honestROMixPROMAdversary hN idx).cumulativeStateOn H ≤ (2 * N ^ 2 + 3 * N + 1) * w := by
  rw [ROMixParallelROAdversary.cumulativeStateOn]
  change ∑ i : Fin (2 * N + 1),
      ((honestROMixPROMAdversary hN idx).stateAt H i.succ).length ≤
    (2 * N ^ 2 + 3 * N + 1) * w
  simp_rw [honestROMix_stateAt_succ_length]
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right w ?_
  calc ∑ i : Fin (2 * N + 1), honestBlockCount N i
      ≤ ∑ _ : Fin (2 * N + 1), (N + 1) := Finset.sum_le_sum fun i _ => by
          unfold honestBlockCount; split_ifs <;> omega
    _ = (2 * N + 1) * (N + 1) := by simp
    _ ≤ 2 * N ^ 2 + 3 * N + 1 := by nlinarith

private theorem honestROMix_fill_ans {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (H : ROMixOracle N w) (i : Fin (2 * N + 1)) (hi : i.val < N)
    (hprev : ∀ (k : Fin (honestInBlocks N i.castSucc)) (hk : k.val < N),
      honestUnpack i.castSucc ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc) k =
        romixFillLabel H.fill ⟨k.val, hk⟩) :
    (((honestROMixPROMAdversary hN idx).queries i
      ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc)).map H.eval).headD
        (fun _ => false) = romixFillLabel H.fill ⟨i.val, hi⟩ := by
  set st := (honestROMixPROMAdversary hN idx).stateAt H i.castSucc
  change (((honestROMixPROMAdversary hN idx).queries i st).map H.eval).headD (fun _ => false) =
    romixFillLabel H.fill ⟨i.val, hi⟩
  dsimp only [honestROMixPROMAdversary]
  simp only [hi, ↓reduceDIte, List.map_cons, List.map_nil, List.headD_cons, ROMixOracle.eval]
  have hq :
      (⟨⟨i.val, hi⟩, fun _ =>
        if hi0 : i.val = 0 then fun _ => false
        else honestUnpack i.castSucc st ⟨i.val - 1, by
          rw [honestInBlocks_pred_lt hi0]
          simp [honestBlockCount, show i.val - 1 < N by omega]⟩⟩ :
        NodeQuery (fillChainDAG N) w) = correctQuery (fillChainDAG N) H.fill ⟨i.val, hi⟩ := by
    ext
    · rfl
    · refine heq_of_eq (funext fun j => ?_)
      have hne0 : i.val ≠ 0 := by
        intro h0; have hlen := j.isLt; simp [fillChainDAG, h0] at hlen
      simp only [hne0, ↓reduceDIte, correctQuery]
      have hj0 : j.val = 0 := by
        have hlen := j.isLt; simp [fillChainDAG, hne0] at hlen; omega
      have hpred : (fillChainDAG N).preds ⟨i.val, hi⟩ = [⟨i.val - 1, by omega⟩] := by
        simp [fillChainDAG, hne0]
      have hget : ((fillChainDAG N).preds ⟨i.val, hi⟩)[j.val] = ⟨i.val - 1, by omega⟩ := by
        simp [hpred, hj0]
      rw [hget]
      exact hprev ⟨i.val - 1, by
        rw [honestInBlocks_pred_lt hne0]
        simp [honestBlockCount, show i.val - 1 < N by omega]⟩ (by dsimp only; omega)
  rw [hq, apply_correctQuery (fillChainDAG N) H.fill ⟨i.val, hi⟩]
  rfl

private theorem honestROMix_mix_ans {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (H : ROMixOracle N w) (i : Fin (2 * N + 1)) (hi : ¬ i.val < N)
    (hfill : ∀ (k : Fin (honestInBlocks N i.castSucc)) (hk : k.val < N),
      honestUnpack i.castSucc ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc) k =
        romixFillLabel H.fill ⟨k.val, hk⟩)
    (hmix : ∀ (hgt : N < i.val) (hN_lt : N < honestInBlocks N i.castSucc),
      honestUnpack i.castSucc ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc) ⟨N, hN_lt⟩ =
        romixMixLabel hN idx H ⟨i.val - (N + 1), by omega⟩) :
    (((honestROMixPROMAdversary hN idx).queries i
      ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc)).map H.eval).headD
        (fun _ => false) = romixMixLabel hN idx H ⟨i.val - N, by omega⟩ := by
  set st := (honestROMixPROMAdversary hN idx).stateAt H i.castSucc
  change (((honestROMixPROMAdversary hN idx).queries i st).map H.eval).headD (fun _ => false) =
    romixMixLabel hN idx H ⟨i.val - N, by omega⟩
  dsimp only [honestROMixPROMAdversary]
  simp only [hi, ↓reduceDIte]
  by_cases hi2 : i.val = N
  · simp only [hi2, ↓reduceDIte, List.map_cons, List.map_nil, List.headD_cons, ROMixOracle.eval]
    have hv := hfill ⟨N - 1, by
      rw [honestInBlocks_pred_lt (by omega)]
      simp [honestBlockCount, hi2, show N - 1 < N by omega]⟩ (by dsimp only; omega)
    rw [hv, show (⟨N - N, by omega⟩ : Fin (N + 1)) = 0 by ext; simp, romixMixLabel_zero]
  · simp only [hi2, ↓reduceDIte, List.map_cons, List.map_nil, List.headD_cons, ROMixOracle.eval]
    have hprev_eq : honestInBlocks N i.castSucc = N + 1 := by
      rw [honestInBlocks_pred_lt (by omega)]
      simp [honestBlockCount, show ¬ (i.val - 1 < N) by omega, show i.val - 1 < 2 * N by omega]
    have hy := hmix (by omega) (by omega)
    have hv : honestUnpack i.castSucc st
        ⟨(idx (honestUnpack i.castSucc st ⟨N, by omega⟩)).val, by omega⟩ =
        romixFillLabel H.fill (idx (honestUnpack i.castSucc st ⟨N, by omega⟩)) :=
      hfill ⟨(idx (honestUnpack i.castSucc st ⟨N, by omega⟩)).val, by omega⟩ (idx _).isLt
    rw [hv, hy]
    let m : Fin N := ⟨i.val - (N + 1), by omega⟩
    have hm1 : (⟨i.val - N, by omega⟩ : Fin (N + 1)) = m.succ := Fin.ext (by simp [m]; omega)
    have hm2 : (⟨i.val - (N + 1), by omega⟩ : Fin (N + 1)) = m.castSucc := Fin.ext (by simp [m])
    rw [hm1, hm2, romixMixLabel_succ]

private theorem honestROMix_state_inv {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (H : ROMixOracle N w) (r : Fin (2 * N + 2)) :
    let vec := honestUnpack (N := N) (w := w) r ((honestROMixPROMAdversary hN idx).stateAt H r)
    (∀ (k : Fin (honestInBlocks N r)), r.val ≤ 2 * N → ∀ (hk : k.val < N),
        vec k = romixFillLabel H.fill ⟨k.val, hk⟩) ∧
    (∀ (hk : N < r.val) (h2 : r.val ≤ 2 * N) (hN_lt : N < honestInBlocks N r),
        vec ⟨N, hN_lt⟩ = romixMixLabel hN idx H ⟨r.val - (N + 1), by omega⟩) ∧
    (r.val = 2 * N + 1 → ∀ (h0 : 0 < honestInBlocks N r),
        vec ⟨0, h0⟩ = romixEval hN idx H) := by
  refine Fin.induction ?_ ?_ r
  · refine ⟨fun k => Fin.elim0 k, ?_, ?_⟩ <;> simp [honestInBlocks]
  · intro i ih
    let A := honestROMixPROMAdversary hN idx
    have hst := ROMixParallelROAdversary.stateAt_succ A H i
    have hstep_unpack : ∀ k : Fin (honestBlockCount N i),
        honestUnpack (N := N) (w := w) i.succ (A.stateAt H i.succ) k =
          (if hi : i.val < N then
            if hk : k.val < i.val then
              honestUnpack (N := N) (w := w) i.castSucc (A.stateAt H i.castSucc) ⟨k.val, by
                rw [honestInBlocks_pred_lt (by omega)]
                simp [honestBlockCount, show i.val - 1 < N by omega]
                omega⟩
            else ((A.queries i (A.stateAt H i.castSucc)).map H.eval).headD (fun _ => false)
          else if hi2 : i.val < 2 * N then
            if hk : k.val < N then
              honestUnpack (N := N) (w := w) i.castSucc (A.stateAt H i.castSucc) ⟨k.val, by
                rw [honestInBlocks_pred_lt (by omega)]
                have h2 : i.val - 1 < 2 * N := by omega
                by_cases h1 : i.val - 1 < N <;> simp [honestBlockCount, h1, h2] <;> omega⟩
            else ((A.queries i (A.stateAt H i.castSucc)).map H.eval).headD (fun _ => false)
          else ((A.queries i (A.stateAt H i.castSucc)).map H.eval).headD (fun _ => false)) :=
      fun k => (congrArg (fun b => honestUnpack (N := N) (w := w) i.succ b k) hst).trans
        (congrFun (honestUnpack_succ_honestPack i _) k)
    refine ⟨?_, ?_, ?_⟩
    · intro k hle hkN
      refine (hstep_unpack k).trans ?_
      by_cases hi : i.val < N
      · simp only [hi, ↓reduceDIte]
        split_ifs with hki
        · exact ih.1 ⟨k.val, _⟩ (by simp; omega) hkN
        · have heq : (⟨i.val, hi⟩ : Fin N) = ⟨k.val, hkN⟩ := Fin.ext (by
            have hklt : k.val < i.val + 1 := by
              simpa [honestInBlocks, honestBlockCount, hi] using k.isLt
            dsimp only; omega)
          rw [← heq]
          exact honestROMix_fill_ans hN idx H i hi (fun m hm => ih.1 m (by simp; omega) hm)
      · have hi2 : i.val < 2 * N := by simp at hle; omega
        simp only [hi, hi2, hkN, ↓reduceDIte]
        exact ih.1 ⟨k.val, _⟩ (by simp; omega) hkN
    · intro hgt hle hN_lt
      refine (hstep_unpack ⟨N, hN_lt⟩).trans ?_
      have hi : ¬ i.val < N := by simp at hgt; omega
      have hi2 : i.val < 2 * N := by simp at hle; omega
      simp only [hi, hi2, lt_irrefl N, ↓reduceDIte]
      rw [show (⟨i.succ.val - (N + 1), by omega⟩ : Fin (N + 1)) = ⟨i.val - N, by omega⟩ from
        Fin.ext (by simp)]
      exact honestROMix_mix_ans hN idx H i hi (fun m hm => ih.1 m (by simp; omega) hm)
        (fun hgt' hN' => ih.2.1 (by simp; omega) (by simp; omega) hN')
    · intro hlast h0
      refine (hstep_unpack ⟨0, h0⟩).trans ?_
      have hi : ¬ i.val < N := by simp at hlast; omega
      have hi2 : ¬ i.val < 2 * N := by simp at hlast; omega
      simp only [hi, hi2, ↓reduceDIte]
      rw [romixEval, ← show (⟨i.val - N, by omega⟩ : Fin (N + 1)) = Fin.last N from by
        ext; simp at hlast ⊢; omega]
      exact honestROMix_mix_ans hN idx H i hi (fun m hm => ih.1 m (by simp; omega) hm)
        (fun hgt' hN' => ih.2.1 (by simp; omega) (by simp; omega) hN')

/-- The honest `ROMix` `pROM` evaluator succeeds on every oracle `H`. -/
theorem honestROMixPROMAdversary_succeeds {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) :
    (honestROMixPROMAdversary hN idx).succeeds hN idx H :=
  (honestROMix_state_inv hN idx H (Fin.last (2 * N + 1))).2.2 (by simp) (by
    have : Fin.last (2 * N + 1) = (⟨2 * N, by omega⟩ : Fin (2 * N + 1)).succ := Fin.ext (by simp)
    rw [this]; change 0 < honestBlockCount N ⟨2 * N, by omega⟩
    simp [honestBlockCount, show ¬ (2 * N < N) by omega])

/-- The honest `ROMix` `pROM` evaluator wins `romixEvalGame` with probability `1`. -/
theorem honestROMixPROMAdversary_evalGame_prob {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) :
    Pr[romixEvalGame hN idx (honestROMixPROMAdversary hN idx)] = 1 := by
  classical
  rw [romixEvalGame_prob_eq]
  have hcard :
      (Finset.univ.filter ((honestROMixPROMAdversary hN idx).succeeds hN idx)).card =
        Fintype.card (ROMixOracle N w) := by
    simp [honestROMixPROMAdversary_succeeds]
  rw [hcard, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Variable-length early-aborting `pROM` evaluator for `ROMix`: queries `V[0]` in round `0`, runs
`honestROMixPROMAdversary` when bit `0` of `V[0]` is `false` (probability `1 / 2`), and otherwise
immediately discards its state (`[]`, `0` bits) and makes `0` further queries across all remaining
rounds. Demonstrates genuinely oracle-adaptive `List Bool` state lengths (`0` cumulative state bits
on half of the oracle space). -/
def halfHonestROMixPROMAdversary {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) : ROMixParallelROAdversary N w where
  rounds := 2 * N + 1
  queries := fun i st =>
    if i.val = 0 then (honestROMixPROMAdversary hN idx).queries i st
    else if st.isEmpty then []
    else (honestROMixPROMAdversary hN idx).queries i st
  next := fun i st ans =>
    if i.val = 0 then
      if (ans.headD (fun _ => false)) ⟨0, hw⟩ = false then
        (honestROMixPROMAdversary hN idx).next i st ans
      else []
    else if st.isEmpty then []
    else (honestROMixPROMAdversary hN idx).next i st ans
  output := fun st =>
    if st.isEmpty then fun _ => false else (honestROMixPROMAdversary hN idx).output st

/-- `halfHonestROMixPROMAdversary` runs over a `(2 * N + 1)`-round horizon. -/
@[simp] theorem halfHonestROMixPROMAdversary_rounds {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) :
    (halfHonestROMixPROMAdversary hN hw idx).rounds = 2 * N + 1 := by rfl

/-- `halfHonestROMixPROMAdversary` makes at most `2 * N + 1` total queries on every oracle `H`. -/
theorem halfHonestROMixPROMAdversary_isQueryBounded {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) :
    (halfHonestROMixPROMAdversary hN hw idx).IsQueryBounded (2 * N + 1) := by
  intro H
  rw [ROMixParallelROAdversary.totalQueries]
  calc ∑ i : Fin (2 * N + 1), ((halfHonestROMixPROMAdversary hN hw idx).queryBatch H i).length
      ≤ ∑ _ : Fin (2 * N + 1), 1 := Finset.sum_le_sum fun i _ => by
          dsimp only [ROMixParallelROAdversary.queryBatch, halfHonestROMixPROMAdversary]
          split_ifs <;> simp [honestROMixPROMAdversary] <;> split_ifs <;> simp
    _ = 2 * N + 1 := by simp

private theorem honestROMix_round0_headD {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    (H : ROMixOracle N w) :
    (((honestROMixPROMAdversary hN idx).queries (0 : Fin (2 * N + 1)) []).map H.eval).headD
      (fun _ => false) = romixFillLabel H.fill ⟨0, hN⟩ :=
  honestROMix_fill_ans hN idx H (0 : Fin (2 * N + 1)) hN (fun k => Fin.elim0 k)

private theorem honestROMix_stateAt_succ_isEmpty {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) (H : ROMixOracle N w) (i : Fin (2 * N + 1)) :
    ((honestROMixPROMAdversary hN idx).stateAt H i.succ).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, honestROMix_stateAt_succ_length]
  have hbc : 1 ≤ honestBlockCount N i := by unfold honestBlockCount; split_ifs <;> omega
  exact Nat.mul_pos hbc hw

private theorem halfHonest_stateAt_of_false {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) {H : ROMixOracle N w}
    (hbit : romixFillLabel H.fill ⟨0, hN⟩ ⟨0, hw⟩ = false) (r : Fin (2 * N + 2)) :
    (halfHonestROMixPROMAdversary hN hw idx).stateAt H r =
      (honestROMixPROMAdversary hN idx).stateAt H r := by
  refine Fin.induction rfl (fun i ih => ?_) r
  refine (ROMixParallelROAdversary.stateAt_succ
    (halfHonestROMixPROMAdversary hN hw idx) H i).trans
    (Eq.trans ?_ (ROMixParallelROAdversary.stateAt_succ
      (honestROMixPROMAdversary hN idx) H i).symm)
  refine (congrArg (fun st => (halfHonestROMixPROMAdversary hN hw idx).next i st
    (((halfHonestROMixPROMAdversary hN hw idx).queries i st).map H.eval)) ih).trans ?_
  dsimp only [halfHonestROMixPROMAdversary]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    rw [hi_eq]
    have hst0 : (honestROMixPROMAdversary hN idx).stateAt H (0 : Fin (2 * N + 1)).castSucc = [] :=
      rfl
    simp only [hst0, Fin.val_zero, ↓reduceIte, honestROMix_round0_headD, hbit]
    rfl
  · have hpred : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin (2 * N + 1)).succ :=
      Fin.ext (by simp; omega)
    have hne : ((honestROMixPROMAdversary hN idx).stateAt H i.castSucc).isEmpty = false := by
      rw [hpred]; exact honestROMix_stateAt_succ_isEmpty hN hw idx H _
    simp only [hi0, hne, ↓reduceIte, Bool.false_eq_true]
    rfl

/-- When bit `0` of `V[0]` is `true`, `halfHonestROMixPROMAdversary` aborts after round `0` and
incurs `0` cumulative state bits across the entire execution. -/
theorem halfHonestROMixPROMAdversary_cumulativeStateOn_of_true {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) {H : ROMixOracle N w}
    (hbit : romixFillLabel H.fill ⟨0, hN⟩ ⟨0, hw⟩ = true) :
    (halfHonestROMixPROMAdversary hN hw idx).cumulativeStateOn H = 0 := by
  have hst : ∀ r : Fin (2 * N + 2),
      (halfHonestROMixPROMAdversary hN hw idx).stateAt H r = [] := by
    intro r
    refine Fin.induction rfl (fun i ih => ?_) r
    refine (ROMixParallelROAdversary.stateAt_succ
      (halfHonestROMixPROMAdversary hN hw idx) H i).trans ?_
    refine (congrArg (fun st => (halfHonestROMixPROMAdversary hN hw idx).next i st
      (((halfHonestROMixPROMAdversary hN hw idx).queries i st).map H.eval)) ih).trans ?_
    dsimp only [halfHonestROMixPROMAdversary]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq]
      simp only [Fin.val_zero, ↓reduceIte, honestROMix_round0_headD, hbit, Bool.true_eq_false]
    · simp only [hi0, ↓reduceIte]
      rfl
  rw [ROMixParallelROAdversary.cumulativeStateOn]
  exact Finset.sum_eq_zero fun i _ => by
    change ((halfHonestROMixPROMAdversary hN hw idx).stateAt H i.succ).length = 0
    rw [hst i.succ]; rfl

/-- `halfHonestROMixPROMAdversary` succeeds whenever bit `0` of `V[0]` is `false`. -/
theorem halfHonestROMixPROMAdversary_succeeds_of_false {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) {H : ROMixOracle N w}
    (hbit : romixFillLabel H.fill ⟨0, hN⟩ ⟨0, hw⟩ = false) :
    (halfHonestROMixPROMAdversary hN hw idx).succeeds hN idx H := by
  have hst := halfHonest_stateAt_of_false hN hw idx hbit (Fin.last (2 * N + 1))
  change (halfHonestROMixPROMAdversary hN hw idx).output
    ((halfHonestROMixPROMAdversary hN hw idx).stateAt H (Fin.last (2 * N + 1))) =
    romixEval hN idx H
  rw [hst]
  have hlast : Fin.last (2 * N + 1) = (⟨2 * N, by omega⟩ : Fin (2 * N + 1)).succ :=
    Fin.ext (by simp)
  have hne : ((honestROMixPROMAdversary hN idx).stateAt H (Fin.last (2 * N + 1))).isEmpty =
      false := by
    rw [hlast]; exact honestROMix_stateAt_succ_isEmpty hN hw idx H _
  dsimp only [halfHonestROMixPROMAdversary]
  rw [hne]
  exact honestROMixPROMAdversary_succeeds hN idx H

/-- `halfHonestROMixPROMAdversary` wins `romixEvalGame` with probability at least `1 / 2`. -/
theorem halfHonestROMixPROMAdversary_evalGame_prob_ge {N w : ℕ} (hN : 1 ≤ N) (hw : 1 ≤ w)
    (idx : Cslib.BitString w → Fin N) :
    (1 / 2 : ℝ) ≤ Pr[romixEvalGame hN idx (halfHonestROMixPROMAdversary hN hw idx)] := by
  classical
  rw [romixEvalGame_prob_eq]
  let q₀ : NodeQuery (fillChainDAG N) w :=
    ⟨⟨0, hN⟩, fun i => absurd i.isLt (by simp [fillChainDAG])⟩
  have hlbl : ∀ H : ROMixOracle N w, romixFillLabel H.fill ⟨0, hN⟩ = H.fill q₀ := fun H => by
    rw [romixFillLabel, graphLabel_eq]
    congr 1; ext; · rfl
    · exact heq_of_eq (funext fun i => absurd i.isLt (by simp [fillChainDAG]))
  let flip (H : ROMixOracle N w) : ROMixOracle N w :=
    ⟨Function.update H.fill q₀ (Function.update (H.fill q₀) ⟨0, hw⟩ (!(H.fill q₀ ⟨0, hw⟩))), H.mix⟩
  have hflip_inv : Function.Involutive flip := fun H => by
    refine ROMixOracle.ext (funext fun q => ?_) rfl
    by_cases hq : q = q₀
    · subst hq
      simp only [flip, Function.update_self]
      funext j
      by_cases hj : j = ⟨0, hw⟩
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · simp [flip, Function.update_of_ne hq]
  let F := Finset.univ.filter fun H : ROMixOracle N w => H.fill q₀ ⟨0, hw⟩ = false
  have hcover : (Finset.univ : Finset (ROMixOracle N w)) ⊆ F ∪ F.image flip := fun H _ => by
    rw [Finset.mem_union]
    cases h : H.fill q₀ ⟨0, hw⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · refine Or.inr (Finset.mem_image.mpr ⟨flip H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        hflip_inv H⟩)
      simp [flip, h]
  have hhalf : Fintype.card (ROMixOracle N w) ≤ 2 * F.card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le F (F.image flip))
    have h2 : (F.image flip).card = F.card := Finset.card_image_of_injective F hflip_inv.injective
    rw [Finset.card_univ, h2] at h1; omega
  have hsub : F ⊆ Finset.univ.filter
      ((halfHonestROMixPROMAdversary hN hw idx).succeeds hN idx) := fun H hH =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      halfHonestROMixPROMAdversary_succeeds_of_false hN hw idx
        (by rw [hlbl]; exact (Finset.mem_filter.mp hH).2)⟩
  have hle : Fintype.card (ROMixOracle N w) ≤
      2 * (Finset.univ.filter ((halfHonestROMixPROMAdversary hN hw idx).succeeds hN idx)).card :=
    hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
  have hle' : 1 * Fintype.card (ROMixOracle N w) ≤
      (Finset.univ.filter ((halfHonestROMixPROMAdversary hN hw idx).succeeds hN idx)).card * 2 := by
    omega
  exact_mod_cast hle'

end HonestPROM

/-! ## Exact constant-fiber reparameterization of `ROMixOracle` -/

section Reparameterization

/-- Reparameterized sample: fill oracle `fill`, background mixing oracle `bg`, and `N + 1`
independent uniform mixing outputs `mixOut`. -/
@[ext]
structure ReparamSample (N w : ℕ) : Type where
  /-- Fill-chain random oracle. -/
  fill : Oracle (fillChainDAG N) w
  /-- Background mixing oracle queried outside the secret evaluation inputs. -/
  bg : MixOracle N w
  /-- Independent uniform outputs `Y_0, …, Y_N` planted at the evaluation inputs. -/
  mixOut : Fin (N + 1) → Cslib.BitString w

/-- Equivalence between `ReparamSample N w` and its product of fields. -/
@[expose] def ReparamSample.equivProd (N w : ℕ) :
    ReparamSample N w ≃
      Oracle (fillChainDAG N) w × MixOracle N w × (Fin (N + 1) → Cslib.BitString w) where
  toFun s := (s.fill, s.bg, s.mixOut)
  invFun := fun (fill, bg, mixOut) => ⟨fill, bg, mixOut⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeReparamSample (N w : ℕ) : Fintype (ReparamSample N w) :=
  Fintype.ofEquiv _ (ReparamSample.equivProd N w).symm

instance instNonemptyReparamSample (N w : ℕ) : Nonempty (ReparamSample N w) :=
  ⟨⟨fun _ _ => false, fun _ _ => false, fun _ _ => false⟩⟩

/-- The input payload `mixInputFromY` at tag `t : Fin (N + 1)` computed solely from `H_fill` and
`Y 0, …, Y (t - 1)`. -/
@[expose] noncomputable def mixInputFromY {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (H_fill : Oracle (fillChainDAG N) w)
    (Y : Fin (N + 1) → Cslib.BitString w) (t : Fin (N + 1)) : Cslib.BitString w :=
  Fin.cases
    (romixFillLabel H_fill ⟨N - 1, by omega⟩)
    (fun i => Y i.castSucc + romixFillLabel H_fill (idx (Y i.castSucc)))
    t

/-- Unified cutoff reparameterization: plants `s.mixOut t` at `(t, mixInputFromY ... t)` on tags
`t < m` and falls back to `s.bg` elsewhere (`m = N + 1` is `reparamOracle`, `m = i.val` is
`prefixBaseOracle`). -/
private noncomputable def prefixOracleAt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (m : ℕ) : ROMixOracle N w where
  fill := s.fill
  mix := fun q =>
    if q.1.val < m then
      if q.2 = mixInputFromY hN idx s.fill s.mixOut q.1 then s.mixOut q.1 else s.bg q
    else s.bg q

/-- Reconstruct the mixing oracle from a `ReparamSample` by planting `s.mixOut t` at
`(t, mixInputFromY ... t)` and falling back to `s.bg` elsewhere. -/
@[expose] noncomputable def reparamOracle {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) : ROMixOracle N w where
  fill := s.fill
  mix := fun q =>
    if q.2 = mixInputFromY hN idx s.fill s.mixOut q.1 then s.mixOut q.1 else s.bg q

/-- Prefix-base mixing oracle at step `i : Fin N`: agrees with `reparamOracle` on tags `< i` and
with `s.bg` on tags `≥ i`. -/
@[expose] noncomputable def prefixBaseOracle {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (i : Fin N) : ROMixOracle N w where
  fill := s.fill
  mix := fun q =>
    if q.1.val < i.val then
      if q.2 = mixInputFromY hN idx s.fill s.mixOut q.1 then s.mixOut q.1 else s.bg q
    else s.bg q

private theorem reparamOracle_eq_prefixOracleAt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) :
    reparamOracle hN idx s = prefixOracleAt hN idx s (N + 1) :=
  ROMixOracle.ext rfl (funext fun q => by
    dsimp only [reparamOracle, prefixOracleAt]
    rw [ite_eq_left q.1.isLt])

private theorem romixMixLabel_prefixOracleAt_of_lt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (m : ℕ) (t : Fin (N + 1))
    (ht : t.val < m) :
    romixMixLabel hN idx (prefixOracleAt hN idx s m) t = s.mixOut t := by
  refine Fin.induction ?_ ?_ t ht
  · intro h0
    rw [romixMixLabel_zero]
    dsimp only [prefixOracleAt]
    rw [ite_eq_left h0, ite_eq_left (by simp [mixInputFromY])]
  · intro j ih hj
    have hjlt : j.castSucc.val < m := by simp at hj ⊢; omega
    rw [romixMixLabel_succ, ih hjlt]
    dsimp only [prefixOracleAt]
    rw [ite_eq_left hj, ite_eq_left (by simp [mixInputFromY])]

/-- Evaluating `romixMixLabel` on `reparamOracle hN idx s` recovers `s.mixOut` verbatim. -/
theorem romixMixLabel_reparamOracle {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (t : Fin (N + 1)) :
    romixMixLabel hN idx (reparamOracle hN idx s) t = s.mixOut t := by
  rw [reparamOracle_eq_prefixOracleAt]
  exact romixMixLabel_prefixOracleAt_of_lt hN idx s (N + 1) t t.isLt

/-- On tags strictly below `i`, `prefixBaseOracle hN idx s i` has the exact same mixing labels as
`s.mixOut`. -/
theorem romixMixLabel_prefixBaseOracle_of_lt {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (i : Fin N) (t : Fin (N + 1))
    (ht : t.val < i.val) :
    romixMixLabel hN idx (prefixBaseOracle hN idx s i) t = s.mixOut t :=
  romixMixLabel_prefixOracleAt_of_lt hN idx s i.val t ht

/-- On `reparamOracle hN idx s`, `romixMixQuery` at tag `t` equals `(t, mixInputFromY ... t)`. -/
theorem romixMixQuery_reparamOracle {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (t : Fin (N + 1)) :
    romixMixQuery hN idx (reparamOracle hN idx s) t =
      (t, mixInputFromY hN idx s.fill s.mixOut t) := by
  refine Fin.cases ?_ ?_ t
  · simp [romixMixQuery, reparamOracle, mixInputFromY]
  · intro i
    simp only [romixMixQuery, Fin.cases_succ, mixInputFromY]
    rw [romixMixLabel_reparamOracle]
    rfl

/-- On `prefixBaseOracle hN idx s i`, `romixMixQuery` at step `i.castSucc` equals
`(i.castSucc, mixInputFromY ... i.castSucc)`. -/
theorem romixMixQuery_prefixBaseOracle_eq {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (s : ReparamSample N w) (i : Fin N) :
    romixMixQuery hN idx (prefixBaseOracle hN idx s i) i.castSucc =
      (i.castSucc, mixInputFromY hN idx s.fill s.mixOut i.castSucc) := by
  cases hi : i.val with
  | zero =>
    have h0 : i.castSucc = 0 := Fin.ext (by simp [hi])
    rw [h0]; simp [romixMixQuery, prefixBaseOracle, mixInputFromY]
  | succ m =>
    let j : Fin N := ⟨m, by omega⟩
    have hj : i.castSucc = j.succ := Fin.ext (by simp [j, hi])
    rw [hj]
    have hlt : j.castSucc.val < i.val := by simp [j, hi]
    simp only [romixMixQuery, Fin.cases_succ, mixInputFromY]
    rw [romixMixLabel_prefixBaseOracle_of_lt hN idx s i _ hlt]
    rfl

/-- `prefixBaseOracle` depends only on `s.fill`, `s.bg`, and `s.mixOut` at indices `< i`. -/
theorem prefixBaseOracle_congr {N w : ℕ} (hN : 1 ≤ N) (idx : Cslib.BitString w → Fin N)
    {s₁ s₂ : ReparamSample N w} (i : Fin N) (hfill : s₁.fill = s₂.fill) (hbg : s₁.bg = s₂.bg)
    (hY : ∀ t : Fin (N + 1), t.val < i.val → s₁.mixOut t = s₂.mixOut t) :
    prefixBaseOracle hN idx s₁ i = prefixBaseOracle hN idx s₂ i := by
  refine ROMixOracle.ext hfill (funext fun q => ?_)
  dsimp only [prefixBaseOracle]
  by_cases hlt : q.1.val < i.val
  · simp only [hlt, ↓reduceIte, hbg, hY q.1 hlt]
    have hmi : mixInputFromY hN idx s₁.fill s₁.mixOut q.1 =
        mixInputFromY hN idx s₂.fill s₂.mixOut q.1 := by
      cases hqv : q.1.val with
      | zero =>
        have h0 : q.1 = 0 := Fin.ext hqv
        rw [h0]; simp [mixInputFromY, hfill]
      | succ m =>
        let j : Fin N := ⟨m, by omega⟩
        have hj : q.1 = j.succ := Fin.ext (by simp [j, hqv])
        rw [hj]
        simp [mixInputFromY, hfill, hY j.castSucc (by simp [j]; omega)]
    rw [hmi]
  · simp only [hlt, ↓reduceIte, hbg]

private theorem card_prefixOracleAt_fiber {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (m : ℕ) (H : ROMixOracle N w) :
    open Classical in
    (Finset.univ.filter fun s : ReparamSample N w => prefixOracleAt hN idx s m = H).card =
      (2 ^ w) ^ (N + 1) := by
  classical
  let Fib := Finset.univ.filter fun s : ReparamSample N w => prefixOracleAt hN idx s m = H
  let e : {s : ReparamSample N w // s ∈ Fib} ≃ (Fin (N + 1) → Cslib.BitString w) :=
    { toFun := fun s t =>
        if t.val < m then s.val.bg (romixMixQuery hN idx H t) else s.val.mixOut t
      invFun := fun dummy =>
        ⟨⟨H.fill,
          fun q =>
            if q.1.val < m ∧ q = romixMixQuery hN idx H q.1 then dummy q.1 else H.mix q,
          fun t => if t.val < m then romixMixLabel hN idx H t else dummy t⟩, by
          simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ROMixOracle.ext rfl (funext fun q => ?_)
          dsimp only [prefixOracleAt]
          by_cases hlt : q.1.val < m
          · simp only [hlt, ↓reduceIte]
            have hq : mixInputFromY hN idx H.fill
                (fun t => if t.val < m then romixMixLabel hN idx H t else dummy t) q.1 =
                (romixMixQuery hN idx H q.1).2 := by
              cases hqv : q.1.val with
              | zero => have h0 : q.1 = 0 := Fin.ext hqv; rw [h0]; rfl
              | succ k =>
                let j : Fin N := ⟨k, by omega⟩
                have hj : q.1 = j.succ := Fin.ext (by simp [j, hqv])
                have hjlt : j.castSucc.val < m := by simp [j]; omega
                rw [hj]; simp only [mixInputFromY, romixMixQuery, Fin.cases_succ, hjlt, ↓reduceIte]
            rw [hq]
            by_cases heq : q.2 = (romixMixQuery hN idx H q.1).2
            · simp only [heq, ↓reduceIte, ← apply_romixMixQuery hN idx H q.1]
              congr 1; exact Prod.ext (romixMixQuery_fst hN idx H q.1) heq.symm
            · have hqne : q ≠ romixMixQuery hN idx H q.1 := fun h => heq (congrArg Prod.snd h)
              simp only [heq, hqne, and_false, ↓reduceIte]
          · simp only [hlt, false_and, ↓reduceIte]⟩
      left_inv := fun ⟨s, hs⟩ => by
        have hEq : prefixOracleAt hN idx s m = H := (Finset.mem_filter.mp hs).2
        have hfill : s.fill = H.fill := congrArg ROMixOracle.fill hEq
        have hY_lt : ∀ t : Fin (N + 1), t.val < m → s.mixOut t = romixMixLabel hN idx H t :=
          fun t ht => by rw [← hEq, romixMixLabel_prefixOracleAt_of_lt hN idx s m t ht]
        refine Subtype.ext (ReparamSample.ext hfill.symm (funext fun q => ?_) (funext fun t => ?_))
        · dsimp only
          by_cases hlt : q.1.val < m
          · by_cases hq : q = romixMixQuery hN idx H q.1
            · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hlt, hq⟩ h, ← hq]
              simp only [hlt, ↓reduceIte]
            · simp only [hlt, hq, and_false, ↓reduceIte]
              have hmix := congrFun (congrArg ROMixOracle.mix hEq) q
              dsimp only [prefixOracleAt] at hmix
              simp only [hlt, ↓reduceIte] at hmix
              have hne2 : q.2 ≠ mixInputFromY hN idx s.fill s.mixOut q.1 := by
                intro h2; apply hq
                have hmq : romixMixQuery hN idx H q.1 =
                    (q.1, mixInputFromY hN idx s.fill s.mixOut q.1) := by
                  cases hqv : q.1.val with
                  | zero =>
                    have h0 : q.1 = 0 := Fin.ext hqv
                    rw [h0]; simp [romixMixQuery, mixInputFromY, hfill]
                  | succ k =>
                    let j : Fin N := ⟨k, by omega⟩
                    have hj : q.1 = j.succ := Fin.ext (by simp [j, hqv])
                    rw [hj]
                    simp [romixMixQuery, mixInputFromY, hfill,
                      ← hY_lt _ (show j.castSucc.val < m by simp [j]; omega)]
                rw [hmq]; exact Prod.ext rfl h2
              simp only [hne2, ↓reduceIte] at hmix
              exact hmix.symm
          · simp only [hlt, false_and, ↓reduceIte]
            have hmix := congrFun (congrArg ROMixOracle.mix hEq) q
            dsimp only [prefixOracleAt] at hmix
            simp only [hlt, ↓reduceIte] at hmix
            exact hmix.symm
        · by_cases hlt : t.val < m
          · simp [hlt, hY_lt t hlt]
          · simp [hlt]
      right_inv := fun dummy => by
        funext t
        by_cases hlt : t.val < m
        · simp [hlt, romixMixQuery_fst]
        · simp [hlt] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Cslib.BitString.card]

private theorem prob_eq_of_const_fiber {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (c : ℕ) (hc : 0 < c)
    (hfiber : ∀ b : β, open Classical in (Finset.univ.filter fun a => f a = b).card = c)
    (P : β → Prop) :
    open Classical in
    ((Finset.univ.filter fun a => P (f a)).card : ℝ) / (Fintype.card α : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card β : ℝ) := by
  classical
  have hcard_event :
      (Finset.univ.filter fun a => P (f a)).card = (Finset.univ.filter P).card * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ.filter fun a => P (f a)) (t := Finset.univ.filter P)
      fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    rw [hpart]
    have hfib : ∀ b ∈ Finset.univ.filter P,
        ((Finset.univ.filter fun a => P (f a)).filter fun a => f a = b).card = c := fun b hb => by
      have hPb : P b := (Finset.mem_filter.mp hb).2
      have heq : ((Finset.univ.filter fun a => P (f a)).filter fun a => f a = b) =
          Finset.univ.filter fun a => f a = b := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hPb, h⟩⟩
      rw [heq, hfiber b]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hcard_total : Fintype.card α = Fintype.card β * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))
      fun _ _ => Finset.mem_univ _
    simp only [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl fun b _ => hfiber b, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hcard_event, hcard_total, Nat.cast_mul, Nat.cast_mul]
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_right _ _ hc'

/-- Exact probability preservation under `reparamOracle`. -/
theorem prob_reparamOracle_eq {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (P : ROMixOracle N w → Prop) :
    open Classical in
    ((Finset.univ.filter fun s : ReparamSample N w => P (reparamOracle hN idx s)).card : ℝ) /
        (Fintype.card (ReparamSample N w) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) := by
  classical
  have heq : ∀ s, reparamOracle hN idx s = prefixOracleAt hN idx s (N + 1) :=
    reparamOracle_eq_prefixOracleAt hN idx
  have hfilt : (Finset.univ.filter fun s : ReparamSample N w => P (reparamOracle hN idx s)) =
      Finset.univ.filter fun s : ReparamSample N w => P (prefixOracleAt hN idx s (N + 1)) := by
    ext s; simp [heq]
  rw [hfilt]
  exact prob_eq_of_const_fiber (fun s => prefixOracleAt hN idx s (N + 1))
    ((2 ^ w) ^ (N + 1)) (by positivity) (card_prefixOracleAt_fiber hN idx (N + 1)) P

/-- Exact probability preservation under `prefixBaseOracle` at any step `i : Fin N`. -/
theorem prob_prefixBaseOracle_eq {N w : ℕ} (hN : 1 ≤ N)
    (idx : Cslib.BitString w → Fin N) (i : Fin N) (P : ROMixOracle N w → Prop) :
    open Classical in
    ((Finset.univ.filter fun s : ReparamSample N w => P (prefixBaseOracle hN idx s i)).card : ℝ) /
        (Fintype.card (ReparamSample N w) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (ROMixOracle N w) : ℝ) :=
  prob_eq_of_const_fiber (fun s => prefixOracleAt hN idx s i.val) ((2 ^ w) ^ (N + 1))
    (by positivity) (card_prefixOracleAt_fiber hN idx i.val) P

end Reparameterization

end Cslib.Crypto.Protocols.Scrypt
