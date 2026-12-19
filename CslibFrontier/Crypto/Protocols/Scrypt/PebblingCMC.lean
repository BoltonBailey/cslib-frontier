/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO.Model
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data-dependent parallel black pebbling and cumulative memory complexity of `ROMix`

This module formalizes the data-dependent `ROMix` DAG (`romixDAG`) and proves tight quadratic
`Θ(N²)` cumulative memory complexity (CMC) bounds in the online parallel black pebbling model,
following Alwen, Chen, Pietrzak, Reyzin, and Tessaro ([AlwenChenPietrzakReyzinTessaro2017],
background provenance; internal theorem/page locators not verified).

Given `N ≥ 1` and a challenge sequence `c : Fin N → Fin N`, the `ROMix` DAG on `2 * N + 1`
vertices consists of a sequential fill chain `fill 0 → fill 1 → ⋯ → fill N` followed by `N`
mixing vertices `mix 0, …, mix (N - 1)`, where `mix i` has immediate predecessors `mixPrev i`
(with `mixPrev 0 = fill N` and `mixPrev (i + 1) = mix i`) and `fill (c i)`.

An offline pebbler knowing `c` in advance could binary-split the fill chain to beat `Ω(N²)`, so
causality (data-dependence) is essential. We model online parallel black pebblers
(`OnlineROMixPebbler`) whose prefix of configurations through the first time `mixPrev i` is
pebbled depends only on the previously revealed challenges `c 0, …, c (i - 1)`, and prove:

1. **Matching honest upper bound:** `honestROMixPebbling` (and `honestOnlineROMixPebbler`)
   is a valid parallel pebbling of `{mix (N - 1)}` with exact CMC `(N + 1) * (3 * N + 2) / 2`
   (at most `2 * N² + 3 * N + 1`).
2. **Deterministic dyadic-scale lower bound (`romix_pebblingCMC_ge_goodSteps`):** at each mixing
   step `i`, let `C_i` be the fill-chain pebbles held at the first round `t_i` where `mixPrev i`
   is pebbled, and let `k_i = dyadicScale N C_i` be the dyadic radius at which the forward
   influence ball `fillBall C_i (2^k - 1)` crosses `N / 2`. Whenever `i` is a good step
   (`IsGoodStep`), either `|C_i| > N / 2`, or `12 * 2^k_i > N` (contributing `≥ N / 12` pebbles
   on the disjoint interval `[t_i, t_{i+1})`), or `12 * 2^k_i ≤ N` (forcing
   `|C_r| > N / (12 * 2^k_i)` on the backward window `(t_i - 2^k_i, t_i]`). A geometric-doubling
   overlap lemma (`geometric_doubling_sum_le`) bounds the overlap at every round `r` by a factor of
   `2`, yielding `N * |Good| ≤ 36 * pebblingCMC P`.
3. **Tight `Ω(N²)` expectation and exponential tail bounds:** for every online parallel pebbler
   `P`, `expectedROMixPebblingCMC P ≥ N² / 72` and the fraction of challenge sequences with
   `144 * pebblingCMC (P.run c) < N²` is at most `(9 / 10) ^ N`.

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.ROMixVertex`, `Cslib.Crypto.Protocols.Scrypt.mixPrev`,
  `Cslib.Crypto.Protocols.Scrypt.romixDAG`: the `ROMix` data-dependent ordered DAG.
* `Cslib.Crypto.Protocols.Scrypt.honestROMixPebbling`: the standard honest parallel pebbling.
* `Cslib.Crypto.Protocols.Scrypt.fillPebbles`, `Cslib.Crypto.Protocols.Scrypt.fillBall`,
  `Cslib.Crypto.Protocols.Scrypt.dyadicScale`, `Cslib.Crypto.Protocols.Scrypt.IsGoodStep`:
  forward fill-chain balls, dyadic scale, and good-step predicate.
* `Cslib.Crypto.Protocols.Scrypt.OnlineROMixPebbler`,
  `Cslib.Crypto.Protocols.Scrypt.honestOnlineROMixPebbler`,
  `Cslib.Crypto.Protocols.Scrypt.expectedROMixPebblingCMC`: online pebbler model and expected CMC.

## Main results

* `Cslib.Crypto.Protocols.Scrypt.validParallelPebbling_honestROMixPebbling`,
  `Cslib.Crypto.Protocols.Scrypt.pebblingCMC_honestROMixPebbling`,
  `Cslib.Crypto.Protocols.Scrypt.pebblingCMC_honestROMixPebbling_le`
* `Cslib.Crypto.Protocols.Scrypt.geometric_doubling_sum_le`
* `Cslib.Crypto.Protocols.Scrypt.romix_pebblingCMC_ge_goodSteps`
* `Cslib.Crypto.Protocols.Scrypt.expectedROMixPebblingCMC_ge`
* `Cslib.Crypto.Protocols.Scrypt.prob_lowCMC_onlineROMix_le`

## References

* [J. Alwen, B. Chen, K. Pietrzak, L. Reyzin, and S. Tessaro, *Scrypt is Maximally
  Memory-Hard*][AlwenChenPietrzakReyzinTessaro2017] (background provenance; internal locators not
  verified).
-/

public section

namespace Cslib.Crypto.Protocols.Scrypt

open Cslib.Crypto.MemoryHard

/-! ## The `ROMix` data-dependent DAG -/

section ROMixDAG

/-- Vertices of the `ROMix` DAG for cost parameter `N`: `N + 1` sequential fill-chain vertices
`fill 0, …, fill N` and `N` data-dependent mixing vertices `mix 0, …, mix (N - 1)`. -/
inductive ROMixVertex (N : ℕ) : Type
  | fill : Fin (N + 1) → ROMixVertex N
  | mix : Fin N → ROMixVertex N
deriving DecidableEq

instance instFintypeROMixVertex (N : ℕ) : Fintype (ROMixVertex N) :=
  Fintype.ofEquiv (Fin (N + 1) ⊕ Fin N)
    { toFun
        | Sum.inl j => .fill j
        | Sum.inr i => .mix i
      invFun
        | .fill j => Sum.inl j
        | .mix i => Sum.inr i
      left_inv s := by cases s <;> rfl
      right_inv v := by cases v <;> rfl }

/-- `ROMixVertex N` has `2 * N + 1` vertices. -/
@[simp] theorem card_romixVertex (N : ℕ) : Fintype.card (ROMixVertex N) = 2 * N + 1 := by
  let e : ROMixVertex N ≃ Fin (N + 1) ⊕ Fin N :=
    { toFun
        | .fill j => Sum.inl j
        | .mix i => Sum.inr i
      invFun
        | Sum.inl j => .fill j
        | Sum.inr i => .mix i
      left_inv v := by cases v <;> rfl
      right_inv s := by cases s <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Topological rank of a `ROMixVertex`: `0, …, N` for the fill chain and `N + 1, …, 2 * N` for
the mixing chain. -/
private def ROMixVertex.rank {N : ℕ} : ROMixVertex N → ℕ
  | .fill j => j.val
  | .mix i => N + 1 + i.val

/-- The `k`-th vertex along the mixing spine: `mixChain 0 = fill N` and
`mixChain (i + 1) = mix i`. -/
@[expose] def mixChain {N : ℕ} (k : Fin (N + 1)) : ROMixVertex N :=
  if h : k.val = 0 then .fill (Fin.last N) else .mix ⟨k.val - 1, by omega⟩

/-- The sequential predecessor of mixing vertex `mix i` (`fill N` for `i = 0`, `mix (i - 1)`
otherwise). -/
@[expose] def mixPrev {N : ℕ} (i : Fin N) : ROMixVertex N :=
  mixChain i.castSucc

@[simp, scoped grind =] theorem mixChain_zero {N : ℕ} :
    mixChain (0 : Fin (N + 1)) = .fill (Fin.last N) := rfl

@[simp, scoped grind =] theorem mixChain_succ {N : ℕ} (i : Fin N) :
    mixChain i.succ = .mix i := by
  simp [mixChain]

@[simp, scoped grind =] theorem mixPrev_eq_mixChain {N : ℕ} (i : Fin N) :
    mixPrev i = mixChain i.castSucc := rfl

/-- `mixPrev i` is never equal to a fill-table vertex `fill j` with `j < N`. -/
private theorem mixPrev_ne_fill_castSucc {N : ℕ} (i j : Fin N) :
    mixPrev i ≠ .fill j.castSucc := by
  unfold mixPrev mixChain
  split_ifs with h
  · intro heq
    have hval := congrArg Fin.val (ROMixVertex.fill.inj heq)
    simp at hval
    omega
  · intro heq
    cases heq

/-- Predecessor list of each vertex in `romixDAG N c`. -/
@[expose] def romixPreds (N : ℕ) (c : Fin N → Fin N) : ROMixVertex N → List (ROMixVertex N)
  | .fill j => if h : j.val = 0 then [] else [.fill ⟨j.val - 1, by omega⟩]
  | .mix i => [mixPrev i, .fill (c i).castSucc]

/-- Every predecessor of a vertex in `romixPreds N c` has strictly smaller topological rank. -/
private theorem romixPreds_rank_lt {N : ℕ} {c : Fin N → Fin N} {u v : ROMixVertex N}
    (h : u ∈ romixPreds N c v) : u.rank < v.rank := by
  cases v with
  | fill j =>
    simp only [romixPreds] at h
    split_ifs at h with hj
    · cases h
    · rcases List.mem_singleton.mp h with rfl
      simp only [ROMixVertex.rank]
      omega
  | mix i =>
    simp only [romixPreds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · fin_index [mixPrev, mixChain, ROMixVertex.rank]
    · fin_index [ROMixVertex.rank]

/-- The data-dependent `ROMix` ordered DAG for cost parameter `N` and challenge sequence
`c : Fin N → Fin N`. -/
def romixDAG (N : ℕ) (c : Fin N → Fin N) : OrderedDAG (ROMixVertex N) where
  preds := romixPreds N c
  preds_nodup v := by
    cases v with
    | fill j =>
      simp only [romixPreds]
      split_ifs <;> simp
    | mix i =>
      simp only [romixPreds, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact mixPrev_ne_fill_castSucc i (c i)
  wf := Subrelation.wf (r := InvImage (· < ·) ROMixVertex.rank)
    (fun h => romixPreds_rank_lt h) (InvImage.wf _ wellFounded_lt)

/-- The predecessor list of `romixDAG N c` is `romixPreds N c`. -/
@[simp] theorem romixDAG_preds (N : ℕ) (c : Fin N → Fin N) :
    (romixDAG N c).preds = romixPreds N c := by rfl

/-- Fill-chain predecessor adjacency in `romixDAG N c`. -/
theorem romixDAG_adj_fill_succ {N : ℕ} (c : Fin N → Fin N) {k : ℕ} (hk : k + 1 < N + 1) :
    (romixDAG N c).toDigraph.Adj (.fill ⟨k, by omega⟩) (.fill ⟨k + 1, hk⟩) := by
  simp [romixDAG, romixPreds]

/-- Mixing-spine predecessor adjacency in `romixDAG N c`. -/
theorem romixDAG_adj_mixPrev {N : ℕ} (c : Fin N → Fin N) (i : Fin N) :
    (romixDAG N c).toDigraph.Adj (mixPrev i) (.mix i) := by
  simp [romixDAG, romixPreds]

/-- Challenge fill-table predecessor adjacency in `romixDAG N c`. -/
theorem romixDAG_adj_mixChallenge {N : ℕ} (c : Fin N → Fin N) (i : Fin N) :
    (romixDAG N c).toDigraph.Adj (.fill (c i).castSucc) (.mix i) := by
  simp [romixDAG, romixPreds]

/-- The final target vertex `mix (N - 1)` of `romixDAG N c` for `1 ≤ N`. -/
@[expose] def romixTarget (N : ℕ) (hN : 1 ≤ N) : ROMixVertex N :=
  .mix ⟨N - 1, by omega⟩

end ROMixDAG

/-! ## Honest parallel pebbling upper bound -/

section HonestPebbling

/-- The `N` fill-table vertices `{fill 0, …, fill (N - 1)}`. -/
private def fillTable (N : ℕ) : Finset (ROMixVertex N) :=
  Finset.univ.image fun j : Fin N => .fill j.castSucc

/-- The fill-chain prefix `{fill 0, …, fill k}` for `k : Fin (N + 1)`. -/
private def fillPrefix {N : ℕ} (k : Fin (N + 1)) : Finset (ROMixVertex N) :=
  (Finset.Iic k).image ROMixVertex.fill

private theorem card_fillTable (N : ℕ) : (fillTable N).card = N := by
  rw [fillTable, Finset.card_image_of_injective _ fun a b h => Fin.castSucc_injective N
    (ROMixVertex.fill.inj h), Finset.card_fin]

private theorem card_fillPrefix {N : ℕ} (k : Fin (N + 1)) :
    (fillPrefix k).card = k.val + 1 := by
  rw [fillPrefix, Finset.card_image_of_injective _ fun _ _ h => ROMixVertex.fill.inj h,
    Fin.card_Iic]

/-- The standard honest parallel pebbling of `romixDAG N c`: accumulate `fill 0, …, fill N` in
`N + 1` rounds, then keep the `N`-entry table alongside each sequential mixing vertex
`mix 0, …, mix (N - 1)` for `N` rounds. Note that this pebbling sequence is completely independent
of `c`. -/
def honestROMixPebbling (N : ℕ) : ParallelPebbleSeq (ROMixVertex N) :=
  ((List.finRange (N + 1)).map fillPrefix) ++
    ((List.finRange N).map fun i => insert (.mix i) (fillTable N))

@[simp] theorem length_honestROMixPebbling (N : ℕ) :
    (honestROMixPebbling N).length = 2 * N + 1 := by
  simp [honestROMixPebbling]
  omega

private theorem pebbleConfig_honestROMixPebbling_fill {N : ℕ} {t : ℕ} (ht : t < N + 1) :
    pebbleConfig (honestROMixPebbling N) (t + 1) = fillPrefix ⟨t, ht⟩ := by
  rw [pebbleConfig_succ_eq_getElem _ (by rw [length_honestROMixPebbling]; omega)]
  unfold honestROMixPebbling
  rw [List.getElem_append_left (by simp [ht])]
  simp

private theorem pebbleConfig_honestROMixPebbling_mix {N : ℕ} {i : ℕ} (hi : i < N) :
    pebbleConfig (honestROMixPebbling N) (N + 1 + i + 1) =
      insert (.mix ⟨i, hi⟩) (fillTable N) := by
  rw [pebbleConfig_succ_eq_getElem _ (by rw [length_honestROMixPebbling]; omega)]
  unfold honestROMixPebbling
  rw [List.getElem_append_right (by simp)]
  simp

private theorem honestROMixPebbling_step_fill {N : ℕ} (c : Fin N → Fin N) {t : ℕ} (ht : t < N + 1) :
    ParallelPebbleStep (romixDAG N c).toDigraph
      (pebbleConfig (honestROMixPebbling N) t)
      (pebbleConfig (honestROMixPebbling N) (t + 1)) := by
  rw [pebbleConfig_honestROMixPebbling_fill ht]
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  have hjle : j.val ≤ t := Fin.le_def.mp (Finset.mem_Iic.mp hj)
  right
  intro u hu
  simp only [OrderedDAG.toDigraph_adj, romixDAG, romixPreds] at hu
  split_ifs at hu with hj0
  · cases hu
  · rcases List.mem_singleton.mp hu with rfl
    cases t with
    | zero => omega
    | succ k =>
      rw [pebbleConfig_honestROMixPebbling_fill (by omega)]
      exact Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp only; omega)), rfl⟩

private theorem honestROMixPebbling_step_mix {N : ℕ} (c : Fin N → Fin N) {i : ℕ} (hi : i < N) :
    ParallelPebbleStep (romixDAG N c).toDigraph
      (pebbleConfig (honestROMixPebbling N) (N + 1 + i))
      (pebbleConfig (honestROMixPebbling N) (N + 1 + i + 1)) := by
  rw [pebbleConfig_honestROMixPebbling_mix hi]
  have hfill_in : fillTable N ⊆ pebbleConfig (honestROMixPebbling N) (N + 1 + i) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, -, rfl⟩
    cases i with
    | zero =>
      rw [add_zero, pebbleConfig_honestROMixPebbling_fill (Nat.lt_succ_self N)]
      exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_Iic.mpr (Fin.le_last _), rfl⟩
    | succ k =>
      rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega,
        pebbleConfig_honestROMixPebbling_mix (by omega)]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv_fill
  · right
    intro u hu
    simp only [OrderedDAG.toDigraph_adj, romixDAG, romixPreds, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl
    · cases i with
      | zero =>
        rw [add_zero, pebbleConfig_honestROMixPebbling_fill (Nat.lt_succ_self N)]
        exact Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_Iic.mpr le_rfl, rfl⟩
      | succ k =>
        rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega,
          pebbleConfig_honestROMixPebbling_mix (by omega)]
        exact Finset.mem_insert_self _ _
    · exact hfill_in (Finset.mem_image.mpr ⟨c ⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
  · exact Or.inl (hfill_in hv_fill)

/-- `honestROMixPebbling N` is a valid parallel pebbling of `{romixTarget N hN}` on `romixDAG N c`
for every challenge sequence `c`. -/
theorem validParallelPebbling_honestROMixPebbling {N : ℕ} (hN : 1 ≤ N) (c : Fin N → Fin N) :
    ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} (honestROMixPebbling N) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [length_honestROMixPebbling] at ht
    by_cases hlt : t < N + 1
    · exact honestROMixPebbling_step_fill c hlt
    · have heq : t = N + 1 + (t - (N + 1)) := by omega
      rw [heq]
      exact honestROMixPebbling_step_mix c (by omega)
  · rw [finalConfig, length_honestROMixPebbling,
      show 2 * N + 1 = N + 1 + (N - 1) + 1 by omega,
      pebbleConfig_honestROMixPebbling_mix (by omega)]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)

/-- Exact cumulative memory complexity of `honestROMixPebbling N`:
`(N + 1) * (N + 2) / 2 + N * (N + 1)`. -/
theorem pebblingCMC_honestROMixPebbling (N : ℕ) :
    pebblingCMC (honestROMixPebbling N) = (N + 1) * (N + 2) / 2 + N * (N + 1) := by
  rw [honestROMixPebbling, pebblingCMC_append]
  have h1 : pebblingCMC ((List.finRange (N + 1)).map fillPrefix) = (N + 1) * (N + 2) / 2 := by
    calc pebblingCMC ((List.finRange (N + 1)).map fillPrefix)
        = ∑ k : Fin (N + 1), (fillPrefix k).card := by
            simp only [pebblingCMC, List.map_map, Function.comp_def]
            exact (Fin.sum_univ_def _).symm
      _ = ∑ k ∈ Finset.range (N + 1), (k + 1) := by
            simp only [card_fillPrefix]
            exact Fin.sum_univ_eq_sum_range (fun k => k + 1) (N + 1)
      _ = ∑ k ∈ Finset.range (N + 2), k := by
            conv_rhs => rw [Finset.sum_range_succ', add_zero]
      _ = (N + 1) * (N + 2) / 2 := by
            rw [Finset.sum_range_id, show N + 2 - 1 = N + 1 by omega, Nat.mul_comm]
  have h2 : pebblingCMC ((List.finRange N).map fun i => insert (.mix i) (fillTable N)) =
      N * (N + 1) := by
    have hnot : ∀ i : Fin N, ROMixVertex.mix i ∉ fillTable N := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨j, -, heq⟩
      cases heq
    calc pebblingCMC ((List.finRange N).map fun i => insert (.mix i) (fillTable N))
        = ∑ i : Fin N, (insert (.mix i) (fillTable N)).card := by
            simp only [pebblingCMC, List.map_map, Function.comp_def]
            exact (Fin.sum_univ_def _).symm
      _ = ∑ _ : Fin N, (N + 1) := Finset.sum_congr rfl fun i _ => by
            rw [Finset.card_insert_of_notMem (hnot i), card_fillTable]
      _ = N * (N + 1) := by simp
  rw [h1, h2]

/-- Coarse quadratic upper bound `pebblingCMC (honestROMixPebbling N) ≤ 2 * N² + 3 * N + 1`. -/
theorem pebblingCMC_honestROMixPebbling_le (N : ℕ) :
    pebblingCMC (honestROMixPebbling N) ≤ 2 * N ^ 2 + 3 * N + 1 := by
  rw [pebblingCMC_honestROMixPebbling]
  have hdiv : (N + 1) * (N + 2) / 2 ≤ (N + 1) * (N + 2) := Nat.div_le_self _ 2
  have h2 : 2 * ((N + 1) * (N + 2) / 2) ≤ (N + 1) * (N + 2) := Nat.mul_div_le _ 2
  nlinarith

end HonestPebbling

/-! ## Forward fill-chain balls and dyadic scale -/

section FillBalls

/-- The fill-table indices `u : Fin N` whose vertex `fill u.castSucc` is pebbled in `C`. -/
@[expose] def fillPebbles {N : ℕ} (C : Finset (ROMixVertex N)) : Finset (Fin N) :=
  Finset.univ.filter fun u : Fin N => .fill u.castSucc ∈ C

@[simp] theorem mem_fillPebbles {N : ℕ} {C : Finset (ROMixVertex N)} {u : Fin N} :
    u ∈ fillPebbles C ↔ .fill u.castSucc ∈ C := by
  simp [fillPebbles]

/-- Every fill pebble in `fillPebbles C` injects into `C`. -/
theorem card_fillPebbles_le {N : ℕ} (C : Finset (ROMixVertex N)) :
    (fillPebbles C).card ≤ C.card := by
  have hsub : (fillPebbles C).image (fun u : Fin N => ROMixVertex.fill u.castSucc) ⊆ C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact mem_fillPebbles.mp hu
  calc (fillPebbles C).card
      = ((fillPebbles C).image (fun u : Fin N => ROMixVertex.fill u.castSucc)).card :=
          (Finset.card_image_of_injective _ fun _ _ h =>
            Fin.castSucc_injective N (ROMixVertex.fill.inj h)).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- Forward radius-`R` ball of a set `C : Finset (Fin N)` along the fill chain: all vertices
reachable within `R` steps from either the source `0` (so `v < R`) or some pebbled vertex
`u ∈ C` (`u ≤ v ≤ u + R`). -/
@[expose] def fillBall {N : ℕ} (C : Finset (Fin N)) (R : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N => v.val < R ∨ ∃ u ∈ C, u.val ≤ v.val ∧ v.val - u.val ≤ R

@[simp] theorem mem_fillBall {N : ℕ} {C : Finset (Fin N)} {R : ℕ} {v : Fin N} :
    v ∈ fillBall C R ↔ v.val < R ∨ ∃ u ∈ C, u.val ≤ v.val ∧ v.val - u.val ≤ R := by
  simp [fillBall]

@[simp] theorem fillBall_zero {N : ℕ} (C : Finset (Fin N)) : fillBall C 0 = C := by
  ext v
  simp only [mem_fillBall, Nat.not_lt_zero, false_or]
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    have heq : u = v := Fin.ext (by omega)
    exact heq ▸ hu
  · intro hv
    exact ⟨v, hv, le_rfl, by omega⟩

/-- Monotonicity of `fillBall` in the radius `R`. -/
theorem fillBall_mono_radius {N : ℕ} (C : Finset (Fin N)) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    fillBall C R₁ ⊆ fillBall C R₂ := by
  intro v hv
  rcases mem_fillBall.mp hv with hlt | ⟨u, hu, h1, h2⟩
  · exact mem_fillBall.mpr (Or.inl (by omega))
  · exact mem_fillBall.mpr (Or.inr ⟨u, hu, h1, by omega⟩)

/-- When `N ≤ R`, `fillBall C R` covers all of `Fin N`. -/
theorem fillBall_eq_univ {N : ℕ} (C : Finset (Fin N)) {R : ℕ} (hR : N ≤ R) :
    fillBall C R = Finset.univ := by
  ext v
  simp only [mem_fillBall, Finset.mem_univ, iff_true]
  exact Or.inl (lt_of_lt_of_le v.isLt hR)

/-- Size bound: `(fillBall C R).card ≤ (C.card + 1) * (R + 1)`. -/
theorem card_fillBall_le {N : ℕ} (C : Finset (Fin N)) (R : ℕ) :
    (fillBall C R).card ≤ (C.card + 1) * (R + 1) := by
  let head : Finset (Fin N) := Finset.univ.filter fun v : Fin N => v.val < R
  let seg (u : Fin N) : Finset (Fin N) :=
    Finset.univ.filter fun v : Fin N => u.val ≤ v.val ∧ v.val - u.val ≤ R
  have hsub : fillBall C R ⊆ head ∪ C.biUnion seg := by
    intro v hv
    rcases mem_fillBall.mp hv with hlt | ⟨u, hu, h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
  have hhead : head.card ≤ R := by
    have hinj : Set.InjOn (fun v : Fin N => v.val) (head : Set (Fin N)) :=
      fun _ _ _ _ h => Fin.ext h
    have himg : head.image Fin.val ⊆ Finset.range R := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    calc head.card = (head.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range R).card := Finset.card_le_card himg
      _ = R := Finset.card_range R
  have hseg : ∀ u : Fin N, (seg u).card ≤ R + 1 := fun u => by
    have hinj : Set.InjOn (fun v : Fin N => v.val - u.val) (seg u : Set (Fin N)) := by
      intro a ha b hb h
      dsimp only at h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have himg : (seg u).image (fun v => v.val - u.val) ⊆ Finset.range (R + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_range.mpr (by omega)
    calc (seg u).card = ((seg u).image (fun v => v.val - u.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (R + 1)).card := Finset.card_le_card himg
      _ = R + 1 := Finset.card_range (R + 1)
  have hbi : (C.biUnion seg).card ≤ C.card * (R + 1) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ => hseg u).trans_eq (by simp))
  calc (fillBall C R).card
      ≤ (head ∪ C.biUnion seg).card := Finset.card_le_card hsub
    _ ≤ head.card + (C.biUnion seg).card := Finset.card_union_le _ _
    _ ≤ R + C.card * (R + 1) := Nat.add_le_add hhead hbi
    _ ≤ (C.card + 1) * (R + 1) := by nlinarith

/-- Forward triangle inequality for `fillBall` under any valid parallel pebbling of `romixDAG N c`:
between rounds `r ≤ t ≤ P.length`, the radius-`R` ball at round `t` is contained in the
radius-`((t - r) + R)` ball at round `r`. -/
theorem fillBall_mono_step {N : ℕ} {c : Fin N → Fin N} {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : IsValidParallelPebbling (romixDAG N c).toDigraph P) {r t : ℕ}
    (hrt : r ≤ t) (ht : t ≤ P.length) (R : ℕ) :
    fillBall (fillPebbles (pebbleConfig P t)) R ⊆
      fillBall (fillPebbles (pebbleConfig P r)) ((t - r) + R) := by
  intro v hv
  rcases mem_fillBall.mp hv with hlt | ⟨u, hu, huv, hdiff⟩
  · exact mem_fillBall.mpr (Or.inl (by omega))
  · by_cases hu_small : u.val < t - r
    · exact mem_fillBall.mpr (Or.inl (by omega))
    · have hu_mem : ROMixVertex.fill u.castSucc ∈ pebbleConfig P t := mem_fillPebbles.mp hu
      let d := t - r + 1
      let p : Fin d → ROMixVertex N := fun k => .fill ⟨u.val - (t - r) + k.val, by omega⟩
      have hp : IsDirectedPath (romixDAG N c).toDigraph p := fun i hi => by
        have hstep : u.val - (t - r) + (i + 1) = (u.val - (t - r) + i) + 1 := by omega
        simpa [p, hstep] using romixDAG_adj_fill_succ c (k := u.val - (t - r) + i) (by omega)
      have hex : ∃ k : Fin d, p k ∈ pebbleConfig P r := by
        by_contra hnone
        push Not at hnone
        have hlast : p ⟨d - 1, by omega⟩ ∈ pebbleConfig P t := by
          have heq : (⟨u.val - (t - r) + (d - 1), by omega⟩ : Fin (N + 1)) = u.castSucc := by
            ext; simp only [Fin.val_castSucc]; dsimp only [d]; omega
          simpa [p, heq] using hu_mem
        obtain ⟨hdelay, -⟩ := path_delay_le hP (by omega) p hp hrt ht hnone hlast
        dsimp only [d] at hdelay
        omega
      obtain ⟨k, hk⟩ := hex
      let w : Fin N := ⟨u.val - (t - r) + k.val, by omega⟩
      have hw : w ∈ fillPebbles (pebbleConfig P r) := by
        rw [mem_fillPebbles]
        simpa [p, w] using hk
      exact mem_fillBall.mpr (Or.inr ⟨w, hw, by dsimp only [w]; omega, by dsimp only [w]; omega⟩)

/-- Dyadic scale `k < N` of a fill-pebble set `C : Finset (Fin N)`: the least `k < N` such that
the doubled ball `fillBall C (2 ^ (k + 1) - 1)` covers strictly more than half of `Fin N`. -/
@[expose] def dyadicScale (N : ℕ) (C : Finset (Fin N)) : ℕ :=
  ((List.range N).find? fun k => decide (N < 2 * (fillBall C (2 ^ (k + 1) - 1)).card)).getD 0

/-- Characterization of `dyadicScale`: whenever `1 ≤ N` and `2 * C.card ≤ N`, letting
`k = dyadicScale N C` gives `k < N`, `2 * (fillBall C (2 ^ k - 1)).card ≤ N`, and
`N < 2 * (fillBall C (2 ^ (k + 1) - 1)).card`. -/
theorem dyadicScale_spec {N : ℕ} (hN : 1 ≤ N) {C : Finset (Fin N)} (hC : 2 * C.card ≤ N) :
    let k := dyadicScale N C
    k < N ∧
      2 * (fillBall C (2 ^ k - 1)).card ≤ N ∧
      N < 2 * (fillBall C (2 ^ (k + 1) - 1)).card := by
  let pred : ℕ → Bool := fun k => decide (N < 2 * (fillBall C (2 ^ (k + 1) - 1)).card)
  have hex : ∃ k ∈ List.range N, pred k = true := by
    refine ⟨N - 1, List.mem_range.mpr (by omega), ?_⟩
    have hpow : N ≤ 2 ^ (N - 1 + 1) - 1 := by
      rw [Nat.sub_add_cancel hN]
      exact Nat.le_sub_one_of_lt Nat.lt_two_pow_self
    simp only [pred, decide_eq_true_eq, fillBall_eq_univ C hpow, Finset.card_univ,
      Fintype.card_fin]
    omega
  cases hfind : (List.range N).find? pred with
  | none =>
    obtain ⟨k, hk, hpk⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind k hk
    rw [hpk] at hfalse
    exact absurd rfl hfalse
  | some k =>
    have hspec := List.find?_eq_some_iff_getElem.mp hfind
    obtain ⟨hpk, i, hi_lt, hi_eq, hmin⟩ := hspec
    have hk_eq : dyadicScale N C = k := by simp [dyadicScale, pred, hfind]
    have hki : i = k := by simpa using hi_eq
    subst hki
    have hk_lt : i < N := by simpa using hi_lt
    have hupper : N < 2 * (fillBall C (2 ^ (i + 1) - 1)).card := of_decide_eq_true hpk
    have hlower : 2 * (fillBall C (2 ^ i - 1)).card ≤ N := by
      cases i with
      | zero => simpa using hC
      | succ m =>
        have hprev := hmin m (by omega)
        simp only [List.getElem_range, pred, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt] at hprev
        exact hprev
    simpa [hk_eq] using ⟨hk_lt, hlower, hupper⟩

end FillBalls

/-! ## Shared geometric-doubling overlap lemma -/

section GeometricDoubling

/-- **Geometric-doubling overlap bound**: if a finite set `S` of steps `i` has strictly increasing
dyadic exponents `k i` (`i < j → k i < k j`) and every `i ∈ S` satisfies
`A / (c * 2 ^ (k i)) ≤ M`, then the combined contribution at that round satisfies
`∑ i ∈ S, A / (c * 2 ^ (k i)) ≤ 2 * M`.

Used by both the online parallel black pebbling lower bound (`romix_pebblingCMC_ge_goodSteps`)
and the parallel random oracle lower bound (`romix_prom_evalGame_prob_le`). -/
theorem geometric_doubling_sum_le {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (k : ι → ℕ) {A c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, i < j → k i < k j)
    (hbound : ∀ i ∈ S, A / (c * (2 : ℝ) ^ (k i)) ≤ M) :
    ∑ i ∈ S, A / (c * (2 : ℝ) ^ (k i)) ≤ 2 * M := by
  classical
  by_cases hA : 0 ≤ A
  · by_cases hne : S.Nonempty
    · let i₀ : ι := S.min' hne
      have hi₀ : i₀ ∈ S := S.min'_mem hne
      have hk_le : ∀ i ∈ S, k i₀ ≤ k i := fun i hi => by
        rcases eq_or_lt_of_le (S.min'_le i hi) with heq | hlt
        · exact heq ▸ le_rfl
        · exact (hmono i₀ hi₀ i hi hlt).le
      have hk_inj : Set.InjOn (fun i => k i - k i₀) (S : Set ι) := by
        intro a ha b hb hab
        dsimp only at hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have := hmono a ha b hb hlt
          have := hk_le a ha
          have := hk_le b hb
          omega
        · rfl
        · have := hmono b hb a ha hgt
          have := hk_le a ha
          have := hk_le b hb
          omega
      let mMax : ℕ := (S.image fun i => k i - k i₀).sup id + 1
      have hsub_range : S.image (fun i => k i - k i₀) ⊆ Finset.range mMax := fun x hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
      have hfactor : ∀ i ∈ S,
          A / (c * (2 : ℝ) ^ (k i)) =
            (A / (c * (2 : ℝ) ^ (k i₀))) * ((1 / 2 : ℝ) ^ (k i - k i₀)) := fun i hi => by
        have hadd : k i = k i₀ + (k i - k i₀) := (Nat.add_sub_cancel' (hk_le i hi)).symm
        conv_lhs => rw [hadd, pow_add]
        field_simp
        rw [mul_assoc, ← mul_pow]
        norm_num
      have hgeom : ∑ m ∈ Finset.range mMax, (1 / 2 : ℝ) ^ m ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ mMax := by positivity
        have hrew : ((1 / 2 : ℝ) ^ mMax - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ mMax := by ring
        linarith
      have hsum_img :
          ∑ i ∈ S, (1 / 2 : ℝ) ^ (k i - k i₀) ≤ ∑ m ∈ Finset.range mMax, (1 / 2 : ℝ) ^ m := by
        rw [← Finset.sum_image hk_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => by positivity
      calc ∑ i ∈ S, A / (c * (2 : ℝ) ^ (k i))
          = ∑ i ∈ S, (A / (c * (2 : ℝ) ^ (k i₀))) * ((1 / 2 : ℝ) ^ (k i - k i₀)) :=
              Finset.sum_congr rfl hfactor
        _ = (A / (c * (2 : ℝ) ^ (k i₀))) * ∑ i ∈ S, (1 / 2 : ℝ) ^ (k i - k i₀) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (A / (c * (2 : ℝ) ^ (k i₀))) * 2 := by
              gcongr
              exact hsum_img.trans hgeom
        _ ≤ M * 2 := by gcongr; exact hbound i₀ hi₀
        _ = 2 * M := mul_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  · have hle0 : ∑ i ∈ S, A / (c * (2 : ℝ) ^ (k i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) (by positivity)
    linarith

end GeometricDoubling

/-! ## Deterministic good-step CMC lower bound -/

section DeterministicLowerBound

/-- First round `t ≤ P.length` at which vertex `v` is pebbled in `P` (defaulting to `P.length` if
`v` is never pebbled). -/
@[expose] noncomputable def firstPebbleTime {N : ℕ} (P : ParallelPebbleSeq (ROMixVertex N))
    (v : ROMixVertex N) : ℕ :=
  open Classical in
  if h : ∃ t, t ≤ P.length ∧ v ∈ pebbleConfig P t then Nat.find h else P.length

/-- The fill-pebble set held at the first round `mixPrev i` is pebbled. -/
@[expose] noncomputable def stepFillPebbles {N : ℕ} (P : ParallelPebbleSeq (ROMixVertex N))
    (i : Fin N) : Finset (Fin N) :=
  fillPebbles (pebbleConfig P (firstPebbleTime P (mixPrev i)))

/-- A mixing step `i : Fin N` is *good* for pebbling `P` and challenge sequence `c` when either
strictly more than `N / 2` fill pebbles are held at `firstPebbleTime P (mixPrev i)`, or the
challenge `c i` lands outside the dyadic ball `fillBall C_i (2 ^ k_i - 1)`. -/
@[expose] noncomputable def IsGoodStep {N : ℕ} (P : ParallelPebbleSeq (ROMixVertex N))
    (c : Fin N → Fin N) (i : Fin N) : Prop :=
  let C := stepFillPebbles P i
  N < 2 * C.card ∨ c i ∉ fillBall C (2 ^ dyadicScale N C - 1)

private theorem firstPebbleTime_spec {N : ℕ} {P : ParallelPebbleSeq (ROMixVertex N)}
    {v : ROMixVertex N} (hex : ∃ t, t ≤ P.length ∧ v ∈ pebbleConfig P t) :
    firstPebbleTime P v ≤ P.length ∧
      v ∈ pebbleConfig P (firstPebbleTime P v) ∧
      ∀ s < firstPebbleTime P v, v ∉ pebbleConfig P s := by
  classical
  have hdef : firstPebbleTime P v = Nat.find hex := by simp [firstPebbleTime, hex]
  rw [hdef]
  have hspec := Nat.find_spec hex
  exact ⟨hspec.1, hspec.2, fun s hs hmem => Nat.find_min hex hs ⟨hs.le.trans hspec.1, hmem⟩⟩

private theorem firstPebbleTime_pos {N : ℕ} {P : ParallelPebbleSeq (ROMixVertex N)}
    {v : ROMixVertex N} (hex : ∃ t, t ≤ P.length ∧ v ∈ pebbleConfig P t) :
    1 ≤ firstPebbleTime P v := by
  have hmem := (firstPebbleTime_spec hex).2.1
  by_contra h0
  have hzero : firstPebbleTime P v = 0 := by omega
  rw [hzero, pebbleConfig_zero] at hmem
  exact Finset.notMem_empty v hmem

private theorem exists_pebbled_mixChain {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) :
    ∀ k : Fin (N + 1), ∃ t, t ≤ P.length ∧ mixChain k ∈ pebbleConfig P t := by
  suffices ∀ d (hd : d ≤ N),
      ∃ t, t ≤ P.length ∧ mixChain ⟨N - d, by omega⟩ ∈ pebbleConfig P t by
    intro k
    have heq : (⟨N - (N - k.val), by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp only; omega)
    simpa [heq] using this (N - k.val) (by omega)
  intro d hd
  induction d with
  | zero =>
    have hfin : romixTarget N hN ∈ pebbleConfig P P.length := hP.2 (Finset.mem_singleton_self _)
    have hlast : mixChain ⟨N - 0, by omega⟩ = romixTarget N hN := by
      simp [mixChain, romixTarget, show N ≠ 0 by omega]
    exact ⟨P.length, le_rfl, hlast ▸ hfin⟩
  | succ m ih =>
    obtain ⟨t, ht, hmem⟩ := ih (by omega)
    let i : Fin N := ⟨N - (m + 1), by omega⟩
    have hmix : mixChain ⟨N - m, by omega⟩ = .mix i := by
      have : (⟨N - m, by omega⟩ : Fin (N + 1)) = i.succ := Fin.ext (by simp [i]; omega)
      rw [this, mixChain_succ]
    rw [hmix] at hmem
    obtain ⟨s, -, hst, hnot_s, hmem_s⟩ := Nat.exists_not_and_succ
      (P := fun k => ROMixVertex.mix i ∈ pebbleConfig P k) (Nat.zero_le t)
      (Finset.notMem_empty _) hmem
    have hprev := (hP.1 s (by omega)).pred_mem_of_notMem hmem_s hnot_s (romixDAG_adj_mixPrev c i)
    exact ⟨s, by omega, hprev⟩

private theorem spine_path_directed {N : ℕ} (c : Fin N → Fin N) (k : Fin (N + 1)) :
    let p : Fin (N + 1 + k.val) → ROMixVertex N := fun j =>
      if hj : j.val < N + 1 then .fill ⟨j.val, hj⟩ else .mix ⟨j.val - (N + 1), by omega⟩
    IsDirectedPath (romixDAG N c).toDigraph p ∧
      p ⟨N + 1 + k.val - 1, by omega⟩ = mixChain k := by
  intro p
  refine ⟨fun i hi => ?_, ?_⟩
  · dsimp only [p]
    split_ifs with h0 h1 h1
    · exact romixDAG_adj_fill_succ c h1
    · have hiN : i = N := by omega
      have hfill : (⟨i, h0⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [hiN])
      have hm0 : (⟨i + 1 - (N + 1), by omega⟩ : Fin N) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hprev : mixPrev (⟨0, by omega⟩ : Fin N) = .fill (Fin.last N) := by
        simp [mixPrev, mixChain]
      rw [hfill, hm0, ← hprev]
      exact romixDAG_adj_mixPrev c ⟨0, by omega⟩
    · omega
    · let m : Fin N := ⟨i + 1 - (N + 1), by omega⟩
      have hprev : mixPrev m = .mix ⟨i - (N + 1), by omega⟩ := by
        unfold mixPrev mixChain
        have hm0 : m.castSucc.val ≠ 0 := by simp [m]; omega
        split_ifs with h
        · exact absurd h hm0
        · congr 1; ext; simp [m]; omega
      rw [← hprev]
      exact romixDAG_adj_mixPrev c m
  · dsimp only [p, mixChain]
    split_ifs with h1 h2 h2
    · congr 1; ext; simp only [Fin.val_last]; omega
    · omega
    · omega
    · congr 1; ext; dsimp only; omega

private theorem firstPebbleTime_mixChain_step {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) (i : Fin N) :
    let t₀ := firstPebbleTime P (mixChain i.castSucc)
    let t₁ := firstPebbleTime P (mixChain i.succ)
    N + 1 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ P.length ∧
      mixPrev i ∈ pebbleConfig P (t₁ - 1) ∧
      ROMixVertex.fill (c i).castSucc ∈ pebbleConfig P (t₁ - 1) := by
  have hex0 := exists_pebbled_mixChain hN hP i.castSucc
  have hex1 := exists_pebbled_mixChain hN hP i.succ
  have hspec0 := firstPebbleTime_spec hex0
  have hspec1 := firstPebbleTime_spec hex1
  have ht1_pos := firstPebbleTime_pos hex1
  have hnot_prev :
      ROMixVertex.mix i ∉ pebbleConfig P (firstPebbleTime P (mixChain i.succ) - 1) := by
    rw [← mixChain_succ]
    exact hspec1.2.2 _ (by omega)
  have hmem_t1 : ROMixVertex.mix i ∈ pebbleConfig P (firstPebbleTime P (mixChain i.succ)) := by
    rw [← mixChain_succ]
    exact hspec1.2.1
  have hstep := hP.1 (firstPebbleTime P (mixChain i.succ) - 1) (by omega)
  rw [Nat.sub_add_cancel ht1_pos] at hstep
  have hprev_mem := hstep.pred_mem_of_notMem hmem_t1 hnot_prev (romixDAG_adj_mixPrev c i)
  have hchal_mem := hstep.pred_mem_of_notMem hmem_t1 hnot_prev (romixDAG_adj_mixChallenge c i)
  have hlt : firstPebbleTime P (mixChain i.castSucc) < firstPebbleTime P (mixChain i.succ) := by
    have hle : firstPebbleTime P (mixChain i.castSucc) ≤ firstPebbleTime P (mixChain i.succ) - 1 :=
      by_contra fun hgt => hspec0.2.2 _ (by omega) hprev_mem
    omega
  have hN_le : N + 1 ≤ firstPebbleTime P (mixChain i.castSucc) := by
    obtain ⟨hp, hlast⟩ := spine_path_directed c i.castSucc
    have hmem0 : (fun j : Fin (N + 1 + i.castSucc.val) =>
        if hj : j.val < N + 1 then .fill ⟨j.val, hj⟩ else .mix ⟨j.val - (N + 1), by omega⟩)
        ⟨N + 1 + i.castSucc.val - 1, by omega⟩ ∈
          pebbleConfig P (firstPebbleTime P (mixChain i.castSucc)) := by
      rw [hlast]; exact hspec0.2.1
    obtain ⟨hdelay, -⟩ := path_delay_le hP.1 (by omega) _ hp (Nat.zero_le _) hspec0.1
      (fun _ => Finset.notMem_empty _) hmem0
    omega
  exact ⟨hN_le, hlt, hspec1.1, hprev_mem, hchal_mem⟩

private theorem firstPebbleTime_mixChain_mono {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P)
    {a b : Fin (N + 1)} (hab : a ≤ b) :
    firstPebbleTime P (mixChain a) ≤ firstPebbleTime P (mixChain b) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact le_rfl
  | succ m ih =>
    let j : Fin N := ⟨a.val + m, by omega⟩
    have hprev := ih (b := j.castSucc) (Fin.le_iff_val_le_val.mpr (by simp [j])) (by simp [j])
    have hstep := (firstPebbleTime_mixChain_step hN hP j).2.1
    have hbeq : j.succ = b := Fin.ext (by simp [j]; omega)
    rw [← hbeq]
    omega

private theorem goodStep_delay_ge {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) {i : Fin N}
    {R : ℕ} (hnot : c i ∉ fillBall (stepFillPebbles P i) R) :
    R + 1 ≤ firstPebbleTime P (mixChain i.succ) - firstPebbleTime P (mixChain i.castSucc) := by
  have hstep := firstPebbleTime_mixChain_step hN hP i
  have hsub := fillBall_mono_step hP.1 (r := firstPebbleTime P (mixChain i.castSucc))
    (t := firstPebbleTime P (mixChain i.succ) - 1) (by omega) (by omega) 0
  have hci : c i ∈
      fillBall (fillPebbles (pebbleConfig P (firstPebbleTime P (mixChain i.succ) - 1))) 0 := by
    rw [fillBall_zero, mem_fillPebbles]
    exact hstep.2.2.2.2
  have hci' := hsub hci
  rw [add_zero] at hci'
  by_contra hlt
  exact hnot (fillBall_mono_radius _ (by omega) hci')

private theorem direct_interval_cmc_ge {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) {i : Fin N}
    (hgood : IsGoodStep P c i)
    (hdir : N < 2 * (stepFillPebbles P i).card ∨
      N < 12 * 2 ^ dyadicScale N (stepFillPebbles P i)) :
    N ≤ 12 * ∑ r ∈ Finset.Ico (firstPebbleTime P (mixChain i.castSucc))
        (firstPebbleTime P (mixChain i.succ)), (pebbleConfig P r).card := by
  have hstep := firstPebbleTime_mixChain_step hN hP i
  set t₀ := firstPebbleTime P (mixChain i.castSucc)
  set t₁ := firstPebbleTime P (mixChain i.succ)
  by_cases hbig : N < 2 * (stepFillPebbles P i).card
  · have hmem : t₀ ∈ Finset.Ico t₀ t₁ := Finset.mem_Ico.mpr ⟨le_rfl, hstep.2.1⟩
    have hcard : (stepFillPebbles P i).card ≤ (pebbleConfig P t₀).card := card_fillPebbles_le _
    have hle : (pebbleConfig P t₀).card ≤ ∑ r ∈ Finset.Ico t₀ t₁, (pebbleConfig P r).card :=
      Finset.single_le_sum (f := fun r => (pebbleConfig P r).card)
        (fun _ _ => Nat.zero_le _) hmem
    omega
  · have hscale : N < 12 * 2 ^ dyadicScale N (stepFillPebbles P i) := hdir.resolve_left hbig
    have hnot :
        c i ∉ fillBall (stepFillPebbles P i) (2 ^ dyadicScale N (stepFillPebbles P i) - 1) :=
      hgood.resolve_left hbig
    have hdelay := goodStep_delay_ge hN hP hnot
    have hpow_pos : 1 ≤ 2 ^ dyadicScale N (stepFillPebbles P i) := Nat.one_le_two_pow
    by_cases hempty : ∃ r ∈ Finset.Ico t₀ t₁, pebbleConfig P r = ∅
    · obtain ⟨r, hr, hrempty⟩ := hempty
      rcases Finset.mem_Ico.mp hr with ⟨hr0, hr1⟩
      obtain ⟨hp, hlast⟩ := spine_path_directed c i.castSucc
      have hmem_prev : (fun j : Fin (N + 1 + i.castSucc.val) =>
          if hj : j.val < N + 1 then .fill ⟨j.val, hj⟩ else .mix ⟨j.val - (N + 1), by omega⟩)
          ⟨N + 1 + i.castSucc.val - 1, by omega⟩ ∈ pebbleConfig P (t₁ - 1) := by
        rw [hlast]; exact hstep.2.2.2.1
      obtain ⟨-, hsum⟩ := path_delay_le hP.1 (by omega) _ hp (by omega : r ≤ t₁ - 1) (by omega)
        (fun _ => by rw [hrempty]; exact Finset.notMem_empty _) hmem_prev
      have hsub : Finset.Icc (r + 1) (t₁ - 1) ⊆ Finset.Ico t₀ t₁ := fun x hx => by
        rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsum' := hsum.trans (Finset.sum_le_sum_of_subset hsub)
      omega
    · push Not at hempty
      have hones : t₁ - t₀ ≤ ∑ r ∈ Finset.Ico t₀ t₁, (pebbleConfig P r).card := by
        calc t₁ - t₀ = (Finset.Ico t₀ t₁).card := (Nat.card_Ico t₀ t₁).symm
          _ = ∑ _ ∈ Finset.Ico t₀ t₁, 1 := by simp
          _ ≤ ∑ r ∈ Finset.Ico t₀ t₁, (pebbleConfig P r).card :=
              Finset.sum_le_sum fun r hr => Finset.card_pos.mpr (hempty r hr)
      omega

private theorem backward_window_pebbles_gt {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) {i : Fin N}
    (hC : 2 * (stepFillPebbles P i).card ≤ N)
    (hsmall : 12 * 2 ^ dyadicScale N (stepFillPebbles P i) ≤ N) {r : ℕ}
    (hr1 : firstPebbleTime P (mixChain i.castSucc) - 2 ^ dyadicScale N (stepFillPebbles P i) < r)
    (hr2 : r ≤ firstPebbleTime P (mixChain i.castSucc)) :
    N < 12 * (pebbleConfig P r).card * 2 ^ dyadicScale N (stepFillPebbles P i) := by
  have hstep := firstPebbleTime_mixChain_step hN hP i
  have hspec := dyadicScale_spec hN hC
  set ℓ := 2 ^ dyadicScale N (stepFillPebbles P i)
  have hℓ_pos : 1 ≤ ℓ := Nat.one_le_two_pow
  have hsub1 : fillBall (stepFillPebbles P i) (2 ^ (dyadicScale N (stepFillPebbles P i) + 1) - 1) ⊆
      fillBall (fillPebbles (pebbleConfig P r)) (3 * ℓ - 2) := by
    have hmono := fillBall_mono_step hP.1 hr2 (by omega) (2 * ℓ - 1)
    have hpow : 2 ^ (dyadicScale N (stepFillPebbles P i) + 1) - 1 = 2 * ℓ - 1 := by
      rw [pow_succ, Nat.mul_comm]
    rw [hpow]
    exact hmono.trans (fillBall_mono_radius _ (by omega))
  have hball := card_fillBall_le (fillPebbles (pebbleConfig P r)) (3 * ℓ - 2)
  have hcard1 : N < 2 * ((fillPebbles (pebbleConfig P r)).card + 1) * (3 * ℓ) := by
    have h1 := Finset.card_le_card hsub1
    have h2 : 3 * ℓ - 2 + 1 ≤ 3 * ℓ := by omega
    have h3 : (fillBall (fillPebbles (pebbleConfig P r)) (3 * ℓ - 2)).card ≤
        ((fillPebbles (pebbleConfig P r)).card + 1) * (3 * ℓ) :=
      hball.trans (Nat.mul_le_mul_left _ h2)
    nlinarith [hspec.2.2]
  have hpos_card : 1 ≤ (fillPebbles (pebbleConfig P r)).card := by
    by_contra h0
    have hz : (fillPebbles (pebbleConfig P r)).card = 0 := by omega
    rw [hz] at hcard1
    nlinarith
  have hcard_le := card_fillPebbles_le (pebbleConfig P r)
  nlinarith

/-- Direct-interval CMC bound for good steps `G_direct` (high fill-pebble count or large dyadic
scale) over pairwise disjoint mixing intervals `[t_i, t_{i+1})`. -/
private theorem cmc_ge_direct_goodSteps {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) :
    open Classical in
    let Gdir := Finset.univ.filter fun i : Fin N =>
      IsGoodStep P c i ∧
        (N < 2 * (stepFillPebbles P i).card ∨ N < 12 * 2 ^ dyadicScale N (stepFillPebbles P i))
    N * Gdir.card ≤ 12 * pebblingCMC P := by
  classical
  intro Gdir
  let I : Fin N → Finset ℕ := fun i =>
    Finset.Ico (firstPebbleTime P (mixChain i.castSucc)) (firstPebbleTime P (mixChain i.succ))
  have hdisj : Set.PairwiseDisjoint (Gdir : Set (Fin N)) I := by
    intro a _ b _ hne
    change Disjoint (I a) (I b)
    rw [Finset.disjoint_left]
    intro r hra hrb
    rcases Finset.mem_Ico.mp hra with ⟨ha1, ha2⟩
    rcases Finset.mem_Ico.mp hrb with ⟨hb1, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := firstPebbleTime_mixChain_mono hN hP
        (Fin.le_iff_val_le_val.mpr (show a.succ.val ≤ b.castSucc.val by
          simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt))
      omega
    · have hle := firstPebbleTime_mixChain_mono hN hP
        (Fin.le_iff_val_le_val.mpr (show b.succ.val ≤ a.castSucc.val by
          simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt))
      omega
  have hsub : Gdir.biUnion I ⊆ Finset.Icc 1 P.length := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨i, -, hri⟩
    rcases Finset.mem_Ico.mp hri with ⟨h1, h2⟩
    have hstep := firstPebbleTime_mixChain_step hN hP i
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc N * Gdir.card
      = ∑ _ ∈ Gdir, N := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ Gdir, 12 * ∑ r ∈ I i, (pebbleConfig P r).card :=
          Finset.sum_le_sum fun i hi =>
            direct_interval_cmc_ge hN hP (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    _ = 12 * ∑ i ∈ Gdir, ∑ r ∈ I i, (pebbleConfig P r).card := (Finset.mul_sum _ _ _).symm
    _ = 12 * ∑ r ∈ Gdir.biUnion I, (pebbleConfig P r).card := by
          rw [Finset.sum_biUnion hdisj]
    _ ≤ 12 * ∑ r ∈ Finset.Icc 1 P.length, (pebbleConfig P r).card :=
          Nat.mul_le_mul_left 12 (Finset.sum_le_sum_of_subset hsub)
    _ = 12 * pebblingCMC P := by rw [← pebblingCMC_eq_sum_Icc]

/-- Backward-window (`2B`) CMC bound for small-scale good steps via `geometric_doubling_sum_le`. -/
private theorem cmc_ge_backward_goodSteps {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) :
    open Classical in
    let Gbw := Finset.univ.filter fun i : Fin N =>
      IsGoodStep P c i ∧
        2 * (stepFillPebbles P i).card ≤ N ∧ 12 * 2 ^ dyadicScale N (stepFillPebbles P i) ≤ N
    N * Gbw.card ≤ 24 * pebblingCMC P := by
  classical
  intro Gbw
  let k : Fin N → ℕ := fun i => dyadicScale N (stepFillPebbles P i)
  let t : Fin N → ℕ := fun i => firstPebbleTime P (mixChain i.castSucc)
  let W : Fin N → Finset ℕ := fun i => Finset.Ioc (t i - 2 ^ k i) (t i)
  have hW_sub : ∀ i ∈ Gbw, W i ⊆ Finset.Icc 1 P.length := fun i hi r hr => by
    have hstep := firstPebbleTime_mixChain_step hN hP i
    have hsmall := (Finset.mem_filter.mp hi).2.2.2
    rcases Finset.mem_Ioc.mp hr with ⟨h1, h2⟩
    dsimp only [t, k] at h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hround : ∀ r ∈ Finset.Icc 1 P.length,
      ∑ i ∈ Gbw.filter (fun i => r ∈ W i), (N : ℝ) / (12 * (2 : ℝ) ^ (k i)) ≤
        2 * ((pebbleConfig P r).card : ℝ) := fun r _ => by
    refine geometric_doubling_sum_le (Gbw.filter fun i => r ∈ W i) k
      (by norm_num) (Nat.cast_nonneg _) ?_ ?_
    · intro i hi j hj hij
      obtain ⟨hi1, hri⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hrj⟩ := Finset.mem_filter.mp hj
      have hi_good := (Finset.mem_filter.mp hi1).2
      have hdelay := goodStep_delay_ge hN hP (hi_good.1.resolve_left (not_lt.mpr hi_good.2.1))
      have hpow_pos : 1 ≤ 2 ^ k i := Nat.one_le_two_pow
      have hle_t := firstPebbleTime_mixChain_mono hN hP
        (show i.succ ≤ j.castSucc from Fin.le_iff_val_le_val.mpr hij)
      have hpow_lt : 2 ^ k i < 2 ^ k j := by
        simp only [W, t, k, Finset.mem_Ioc] at hri hrj ⊢
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    · intro i hi
      obtain ⟨hi1, hri⟩ := Finset.mem_filter.mp hi
      have hi_good := (Finset.mem_filter.mp hi1).2
      obtain ⟨hri1, hri2⟩ := Finset.mem_Ioc.mp hri
      have hreal : (N : ℝ) < 12 * ((pebbleConfig P r).card : ℝ) * (2 : ℝ) ^ (k i) := by
        exact_mod_cast backward_window_pebbles_gt hN hP hi_good.2.1 hi_good.2.2 hri1 hri2
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hreal_bound : (N : ℝ) * (Gbw.card : ℝ) ≤ 24 * (pebblingCMC P : ℝ) := by
    have hsum1 : ∑ r ∈ Finset.Icc 1 P.length,
        ∑ i ∈ Gbw.filter (fun i => r ∈ W i), (N : ℝ) / (12 * (2 : ℝ) ^ (k i)) ≤
        2 * (pebblingCMC P : ℝ) := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 P.length, 2 * ((pebbleConfig P r).card : ℝ) :=
            Finset.sum_le_sum hround
        _ = 2 * ∑ r ∈ Finset.Icc 1 P.length, ((pebbleConfig P r).card : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * (pebblingCMC P : ℝ) := by
            rw [pebblingCMC_eq_sum_Icc, Nat.cast_sum]
    have hswap : ∑ r ∈ Finset.Icc 1 P.length,
        ∑ i ∈ Gbw.filter (fun i => r ∈ W i), (N : ℝ) / (12 * (2 : ℝ) ^ (k i)) =
        ∑ i ∈ Gbw, (N : ℝ) / 12 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      have hfilt' : (Finset.Icc 1 P.length).filter (fun r => r ∈ W i) = W i := by
        ext r
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hr => hW_sub i hi hr
      rw [hfilt', Finset.sum_const, nsmul_eq_mul]
      have hstep := firstPebbleTime_mixChain_step hN hP i
      have hsmall := (Finset.mem_filter.mp hi).2.2.2
      have hcardW : (W i).card = 2 ^ k i := by
        rw [Nat.card_Ioc]
        dsimp only [t, k]
        omega
      rw [hcardW, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hswap, Finset.sum_const, nsmul_eq_mul] at hsum1
    linarith
  exact_mod_cast hreal_bound

/-- **Deterministic `ROMix` Good-Step CMC Lower Bound**: for every valid parallel pebbling `P` of
`{romixTarget N hN}` on `romixDAG N c`, `N * |Good(P, c)| ≤ 36 * pebblingCMC P`. -/
theorem romix_pebblingCMC_ge_goodSteps {N : ℕ} (hN : 1 ≤ N) {c : Fin N → Fin N}
    {P : ParallelPebbleSeq (ROMixVertex N)}
    (hP : ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} P) :
    open Classical in
    N * (Finset.univ.filter fun i : Fin N => IsGoodStep P c i).card ≤ 36 * pebblingCMC P := by
  classical
  let G := Finset.univ.filter fun i : Fin N => IsGoodStep P c i
  let Gdir := Finset.univ.filter fun i : Fin N =>
    IsGoodStep P c i ∧
      (N < 2 * (stepFillPebbles P i).card ∨ N < 12 * 2 ^ dyadicScale N (stepFillPebbles P i))
  let Gbw := Finset.univ.filter fun i : Fin N =>
    IsGoodStep P c i ∧
      2 * (stepFillPebbles P i).card ≤ N ∧ 12 * 2 ^ dyadicScale N (stepFillPebbles P i) ≤ N
  have hcard : G.card ≤ Gdir.card + Gbw.card := by
    have hsub : G ⊆ Gdir ∪ Gbw := fun i hi => by
      have hg := (Finset.mem_filter.mp hi).2
      by_cases h1 : N < 2 * (stepFillPebbles P i).card ∨
          N < 12 * 2 ^ dyadicScale N (stepFillPebbles P i)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, h1⟩)
      · push Not at h1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, h1.1, h1.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := cmc_ge_direct_goodSteps hN hP
  have h2 := cmc_ge_backward_goodSteps hN hP
  calc N * G.card
      ≤ N * (Gdir.card + Gbw.card) := Nat.mul_le_mul_left N hcard
    _ = N * Gdir.card + N * Gbw.card := Nat.mul_add _ _ _
    _ ≤ 12 * pebblingCMC P + 24 * pebblingCMC P := Nat.add_le_add h1 h2
    _ = 36 * pebblingCMC P := by omega

end DeterministicLowerBound

/-! ## Online parallel black pebblers: tight `Ω(N²)` expectation and exponential tail -/

section OnlinePebbler

/-- An online (causal) parallel black pebbler for `ROMix` at cost parameter `N ≥ 1`.
For every challenge sequence `c : Fin N → Fin N`, `run c` is a valid parallel pebbling of
`{romixTarget N hN}` on `romixDAG N c`, and its prefix through the first round at which `mixPrev i`
is pebbled depends only on the previously revealed challenges `c 0, …, c (i - 1)`. -/
structure OnlineROMixPebbler (N : ℕ) (hN : 1 ≤ N) where
  /-- Parallel pebbling produced on challenge sequence `c`. -/
  run : (Fin N → Fin N) → ParallelPebbleSeq (ROMixVertex N)
  /-- Validity for every challenge sequence `c`. -/
  valid : ∀ c, ValidParallelPebbling (romixDAG N c).toDigraph {romixTarget N hN} (run c)
  /-- Causality: if `c₁` and `c₂` agree strictly before step `i`, the pebbling prefixes through
  `firstPebbleTime (run c₁) (mixPrev i)` coincide. -/
  causal : ∀ (c₁ c₂ : Fin N → Fin N) (i : Fin N),
    (∀ j : Fin N, j < i → c₁ j = c₂ j) →
    (run c₁).take (firstPebbleTime (run c₁) (mixPrev i)) =
      (run c₂).take (firstPebbleTime (run c₁) (mixPrev i))

/-- The honest `ROMix` pebbler as an `OnlineROMixPebbler` (its sequence is independent of `c`). -/
@[expose] def honestOnlineROMixPebbler (N : ℕ) (hN : 1 ≤ N) : OnlineROMixPebbler N hN where
  run _ := honestROMixPebbling N
  valid c := validParallelPebbling_honestROMixPebbling hN c
  causal _ _ _ _ := rfl

/-- Expected cumulative memory complexity of an `OnlineROMixPebbler` over a uniformly random
challenge sequence `c : Fin N → Fin N`. -/
@[expose] noncomputable def expectedROMixPebblingCMC {N : ℕ} {hN : 1 ≤ N}
    (P : OnlineROMixPebbler N hN) : ℝ :=
  (∑ c : Fin N → Fin N, (pebblingCMC (P.run c) : ℝ)) / (Fintype.card (Fin N → Fin N) : ℝ)

private theorem pebbleConfig_eq_of_take_eq {V : Type*} {P Q : ParallelPebbleSeq V} {m : ℕ}
    (h : P.take m = Q.take m) {t : ℕ} (ht : t ≤ m) :
    pebbleConfig P t = pebbleConfig Q t := by
  cases t with
  | zero => rfl
  | succ k =>
    have hget : (P.take m)[k]? = (Q.take m)[k]? := congrArg (·[k]?) h
    simp only [List.getElem?_take_of_lt (by omega : k < m)] at hget
    simpa [pebbleConfig, List.getD_eq_getElem?_getD] using congrArg (·.getD ∅) hget

private theorem online_firstPebbleTime_eq {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN)
    {c₁ c₂ : Fin N → Fin N} {i : Fin N} (hagree : ∀ j : Fin N, j < i → c₁ j = c₂ j) :
    firstPebbleTime (P.run c₁) (mixPrev i) = firstPebbleTime (P.run c₂) (mixPrev i) := by
  have htake := P.causal c₁ c₂ i hagree
  have hex1 : ∃ t, t ≤ (P.run c₁).length ∧ mixPrev i ∈ pebbleConfig (P.run c₁) t :=
    exists_pebbled_mixChain hN (P.valid c₁) i.castSucc
  have hex2 : ∃ t, t ≤ (P.run c₂).length ∧ mixPrev i ∈ pebbleConfig (P.run c₂) t :=
    exists_pebbled_mixChain hN (P.valid c₂) i.castSucc
  have hspec1 := firstPebbleTime_spec hex1
  have hspec2 := firstPebbleTime_spec hex2
  set t₁ := firstPebbleTime (P.run c₁) (mixPrev i)
  set t₂ := firstPebbleTime (P.run c₂) (mixPrev i)
  have ht1_le2 : t₁ ≤ (P.run c₂).length := by
    have hlen := congrArg List.length htake
    rw [List.length_take, Nat.min_eq_left hspec1.1, List.length_take] at hlen
    exact (Nat.min_le_right _ _).trans_eq' hlen.symm
  have hmem2 : mixPrev i ∈ pebbleConfig (P.run c₂) t₁ := by
    rw [← pebbleConfig_eq_of_take_eq htake le_rfl]
    exact hspec1.2.1
  have hle : t₂ ≤ t₁ := by_contra fun hgt => hspec2.2.2 t₁ (by omega) hmem2
  have hge : t₁ ≤ t₂ := by
    by_contra hlt
    have hmem1 : mixPrev i ∈ pebbleConfig (P.run c₁) t₂ := by
      rw [pebbleConfig_eq_of_take_eq htake (by omega)]
      exact hspec2.2.1
    exact hspec1.2.2 t₂ (by omega) hmem1
  exact le_antisymm hge hle

private theorem online_stepFillPebbles_eq {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN)
    {c₁ c₂ : Fin N → Fin N} {i : Fin N} (hagree : ∀ j : Fin N, j < i → c₁ j = c₂ j) :
    stepFillPebbles (P.run c₁) i = stepFillPebbles (P.run c₂) i := by
  have ht := online_firstPebbleTime_eq P hagree
  have hcfg := pebbleConfig_eq_of_take_eq (P.causal c₁ c₂ i hagree) le_rfl
  simp only [stepFillPebbles, ← ht, hcfg]

private theorem online_isGoodStep_eq_of_lt {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN)
    {c₁ c₂ : Fin N → Fin N} {i j : Fin N} (hji : j < i)
    (hagree : ∀ l : Fin N, l < i → c₁ l = c₂ l) :
    IsGoodStep (P.run c₁) c₁ j ↔ IsGoodStep (P.run c₂) c₂ j := by
  have hC : stepFillPebbles (P.run c₁) j = stepFillPebbles (P.run c₂) j :=
    online_stepFillPebbles_eq P fun l hl => hagree l (hl.trans hji)
  simp only [IsGoodStep, hC, hagree j hji]

/-- In every fiber fixing all coordinates `j ≠ i`, at least half (`≥ N / 2`) of choices for `c i`
make step `i` a good step. -/
private theorem card_good_fiber_ge {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN)
    (i : Fin N) (c : Fin N → Fin N) :
    open Classical in
    N ≤ 2 * (Finset.univ.filter fun x : Fin N =>
      IsGoodStep (P.run (Function.update c i x)) (Function.update c i x) i).card := by
  classical
  let C := stepFillPebbles (P.run c) i
  have hC_eq : ∀ x : Fin N, stepFillPebbles (P.run (Function.update c i x)) i = C := fun x =>
    online_stepFillPebbles_eq P fun j hj => Function.update_of_ne (ne_of_lt hj) x c
  by_cases hbig : N < 2 * C.card
  · have hall : (Finset.univ.filter fun x : Fin N =>
        IsGoodStep (P.run (Function.update c i x)) (Function.update c i x) i) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Or.inl (by rw [hC_eq x]; exact hbig)
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · have hC_le : 2 * C.card ≤ N := not_lt.mp hbig
    have hspec := dyadicScale_spec hN hC_le
    let B := fillBall C (2 ^ dyadicScale N C - 1)
    have hB_le : 2 * B.card ≤ N := hspec.2.1
    have hsub : Finset.univ \ B ⊆ Finset.univ.filter fun x : Fin N =>
        IsGoodStep (P.run (Function.update c i x)) (Function.update c i x) i := fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGoodStep, hC_eq x,
        Function.update_self]
      exact Or.inr hx
    finset_card [hsub, hB_le, Fintype.card_fin]

/-- **Tight `Ω(N²)` Expected CMC Lower Bound** for online parallel black pebblers on `ROMix`:
`expectedROMixPebblingCMC P ≥ N² / 72`. -/
theorem expectedROMixPebblingCMC_ge {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN) :
    (N : ℝ) ^ 2 / 72 ≤ expectedROMixPebblingCMC P := by
  classical
  have hposN : 0 < N := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Fin N) : ℝ) := by
    have : Nonempty (Fin N) := ⟨⟨0, hposN⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hstep_sum : ∀ i : Fin N,
      (Fintype.card (Fin N → Fin N) : ℝ) ≤
        2 * ∑ c : Fin N → Fin N, if IsGoodStep (P.run c) c i then (1 : ℝ) else 0 := fun i => by
    let e := (Equiv.piSplitAt i (fun _ : Fin N => Fin N)).symm
    have hsplit :
        (∑ c : Fin N → Fin N, if IsGoodStep (P.run c) c i then (1 : ℝ) else 0) =
          ∑ rest : {j : Fin N // j ≠ i} → Fin N,
            ∑ x : Fin N,
              if IsGoodStep (P.run (e (x, rest))) (e (x, rest)) i then (1 : ℝ) else 0 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    rw [hsplit, Finset.mul_sum]
    have hcard_eq : Fintype.card (Fin N → Fin N) =
        Fintype.card ({j : Fin N // j ≠ i} → Fin N) * N := by
      rw [Fintype.card_congr e.symm, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    rw [hcard_eq, Nat.cast_mul, show (Fintype.card ({j : Fin N // j ≠ i} → Fin N) : ℝ) * (N : ℝ) =
        ∑ _ : {j : Fin N // j ≠ i} → Fin N, (N : ℝ) by simp]
    refine Finset.sum_le_sum fun rest _ => ?_
    let c₀ := e (⟨0, hposN⟩, rest)
    have hupd : ∀ x : Fin N, e (x, rest) = Function.update c₀ i x := fun x => by
      funext j
      by_cases hj : j = i
      · subst hj; simp [e, c₀, Function.update_self]
      · simp [e, c₀, Equiv.piSplitAt_symm_apply, hj]
    simp_rw [hupd]
    rw [Finset.sum_boole]
    exact_mod_cast card_good_fiber_ge P i c₀
  have hgood_sum : (N : ℝ) * (Fintype.card (Fin N → Fin N) : ℝ) ≤
      2 * ∑ c : Fin N → Fin N,
        ((Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card : ℝ) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_sum i
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at h1
    simpa [Finset.sum_boole] using h1
  have hcmc_sum : (N : ℝ) * ∑ c : Fin N → Fin N,
        ((Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card : ℝ) ≤
      36 * ∑ c : Fin N → Fin N, (pebblingCMC (P.run c) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    exact_mod_cast romix_pebblingCMC_ge_goodSteps hN (P.valid c)
  rw [expectedROMixPebblingCMC, div_le_div_iff₀ (by norm_num) hcard_pos]
  nlinarith

/-- One inductive coordinate step of the causal prefix martingale bound. -/
private theorem prefix_martingale_step_le {N : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (Good : (Fin N → α) → Fin N → Prop) {p : ℝ}
    (hcausal : ∀ (y₁ y₂ : Fin N → α) (i j : Fin N),
      j < i → (∀ l : Fin N, l < i → y₁ l = y₂ l) → (Good y₁ j ↔ Good y₂ j))
    (hfiber : ∀ (i : Fin N) (y : Fin N → α),
      open Classical in
      p * (Fintype.card α : ℝ) ≤
        ((Finset.univ.filter fun x : α => Good (Function.update y i x) i).card : ℝ))
    {k : ℕ} (hk : k < N) :
    open Classical in
    ∑ y : Fin N → α,
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => i.val < k + 1 ∧ Good y i).card ≤
      (1 - p / 2) * ∑ y : Fin N → α,
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => i.val < k ∧ Good y i).card := by
  classical
  let idx : Fin N := ⟨k, hk⟩
  let e := (Equiv.piSplitAt idx (fun _ : Fin N => α)).symm
  let cnt (n : ℕ) (y : Fin N → α) : ℕ :=
    (Finset.univ.filter fun i : Fin N => i.val < n ∧ Good y i).card
  have hstep : ∀ y : Fin N → α, cnt (k + 1) y = cnt k y + if Good y idx then 1 else 0 := fun y => by
    let S₁ := Finset.univ.filter fun i : Fin N => i.val < k ∧ Good y i
    let S₂ : Finset (Fin N) := if Good y idx then {idx} else ∅
    have hdisj : Disjoint S₁ S₂ := by dsimp only [S₁, S₂]; split_ifs <;> simp [idx]
    have hunion : (Finset.univ.filter fun i : Fin N => i.val < k + 1 ∧ Good y i) = S₁ ∪ S₂ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      split_ifs with hg
      · simp only [Finset.mem_singleton, Fin.ext_iff, idx]
        exact ⟨fun ⟨hlt, hjg⟩ => if hjk : j.val = k then Or.inr hjk else Or.inl ⟨by omega, hjg⟩,
          fun h => h.elim (fun ⟨hlt, hjg⟩ => ⟨by omega, hjg⟩)
            (fun hjk => ⟨by omega, (Fin.ext hjk : j = idx) ▸ hg⟩)⟩
      · simp only [Finset.notMem_empty, or_false]
        exact ⟨fun ⟨hlt, hjg⟩ => ⟨by
          by_contra hge
          exact hg ((Fin.ext (by dsimp only [idx]; omega) : j = idx) ▸ hjg), hjg⟩,
          fun ⟨hlt, hjg⟩ => ⟨by omega, hjg⟩⟩
    change (Finset.univ.filter fun i : Fin N => i.val < k + 1 ∧ Good y i).card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    dsimp only [S₁, S₂, cnt]
    split_ifs <;> simp
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right,
    ← Equiv.sum_comp e, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ => ?_
  let y₀ := e (Classical.arbitrary α, rest)
  have hupd : ∀ x : α, e (x, rest) = Function.update y₀ idx x := fun x => by
    funext j
    by_cases hj : j = idx
    · subst hj; simp [e, y₀, Function.update_self]
    · simp [e, y₀, Equiv.piSplitAt_symm_apply, hj]
  have hcnt_const : ∀ x : α, cnt k (Function.update y₀ idx x) = cnt k y₀ := fun x => by
    dsimp only [cnt]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hjk => hcausal _ _ idx j (show j < idx from hjk)
      fun l hl => Function.update_of_ne (ne_of_lt hl) x y₀
  simp_rw [hupd]
  change ∑ x : α, (1 / 2 : ℝ) ^ cnt (k + 1) (Function.update y₀ idx x) ≤
    (1 - p / 2) * ∑ x : α, (1 / 2 : ℝ) ^ cnt k (Function.update y₀ idx x)
  simp_rw [hstep, hcnt_const]
  let B := Finset.univ.filter fun x : α => Good (Function.update y₀ idx x) idx
  have hB : p * (Fintype.card α : ℝ) ≤ (B.card : ℝ) := hfiber idx y₀
  have hB_le : B.card ≤ Fintype.card α := Finset.card_le_univ B
  have hlhs : ∑ x : α,
        (1 / 2 : ℝ) ^ (cnt k y₀ + if Good (Function.update y₀ idx x) idx then 1 else 0) =
      (1 / 2 : ℝ) ^ cnt k y₀ * ((Fintype.card α : ℝ) - (B.card : ℝ) / 2) := by
    have hterm : ∀ x : α,
        (1 / 2 : ℝ) ^ (cnt k y₀ + if Good (Function.update y₀ idx x) idx then 1 else 0) =
        (1 / 2 : ℝ) ^ cnt k y₀ * (if x ∈ B then (1 / 2 : ℝ) else 1) := fun x => by
      by_cases hx : Good (Function.update y₀ idx x) idx
      · have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        simp [hx, hxB, pow_succ]
      · have hxB : x ∉ B := fun h => hx (Finset.mem_filter.mp h).2
        simp [hx, hxB]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (Finset.univ.filter (· ∈ B)).card = B.card := by simp
    have h2 : (Finset.univ.filter (· ∉ B)).card = Fintype.card α - B.card := by
      rw [show Finset.univ.filter (· ∉ B) = Finset.univ \ B by ext; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    rw [h1, h2, Nat.cast_sub hB_le]
    ring
  have hrhs : (1 - p / 2) * ∑ _ : α, (1 / 2 : ℝ) ^ cnt k y₀ =
      (1 / 2 : ℝ) ^ cnt k y₀ * ((1 - p / 2) * (Fintype.card α : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hlhs, hrhs]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ cnt k y₀ := by positivity
  nlinarith

/-- **Causal Prefix Martingale Bound**: given a finite alphabet `α` and a prefix-causal predicate
`Good : (Fin N → α) → Fin N → Prop` that holds on at least a `p`-fraction of every single-coordinate
fiber, the exponential moment satisfies
`∑ y : Fin N → α, (1 / 2) ^ |{i | Good y i}| ≤ (1 - p / 2) ^ N * |Fin N → α|`. -/
theorem prefix_martingale_half_sum_le {N : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (Good : (Fin N → α) → Fin N → Prop) {p : ℝ}
    (hcausal : ∀ (y₁ y₂ : Fin N → α) (i j : Fin N),
      j < i → (∀ l : Fin N, l < i → y₁ l = y₂ l) → (Good y₁ j ↔ Good y₂ j))
    (hfiber : ∀ (i : Fin N) (y : Fin N → α),
      open Classical in
      p * (Fintype.card α : ℝ) ≤
        ((Finset.univ.filter fun x : α => Good (Function.update y i x) i).card : ℝ)) :
    open Classical in
    ∑ y : Fin N → α, (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => Good y i).card ≤
      (1 - p / 2) ^ N * (Fintype.card (Fin N → α) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hp : p ≤ 2 := by
    have h0 := hfiber ⟨0, hN⟩ (fun _ => Classical.arbitrary α)
    have hle : ((Finset.univ.filter fun x : α =>
        Good (Function.update (fun _ => Classical.arbitrary α) ⟨0, hN⟩ x) ⟨0, hN⟩).card : ℝ) ≤
        (Fintype.card α : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  suffices ∀ m ≤ N,
      ∑ y : Fin N → α,
          (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => i.val < m ∧ Good y i).card ≤
        (1 - p / 2) ^ m * (Fintype.card (Fin N → α) : ℝ) by
    simpa [Fin.isLt] using this N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    calc _ ≤ (1 - p / 2) * ∑ y : Fin N → α,
              (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => i.val < k ∧ Good y i).card :=
            prefix_martingale_step_le Good hcausal hfiber (by omega)
      _ ≤ (1 - p / 2) * ((1 - p / 2) ^ k * (Fintype.card (Fin N → α) : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ = (1 - p / 2) ^ (k + 1) * (Fintype.card (Fin N → α) : ℝ) := by rw [pow_succ']; ring

/-- Tail-probability extraction from a `1 / 2`-base exponential moment bound: if
`∑ x, (1 / 2) ^ f x ≤ base ^ N * |α|` and `2 * base ^ d ≤ r ^ d`, then
`|{x | d * f x < N}| ≤ r ^ N * |α|`. -/
theorem card_low_of_half_sum_le {α : Type*} [Fintype α] {N d : ℕ} (f : α → ℕ)
    {base r : ℝ} (hsum : ∑ x : α, (1 / 2 : ℝ) ^ f x ≤ base ^ N * (Fintype.card α : ℝ))
    (hbase : 0 ≤ base) (hr : 0 ≤ r) (hratio : 2 * base ^ d ≤ r ^ d) :
    open Classical in
    ((Finset.univ.filter fun x : α => d * f x < N).card : ℝ) ≤ r ^ N * (Fintype.card α : ℝ) := by
  classical
  have hd : d ≠ 0 := by rintro rfl; norm_num at hratio
  let Low := Finset.univ.filter fun x : α => d * f x < N
  have hlow_bound : (Low.card : ℝ) * (1 / 2 : ℝ) ^ (N / d) ≤ base ^ N * (Fintype.card α : ℝ) := by
    calc (Low.card : ℝ) * (1 / 2 : ℝ) ^ (N / d)
        = ∑ _ ∈ Low, (1 / 2 : ℝ) ^ (N / d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Low, (1 / 2 : ℝ) ^ f x := Finset.sum_le_sum fun x hx =>
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd) |>.mpr (by
                have hlt := (Finset.mem_filter.mp hx).2
                rw [Nat.mul_comm]; exact le_of_lt hlt))
      _ ≤ ∑ x : α, (1 / 2 : ℝ) ^ f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Low)
              fun _ _ _ => by positivity
      _ ≤ base ^ N * (Fintype.card α : ℝ) := hsum
  have hpow_le : (2 : ℝ) ^ (N / d) * base ^ N ≤ r ^ N := by
    refine le_of_pow_le_pow_left₀ hd (by positivity) ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (N / d) d]
    have h1 : (2 : ℝ) ^ (d * (N / d)) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le N d)
    calc (2 : ℝ) ^ (d * (N / d)) * base ^ (N * d)
        ≤ (2 : ℝ) ^ N * base ^ (N * d) := by gcongr
      _ = (2 * base ^ d) ^ N := by rw [mul_pow, ← pow_mul, mul_comm d N]
      _ ≤ (r ^ d) ^ N := by gcongr
      _ = r ^ (N * d) := by rw [← pow_mul, mul_comm d N]
  calc (Low.card : ℝ)
      = (Low.card : ℝ) * (1 / 2 : ℝ) ^ (N / d) * (2 : ℝ) ^ (N / d) := by
          rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (base ^ N * (Fintype.card α : ℝ)) * (2 : ℝ) ^ (N / d) := by gcongr
    _ = ((2 : ℝ) ^ (N / d) * base ^ N) * (Fintype.card α : ℝ) := by ring
    _ ≤ r ^ N * (Fintype.card α : ℝ) := by gcongr

/-- **Exponential Tail Bound for Online `ROMix` Pebblers**: for every online parallel black
pebbler `P`, the fraction of challenge sequences `c : Fin N → Fin N` with
`144 * pebblingCMC (P.run c) < N²` is at most `(9 / 10) ^ N`. -/
theorem prob_lowCMC_onlineROMix_le {N : ℕ} {hN : 1 ≤ N} (P : OnlineROMixPebbler N hN) :
    open Classical in
    ((Finset.univ.filter fun c : Fin N → Fin N =>
        144 * pebblingCMC (P.run c) < N ^ 2).card : ℝ) /
        (Fintype.card (Fin N → Fin N) : ℝ) ≤
      (9 / 10 : ℝ) ^ N := by
  classical
  have hposN : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hposN⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Fin N) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmart :
      ∑ c : Fin N → Fin N,
          (1 / 2 : ℝ) ^ (Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card ≤
        (3 / 4 : ℝ) ^ N * (Fintype.card (Fin N → Fin N) : ℝ) := by
    have h := prefix_martingale_half_sum_le (p := 1 / 2)
      (fun c i => IsGoodStep (P.run c) c i)
      (fun c₁ c₂ i j hji hag => online_isGoodStep_eq_of_lt P hji hag)
      (fun i c => by
        rw [Fintype.card_fin]
        have hnat : (N : ℝ) ≤ 2 * ((Finset.univ.filter fun x : Fin N =>
            IsGoodStep (P.run (Function.update c i x)) (Function.update c i x) i).card : ℝ) := by
          exact_mod_cast card_good_fiber_ge P i c
        linarith)
    have h34 : (1 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
    rwa [h34] at h
  have hsub : (Finset.univ.filter fun c : Fin N → Fin N => 144 * pebblingCMC (P.run c) < N ^ 2) ⊆
      Finset.univ.filter fun c : Fin N → Fin N =>
        4 * (Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card < N := by
    intro c hc
    have hlt : 144 * pebblingCMC (P.run c) < N ^ 2 := (Finset.mem_filter.mp hc).2
    have hdet := romix_pebblingCMC_ge_goodSteps hN (P.valid c)
    set g := (Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card
    have h4 : 4 * g * N < N * N := by nlinarith [sq N]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_mul_lt_mul_right h4⟩
  have hlow := card_low_of_half_sum_le
    (fun c : Fin N → Fin N => (Finset.univ.filter fun i : Fin N => IsGoodStep (P.run c) c i).card)
    hmart (by norm_num) (by norm_num) (by norm_num : 2 * (3 / 4 : ℝ) ^ 4 ≤ (9 / 10 : ℝ) ^ 4)
  rw [div_le_iff₀ hcard_pos]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hlow

end OnlinePebbler

end Cslib.Crypto.Protocols.Scrypt
