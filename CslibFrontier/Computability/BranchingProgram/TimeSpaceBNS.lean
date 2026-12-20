/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Computability.Circuit.Frontier.NOFFormula
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import CslibFrontier.Computability.Complexity.Classes.P
public import Cslib.Computability.Languages.Slice
import CslibFrontier.Computability.Complexity.Classes.P.Slices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Babai–Nisan–Szegedy time–space tradeoffs for oblivious branching programs

Unconditional time–space tradeoffs `T = Ω(n log(n / (log n · log W)))` for deterministic and
fixed-schedule randomized oblivious branching programs on an explicit pointer-indexed generalized
inner product language `labeledGIPLang`, after Babai, Nisan, and Szegedy [BabaiNisanSzegedy1992]
and Jukna [Jukna2012]:

1. **Oblivious branching programs and bridges (`ObliviousBP`, `RandomizedObliviousBP`):**
   An `ObliviousBP ι α W T` consists of `T` coordinate-indexed transition layers on `Fin W` states,
   together with explicit semantics-preserving embeddings into `BranchingProgram` of size
   `(T + 1) * W` (`ObliviousBP.toBranchingProgram`) and from `MonoidProgram` over
   `Function.End (Fin W)` (`ObliviousBP.ofMonoidProgram`). A `RandomizedObliviousBP ι α W T` is a
   distribution (`PMF`) over transition tables sharing a fixed oblivious schedule `var : Fin T → ι`.

2. **Epoch chopping + Hall block avoidance → NOF protocol compiler
   (`exists_nof_protocol_of_obliviousBP`):**
   Given an oblivious schedule `var : Fin T → Fin n` on a data coordinate pool `D ⊆ Fin n`, letting
   `d ≥ 1` satisfy `2 * T ≤ (d + 1) * #D`, Markov's inequality leaves `#L ≥ #D / 2` variables read
   at most `d` times. Grouping `L`-steps into `q ≤ 4 * d ^ 2 + 1` contiguous epochs of at most
   `B = #L / (2 * d)` `L`-steps each, greedily assigning epochs to `d + 1` player bags, and invoking
   Hall block avoidance (`Cslib.Circuits.Frontier.exists_disjoint_blocks_avoiding_bags`) produces
   `d + 1` pairwise disjoint blocks `X : Fin (d + 1) → Finset (Fin n)` of size
   `#L / (2 * d * (d + 1))` such that every epoch avoids its owning player's block. Any
   deterministic (resp. `ε`-error randomized) oblivious BP with schedule `var` compiles to a
   `(d + 1)`-party `NOF.Protocol` (resp. `NOF.PublicCoin` protocol) on `X` of depth at most
   `(4 * d ^ 2 + 1) * Nat.clog 2 W`.

3. **Explicit pointer-indexed generalized inner product (`labeledGIPSlice`, `labeledGIPLang ∈ P`):**
   Splitting `n` bits into `half = n / 2` data bits and `n - half` control bits encoding
   `(k, m, pointers)` in binary (`bw = Nat.clog 2 (half + 1) + 1` bits per field), any family of
   `k` disjoint `m`-element data blocks embeds `NOF.gip` directly into `labeledGIPSlice n` whenever
   `2 * bw + k * m * bw ≤ n - half`, while `labeledGIPLang ∈ Complexity.P encBits`.

4. **Babai–Nisan–Szegedy time–space tradeoffs:**
   Combining the compiler with `NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le` and
   `NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le` yields:
   - Deterministic (`bns_obliviousBP_timeSpace_tradeoff`, and on canonical oblivious
     `BranchingProgram` via `ObliviousBP.ofBranchingProgram` in
     `bns_branchingProgram_timeSpace_tradeoff`), whenever `8 * d ≤ n / 2` and
     `2 * bw ≤ n - n / 2`:
     `2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W)`.
   - `1 / 3`-error randomized (`bns_randomizedObliviousBP_timeSpace_tradeoff`), whenever
     `8 * d ≤ n / 2` and `2 * bw ≤ n - n / 2`:
     `2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2)`.
   In particular, constant-pass (`T ≤ r * n`) randomized oblivious BPs require exponential width
   `W ≥ 2 ^ Ω(n / (r ^ 3 * 4 ^ r * log n))`, and polynomial width `W ≤ n ^ c` forces superlinear
   time `T = Ω(n * log n)`.

## Main definitions

* `Cslib.BranchingPrograms.ObliviousBP`, `Cslib.BranchingPrograms.ObliviousTransitions`,
  `Cslib.BranchingPrograms.RandomizedObliviousBP`: deterministic and fixed-schedule randomized
  oblivious branching programs.
* `Cslib.BranchingPrograms.ObliviousBP.toBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.ofBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.ofMonoidProgram`: bridges to and from canonical
  branching-program models.
* `Cslib.BranchingPrograms.labeledGIPSlice`, `Cslib.BranchingPrograms.labeledGIPLang`: explicit
  pointer-indexed generalized inner product.

## Main results

* `Cslib.BranchingPrograms.ObliviousBP.eval_toBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.eval_ofBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.eval_ofMonoidProgram`: semantic equivalence of the bridges.
* `Cslib.BranchingPrograms.exists_epochs_and_blocks_of_schedule`: epoch-chopping and Hall
  block-avoidance decomposition for any oblivious schedule.
* `Cslib.BranchingPrograms.exists_nof_publicCoin_of_randomizedObliviousBP`: compilation of
  fixed-schedule randomized oblivious BPs to `NOF.PublicCoin` protocols.
* `Cslib.BranchingPrograms.labeledGIPLang_mem_P`: `labeledGIPLang ∈ P encBits`.
* `Cslib.BranchingPrograms.bns_obliviousBP_timeSpace_tradeoff`,
  `Cslib.BranchingPrograms.bns_branchingProgram_timeSpace_tradeoff`,
  `Cslib.BranchingPrograms.bns_randomizedObliviousBP_timeSpace_tradeoff`: Babai–Nisan–Szegedy
  deterministic (including canonical `BranchingProgram`) and `1 / 3`-error randomized time–space
  tradeoffs on `labeledGIPSlice`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 15][Jukna2012]
-/

public section

namespace Cslib.BranchingPrograms

open Finset BitString Cslib.Communication Cslib.Probability Cslib.Circuits.Frontier
open Turing.MultiTapeTM

/-! ### 1. Deterministic and fixed-schedule randomized oblivious branching programs -/

/-- A deterministic oblivious branching program of width `W` and length `T` over inputs `ι → α`:
at step `t : Fin T` it queries coordinate `var t` and transitions along `step t (x (var t))`. -/
structure ObliviousBP (ι α : Type*) (W T : ℕ) where
  /-- Coordinate read at each layer (oblivious of input and state). -/
  var : Fin T → ι
  /-- Transition function at each layer and letter. -/
  step : Fin T → α → Fin W → Fin W
  /-- Initial state in `Fin W`. -/
  start : Fin W
  /-- Accepting states at layer `T`. -/
  accept : Fin W → Bool

/-- Run steps `[a, b)` of an `ObliviousBP` on input `x` starting from state `s`. -/
@[expose]
def ObliviousBP.runInterval {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) (x : ι → α)
    (a b : ℕ) (hb : b ≤ T) (s : Fin W) : Fin W :=
  match b with
  | 0 => s
  | b' + 1 =>
    if a ≤ b' then
      P.step ⟨b', hb⟩ (x (P.var ⟨b', hb⟩)) (P.runInterval x a b' (Nat.le_of_succ_le hb) s)
    else s

/-- Output of an `ObliviousBP` on input `x`. -/
@[expose]
def ObliviousBP.eval {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) (x : ι → α) : Bool :=
  P.accept (P.runInterval x 0 T le_rfl P.start)

theorem ObliviousBP.runInterval_self {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) (a : ℕ) (ha : a ≤ T) (s : Fin W) :
    P.runInterval x a a ha s = s := by
  cases a <;> simp [runInterval]

theorem ObliviousBP.runInterval_succ {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ T) (s : Fin W) :
    P.runInterval x a (b + 1) hb s =
      P.step ⟨b, hb⟩ (x (P.var ⟨b, hb⟩)) (P.runInterval x a b (Nat.le_of_succ_le hb) s) := by
  simp [runInterval, hab]

theorem ObliviousBP.runInterval_trans {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (s : Fin W) :
    P.runInterval x b c hc (P.runInterval x a b (hbc.trans hc) s) =
      P.runInterval x a c hc s := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.le_zero.mp hbc
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    rfl
  | succ c' ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · rw [runInterval_self]
    · have hbc' : b ≤ c' := Nat.lt_succ_iff.mp hlt
      rw [runInterval_succ P x hbc' hc, runInterval_succ P x (hab.trans hbc') hc,
        ih hbc' (Nat.le_of_succ_le hc)]

theorem ObliviousBP.runInterval_congr {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    {x y : ι → α} {a b : ℕ} (hb : b ≤ T) (s : Fin W)
    (hxy : ∀ t : Fin T, a ≤ t.val → t.val < b → x (P.var t) = y (P.var t)) :
    P.runInterval x a b hb s = P.runInterval y a b hb s := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    simp only [runInterval]
    split_ifs with h
    · rw [hxy ⟨b', hb⟩ h (Nat.lt_succ_self b'),
        ih (Nat.le_of_succ_le hb) fun t ha ht => hxy t ha (Nat.lt_succ_of_lt ht)]
    · rfl

/-- Ranked graph representation of an `ObliviousBP` on `Fin (T + 1) × Fin W`, bridging to canonical
`Cslib.BranchingPrograms.BranchingProgram`. -/
def ObliviousBP.toGraph {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) :
    BranchingProgram.Graph ι α (Fin (T + 1) × Fin W) where
  start := (⟨0, Nat.zero_lt_succ T⟩, P.start)
  node
    | (t, s) =>
      if h : t.val < T then
        .branch (P.var ⟨t.val, h⟩) fun a => (⟨t.val + 1, Nat.succ_lt_succ h⟩, P.step ⟨t.val, h⟩ a s)
      else
        .sink (P.accept s)
  rank
    | (t, _) => T - t.val
  rank_lt := fun p i next a h => by
    rcases p with ⟨t, s⟩
    dsimp only at h ⊢
    split_ifs at h with hlt
    · cases h
      change T - (t.val + 1) < T - t.val
      omega

/-- Compile an `ObliviousBP ι α W T` to a canonical `BranchingProgram ι α` of size `(T + 1) * W`. -/
noncomputable def ObliviousBP.toBranchingProgram {ι α : Type*} {W T : ℕ}
    (P : ObliviousBP ι α W T) : BranchingProgram ι α :=
  P.toGraph.toBranchingProgram

theorem ObliviousBP.size_toBranchingProgram {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) :
    P.toBranchingProgram.size = (T + 1) * W := by
  simp only [toBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram,
    Fintype.card_prod, Fintype.card_fin]

theorem ObliviousBP.eval_toBranchingProgram {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) : P.toBranchingProgram.eval x = P.eval x := by
  have haux : ∀ rem (t : ℕ) (ht : t + rem = T) (s : Fin W),
      P.toGraph.evalNode x (⟨t, by omega⟩, s) =
        P.accept (P.runInterval x t T le_rfl s) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht s
      obtain rfl : t = T := by omega
      rw [P.runInterval_self,
        BranchingProgram.Graph.evalNode_sink x (b := P.accept s) (by simp [toGraph])]
    | succ rem ih =>
      intro t ht s
      have hlt : t < T := by omega
      rw [BranchingProgram.Graph.evalNode_branch x (i := P.var ⟨t, hlt⟩)
          (next := fun a => (⟨t + 1, Nat.succ_lt_succ hlt⟩, P.step ⟨t, hlt⟩ a s))
          (by simp [toGraph, hlt]),
        ih (t + 1) (by omega), ← P.runInterval_trans x (Nat.le_succ t) hlt le_rfl s,
        P.runInterval_succ x le_rfl hlt s, P.runInterval_self]
  exact (P.toGraph.eval_toBranchingProgram x).trans (haux T 0 (Nat.zero_add T) P.start)

/-- Convert a `MonoidProgram` over `Function.End (Fin W)` into an `ObliviousBP` of length
`M.toList.length` computing `accept (M.eval x start)`. -/
def ObliviousBP.ofMonoidProgram {ι α : Type*} {W : ℕ}
    (M : MonoidProgram ι α (Function.End (Fin W))) (start : Fin W) (accept : Fin W → Bool) :
    ObliviousBP ι α W M.toList.length where
  var t := (M.toList.reverse[t.val]'(by rw [List.length_reverse]; exact t.isLt)).var
  step t a := (M.toList.reverse[t.val]'(by rw [List.length_reverse]; exact t.isLt)).select a
  start := start
  accept := accept

theorem ObliviousBP.eval_ofMonoidProgram {ι α : Type*} {W : ℕ}
    (M : MonoidProgram ι α (Function.End (Fin W))) (start : Fin W) (accept : Fin W → Bool)
    (x : ι → α) :
    (ObliviousBP.ofMonoidProgram M start accept).eval x = accept (M.eval x start) := by
  have hrun : ∀ (k : ℕ) (hk : k ≤ M.toList.length),
      (ObliviousBP.ofMonoidProgram M start accept).runInterval x 0 k hk start =
        ((M.toList.reverse.take k).reverse.map (·.eval x)).prod start := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [ObliviousBP.runInterval_succ _ x (Nat.zero_le k) hk start, ih (Nat.le_of_succ_le hk),
        List.take_succ_eq_append_getElem (by rwa [List.length_reverse]), List.reverse_append,
        List.reverse_singleton, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      rfl
  rw [ObliviousBP.eval, MonoidProgram.eval_eq_prod]
  refine congrArg accept ?_
  change (ObliviousBP.ofMonoidProgram M start accept).runInterval x 0 M.toList.length
    le_rfl start = _
  simpa only [List.take_of_length_le
    (by rw [List.length_reverse] : M.toList.reverse.length ≤ M.toList.length),
    List.reverse_reverse] using hrun M.toList.length le_rfl

/-- Convert a canonical oblivious `BranchingProgram ι α` with horizon `T`
(`hobl : P.IsOblivious T`) into an `ObliviousBP ι α P.size T` of width `P.size`. -/
noncomputable def ObliviousBP.ofBranchingProgram {ι α : Type*} (P : BranchingProgram ι α)
    (T : ℕ) (hobl : P.IsOblivious T) : ObliviousBP ι α P.size T where
  var := Classical.choose hobl
  step _ a v := match P.stepOf v with
    | .sink _ => v
    | .branch _ next => next a
  start := P.start
  accept v := match P.stepOf v with
    | .sink b => b
    | .branch _ _ => false

/-- Semantic equivalence for `ObliviousBP.ofBranchingProgram`: whenever `P.RunsInTime T` and
`P.IsOblivious T`, the converted `ObliviousBP` computes `P.eval` identically. -/
theorem ObliviousBP.eval_ofBranchingProgram {ι α : Type*} (P : BranchingProgram ι α) (T : ℕ)
    (hrun : P.RunsInTime T) (hobl : P.IsOblivious T) (x : ι → α) :
    (ObliviousBP.ofBranchingProgram P T hobl).eval x = P.eval x := by
  have hiter : ∀ (t : ℕ) (ht : t ≤ T),
      (ObliviousBP.ofBranchingProgram P T hobl).runInterval x 0 t ht P.start =
        P.iterStep x t P.start := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      rw [ObliviousBP.runInterval_succ _ x (Nat.zero_le t) ht P.start,
        ih (Nat.le_of_succ_le ht),
        show P.iterStep x (t + 1) P.start = P.oneStep x (P.iterStep x t P.start) from
          Function.iterate_succ_apply' _ t _]
      dsimp only [ofBranchingProgram, BranchingProgram.oneStep]
      cases hst : P.stepOf (P.iterStep x t P.start) with
      | sink _ => rfl
      | branch i next => rw [Classical.choose_spec hobl x t ht i next hst]
  rw [ObliviousBP.eval, show (ObliviousBP.ofBranchingProgram P T hobl).start = P.start from rfl,
    hiter T le_rfl]
  dsimp only [ofBranchingProgram]
  rw [BranchingProgram.stepOf_iterStep_eq_sink_of_evalTime_le P x T P.start (hrun x)]
  rfl

/-- Transition table and acceptance predicate for a fixed oblivious schedule. -/
structure ObliviousTransitions (α : Type*) (W T : ℕ) where
  /-- Transition function at each layer and letter. -/
  step : Fin T → α → Fin W → Fin W
  /-- Initial state in `Fin W`. -/
  start : Fin W
  /-- Accepting states at layer `T`. -/
  accept : Fin W → Bool

/-- Pair a transition table with a fixed schedule `var` to obtain a deterministic `ObliviousBP`. -/
@[expose]
def ObliviousTransitions.toObliviousBP {ι α : Type*} {W T : ℕ} (var : Fin T → ι)
    (tr : ObliviousTransitions α W T) : ObliviousBP ι α W T :=
  ⟨var, tr.step, tr.start, tr.accept⟩

/-- A fixed-schedule public-coin randomized oblivious branching program of width `W` and length
`T`. -/
structure RandomizedObliviousBP (ι α : Type*) (W T : ℕ) where
  /-- Fixed oblivious variable schedule shared across random coins. -/
  var : Fin T → ι
  /-- Distribution over transition tables. -/
  dist : PMF (ObliviousTransitions α W T)

/-- `R` solves `f` with worst-case error at most `ε` on every input `x`. -/
@[expose]
def RandomizedObliviousBP.Solves {ι α : Type*} {W T : ℕ}
    (R : RandomizedObliviousBP ι α W T) (ε : ℝ) (f : (ι → α) → Bool) : Prop :=
  ∀ x : ι → α,
    PMF.errorProb (fun (tr : ObliviousTransitions α W T) x =>
      f x = (tr.toObliviousBP R.var).eval x) R.dist x ≤ ε

/-! ### 2. Epoch chopping, greedy bag packing, and Hall block avoidance -/

/-- Greedy assignment of `q` items of weight `w e ≤ B` (`∑ w e ≤ Total`) to `r + 1` bags. -/
private noncomputable def greedyAssign {r : ℕ} :
    (q : ℕ) → (Fin q → ℕ) → (Fin (r + 1) → ℕ) × (Fin q → Fin (r + 1))
  | 0, _ => (fun _ => 0, Fin.elim0)
  | q + 1, w =>
    let prev := greedyAssign q (fun e : Fin q => w e.castSucc)
    let load := prev.1
    let j₀ : Fin (r + 1) :=
      Classical.choose (Finset.exists_min_image univ load ⟨0, mem_univ 0⟩)
    (Function.update load j₀ (load j₀ + w (Fin.last q)), Fin.snoc prev.2 j₀)

private theorem greedyAssign_spec {r : ℕ} :
    ∀ (q : ℕ) (w : Fin q → ℕ) (B : ℕ),
      (∀ e : Fin q, w e ≤ B) →
      (∀ j : Fin (r + 1), (greedyAssign (r := r) q w).1 j =
          ∑ e : Fin q with (greedyAssign (r := r) q w).2 e = j, w e) ∧
      (∀ j : Fin (r + 1), (greedyAssign (r := r) q w).1 j ≤
          ((∑ e : Fin q, w e) + r * B) / (r + 1))
  | 0, _, _, _ => ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
  | q + 1, w, B, hB => by
    obtain ⟨hsum_prev, hbd_prev⟩ := greedyAssign_spec (r := r) q (fun e : Fin q => w e.castSucc) B
      fun e => hB e.castSucc
    set prev := greedyAssign (r := r) q (fun e : Fin q => w e.castSucc)
    let j₀ : Fin (r + 1) :=
      Classical.choose (Finset.exists_min_image univ prev.1 ⟨0, mem_univ 0⟩)
    have hj₀_min : ∀ j : Fin (r + 1), prev.1 j₀ ≤ prev.1 j := fun j =>
      (Classical.choose_spec (Finset.exists_min_image univ prev.1 ⟨0, mem_univ 0⟩)).2 j (mem_univ j)
    have hmul_min : (r + 1) * prev.1 j₀ ≤ ∑ e : Fin q, w e.castSucc := by
      calc (r + 1) * prev.1 j₀ = ∑ _ : Fin (r + 1), (prev.1 j₀ : ℕ) := by simp
        _ ≤ ∑ j : Fin (r + 1), prev.1 j := sum_le_sum fun j _ => hj₀_min j
        _ = ∑ e : Fin q, w e.castSucc := by
          simp_rw [hsum_prev]
          rw [Finset.sum_fiberwise_of_maps_to (g := prev.2) fun _ _ => mem_univ _]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [sum_filter, Fin.sum_univ_castSucc,
        show greedyAssign (r := r) (q + 1) w =
          (Function.update prev.1 j₀ (prev.1 j₀ + w (Fin.last q)), Fin.snoc prev.2 j₀) from rfl]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← sum_filter, ← hsum_prev j,
        Function.update_apply]
      by_cases hj : j = j₀
      · simp [hj]
      · simp [hj, Ne.symm hj]
    · dsimp only [greedyAssign]
      rw [Fin.sum_univ_castSucc]
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self, Nat.le_div_iff_mul_le (Nat.succ_pos r)]
        change (prev.1 j₀ + w (Fin.last q)) * (r + 1) ≤ _
        have := Nat.mul_le_mul_left r (hB (Fin.last q))
        have : (prev.1 j₀ + w (Fin.last q)) * (r + 1) =
            (r + 1) * prev.1 j₀ + w (Fin.last q) + r * w (Fin.last q) := by ring
        omega
      · rw [Function.update_of_ne hj]
        exact (hbd_prev j).trans (Nat.div_le_div_right (by omega))

/-- Markov's inequality for read frequencies: if `2 * T ≤ (d + 1) * #D`, then at least half of `D`
consists of coordinates queried at most `d` times by `var : Fin T → Fin n`. -/
private theorem lightPool_card_ge_half {n T d : ℕ} (var : Fin T → Fin n) (D : Finset (Fin n))
    (hT : 2 * T ≤ (d + 1) * D.card) :
    D.card ≤ 2 * (D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d).card := by
  classical
  let H := D.filter fun i => ¬ (#(univ.filter fun t : Fin T => var t = i) ≤ d)
  have hH_sum : (d + 1) * H.card ≤ T := by
    calc (d + 1) * H.card = ∑ _i ∈ H, (d + 1) := by simp [mul_comm]
      _ ≤ ∑ i ∈ H, #(univ.filter fun t : Fin T => var t = i) :=
          sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hi).2)
      _ = #(H.biUnion fun i => univ.filter fun t : Fin T => var t = i) :=
          (card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun t ha hb =>
            hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)).symm
      _ ≤ T := (card_le_univ _).trans_eq (by simp)
  have hDLH : (D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d).card + H.card =
      D.card := Finset.card_filter_add_card_filter_not _
  have h2H : 2 * H.card ≤ D.card := Nat.le_of_mul_le_mul_left
    ((Nat.mul_left_comm (d + 1) 2 H.card).trans_le ((Nat.mul_le_mul_left 2 hH_sum).trans hT))
    (Nat.succ_pos d)
  omega

/-- Number of steps `< t` in schedule `var` that read a coordinate in `L`. -/
private def prefCount {n T : ℕ} (var : Fin T → Fin n) (L : Finset (Fin n)) (t : ℕ) : ℕ :=
  #(univ.filter fun u : Fin T => u.val < t ∧ var u ∈ L)

/-- Strict monotonicity of the `L`-step prefix count across any `L`-step `a < b`. -/
private theorem prefCount_lt_of_lt {n T : ℕ} (var : Fin T → Fin n) (L : Finset (Fin n))
    {a : Fin T} {b : ℕ} (hab : a.val < b) (haL : var a ∈ L) :
    prefCount var L a.val < prefCount var L b :=
  Finset.card_lt_card <| Finset.ssubset_iff_of_subset
    (fun _ hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hab,
      (mem_filter.mp hu).2.2⟩) |>.mpr
    ⟨a, mem_filter.mpr ⟨mem_univ _, hab, haL⟩, fun h => lt_irrefl _ (mem_filter.mp h).2.1⟩

/-- Any window `[c₁, c₂)` where the `L`-step prefix count stays inside `[lo, lo + B)` contains at
most `B` steps reading `L`, because the prefix count strictly increases across every `L`-step. -/
private theorem card_window_steps_le_of_prefCount {n T : ℕ} (var : Fin T → Fin n)
    (L : Finset (Fin n)) (c₁ c₂ lo B : ℕ)
    (hlo : ∀ t : Fin T, c₁ ≤ t.val → lo ≤ prefCount var L t.val)
    (hhi : ∀ t : Fin T, t.val < c₂ → var t ∈ L → prefCount var L t.val < lo + B) :
    #(univ.filter fun t : Fin T => c₁ ≤ t.val ∧ t.val < c₂ ∧ var t ∈ L) ≤ B := by
  refine (Finset.card_le_card_of_injOn (fun t : Fin T => prefCount var L t.val - lo)
    (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)).trans_eq (card_range B)
  · obtain ⟨hge, hlt, htL⟩ := (mem_filter.mp ht).2
    have := hlo t hge
    have := hhi t hlt htL
    rw [mem_coe, mem_range]
    dsimp only
    omega
  · have hpeq : prefCount var L t₁.val = prefCount var L t₂.val := by
      dsimp only at heq
      have := hlo t₁ (mem_filter.mp ht₁).2.1
      have := hlo t₂ (mem_filter.mp ht₂).2.1
      omega
    by_contra hne
    rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact (prefCount_lt_of_lt var L hlt (mem_filter.mp ht₁).2.2.2).ne hpeq
    · exact (prefCount_lt_of_lt var L hlt (mem_filter.mp ht₂).2.2.2).ne hpeq.symm

/-- Every step `t : Fin T` belongs to a unique half-open interval `[cut e, cut (e + 1))` for any
monotone partition `0 = cut 0 ≤ … ≤ cut q = T`. -/
private theorem existsUnique_epoch_of_monotone_cuts {T q : ℕ} (cut : Fin (q + 1) → ℕ)
    (h0 : cut 0 = 0) (hlast : cut (Fin.last q) = T) (hmono : Monotone cut) (t : Fin T) :
    ∃! e : Fin q, cut e.castSucc ≤ t.val ∧ t.val < cut e.succ := by
  have hex : ∀ {m : ℕ} (c : Fin (m + 1) → ℕ), c 0 = 0 → t.val < c (Fin.last m) →
      ∃ e : Fin m, c e.castSucc ≤ t.val ∧ t.val < c e.succ := by
    intro m
    induction m with
    | zero =>
      intro c hc0 hlt
      rw [Fin.last_zero, hc0] at hlt
      omega
    | succ m ih =>
      intro c hc0 hlt
      by_cases hle : c (Fin.last m).castSucc ≤ t.val
      · exact ⟨Fin.last m, hle, hlt⟩
      · obtain ⟨e, h1, h2⟩ := ih (fun i => c i.castSucc) hc0 (by omega)
        exact ⟨e.castSucc, h1, h2⟩
  obtain ⟨e₀, he₀⟩ := hex cut h0 (hlast.symm ▸ t.isLt)
  refine ⟨e₀, he₀, fun e he => by_contra fun hne => ?_⟩
  rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with hlt | hlt
  · have := hmono (show e.succ ≤ e₀.castSucc from Fin.le_def.mpr hlt)
    omega
  · have := hmono (show e₀.succ ≤ e.castSucc from Fin.le_def.mpr hlt)
    omega

/-- Chop `Fin T` into `q ≤ 4 * d ^ 2 + 1` contiguous epochs so each epoch contains at most
`B := L.card / (2 * d)` steps reading `L`, given that every coordinate in `L` is read `≤ d` times
and `4 * d ≤ L.card`. -/
private theorem exists_epoch_cuts_of_lightPool {n T d : ℕ} (hd : 1 ≤ d)
    (var : Fin T → Fin n) (L : Finset (Fin n))
    (hL_read : ∀ i ∈ L, #(univ.filter fun t : Fin T => var t = i) ≤ d)
    (hL_ge4d : 4 * d ≤ L.card) :
    let B := L.card / (2 * d)
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ),
      q ≤ 4 * d ^ 2 + 1 ∧ cut 0 = 0 ∧ cut (Fin.last q) = T ∧ Monotone cut ∧
      (∀ e : Fin q,
        #(univ.filter fun t : Fin T => cut e.castSucc ≤ t.val ∧ t.val < cut e.succ ∧ var t ∈ L) ≤
          B) ∧
      prefCount var L T ≤ d * L.card := by
  intro B
  have hB_pos : 0 < B := Nat.div_pos (by omega) (by omega)
  have hpref_mono : Monotone (prefCount var L) := fun _ _ hab =>
    card_le_card fun _ hu => mem_filter.mpr ⟨mem_univ _,
      lt_of_lt_of_le (mem_filter.mp hu).2.1 hab, (mem_filter.mp hu).2.2⟩
  have hpref_T : prefCount var L T ≤ d * L.card :=
    (card_le_card fun u hu => mem_biUnion.mpr ⟨var u, (mem_filter.mp hu).2.2, by simp⟩).trans <|
      card_biUnion_le.trans <| (sum_le_sum fun i hi => hL_read i hi).trans_eq (by simp [mul_comm])
  set q : ℕ := (d * L.card) / B + 1
  have hq_le : q ≤ 4 * d ^ 2 + 1 := by
    have : 2 * d * B + L.card % (2 * d) = L.card := Nat.div_add_mod L.card (2 * d)
    have := Nat.mod_lt L.card (by omega : 0 < 2 * d)
    have := Nat.le_mul_of_pos_right (2 * d) hB_pos
    have h4dB : d * L.card ≤ B * (4 * d ^ 2) :=
      (Nat.mul_le_mul_left d (by omega : L.card ≤ 2 * (2 * d * B))).trans_eq (by ring)
    have := Nat.div_le_of_le_mul h4dB
    omega
  let cut (e : Fin (q + 1)) : ℕ :=
    #((Finset.range T).filter fun t => prefCount var L t < e.val * B)
  have hcut_last : cut (Fin.last q) = T := by
    have hqB : d * L.card < q * B := by
      simpa only [q, Nat.add_one_mul] using Nat.lt_div_mul_add (a := d * L.card) hB_pos
    simpa only [cut, Fin.val_last, filter_true_of_mem fun t ht =>
      lt_of_le_of_lt ((hpref_mono (mem_range.mp ht).le).trans hpref_T) hqB] using card_range T
  have hcut_mono : Monotone cut := fun _ _ he => card_le_card fun _ ht =>
    mem_filter.mpr ⟨(mem_filter.mp ht).1,
      lt_of_lt_of_le (mem_filter.mp ht).2 (Nat.mul_le_mul_right B he)⟩
  have hcut_lt (e : Fin (q + 1)) (t : Fin T) :
      t.val < cut e ↔ prefCount var L t.val < e.val * B :=
    ⟨fun hlt => by_contra fun hge => not_lt.mpr
        ((card_le_card fun u hu => mem_range.mpr <| by_contra fun hle =>
          not_lt.mpr ((not_lt.mp hge).trans (hpref_mono (not_lt.mp hle)))
            (mem_filter.mp hu).2).trans_eq (card_range t.val)) hlt,
      fun hlt => (card_range (t.val + 1)).symm.trans_le <| card_le_card fun u hu =>
        mem_filter.mpr ⟨mem_range.mpr
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hu)) t.isLt),
          lt_of_le_of_lt (hpref_mono (Nat.lt_succ_iff.mp (mem_range.mp hu))) hlt⟩⟩
  refine ⟨q, cut, hq_le, by simp [cut], hcut_last, hcut_mono, fun e => ?_, hpref_T⟩
  exact card_window_steps_le_of_prefCount var L (cut e.castSucc) (cut e.succ) (e.val * B) B
    (fun t hge => not_lt.mp ((hcut_lt e.castSucc t).not.mp (not_lt.mpr hge)))
    (fun t hlt _ => by simpa only [Fin.val_succ, Nat.add_one_mul] using (hcut_lt e.succ t).mp hlt)

/-- **Epoch chopping + Hall block avoidance for any oblivious schedule**:
given `var : Fin T → Fin n`, a data pool `D : Finset (Fin n)`, and `d ≥ 1` with
`2 * T ≤ (d + 1) * #D` and `8 * d ≤ #D`, there exist `q ≤ 4 * d ^ 2 + 1` contiguous epoch
boundaries `0 = cut 0 ≤ cut 1 ≤ … ≤ cut q = T`, epoch owners `owner : Fin q → Fin (d + 1)`, and
`d + 1` pairwise disjoint blocks `X : Fin (d + 1) → Finset (Fin n)` inside `D` of exact size
`#D / (4 * d * (d + 1))` such that every step `t` in epoch `e` (`cut e ≤ t < cut (e + 1)`) avoids
`X (owner e)`. -/
theorem exists_epochs_and_blocks_of_schedule {n T d : ℕ} (hd : 1 ≤ d)
    (var : Fin T → Fin n) (D : Finset (Fin n))
    (hT : 2 * T ≤ (d + 1) * D.card) (hD : 8 * d ≤ D.card) :
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ) (owner : Fin q → Fin (d + 1))
      (X : Fin (d + 1) → Finset (Fin n)),
      q ≤ 4 * d ^ 2 + 1 ∧
      cut 0 = 0 ∧ cut (Fin.last q) = T ∧ Monotone cut ∧
      Pairwise (fun j₁ j₂ => Disjoint (X j₁) (X j₂)) ∧
      (∀ j : Fin (d + 1), X j ⊆ D ∧ (X j).card = D.card / (4 * d * (d + 1))) ∧
      ∀ (e : Fin q) (t : Fin T), cut e.castSucc ≤ t.val → t.val < cut e.succ →
        var t ∉ X (owner e) := by
  classical
  let L : Finset (Fin n) := D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d
  have hL_card : D.card ≤ 2 * L.card := lightPool_card_ge_half var D hT
  set B : ℕ := L.card / (2 * d)
  obtain ⟨q, cut, hq_le, hcut_0, hcut_last, hcut_mono, hepoch_le, hpref_T⟩ :=
    exists_epoch_cuts_of_lightPool hd var L (fun _ hi => (mem_filter.mp hi).2) (by omega)
  let epochSteps (e : Fin q) : Finset (Fin T) :=
    univ.filter fun t : Fin T => cut e.castSucc ≤ t.val ∧ t.val < cut e.succ ∧ var t ∈ L
  let assign := greedyAssign (r := d) q (fun e => (epochSteps e).card)
  let owner : Fin q → Fin (d + 1) := assign.2
  obtain ⟨hload_sum, hload_bd⟩ :=
    greedyAssign_spec (r := d) q (fun e => (epochSteps e).card) B hepoch_le
  have huniq_epoch (t : Fin T) :=
    existsUnique_epoch_of_monotone_cuts cut hcut_0 hcut_last hcut_mono t
  let epochOf (t : Fin T) : Fin q := Classical.choose (huniq_epoch t).exists
  have hepochOf (t : Fin T) (e : Fin q) :
      epochOf t = e ↔ cut e.castSucc ≤ t.val ∧ t.val < cut e.succ :=
    ⟨fun h => h ▸ Classical.choose_spec (huniq_epoch t).exists,
      fun h => (huniq_epoch t).unique (Classical.choose_spec (huniq_epoch t).exists) h⟩
  have hsum_wEpoch : ∑ e : Fin q, (epochSteps e).card ≤ d * L.card := by
    have heq : ∀ e : Fin q, epochSteps e =
        (univ.filter fun t : Fin T => t.val < T ∧ var t ∈ L).filter fun t => epochOf t = e :=
      fun e => ext fun t => by simp [epochSteps, hepochOf, and_comm, and_assoc]
    simp_rw [heq]
    exact (Finset.sum_card_fiberwise_eq_card_filter _ _ epochOf).trans_le
      (by simpa [prefCount] using hpref_T)
  let bags (j : Fin (d + 1)) : Finset (Fin n) :=
    L.filter fun i => ∃ t : Fin T, owner (epochOf t) = j ∧ var t = i
  have hread : ∀ i ∈ L, #(univ.filter fun j : Fin (d + 1) => i ∈ bags j) ≤ d := fun i hi =>
    (Finset.card_le_card_of_surjOn (owner ∘ epochOf) fun j hj => by
      obtain ⟨t, ho, hvar⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
      exact ⟨t, mem_filter.mpr ⟨mem_univ t, hvar⟩, ho⟩).trans (mem_filter.mp hi).2
  set cap : ℕ := (d * L.card + d * B) / (d + 1)
  have hcap (j : Fin (d + 1)) : #(L ∩ bags j) ≤ cap :=
    (Finset.card_le_card_of_surjOn var
      (s := (univ.filter fun e : Fin q => owner e = j).biUnion epochSteps) fun i hi => by
        obtain ⟨hiL, hib⟩ := mem_inter.mp hi
        obtain ⟨t, ho, hvar⟩ := (mem_filter.mp hib).2
        have ⟨h1, h2⟩ := (hepochOf t (epochOf t)).mp rfl
        exact ⟨t, mem_biUnion.mpr ⟨epochOf t, mem_filter.mpr ⟨mem_univ _, ho⟩,
          mem_filter.mpr ⟨mem_univ t, h1, h2, hvar.symm ▸ hiL⟩⟩, hvar⟩).trans <|
      card_biUnion_le.trans <| (hload_sum j).symm.trans_le <| (hload_bd j).trans <|
        Nat.div_le_div_right (Nat.add_le_add_right hsum_wEpoch _)
  set m₀ : ℕ := D.card / (4 * d * (d + 1))
  have h2dm : 2 * d * (d + 1) * m₀ ≤ L.card := by
    have : 2 * (2 * d * (d + 1) * m₀) ≤ D.card := by
      simpa only [← Nat.mul_assoc] using Nat.mul_div_le D.card (4 * d * (d + 1))
    omega
  have hq_cap : cap + d * m₀ ≤ L.card := by
    have h2dB : 2 * (d * B) ≤ L.card := by
      simpa only [Nat.mul_assoc] using Nat.mul_div_le L.card (2 * d)
    rw [← Nat.add_mul_div_right _ _ (by omega : 0 < d + 1)]
    refine (Nat.div_le_div_right ?_).trans_eq (Nat.mul_div_right L.card (by omega : 0 < d + 1))
    have : 2 * ((d * m₀) * (d + 1)) = 2 * d * (d + 1) * m₀ := by ring
    have : 2 * ((d + 1) * L.card) = 2 * (d * L.card) + 2 * L.card := by ring
    omega
  obtain ⟨X, hdisj, hX⟩ := exists_disjoint_blocks_avoiding_bags L bags hread hcap
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * d)).trans
      (by simpa only [Nat.mul_assoc] using h2dm)) hq_cap
  exact ⟨q, cut, owner, X, hq_le, hcut_0, hcut_last, hcut_mono, hdisj,
    fun j => ⟨(hX j).1.trans (filter_subset _ _), (hX j).2.1⟩, fun e t h1 h2 hmem =>
      Finset.disjoint_left.mp (hX (owner e)).2.2 hmem
        (mem_filter.mpr ⟨(hX (owner e)).1 hmem, t,
          congrArg owner ((hepochOf t e).mpr ⟨h1, h2⟩), rfl⟩)⟩

/-! ### 3. Compiling deterministic and randomized oblivious BPs to NOF protocols -/

/-- Embed `k`-party bit-strings `Fin k → BitString m` into `BitString n` along pairwise disjoint
blocks `X j` with indexing bijections `β j : Fin m ≃ X j`, filling outside coordinates with `z`. -/
@[expose]
noncomputable def embedPartyBlocks {k n m : ℕ} (X : Fin k → Finset (Fin n))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (y : Fin k → BitString m) : BitString n :=
  embedBlocks X z fun j a => y j ((β j).symm a)

/-- Player `pl` reconstructs every bit of `embedPartyBlocks` outside `X pl` from `NOF.view pl y`. -/
private noncomputable def reconstructParty {k n m : ℕ} (X : Fin k → Finset (Fin n))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (pl : Fin k)
    (v : NOF.View (fun _ : Fin k => BitString m) pl) (i : Fin n) : Bool :=
  open Classical in
  if h : ∃ j : {j : Fin k // j ≠ pl}, i ∈ X j.val then
    v (Classical.choose h) ((β (Classical.choose h).val).symm ⟨i, Classical.choose_spec h⟩)
  else z i

private theorem reconstructParty_eq_embedPartyBlocks {k n m : ℕ} {X : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (pl : Fin k) (y : Fin k → BitString m)
    {i : Fin n} (hi : i ∉ X pl) :
    reconstructParty X β z pl (NOF.view pl y) i = embedPartyBlocks X β z y i := by
  classical
  unfold reconstructParty embedPartyBlocks
  by_cases hex : ∃ j : {j : Fin k // j ≠ pl}, i ∈ X j.val
  · rw [dite_eq_left hex, embedBlocks_of_mem hdisj z _ (Classical.choose_spec hex)]
    rfl
  · rw [dite_eq_right hex, embedBlocks_of_notMem z _ fun j hj =>
      hex ⟨⟨j, fun h => hi (h ▸ hj)⟩, hj⟩]

/-- Compile an `ObliviousBP` across `rem` remaining epochs starting at `e` (`e + rem = q`) into a
`k`-party deterministic `NOF.Protocol` writing `Nat.clog 2 W` bits per epoch. -/
private noncomputable def compileObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T) :
    (rem e : ℕ) → e + rem = q → Fin W → NOF.Protocol (fun _ : Fin k => BitString m) Bool
  | 0, _, _, s => ViewProtocol.output (P.accept s)
  | rem + 1, e, he, s =>
    have hlt : e < q := by omega
    let pl := owner ⟨e, hlt⟩
    let b := Nat.clog 2 W
    ViewProtocol.sendBits pl b
      (fun v =>
        let s' := P.runInterval (reconstructParty X β z pl v)
          (cut ⟨e, Nat.lt_succ_of_lt hlt⟩) (cut ⟨e + 1, Nat.succ_lt_succ hlt⟩)
          (hcutT ⟨e + 1, Nat.succ_lt_succ hlt⟩) s
        (BitString.equivFin b).symm ⟨s'.val,
            lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩)
      (fun bits =>
        let idx := (BitString.equivFin b bits : ℕ)
        let sNext : Fin W := if h : idx < W then ⟨idx, h⟩ else ⟨0, hW⟩
        compileObliviousBP hW X β z cut hcutT owner P rem (e + 1) (by omega) sNext)

private theorem depth_compileObliviousBP_le {k n m W T q : ℕ} (hW : 1 ≤ W)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T) :
    ∀ (rem e : ℕ) (he : e + rem = q) (s : Fin W),
      (compileObliviousBP hW X β z cut hcutT owner P rem e he s).depth ≤ rem * Nat.clog 2 W
  | 0, _, _, _ => by simp [compileObliviousBP]
  | rem + 1, e, he, _ =>
    (ViewProtocol.depth_sendBits_le fun _ =>
      depth_compileObliviousBP_le hW X β z cut hcutT owner P rem (e + 1) (by omega) _).trans_eq
      (by rw [Nat.add_one_mul, add_comm])

private theorem run_compileObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (hcut_last : cut (Fin.last q) = T) (hcut_mono : Monotone cut)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → P.var t ∉ X (owner e))
    (y : Fin k → BitString m) :
    ∀ (rem e : ℕ) (he : e + rem = q) (s : Fin W),
      (compileObliviousBP hW X β z cut hcutT owner P rem e he s).run y =
        P.accept (P.runInterval (embedPartyBlocks X β z y)
          (cut ⟨e, by omega⟩) T le_rfl s)
  | 0, e, he, s => by
    obtain rfl : e = q := by omega
    change P.accept s = P.accept (P.runInterval _ (cut (Fin.last e)) T le_rfl s)
    rw [hcut_last, P.runInterval_self]
  | rem + 1, e, he, s => by
    have hlt : e < q := by omega
    rw [compileObliviousBP, NOF.Protocol.run, ViewProtocol.run_sendBits]
    dsimp only
    simp only [Equiv.apply_symm_apply, Fin.val_mk, Fin.is_lt, dite_true, Fin.eta]
    rw [← NOF.Protocol.run,
      run_compileObliviousBP hW hdisj β z cut hcutT hcut_last hcut_mono owner P havoid y
        rem (e + 1) (by omega),
      P.runInterval_congr (a := cut ⟨e, Nat.lt_succ_of_lt hlt⟩)
        (b := cut ⟨e + 1, Nat.succ_lt_succ hlt⟩) (hcutT _) s fun t ha hb =>
        reconstructParty_eq_embedPartyBlocks hdisj β z (owner ⟨e, hlt⟩) y (havoid ⟨e, hlt⟩ t ha hb),
      P.runInterval_trans (embedPartyBlocks X β z y)
        (hcut_mono (Fin.le_def.mpr (Nat.le_succ e))) (hcutT _) le_rfl s]

private theorem compileObliviousBP_zero_spec {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcut0 : cut 0 = 0) (hcut_last : cut (Fin.last q) = T)
    (hcut_mono : Monotone cut) (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → P.var t ∉ X (owner e)) :
    let hcutT : ∀ e : Fin (q + 1), cut e ≤ T := fun e => hcut_last ▸ hcut_mono (Fin.le_last e)
    let p := compileObliviousBP hW X β z cut hcutT owner P q 0 (Nat.zero_add q) P.start
    (∀ y : Fin k → BitString m, p.run y = P.eval (embedPartyBlocks X β z y)) ∧
      p.depth ≤ q * Nat.clog 2 W := by
  intro hcutT p
  refine ⟨fun y => ?_,
    depth_compileObliviousBP_le hW X β z cut hcutT owner P q 0 (Nat.zero_add q) P.start⟩
  rw [run_compileObliviousBP hW hdisj β z cut hcutT hcut_last hcut_mono owner P havoid y q 0
    (Nat.zero_add q) P.start]
  change P.accept (P.runInterval (embedPartyBlocks X β z y) (cut 0) T le_rfl P.start) = _
  rw [hcut0]
  rfl

/-- **Deterministic oblivious BP to NOF protocol compiler** (Babai–Nisan–Szegedy 1992). -/
theorem exists_nof_protocol_of_obliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcut0 : cut 0 = 0) (hcut_last : cut (Fin.last q) = T)
    (hcut_mono : Monotone cut) (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → P.var t ∉ X (owner e)) :
    NOF.Protocol.ecomplexityFun (fun y : Fin k → BitString m =>
        P.eval (embedPartyBlocks X β z y)) ≤ (q * Nat.clog 2 W : ℕ) := by
  obtain ⟨hrun, hdepth⟩ :=
    compileObliviousBP_zero_spec hW hdisj β z cut hcut0 hcut_last hcut_mono owner P havoid
  rw [ViewProtocol.ecomplexityFun_le_iff]
  exact ⟨_, funext hrun, hdepth⟩

/-- **Fixed-schedule randomized oblivious BP to `NOF.PublicCoin` protocol compiler**:
if `R : RandomizedObliviousBP (Fin n) Bool W T` (`1 ≤ W`) computes `f` with worst-case error `ε`,
then `y ↦ f (embedPartyBlocks X β z y)` has `ε`-error public-coin `k`-party NOF complexity at most
`q * Nat.clog 2 W`. -/
theorem exists_nof_publicCoin_of_randomizedObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcut0 : cut 0 = 0) (hcut_last : cut (Fin.last q) = T)
    (hcut_mono : Monotone cut) (owner : Fin q → Fin k)
    (R : RandomizedObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → R.var t ∉ X (owner e))
    {ε : ℝ} {f : BitString n → Bool} (hR : R.Solves ε f) :
    NOF.PublicCoin.ecomplexityFun ε (fun y : Fin k → BitString m =>
        f (embedPartyBlocks X β z y)) ≤ (q * Nat.clog 2 W : ℕ) := by
  let hcutT : ∀ e : Fin (q + 1), cut e ≤ T := fun e => hcut_last ▸ hcut_mono (Fin.le_last e)
  let compile (tr : ObliviousTransitions Bool W T) :=
    compileObliviousBP hW X β z cut hcutT owner
      (tr.toObliviousBP R.var) q 0 (Nat.zero_add q) tr.start
  have hspec (tr : ObliviousTransitions Bool W T) :=
    compileObliviousBP_zero_spec hW hdisj β z cut hcut0 hcut_last hcut_mono owner
      (tr.toObliviousBP R.var) havoid
  rw [NOF.PublicCoin.ecomplexityFun, ViewProtocol.PublicCoin.ecomplexity_le_iff]
  refine ⟨R.dist.map compile, ViewProtocol.PublicCoin.solves_iff.mpr fun y _ => ?_,
    ViewProtocol.PublicCoin.depth_le_iff.mpr fun p hp => ?_⟩
  · rw [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb_map]
    have hpt : (fun tr y => f (embedPartyBlocks X β z y) = (compile tr).run y) =
        fun tr y => f (embedPartyBlocks X β z y) =
          (tr.toObliviousBP R.var).eval (embedPartyBlocks X β z y) :=
      funext fun tr => funext fun y => congrArg (f _ = ·) ((hspec tr).1 y)
    rw [hpt]
    exact hR (embedPartyBlocks X β z y)
  · rw [PMF.mem_support_map_iff] at hp
    obtain ⟨tr, _, rfl⟩ := hp
    exact_mod_cast (hspec tr).2

/-! ### 4. Explicit pointer-indexed GIP (`labeledGIPLang`) and BNS time–space tradeoffs -/

/-- Read a `bw`-bit unsigned integer (LSB first) starting at offset `start` in `z : BitString n`. -/
@[expose]
def bpReadBitsNat {n : ℕ} (z : BitString n) (start bw : ℕ) : ℕ :=
  ∑ i : Fin bw, if h : start + i.val < n then (z ⟨start + i.val, h⟩).toNat * 2 ^ i.val else 0

/-- Bit width `bw(n) := Nat.clog 2 (n / 2 + 1) + 1` sufficient to encode indices `< n / 2` and
parameter sizes `≤ n / 2`. -/
@[expose]
def labeledGIPBitWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n / 2 + 1) + 1

/-- Explicit pointer-indexed generalized inner product on `n` bits:
- bits `0, …, n / 2 - 1` hold the data string `x`;
- bits `n / 2, …, n - 1` hold the control header `k`, `m` (each `bw = labeledGIPBitWidth n` bits)
  followed by `k * m` `bw`-bit indices `idx j r` into `0, …, n / 2 - 1`.
When `1 ≤ n / 2`, `1 ≤ k`, and `n / 2 + 2 * bw + k * m * bw ≤ n`, outputs
`NOF.gip (fun j r => x (idx j r % (n / 2)))`; otherwise outputs `false`. -/
@[expose]
def labeledGIPSlice (n : ℕ) (z : BitString n) : Bool :=
  let half := n / 2
  let bw := labeledGIPBitWidth n
  let k := bpReadBitsNat z half bw
  let m := bpReadBitsNat z (half + bw) bw
  if h : 1 ≤ half ∧ 1 ≤ k ∧ half + 2 * bw + k * m * bw ≤ n then
    NOF.gip (ι := Fin k) (n := m) fun j r =>
      z ⟨bpReadBitsNat z (half + 2 * bw + (j.val * m + r.val) * bw) bw % half,
        lt_of_lt_of_le (Nat.mod_lt _ h.1) (Nat.div_le_self n 2)⟩
  else false

/-- The explicit pointer-indexed generalized inner product language on `List Bool`. -/
@[expose]
def labeledGIPLang : Language Bool :=
  Language.ofSlices labeledGIPSlice

private def labeledGIPReadSlot (w : List Bool) (start : ℕ) : ℕ :=
  BitString.boundedBinaryValue (2 * w.length + 4)
    (((w.drop start).take (labeledGIPBitWidth w.length)).reverse)

private theorem two_pow_labeledGIPBitWidth_le (n : ℕ) :
    2 ^ labeledGIPBitWidth n ≤ 2 * n + 4 := by
  unfold labeledGIPBitWidth
  by_cases h0 : n / 2 = 0
  · simp [h0, Nat.clog_one_right]
  · have hpos : 0 < Nat.clog 2 (n / 2 + 1) := Nat.clog_pos one_lt_two (by omega)
    have hpred : 2 ^ (Nat.clog 2 (n / 2 + 1) - 1) < n / 2 + 1 :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    rw [show Nat.clog 2 (n / 2 + 1) + 1 = (Nat.clog 2 (n / 2 + 1) - 1) + 2 by omega, pow_add]
    omega

private theorem labeledGIPReadSlot_eq (w : List Bool) (start : ℕ) :
    bpReadBitsNat (BitString.ofList w.length w) start (labeledGIPBitWidth w.length) =
      labeledGIPReadSlot w start := by
  set bw := labeledGIPBitWidth w.length
  let s : BitString bw := fun i =>
    if h : start + i.val < w.length then BitString.ofList w.length w ⟨start + i.val, h⟩ else false
  have hbp : bpReadBitsNat (BitString.ofList w.length w) start bw =
      (BitString.equivFin bw s : ℕ) := by
    rw [BitString.val_equivFin_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [s]
    split_ifs <;> simp
  have hlsb : (BitString.equivFin bw s : ℕ) = BitString.lsbValue ((w.drop start).take bw) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [BitString.testBit_lsbValue]
    by_cases hi : i < bw
    · rw [BitString.testBit_equivFin s ⟨i, hi⟩]
      simp only [s, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hi, List.getElem?_drop]
      split_ifs with hlen
      · simp [List.getElem?_eq_getElem hlen]
      · simp [List.getElem?_eq_none (not_lt.mp hlen)]
    · rw [Nat.testBit_lt_two_pow ((BitString.equivFin bw s).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))),
        List.getD_eq_default _ _ ((List.length_take_le _ _).trans (not_lt.mp hi))]
  rw [hbp, hlsb, labeledGIPReadSlot, BitString.boundedBinaryValue_eq,
    ← BitString.lsbValue_eq_binaryValue_reverse,
    Nat.min_eq_right (hlsb ▸
      (BitString.equivFin bw s).isLt.le.trans (two_pow_labeledGIPBitWidth_le w.length))]

private theorem labeledGIPSlice_eq_of_header {n k m : ℕ} {z : BitString n}
    (hk : bpReadBitsNat z (n / 2) (labeledGIPBitWidth n) = k)
    (hm : bpReadBitsNat z (n / 2 + labeledGIPBitWidth n) (labeledGIPBitWidth n) = m) :
    labeledGIPSlice n z =
      if h : 1 ≤ n / 2 ∧ 1 ≤ k ∧
          n / 2 + 2 * labeledGIPBitWidth n + k * m * labeledGIPBitWidth n ≤ n then
        NOF.gip (ι := Fin k) (n := m) fun j r =>
          z ⟨bpReadBitsNat z
            (n / 2 + 2 * labeledGIPBitWidth n + (j.val * m + r.val) * labeledGIPBitWidth n)
            (labeledGIPBitWidth n) % (n / 2),
            lt_of_lt_of_le (Nat.mod_lt _ h.1) (Nat.div_le_self n 2)⟩
      else false := by
  subst hk
  subst hm
  rfl

private theorem labeledGIPSlice_ofList_eq (w : List Bool) :
    labeledGIPSlice w.length (BitString.ofList w.length w) =
      let half := w.length / 2
      let bw := labeledGIPBitWidth w.length
      let k := labeledGIPReadSlot w half
      let m := labeledGIPReadSlot w (half + bw)
      if decide (1 ≤ half) && decide (1 ≤ k) &&
          decide (half + 2 * bw + k * m * bw ≤ w.length) then
        ((List.range m).map fun r =>
          (List.range k).all fun j =>
            w.getD (labeledGIPReadSlot w (half + 2 * bw + (j * m + r) * bw) % half) false).foldl
              bne false
      else false := by
  have hprod : ∀ {t : ℕ} (f : Fin t → Bool),
      (∏ i : Fin t, f i) = decide (∀ i : Fin t, f i = true) := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro f
      rw [Fin.prod_univ_succ, ih (fun i : Fin t => f i.succ), Bool.mul_eq_and, Bool.eq_iff_iff,
        Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Fin.forall_fin_succ]
  have hfold (r_len : ℕ) (f : ℕ → Bool) :
      ((List.range r_len).map f).foldl bne false = parity r_len fun i => f i.val := by
    rw [foldl_bne_eq_parity, parity, parityOn_eq_sum, parity, parityOn_eq_sum]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    simp
  rw [labeledGIPSlice_eq_of_header (labeledGIPReadSlot_eq w _) (labeledGIPReadSlot_eq w _)]
  dsimp only
  split_ifs with h1 h2 h2
  · rw [hfold]
    simp only [NOF.gip, parity, parityOn_eq_sum, hprod]
    refine sum_congr rfl fun r _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
    simp only [BitString.ofList, List.mem_range]
    exact ⟨fun hall j hj => by simpa only [labeledGIPReadSlot_eq] using hall ⟨j, hj⟩,
      fun hall j => by simpa only [labeledGIPReadSlot_eq] using hall j.val j.isLt⟩
  · simp [h1] at h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h2
    exact (h1 h2).elim
  · rfl

/-- **`labeledGIPLang ∈ P encBits`**: the pointer-indexed generalized inner product language is
decidable in deterministic polynomial time. -/
theorem labeledGIPLang_mem_P : (labeledGIPLang : Set (List Bool)) ∈ Complexity.P encBits := by
  refine Complexity.ofSlices_mem_P ?_
  simp_rw [labeledGIPSlice_ofList_eq]
  have hbw : ComputableInPolyTime (fun w : List Bool => labeledGIPBitWidth w.length)
      encBits encUnary := by
    have _ : ComputableInPolyTime (fun w : List Bool => Nat.clog 2 (w.length / 2 + 1))
        encBits encUnary := .comp .binary_clog_two (by polytime)
    polytime [labeledGIPBitWidth]
  have hreadSlot : ComputableInPolyTime (fun p : List Bool × ℕ => labeledGIPReadSlot p.1 p.2)
      (encProd encBits encUnary) encUnary :=
    .bitsBoundedBinaryValueWithInput (by polytime)
      (.comp .bitsReverse <|
        .bitsTakeWithInput (.bitsDropWithInput (.fst' .id') (.snd' .id')) (hbw.comp (.fst' .id')))
  have hk : ComputableInPolyTime (fun w : List Bool => labeledGIPReadSlot w (w.length / 2))
      encBits encUnary := hreadSlot.comp (.prod .id' (by polytime))
  have hm : ComputableInPolyTime
      (fun w : List Bool => labeledGIPReadSlot w (w.length / 2 + labeledGIPBitWidth w.length))
      encBits encUnary := hreadSlot.comp (.prod .id' (by polytime))
  have hw : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1)
      (encProd (encProd encBits encUnary) encUnary) encBits := .fst' (.fst' .id')
  let slotOff (w : List Bool) (r j : ℕ) : ℕ :=
    w.length / 2 + 2 * labeledGIPBitWidth w.length +
      (j * labeledGIPReadSlot w (w.length / 2 + labeledGIPBitWidth w.length) + r) *
        labeledGIPBitWidth w.length
  have hstart : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => slotOff q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) encUnary := by
    have _ := hbw.comp hw
    have _ := hm.comp hw
    polytime [slotOff]
  let bitPred (p : List Bool × ℕ) (j : ℕ) : Bool :=
    p.1.getD (labeledGIPReadSlot p.1 (slotOff p.1 p.2 j) % (p.1.length / 2)) false
  have hget : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => bitPred q.1 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
    .bitsGetDWithInput hw (.unary_mod' (hreadSlot.comp (hw.prod hstart)) (by polytime)) false
  exact .ite (by polytime)
    (.bitsFoldlWithInput bne
      (.mapToBitsWithInput
        (f := fun w r => (List.range (labeledGIPReadSlot w (w.length / 2))).all (bitPred (w, r)))
        (.comp .range hm) (.allWithInput (.comp .range (hk.comp (.fst' .id'))) hget))
      (.const false))
    (.const false)

/-- Reading a `bw`-bit unsigned slot from a background string `z` whose bits above `half` encode
`fieldVal : ℕ → ℕ` recovers `fieldVal slot` regardless of the embedded party inputs inside
`{0, …, half - 1}`. -/
private theorem bpReadBitsNat_embedPartyBlocks_slot {k n m : ℕ}
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j)
    (hX_half : ∀ j : Fin k, ∀ i ∈ X j, i.val < n / 2)
    (fieldVal : ℕ → ℕ) (y : Fin k → BitString m) (slot : ℕ)
    (hslot : n / 2 + (slot + 1) * labeledGIPBitWidth n ≤ n)
    (hval_lt : fieldVal slot < 2 ^ labeledGIPBitWidth n) :
    let half := n / 2
    let bw := labeledGIPBitWidth n
    let z : BitString n := fun i =>
      if i.val < half then false
      else (fieldVal ((i.val - half) / bw)).testBit ((i.val - half) % bw)
    bpReadBitsNat (embedPartyBlocks X β z y) (half + slot * bw) bw = fieldVal slot := by
  intro half bw z
  change half + (slot + 1) * bw ≤ n at hslot
  have hlt (i : Fin bw) : half + slot * bw + i.val < n := by
    rw [Nat.add_one_mul] at hslot
    have := i.isLt
    omega
  have hbit (i : Fin bw) :
      embedPartyBlocks X β z y ⟨half + slot * bw + i.val, hlt i⟩ =
        (fieldVal slot).testBit i.val := by
    rw [embedPartyBlocks, embedBlocks_of_notMem z _ fun j hmem =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (hX_half j _ hmem)]
    simp only [z, show ¬ (half + slot * bw + i.val < half) by omega, ite_false]
    rw [show half + slot * bw + i.val - half = bw * slot + i.val by
        rw [add_assoc, Nat.add_sub_cancel_left, mul_comm],
      Nat.mul_add_div (show 0 < bw from Nat.succ_pos _), Nat.div_eq_of_lt i.isLt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  refine Eq.trans ?_ (congrArg Fin.val
    (Equiv.apply_symm_apply (BitString.equivFin bw) ⟨fieldVal slot, hval_lt⟩))
  rw [BitString.val_equivFin_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [BitString.equivFin_symm_apply, hlt i, dite_true, hbit i]

/-- Given `k ≥ 1` pairwise disjoint blocks `X : Fin k → Finset (Fin n)` inside `{0, …, n / 2 - 1}`
of size `m` with `k ≤ n / 2`, `m ≤ n / 2`, and `n / 2 + 2 * bw + k * m * bw ≤ n`, there exists a
fixed background assignment `z : BitString n` such that `labeledGIPSlice n` on
`embedPartyBlocks X β z y` equals `NOF.gip y` identically. -/
theorem exists_bg_labeledGIPSlice_eq_gip {k n m : ℕ} (hk : 1 ≤ k)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j)
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (hX_half : ∀ j : Fin k, ∀ i ∈ X j, i.val < n / 2)
    (h1half : 1 ≤ n / 2) (hk_le : k ≤ n / 2) (hm_le : m ≤ n / 2)
    (hfit : n / 2 + 2 * labeledGIPBitWidth n + k * m * labeledGIPBitWidth n ≤ n) :
    ∃ z : BitString n, ∀ y : Fin k → BitString m,
      labeledGIPSlice n (embedPartyBlocks X β z y) = NOF.gip y := by
  set half := n / 2
  set bw := labeledGIPBitWidth n
  have hhalf_lt : half < 2 ^ bw :=
    lt_of_lt_of_le (Nat.lt_succ_self half)
      ((Nat.le_pow_clog one_lt_two (half + 1)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  let fieldVal (slot : ℕ) : ℕ :=
    if slot = 0 then k
    else if slot = 1 then m
    else if hp : slot - 2 < k * m then
      let jr := finProdFinEquiv.symm ⟨slot - 2, hp⟩
      (β jr.1 jr.2).val.val
    else 0
  let z : BitString n := fun i =>
    if i.val < half then false
    else (fieldVal ((i.val - half) / bw)).testBit ((i.val - half) % bw)
  have hread_slot := bpReadBitsNat_embedPartyBlocks_slot X β hX_half fieldVal
  refine ⟨z, fun y => ?_⟩
  have hk_read : bpReadBitsNat (embedPartyBlocks X β z y) half bw = k := by
    simpa only [zero_mul, add_zero, fieldVal, ite_true] using
      hread_slot y 0 (by omega) (by simpa [fieldVal] using lt_of_le_of_lt hk_le hhalf_lt)
  have hm_read : bpReadBitsNat (embedPartyBlocks X β z y) (half + bw) bw = m := by
    simpa only [one_mul, fieldVal, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] using
      hread_slot y 1 (by omega)
        (by simpa [fieldVal] using lt_of_le_of_lt hm_le hhalf_lt)
  rw [labeledGIPSlice_eq_of_header hk_read hm_read, dite_eq_left ⟨h1half, hk, hfit⟩]
  congr 1
  funext j r
  set slot := 2 + (finProdFinEquiv (j, r)).val
  have hslot_val : fieldVal slot = (β j r).val.val := by
    simp only [fieldVal, show slot ≠ 0 by omega, show slot ≠ 1 by omega, ite_false]
    rw [dite_eq_left (by
          simpa only [slot, Nat.add_sub_cancel_left] using (finProdFinEquiv (j, r)).isLt),
      show (⟨slot - 2, _⟩ : Fin (k * m)) = finProdFinEquiv (j, r) from
        Fin.ext (Nat.add_sub_cancel_left 2 _), Equiv.symm_apply_apply]
  have hslot_lt_half : fieldVal slot < half := hslot_val ▸ hX_half j _ (β j r).property
  have hslot_fit : half + (slot + 1) * bw ≤ n := by
    have h1 : (slot + 1) * bw = 2 * bw + ((finProdFinEquiv (j, r)).val + 1) * bw := by
      dsimp [slot]
      ring
    have h2 : ((finProdFinEquiv (j, r)).val + 1) * bw ≤ k * m * bw :=
      Nat.mul_le_mul_right bw (finProdFinEquiv (j, r)).isLt
    omega
  rw [show (⟨bpReadBitsNat (embedPartyBlocks X β z y)
        (half + 2 * bw + (j.val * m + r.val) * bw) bw % half,
        lt_of_lt_of_le (Nat.mod_lt _ h1half) (Nat.div_le_self n 2)⟩ : Fin n) = (β j r).val from
      Fin.ext <| by
        dsimp only
        rw [show half + 2 * bw + (j.val * m + r.val) * bw = half + slot * bw by
            change _ = half + (2 + (r.val + m * j.val)) * bw
            ring,
          hread_slot y slot hslot_fit (hslot_lt_half.trans hhalf_lt),
          Nat.mod_eq_of_lt hslot_lt_half, hslot_val],
    embedPartyBlocks, embedBlocks_of_mem hdisj z _ (β j r).property, Equiv.symm_apply_apply]

/-- Shared epoch-decomposition and `labeledGIPSlice`-to-`NOF.gip` embedding helper for any
oblivious query schedule `var : Fin T → Fin n` in the BNS regime. -/
private theorem exists_bns_schedule_gip_embedding {n T : ℕ} (var : Fin T → Fin n)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2)
    (hfit_bw : 2 * labeledGIPBitWidth n ≤ n - n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ) (owner : Fin q → Fin (d + 1))
      (X' : Fin (d + 1) → Finset (Fin n)) (β : ∀ j : Fin (d + 1), Fin m ≃ X' j)
      (z : BitString n),
      q ≤ 4 * d ^ 2 + 1 ∧
      cut 0 = 0 ∧
      cut (Fin.last q) = T ∧
      Monotone cut ∧
      (Pairwise fun j₁ j₂ => Disjoint (X' j₁) (X' j₂)) ∧
      (∀ (e : Fin q) (t : Fin T),
        cut e.castSucc ≤ t.val → t.val < cut e.succ → var t ∉ X' (owner e)) ∧
      (∀ y : Fin (d + 1) → BitString m,
        labeledGIPSlice n (embedPartyBlocks X' β z y) = NOF.gip y) := by
  intro d bw m
  have hd : 1 ≤ d := le_max_left 1 _
  have h1half : 1 ≤ n / 2 := by omega
  let D : Finset (Fin n) := Finset.Iio ⟨n / 2, by omega⟩
  have hD_card : D.card = n / 2 := Fin.card_Iio _
  have hT_le : 2 * T ≤ (d + 1) * D.card := by
    rw [hD_card, Nat.add_mul, Nat.one_mul]
    have hdiv : 2 * T / (n / 2) ≤ d := le_max_right 1 _
    have := Nat.mul_le_mul_right (n / 2) hdiv
    have := Nat.lt_div_mul_add (a := 2 * T) h1half
    omega
  obtain ⟨q, cut, owner, X, hq_le, hcut0, hcut_last, hcut_mono, hdisj, hX, havoid⟩ :=
    exists_epochs_and_blocks_of_schedule hd var D hT_le (hD_card.symm ▸ hD)
  choose X' hX'_sub hX'_card using fun j => Finset.exists_subset_card_eq
    (show m ≤ (X j).card from (hX j).2.symm ▸ hD_card.symm ▸ min_le_left _ _)
  let β (j : Fin (d + 1)) : Fin m ≃ X' j :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX'_card j])).symm
  have hdisj' : Pairwise fun j₁ j₂ => Disjoint (X' j₁) (X' j₂) :=
    fun _ _ hne => (hdisj hne).mono (hX'_sub _) (hX'_sub _)
  have hfit : n / 2 + 2 * bw + (d + 1) * m * bw ≤ n := by
    have hmul : (d + 1) * bw * m ≤ n - n / 2 - 2 * bw :=
      (Nat.mul_le_mul_left ((d + 1) * bw) (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_right_comm] at hmul
    omega
  obtain ⟨z, hz⟩ := exists_bg_labeledGIPSlice_eq_gip (Nat.succ_pos d) X' β hdisj'
    (fun j _ hi => (Finset.mem_Iio (a := (⟨n / 2, by omega⟩ : Fin n))).mp ((hX j).1 (hX'_sub j hi)))
    h1half (by omega) ((min_le_left _ _).trans (Nat.div_le_self _ _)) hfit
  exact ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj',
    fun e t h1 h2 hmem => havoid e t h1 h2 (hX'_sub (owner e) hmem), hz⟩

/-- **Babai–Nisan–Szegedy (1992) deterministic oblivious branching program time–space tradeoff**
on `labeledGIPSlice n`: for any deterministic `ObliviousBP (Fin n) Bool W T` (`1 ≤ W`) computing
`labeledGIPSlice n`, setting `d := max 1 (2 * T / (n / 2))`, `bw := labeledGIPBitWidth n`, and
`m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))`, whenever
`8 * d ≤ n / 2` and the two control-header fields fit (`2 * bw ≤ n - n / 2`) we have
`2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W)`. -/
theorem bns_obliviousBP_timeSpace_tradeoff {n W T : ℕ} (hW : 1 ≤ W)
    (P : ObliviousBP (Fin n) Bool W T)
    (hP : ∀ x : BitString n, P.eval x = labeledGIPSlice n x)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2)
    (hfit_bw : 2 * labeledGIPBitWidth n ≤ n - n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W) := by
  intro d bw m
  obtain ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj', havoid, hz⟩ :=
    exists_bns_schedule_gip_embedding P.var hD hfit_bw
  have hcomp := exists_nof_protocol_of_obliviousBP hW hdisj' β z cut hcut0 hcut_last hcut_mono
    owner P havoid
  rw [show (fun y : Fin (d + 1) → BitString m => P.eval (embedPartyBlocks X' β z y)) = NOF.gip from
    funext fun y => (hP _).trans (hz y)] at hcomp
  simpa only [Fintype.card_fin] using
    (NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le hcomp).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le))

/-- **Babai–Nisan–Szegedy (1992) time–space tradeoff for canonical oblivious `BranchingProgram`**
on `labeledGIPSlice n`: any `P : BranchingProgram (Fin n) Bool` satisfying `P.RunsInTime T` and
`P.IsOblivious T` and computing `labeledGIPSlice n` obeys
`2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 P.size)` whenever `8 * d ≤ n / 2` and
`2 * bw ≤ n - n / 2`. -/
theorem bns_branchingProgram_timeSpace_tradeoff {n T : ℕ}
    (P : BranchingProgram (Fin n) Bool) (hrun : P.RunsInTime T) (hobl : P.IsOblivious T)
    (hP : ∀ x : BitString n, P.eval x = labeledGIPSlice n x)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2)
    (hfit_bw : 2 * labeledGIPBitWidth n ≤ n - n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 P.size) :=
  bns_obliviousBP_timeSpace_tradeoff (Fin.pos P.start)
    (ObliviousBP.ofBranchingProgram P T hobl)
    (fun x => (ObliviousBP.eval_ofBranchingProgram P T hrun hobl x).trans (hP x)) hD hfit_bw

/-- **Babai–Nisan–Szegedy (1992) `1 / 3`-error randomized oblivious branching program time–space
tradeoff** on `labeledGIPSlice n`: for any fixed-schedule `RandomizedObliviousBP (Fin n) Bool W T`
(`1 ≤ W`) solving `labeledGIPSlice n` with error at most `1 / 3`, setting
`d := max 1 (2 * T / (n / 2))`, `bw := labeledGIPBitWidth n`, and
`m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))`, whenever
`8 * d ≤ n / 2` and `2 * bw ≤ n - n / 2` we have
`2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2)`. -/
theorem bns_randomizedObliviousBP_timeSpace_tradeoff {n W T : ℕ} (hW : 1 ≤ W)
    (R : RandomizedObliviousBP (Fin n) Bool W T)
    (hR : R.Solves (1 / 3) (labeledGIPSlice n))
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2)
    (hfit_bw : 2 * labeledGIPBitWidth n ≤ n - n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2) := by
  intro d bw m
  obtain ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj', havoid, hz⟩ :=
    exists_bns_schedule_gip_embedding R.var hD hfit_bw
  have hcomp := exists_nof_publicCoin_of_randomizedObliviousBP hW hdisj' β z cut hcut0 hcut_last
    hcut_mono owner R havoid hR
  rw [show (fun y : Fin (d + 1) → BitString m => labeledGIPSlice n (embedPartyBlocks X' β z y)) =
    NOF.gip from funext hz] at hcomp
  simpa only [Fintype.card_fin] using
    lt_of_lt_of_le (NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le hcomp)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_le) 2))

end Cslib.BranchingPrograms

