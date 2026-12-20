/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Decoupling
public import CslibFrontier.Probability.BitString.ToeplitzPreimage
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract 2-message private-coin decoupled interactive protocol specification

Defines the finite per-instance specification `Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`,
the coin-space structures `Coins`, the injective index embedding `embedIdx`, the length-threshold
histogram estimators `piHatNum`, `piTildeNum`, `logTerm`, `ell`, `isActive`, and the complete
2-message protocol (`Msg1`, `Msg2`, `msg1OfCoins`, `verifierAccepts`, `honestProver`).

All definitions and theorems in this module are original formalizations.

## Main definitions

* `Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`, `Coins`, `Msg1`, `Msg2`.
* `Cslib.Complexity.PrivateCoinCollapse.embedIdx`, `spool`, `zSpool`.
* `Cslib.Complexity.PrivateCoinCollapse.piPoolCount`, `piHatNum`, `piTildeNum`, `logTerm`, `ell`,
  `isActive`.
* `Cslib.Complexity.PrivateCoinCollapse.msg1OfCoins`, `verifierAccepts`, `honestProver`.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Per-instance specification and protocol parameters -/

/-- Abstract finite specification for one input `x` of a correlated non-adaptive `q`-query
reduction with `m` random bits, `P` length-threshold histogram buckets, and bucket counting
weights `bWeight`. -/
structure InstanceSpec where
  /-- Number of parallel queries `q ≥ 1`. -/
  q : ℕ
  /-- Random-tape length `m`. -/
  m : ℕ
  /-- Number of histogram tags `P ≥ 1`. -/
  P : ℕ
  hq : 0 < q
  hP : 0 < P
  /-- Query generator `Q i r = (y, s)`. -/
  Q : Fin q → BitString m → List Bool × ℕ
  /-- Reduction acceptance predicate `F r ans`. -/
  F : BitString m → (Fin q → Bool) → Bool
  /-- Histogram tag `tagOf (y, s) : Fin P`. -/
  tagOf : List Bool × ℕ → Fin P
  /-- Non-triviality predicate on queries. -/
  isNonTrivial : List Bool × ℕ → Bool
  /-- Fixed answer returned by both verifier and canonical promise oracle on non-active queries. -/
  smallAns : List Bool × ℕ → Bool
  /-- Counting exponent `bWeight t` for tag `t` (e.g. `s` for `GapK`, `b(k, s)` for `GapMCSP`). -/
  bWeight : Fin P → ℕ

/-- Hash-excess slack `B(q) = 2 * ⌈log₂ q⌉ + 24`. -/
@[expose] def paramB (q : ℕ) : ℕ := 2 * Nat.clog 2 q + 24

/-- Number of bands `R(q) = 5000 * q`. -/
@[expose] def paramR (q : ℕ) : ℕ := 5000 * q

/-- Bit-length `M_tot(q, m) = ⌈log₂ q⌉ + m + 1` of injective query-index embeddings. -/
@[expose] def paramMtot (q m : ℕ) : ℕ := Nat.clog 2 q + m + 1

/-- Bit-length `K_i` for modular uniform sampling on `Fin q`. -/
@[expose] def paramKi (q P : ℕ) : ℕ := 2 * Nat.clog 2 q + Nat.clog 2 (P + 1) + 40

/-- Bit-length `K_j` for modular uniform sampling on `Fin (paramR q)`. -/
@[expose] def paramKj (q : ℕ) : ℕ := Nat.clog 2 (paramR q) + 40

/-- Number of histogram estimation samples `N_π`. -/
@[expose] def paramNpi (q P : ℕ) : ℕ :=
  32 * (10000 * q * P) ^ 2 * max 1 (Nat.clog 2 (2000 * P))

/-- Number of Batch-A forward trials `N_A`. -/
@[expose] def paramNA (q : ℕ) : ℕ := 5000 * (q + 1) ^ 2

/-- Number of Batch-B reverse trials `N_B`. -/
@[expose] def paramNB (q : ℕ) : ℕ := 5000 * q ^ 2

/-- Fixed-width Toeplitz matrix seed container size `W_H = 2 * M_tot - 1`. -/
@[expose] def paramWH (q m : ℕ) : ℕ := 2 * paramMtot q m - 1

/-- Fixed-width Toeplitz target container size `W_u = M_tot`. -/
@[expose] def paramWu (q m : ℕ) : ℕ := paramMtot q m

lemma paramB_ge (q : ℕ) : 24 ≤ paramB q := by
  simp [paramB]

lemma paramR_pos {q : ℕ} (hq : 0 < q) : 0 < paramR q := by
  simp only [paramR]; omega

lemma paramMtot_pos (q m : ℕ) : 0 < paramMtot q m := by
  simp [paramMtot]

lemma paramNpi_pos {q P : ℕ} (hq : 0 < q) (hP : 0 < P) : 0 < paramNpi q P := by
  simp only [paramNpi]
  have h1 : 0 < 10000 * q * P := by positivity
  have h2 : 0 < max 1 (Nat.clog 2 (2000 * P)) := by omega
  positivity

lemma paramNA_pos (q : ℕ) : 0 < paramNA q := by
  simp only [paramNA]; positivity

lemma paramNB_pos {q : ℕ} (hq : 0 < q) : 0 < paramNB q := by
  simp only [paramNB]; positivity

lemma q_mul_two_pow_le_two_pow_mtot_sub_one (q m : ℕ) :
    q * 2 ^ m ≤ 2 ^ (paramMtot q m - 1) := by
  have hq : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog Nat.one_lt_two q
  calc q * 2 ^ m ≤ 2 ^ Nat.clog 2 q * 2 ^ m := Nat.mul_le_mul_right _ hq
    _ = 2 ^ (Nat.clog 2 q + m) := (pow_add 2 _ _).symm
    _ = 2 ^ (paramMtot q m - 1) := by simp [paramMtot]

/-! ### Prefix bit-string projection and uniform averaging -/

/-- Extract the first `k ≤ K` bits of `w : BitString K`. -/
@[expose] def takeBits {k K : ℕ} (hk : k ≤ K) (w : BitString K) : BitString k :=
  fun i => w ⟨i.val, i.isLt.trans_le hk⟩

/-- Partition `BitString K` into its `k`-bit prefix and `(K - k)`-bit suffix. -/
private def splitBitString {k K : ℕ} (hk : k ≤ K) :
    BitString K ≃ BitString k × BitString (K - k) where
  toFun w := (takeBits hk w, fun j => w ⟨k + j.val, by omega⟩)
  invFun p := fun i =>
    if hi : i.val < k then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val - k, by omega⟩
  left_inv w := by
    funext i
    dsimp only [takeBits]
    split_ifs with hi
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    ext x
    · dsimp only [takeBits]; simp [x.isLt]
    · dsimp only
      split_ifs with hi
      · omega
      · exact congrArg p.2 (Fin.ext (by dsimp only; omega))

theorem sum_takeBits {k K : ℕ} (hk : k ≤ K) (f : BitString k → ℝ) :
    ∑ w : BitString K, f (takeBits hk w) = (2 : ℝ) ^ (K - k) * ∑ u : BitString k, f u := by
  have heq : ∑ w : BitString K, f (takeBits hk w) =
      ∑ p : BitString k × BitString (K - k), f p.1 := by
    refine Fintype.sum_equiv (splitBitString hk) _ (fun p => f p.1) fun w => rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem sum_takeBits_prod {k₁ K₁ k₂ K₂ : ℕ} (hk₁ : k₁ ≤ K₁) (hk₂ : k₂ ≤ K₂)
    (f : BitString k₁ × BitString k₂ → ℝ) :
    ∑ p : BitString K₁ × BitString K₂, f (takeBits hk₁ p.1, takeBits hk₂ p.2) =
      (2 : ℝ) ^ (K₁ - k₁) * (2 : ℝ) ^ (K₂ - k₂) *
        ∑ q : BitString k₁ × BitString k₂, f q := by
  rw [Fintype.sum_prod_type]
  have hrow (w₁ : BitString K₁) :
      ∑ w₂ : BitString K₂, f (takeBits hk₁ w₁, takeBits hk₂ w₂) =
        (2 : ℝ) ^ (K₂ - k₂) * ∑ u₂ : BitString k₂, f (takeBits hk₁ w₁, u₂) :=
    sum_takeBits hk₂ fun u₂ => f (takeBits hk₁ w₁, u₂)
  simp_rw [hrow, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol (u₂ : BitString k₂) :
      ∑ w₁ : BitString K₁, f (takeBits hk₁ w₁, u₂) =
        (2 : ℝ) ^ (K₁ - k₁) * ∑ u₁ : BitString k₁, f (u₁, u₂) :=
    sum_takeBits hk₁ fun u₁ => f (u₁, u₂)
  simp_rw [hcol, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  ring

/-! ### Structured protocol coins -/

/-- Coins for one histogram estimation sample. -/
@[ext] structure PiTrialCoins (q m P : ℕ) where
  /-- Index coin bits specifying the queried coordinate modulo `q`. -/
  idx : BitString (paramKi q P)
  /-- Randomness coin bits `r ∈ BitString m`. -/
  rand : BitString m
  deriving DecidableEq

instance (q m P : ℕ) : Fintype (PiTrialCoins q m P) :=
  Fintype.ofEquiv (BitString (paramKi q P) × BitString m)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.idx, c.rand)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance (q m P : ℕ) : Nonempty (PiTrialCoins q m P) :=
  ⟨⟨fun _ => false, fun _ => false⟩⟩

@[simp] theorem card_piTrialCoins (q m P : ℕ) :
    Fintype.card (PiTrialCoins q m P) = 2 ^ (paramKi q P + m) := by
  rw [Fintype.card_congr
    { toFun := fun c : PiTrialCoins q m P => (c.idx, c.rand)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }]
  simp [pow_add]

/-- Coins for one Batch-A trial. -/
@[ext] structure ATrialCoins (q m : ℕ) where
  /-- Randomness string `r^(a) ∈ BitString m` for Batch A trial `a`. -/
  rand : BitString m
  /-- Toeplitz hash seeds for each query coordinate `i : Fin q`. -/
  hashSeeds : Fin q → BitString (paramWH q m)
  /-- Toeplitz hash targets for each query coordinate `i : Fin q`. -/
  hashTargets : Fin q → BitString (paramWu q m)
  deriving DecidableEq

instance (q m : ℕ) : Fintype (ATrialCoins q m) :=
  Fintype.ofEquiv
    (BitString m × (Fin q → BitString (paramWH q m)) × (Fin q → BitString (paramWu q m)))
    { toFun
        | (r, hs, ht) => ⟨r, hs, ht⟩
      invFun := fun c => (c.rand, c.hashSeeds, c.hashTargets)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance (q m : ℕ) : Nonempty (ATrialCoins q m) :=
  ⟨⟨fun _ => false, fun _ _ => false, fun _ _ => false⟩⟩

/-- Coins for one Batch-B trial. -/
@[ext] structure BTrialCoins (q m P : ℕ) where
  /-- Index coin bits specifying the secret coordinate `i_b`. -/
  idx : BitString (paramKi q P)
  /-- Randomness coin bits `r_b ∈ BitString m`. -/
  rand : BitString m
  /-- Toeplitz hash seed `H_b` for Batch B trial `b`. -/
  hashSeed : BitString (paramWH q m)
  deriving DecidableEq

instance (q m P : ℕ) : Fintype (BTrialCoins q m P) :=
  Fintype.ofEquiv (BitString (paramKi q P) × BitString m × BitString (paramWH q m))
    { toFun
        | (i, r, s) => ⟨i, r, s⟩
      invFun := fun c => (c.idx, c.rand, c.hashSeed)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance (q m P : ℕ) : Nonempty (BTrialCoins q m P) :=
  ⟨⟨fun _ => false, fun _ => false, fun _ => false⟩⟩

@[simp] theorem card_bTrialCoins (q m P : ℕ) :
    Fintype.card (BTrialCoins q m P) = 2 ^ (paramKi q P + m + paramWH q m) := by
  rw [Fintype.card_congr
    { toFun := fun c : BTrialCoins q m P => (c.idx, c.rand, c.hashSeed)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }]
  simp [pow_add, Nat.add_assoc]

/-- Complete private random coins for the decoupled protocol. -/
@[ext] structure Coins (q m P : ℕ) where
  /-- Histogram estimation sample coins. -/
  piTrials : Fin (paramNpi q P) → PiTrialCoins q m P
  /-- Coin bits selecting the active band offset `j`. -/
  jCoin : BitString (paramKj q)
  /-- Batch A trial coins. -/
  aTrials : Fin (paramNA q) → ATrialCoins q m
  /-- Batch B challenge coins. -/
  bTrials : Fin (paramNB q) → BTrialCoins q m P
  deriving DecidableEq

instance (q m P : ℕ) : Fintype (Coins q m P) :=
  Fintype.ofEquiv
    ((Fin (paramNpi q P) → PiTrialCoins q m P) × BitString (paramKj q) ×
      (Fin (paramNA q) → ATrialCoins q m) × (Fin (paramNB q) → BTrialCoins q m P))
    { toFun
        | (pi, j, aT, bT) => ⟨pi, j, aT, bT⟩
      invFun := fun c => (c.piTrials, c.jCoin, c.aTrials, c.bTrials)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

instance (q m P : ℕ) : Nonempty (Coins q m P) :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => false, fun _ => Classical.arbitrary _,
    fun _ => Classical.arbitrary _⟩⟩

/-! ### Injective index embedding, pooled preimages, histogram, and band widths -/

/-- Canonical list representation of `(i, r) ∈ Fin q × BitString m` of length `paramMtot q m`. -/
@[expose] def embedIdxList (q m : ℕ) (i : Fin q) (r : BitString m) : List Bool :=
  true :: binaryWord (Nat.clog 2 q) i.val ++ List.ofFn r

theorem length_embedIdxList {q m : ℕ} (i : Fin q) (r : BitString m) :
    (embedIdxList q m i r).length = paramMtot q m := by
  have hi : i.val < 2 ^ Nat.clog 2 q := lt_of_lt_of_le i.isLt (Nat.le_pow_clog Nat.one_lt_two q)
  simp only [embedIdxList, List.length_append, List.length_cons, length_binaryWord hi,
    List.length_ofFn, paramMtot]
  omega

/-- Injective embedding `(Fin q × BitString m) ↪ BitString (paramMtot q m)`. -/
@[expose] def embedIdx (q m : ℕ) (i : Fin q) (r : BitString m) : BitString (paramMtot q m) :=
  BitString.ofList (paramMtot q m) (embedIdxList q m i r)

theorem ofFn_embedIdx {q m : ℕ} (i : Fin q) (r : BitString m) :
    List.ofFn (embedIdx q m i r) = embedIdxList q m i r :=
  BitString.ofFn_ofList (length_embedIdxList i r)

theorem embedIdx_injective (q m : ℕ) :
    Function.Injective (fun p : Fin q × BitString m => embedIdx q m p.1 p.2) := by
  intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  have hl := congrArg (List.ofFn (α := Bool)) h
  rw [ofFn_embedIdx, ofFn_embedIdx] at hl
  have h1 : i₁.val < 2 ^ Nat.clog 2 q :=
    lt_of_lt_of_le i₁.isLt (Nat.le_pow_clog Nat.one_lt_two q)
  have h2 : i₂.val < 2 ^ Nat.clog 2 q :=
    lt_of_lt_of_le i₂.isLt (Nat.le_pow_clog Nat.one_lt_two q)
  have hbw : binaryWord (Nat.clog 2 q) i₁.val = binaryWord (Nat.clog 2 q) i₂.val := by
    have hdrop1 := congrArg (fun l : List Bool => (l.drop 1).take (Nat.clog 2 q)) hl
    simpa [embedIdxList, length_binaryWord h1, length_binaryWord h2] using hdrop1
  have hi : i₁ = i₂ := Fin.ext (by
    have := congrArg binaryValue hbw
    simpa [binaryValue_binaryWord] using this)
  have hr : r₁ = r₂ := by
    have hdrop2 := congrArg (fun l : List Bool => l.drop (Nat.clog 2 q + 1)) hl
    simp only [embedIdxList] at hdrop2
    have hlen2 : (true :: binaryWord (Nat.clog 2 q) i₂.val).length = Nat.clog 2 q + 1 := by
      simp [length_binaryWord h2]
    have hofFn : List.ofFn r₁ = List.ofFn r₂ := by
      rw [hi] at hdrop2
      rw [← hlen2, List.drop_left] at hdrop2
      simpa using hdrop2
    exact List.ofFn_injective hofFn
  exact Prod.ext hi hr

/-- Pooled preimage finset `S_pool(y, s)`. -/
@[expose] def spool (spec : InstanceSpec) (ys : List Bool × ℕ) :
    Finset (Fin spec.q × BitString spec.m) :=
  Finset.univ.filter fun p => spec.Q p.1 p.2 = ys

/-- Embedded pooled preimages `z(S_pool(y, s)) ⊆ BitString (paramMtot q m)`. -/
@[expose] def zSpool (spec : InstanceSpec) (ys : List Bool × ℕ) :
    Finset (BitString (paramMtot spec.q spec.m)) :=
  (spool spec ys).image fun p => embedIdx spec.q spec.m p.1 p.2

theorem card_zSpool (spec : InstanceSpec) (ys : List Bool × ℕ) :
    #(zSpool spec ys) = #(spool spec ys) :=
  Finset.card_image_of_injective _ (embedIdx_injective spec.q spec.m)

/-- Total non-trivial query pairs `(i, r)` with tag `t`. -/
@[expose] def piPoolCount (spec : InstanceSpec) (t : Fin spec.P) : ℕ :=
  #{p : Fin spec.q × BitString spec.m |
    spec.isNonTrivial (spec.Q p.1 p.2) = true ∧ spec.tagOf (spec.Q p.1 p.2) = t}

/-- True histogram weight `π(t)`. -/
@[expose] noncomputable def piReal (spec : InstanceSpec) (t : Fin spec.P) : ℝ :=
  (piPoolCount spec t : ℝ) / ((spec.q : ℝ) * (2 : ℝ) ^ spec.m)

/-- Empirical histogram count out of `N_π` samples. -/
@[expose] def piHatNum (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (t : Fin spec.P) : ℕ :=
  #{k : Fin (paramNpi spec.q spec.P) |
    let ys := spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand
    spec.isNonTrivial ys = true ∧ spec.tagOf ys = t}

/-- Clamped integer numerator for `π̃(t) = piTildeNum / (5000 * q * P * N_π)` from histogram
counts. -/
@[expose] def piTildeNumOfHat (q P : ℕ) (piHat : Fin P → ℕ) (t : Fin P) : ℕ :=
  max (5000 * q * P * piHat t) (paramNpi q P)

/-- Clamped integer numerator for `π̃(t)` from `piCoins`. -/
@[expose] def piTildeNum (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (t : Fin spec.P) : ℕ :=
  piTildeNumOfHat spec.q spec.P (piHatNum spec piCoins) t

/-- Real value of `π̃(t)` from histogram counts. -/
@[expose] noncomputable def piTildeRealOfHat (q P : ℕ) (piHat : Fin P → ℕ) (t : Fin P) : ℝ :=
  (piTildeNumOfHat q P piHat t : ℝ) / ((5000 * q * P * paramNpi q P : ℕ) : ℝ)

/-- Real value of `π̃(t)` from `piCoins`. -/
@[expose] noncomputable def piTildeReal (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (t : Fin spec.P) : ℝ :=
  piTildeRealOfHat spec.q spec.P (piHatNum spec piCoins) t

theorem piHatNum_le_Npi (spec : InstanceSpec) (piCoins) (t : Fin spec.P) :
    piHatNum spec piCoins t ≤ paramNpi spec.q spec.P := by
  simpa [piHatNum] using Finset.card_filter_le
    (Finset.univ : Finset (Fin (paramNpi spec.q spec.P)))
    (fun k => let ys := spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand
      spec.isNonTrivial ys = true ∧ spec.tagOf ys = t)

theorem piTildeNumOfHat_le {q P : ℕ} (hq : 0 < q) (hP : 0 < P) (piHat : Fin P → ℕ)
    (hhat : ∀ t, piHat t ≤ paramNpi q P) (t : Fin P) :
    piTildeNumOfHat q P piHat t ≤ 5000 * q * P * paramNpi q P := by
  refine max_le (Nat.mul_le_mul_left _ (hhat t)) ?_
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Exact integer floor `⌊log₂(π̃(t) · q · 2^m)⌋` from histogram counts. -/
@[expose] def logTermOfHat (spec : InstanceSpec) (piHat : Fin spec.P → ℕ) (t : Fin spec.P) : ℕ :=
  Nat.log 2 (piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m /
    (5000 * spec.P * paramNpi spec.q spec.P))

/-- Exact integer floor `⌊log₂(π̃(t) · q · 2^m)⌋` from `piCoins`. -/
@[expose] def logTerm (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (t : Fin spec.P) : ℕ :=
  logTermOfHat spec (piHatNum spec piCoins) t

/-- Exact band-width exponent `ℓ_j(t) ∈ ℤ` from histogram counts. -/
@[expose] def ellOfHat (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) : ℤ :=
  (logTermOfHat spec piHat t : ℤ) - (spec.bWeight t : ℤ) -
    ((2 * j.val + 1) * paramB spec.q : ℤ) - 2

/-- Exact band-width exponent `ℓ_j(t) ∈ ℤ`. -/
@[expose] def ell (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) : ℤ :=
  ellOfHat spec (piHatNum spec piCoins) j t

/-- Whether query `(y, s)` is active at `(piHat, j)`. -/
@[expose] def isActiveOfHat (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (ys : List Bool × ℕ) : Bool :=
  spec.isNonTrivial ys && decide (1 ≤ ellOfHat spec piHat j (spec.tagOf ys))

/-- Whether query `(y, s)` is active at `(piCoins, j)`. -/
@[expose] def isActive (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (ys : List Bool × ℕ) : Bool :=
  isActiveOfHat spec (piHatNum spec piCoins) j ys

/-- Safe natural-number band width `(ℓ_j(t)).toNat` from histogram counts. -/
@[expose] def ellNatOfHat (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) : ℕ :=
  (ellOfHat spec piHat j t).toNat

/-- Safe natural-number band width `(ℓ_j(t)).toNat`. -/
@[expose] def ellNat (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) : ℕ :=
  ellNatOfHat spec (piHatNum spec piCoins) j t

theorem logTermOfHat_le_mtot_sub_one (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (hhat : ∀ t, piHat t ≤ paramNpi spec.q spec.P) (t : Fin spec.P) :
    logTermOfHat spec piHat t ≤ paramMtot spec.q spec.m - 1 := by
  have hmul : piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m ≤
      (5000 * spec.P * paramNpi spec.q spec.P) * (spec.q * 2 ^ spec.m) := by
    calc piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m
        ≤ (5000 * spec.q * spec.P * paramNpi spec.q spec.P) * 2 ^ spec.m :=
          Nat.mul_le_mul_right _ (piTildeNumOfHat_le spec.hq spec.hP piHat hhat t)
      _ = (5000 * spec.P * paramNpi spec.q spec.P) * (spec.q * 2 ^ spec.m) := by ring
  have hdiv : piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m /
      (5000 * spec.P * paramNpi spec.q spec.P) ≤ spec.q * 2 ^ spec.m :=
    Nat.div_le_of_le_mul hmul
  have hle : piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m /
      (5000 * spec.P * paramNpi spec.q spec.P) ≤ 2 ^ (paramMtot spec.q spec.m - 1) :=
    hdiv.trans (q_mul_two_pow_le_two_pow_mtot_sub_one spec.q spec.m)
  exact (Nat.log_mono_right hle).trans_eq (Nat.log_pow Nat.one_lt_two _)

theorem logTerm_le_mtot_sub_one (spec : InstanceSpec) (piCoins) (t : Fin spec.P) :
    logTerm spec piCoins t ≤ paramMtot spec.q spec.m - 1 :=
  logTermOfHat_le_mtot_sub_one spec (piHatNum spec piCoins) (piHatNum_le_Npi spec piCoins) t

theorem ell_lt_mtot (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q)) (t : Fin spec.P) :
    ell spec piCoins j t < paramMtot spec.q spec.m := by
  have hlt := logTerm_le_mtot_sub_one spec piCoins t
  dsimp only [logTerm] at hlt
  have hB : (24 : ℤ) ≤ (paramB spec.q : ℤ) := Int.ofNat_le.mpr (paramB_ge spec.q)
  have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have hmul : (24 : ℤ) ≤ ((2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ)) := by nlinarith
  have hmt : 1 ≤ paramMtot spec.q spec.m := paramMtot_pos spec.q spec.m
  dsimp only [ell, ellOfHat]
  omega

theorem ellNat_lt_mtot (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q)) (t : Fin spec.P) :
    ellNat spec piCoins j t < paramMtot spec.q spec.m := by
  have h := ell_lt_mtot spec piCoins j t
  dsimp only [ell] at h
  have hmt : 1 ≤ paramMtot spec.q spec.m := paramMtot_pos spec.q spec.m
  dsimp only [ellNat, ellNatOfHat]; omega

theorem ellNat_seed_le_WH (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q))
    (t : Fin spec.P) :
    ellNat spec piCoins j t + paramMtot spec.q spec.m - 1 ≤ paramWH spec.q spec.m := by
  have h1 := ellNat_lt_mtot spec piCoins j t
  have hmt : 1 ≤ paramMtot spec.q spec.m := paramMtot_pos spec.q spec.m
  dsimp only [paramWH]; omega

theorem ellNat_le_Wu (spec : InstanceSpec) (piCoins) (j : Fin (paramR spec.q)) (t : Fin spec.P) :
    ellNat spec piCoins j t ≤ paramWu spec.q spec.m :=
  (ellNat_lt_mtot spec piCoins j t).le

/-! ### Messages, verifier acceptance, and honest prover -/

/-- Transcript message sent by the verifier (`Msg1`). Contains NO `r^(a)` or `(i_b, r_b)`. -/
structure Msg1 (q m P : ℕ) where
  /-- Empirical tag-bucket histogram counts. -/
  piHatNums : Fin P → ℕ
  /-- Selected band offset `j : Fin (paramR q)`. -/
  j : Fin (paramR q)
  /-- Optional `(query, hashSeed, hashTarget)` entries for Batch A active coordinates. -/
  aActive : Fin (paramNA q) → Fin q → Option ((List Bool × ℕ) × List Bool × List Bool)
  /-- Optional `(query, hashSeed, hashValue)` entries for Batch B active challenges. -/
  bActive : Fin (paramNB q) → Option ((List Bool × ℕ) × List Bool × List Bool)

/-- Prover reply message (`Msg2`). -/
structure Msg2 (q m : ℕ) where
  /-- Prover's claimed oracle answer bit for each Batch A trial coordinate. -/
  aHat : Fin (paramNA q) → Fin q → Bool
  /-- Prover's preimage witness `(i', r')` for each Batch A coordinate. -/
  aWit : Fin (paramNA q) → Fin q → Fin q × BitString m
  /-- Prover's preimage guess `(i'_b, r'_b)` for each Batch B challenge. -/
  bGuess : Fin (paramNB q) → Fin q × BitString m

/-- Construct `Msg1` from the verifier's structured coins. -/
@[expose] def msg1OfCoins (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P) :
    Msg1 spec.q spec.m spec.P :=
  let j : Fin (paramR spec.q) := modIdx (paramR_pos spec.hq) c.jCoin
  { piHatNums := piHatNum spec c.piTrials
    j := j
    aActive := fun a i =>
      let ys := spec.Q i (c.aTrials a).rand
      if isActive spec c.piTrials j ys then
        let H := takeBits (ellNat_seed_le_WH spec c.piTrials j (spec.tagOf ys))
          ((c.aTrials a).hashSeeds i)
        let u := takeBits (ellNat_le_Wu spec c.piTrials j (spec.tagOf ys))
          ((c.aTrials a).hashTargets i)
        some (ys, List.ofFn H, List.ofFn u)
      else none
    bActive := fun b =>
      let i_b : Fin spec.q := modIdx spec.hq (c.bTrials b).idx
      let r_b : BitString spec.m := (c.bTrials b).rand
      let ys := spec.Q i_b r_b
      if isActive spec c.piTrials j ys then
        let H := takeBits (ellNat_seed_le_WH spec c.piTrials j (spec.tagOf ys))
          (c.bTrials b).hashSeed
        let u := toeplitzMul H (embedIdx spec.q spec.m i_b r_b)
        some (ys, List.ofFn H, List.ofFn u)
      else none }

/-- Recovered Batch-A query answer `ã_{a,i}`. -/
@[expose] def tildeA (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) (a : Fin (paramNA spec.q)) (i : Fin spec.q) : Bool :=
  let j : Fin (paramR spec.q) := modIdx (paramR_pos spec.hq) c.jCoin
  let ys := spec.Q i (c.aTrials a).rand
  if isActive spec c.piTrials j ys then
    let H := takeBits (ellNat_seed_le_WH spec c.piTrials j (spec.tagOf ys))
      ((c.aTrials a).hashSeeds i)
    let u := takeBits (ellNat_le_Wu spec c.piTrials j (spec.tagOf ys))
      ((c.aTrials a).hashTargets i)
    let wit := m2.aWit a i
    m2.aHat a i && decide (spec.Q wit.1 wit.2 = ys) &&
      decide (toeplitzMul H (embedIdx spec.q spec.m wit.1 wit.2) = u)
  else spec.smallAns ys

/-- Sum of Batch-A scores `∑_a M(x, r^(a), ã_a)`. -/
@[expose] def muANum (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) : ℕ :=
  ∑ a : Fin (paramNA spec.q),
    monotoneLinear spec.q (spec.F (c.aTrials a).rand) (tildeA spec c m2 a)

/-- Batch-B trial score `Z_b`. -/
@[expose] def zB (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) (b : Fin (paramNB spec.q)) : Bool :=
  let j : Fin (paramR spec.q) := modIdx (paramR_pos spec.hq) c.jCoin
  let i_b : Fin spec.q := modIdx spec.hq (c.bTrials b).idx
  let r_b : BitString spec.m := (c.bTrials b).rand
  let ys := spec.Q i_b r_b
  if isActive spec c.piTrials j ys then
    decide (m2.bGuess b = (i_b, r_b))
  else !(spec.smallAns ys)

/-- Sum of Batch-B scores `∑_b Z_b`. -/
@[expose] def muBNum (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) : ℕ :=
  ∑ b : Fin (paramNB spec.q), (zB spec c m2 b).toNat

/-- Integer-cleared verifier decision `μ̂_A + q · μ̂_B - q ≥ 1/2`. -/
@[expose] def verifierAccepts (spec : InstanceSpec) (c : Coins spec.q spec.m spec.P)
    (m2 : Msg2 spec.q spec.m) : Bool :=
  let NA := paramNA spec.q
  let NB := paramNB spec.q
  decide (NA * NB + 2 * spec.q * NA * NB ≤
    2 * NB * muANum spec c m2 + 2 * spec.q * NA * muBNum spec c m2)

/-- Honest prover against `Msg1`: finds heavy preimages in Batch A (`|S_pool| ≥ 2^(ℓ + B)`) and
preimages in Batch B (`|S_pool| < 2^(ℓ - B)`) using only `msg : Msg1`. -/
@[expose] noncomputable def honestProver (spec : InstanceSpec) (msg : Msg1 spec.q spec.m spec.P) :
    Msg2 spec.q spec.m :=
  let defaultPair : Fin spec.q × BitString spec.m := (⟨0, spec.hq⟩, fun _ => false)
  let aEntry (a : Fin (paramNA spec.q)) (i : Fin spec.q) :
      Bool × (Fin spec.q × BitString spec.m) :=
    match msg.aActive a i with
    | none => (false, defaultPair)
    | some (ys, H_bits, u_bits) =>
      let L := ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf ys)
      let H := BitString.ofList (L + paramMtot spec.q spec.m - 1) H_bits
      let u := BitString.ofList L u_bits
      if h : 2 ^ (L + paramB spec.q) ≤ #(spool spec ys) ∧
          ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u then
        (true, Classical.choose h.2)
      else (false, defaultPair)
  let bEntry (b : Fin (paramNB spec.q)) : Fin spec.q × BitString spec.m :=
    match msg.bActive b with
    | none => defaultPair
    | some (ys, H_bits, u_bits) =>
      let L := ellNatOfHat spec msg.piHatNums msg.j (spec.tagOf ys)
      let H := BitString.ofList (L + paramMtot spec.q spec.m - 1) H_bits
      let u := BitString.ofList L u_bits
      if h : #(spool spec ys) < 2 ^ (L - paramB spec.q) ∧
          ∃ p ∈ spool spec ys, toeplitzMul H (embedIdx spec.q spec.m p.1 p.2) = u then
        Classical.choose h.2
      else defaultPair
  { aHat := fun a i => (aEntry a i).1
    aWit := fun a i => (aEntry a i).2
    bGuess := bEntry }

end Cslib.Complexity.PrivateCoinCollapse
