/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.QueryTree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact finite advice–query lower bound for batched permutation inversion

This module proves the exact finite compression lower bound for deterministic adaptive oracle
algorithms that invert a permutation `π : Equiv.Perm (Fin N)` on every `k`-tuple of distinct
elements using `S` bits of advice and at most `Q` oracle queries per `k`-tuple, extending Yao's
and De–Trevisan–Tulsiani's compression argument to `k`-instance batches.

## Main results

* `Cslib.Circuits.Boolean.Iteration.oracle_batch_inversion_finite_lower_bound`: for `1 ≤ k < N`
  and `1 ≤ r` with `r * k ≤ N`, any `(S, Q)` batched inverter satisfies
  `log₂((r * k)!) - (r * k) * (1 + ⌈log₂ k⌉) -`
  `(Q * (r * k) * (r * k - k)) / (k * (N - k)) * (1 + ⌈log₂ (r * k)⌉) ≤ S + 1`.

## Implementation notes

Fix a sequence `Y : Fin (r * k) ↪ Fin N` of `r` disjoint `k`-batches. The encoder writes the
`S`-bit advice, the restriction of `π.symm` outside `Set.range Y`, and then sequentially simulates
the query trees on the `r` batches while maintaining the set `known` of inputs whose `π`-values
are already determined (bundled with the emitted hint stream in `SimState`). Every unknown query
whose answer falls in `Set.range Y` emits a prefix-free hint (`encodeHint`) tagged by whether the
answer belongs to the current batch (`1 + ⌈log₂ k⌉` bits) or another batch (`1 + ⌈log₂ (r * k)⌉`
bits). Prefix-freeness yields the Kraft–Gibbs entropy lower bound, while double-counting over
`Y : Fin (r * k) ↪ Fin N` via `embeddingSplitEquiv` bounds the average cross-batch query cost.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

open scoped BigOperators

section CompressionCodec

/-- Output of simulating a query tree or sequence of batches: the emitted prefix-free hint stream
together with the updated set of inputs whose oracle values are known to the decoder. -/
private structure SimState (N : ℕ) where
  /-- Prefix-free hint bits emitted during the simulation. -/
  bits : List Bool
  /-- Inputs `x : Fin N` whose oracle value `π x` is known after the simulation. -/
  known : Finset (Fin N)

/-- The `i`-th disjoint `k`-tuple extracted from an embedding `Y : Fin (r * k) ↪ Fin N`. -/
private def batchEmbed {N k r : ℕ} (Y : Fin (r * k) ↪ Fin N) (i : Fin r) : Fin k ↪ Fin N :=
  ⟨fun j => Y (finProdFinEquiv (i, j)), fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective (Y.injective h))⟩

section ExtMapCodec

variable {N m : ℕ} (Y : Fin m ↪ Fin N)

/-- Restriction of `π.symm` to elements outside `Set.range Y`. -/
private def extMap (π : Equiv.Perm (Fin N)) :
    {y : Fin N // y ∉ Set.range Y} ↪ Fin N :=
  ⟨fun y => π.symm y.val, fun _ _ h => Subtype.ext (π.symm.injective h)⟩

open scoped Classical in
/-- Initial set of inputs whose images under `π` lie outside `Set.range Y`. -/
private noncomputable def initKnown (π : Equiv.Perm (Fin N)) :
    Finset (Fin N) :=
  Finset.univ.filter fun x => π x ∉ Set.range Y

private theorem mem_initKnown_iff (π : Equiv.Perm (Fin N)) (x : Fin N) :
    x ∈ initKnown Y π ↔ π x ∉ Set.range Y := by
  classical simp [initKnown]

private theorem extMap_eq_imp_initKnown {Y : Fin m ↪ Fin N}
    {π₁ π₂ : Equiv.Perm (Fin N)} (h : extMap Y π₁ = extMap Y π₂) :
    initKnown Y π₁ = initKnown Y π₂ ∧ ∀ x ∈ initKnown Y π₁, π₁ x = π₂ x := by
  have hagree {π₁ π₂ : Equiv.Perm (Fin N)} (he : extMap Y π₁ = extMap Y π₂)
      {x : Fin N} (hx : π₁ x ∉ Set.range Y) : π₁ x = π₂ x := by
    have heq : π₁.symm (π₁ x) = π₂.symm (π₁ x) := congrArg (fun f => f ⟨π₁ x, hx⟩) he
    exact (Equiv.symm_apply_eq π₂).mp (by simpa using heq.symm)
  exact ⟨Finset.ext fun x => by
      simp only [mem_initKnown_iff]
      exact ⟨fun hx => hagree h hx ▸ hx, fun hx => hagree h.symm hx ▸ hx⟩,
    fun x hx => hagree h ((mem_initKnown_iff Y π₁ x).mp hx)⟩

private theorem card_extMap_mul_factorial (hm : m ≤ N) :
    Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) * m.factorial = N.factorial := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
    (Fintype.card_congr (Equiv.ofInjective Y Y.injective)).symm.trans (Fintype.card_fin m),
    Nat.descFactorial_eq_factorial_mul_choose]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N m)
  rw [Nat.sub_sub_self hm] at hchoose
  linarith [mul_comm (N - m).factorial (N.choose (N - m))]

private theorem length_encodeFintype_extMap_le (hm : m ≤ N) (π : Equiv.Perm (Fin N)) :
    ((Cslib.BitString.encodeFintype (extMap Y π)).length : ℝ) ≤
      Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1 := by
  classical
  rw [Cslib.BitString.length_encodeFintype]
  have hprod := card_extMap_mul_factorial Y hm
  have hcard_pos : 1 ≤ Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) :=
    Nat.pos_of_ne_zero fun h0 => (Nat.factorial_pos N).ne (by rwa [h0, zero_mul] at hprod)
  have hlog : Real.logb 2 (Fintype.card ({y : Fin N // y ∉ Set.range Y} ↪ Fin N) : ℝ) +
      Real.logb 2 (m.factorial : ℝ) = Real.logb 2 (N.factorial : ℝ) := by
    rw [← Real.logb_mul (by positivity) (by positivity), ← Nat.cast_mul, hprod]
  linarith [Cslib.BitString.clog_two_lt_logb_add_one hcard_pos]

end ExtMapCodec

section TreeSimulation

variable {N k r : ℕ} (Y : Fin (r * k) ↪ Fin N)

open scoped Classical in
/-- Prefix-free hint identifying `y ∈ Set.range Y`: tag `false` followed by the `⌈log₂ k⌉`-bit
index inside batch `i`, or tag `true` followed by the `⌈log₂ (r * k)⌉`-bit index inside `Y`. -/
private noncomputable def encodeHint (i : Fin r) (y : Fin N) : List Bool :=
  if h₁ : ∃ j : Fin k, batchEmbed Y i j = y then
    false :: Cslib.BitString.finIdxBits k (Classical.choose h₁)
  else if h₂ : ∃ p : Fin (r * k), Y p = y then
    true :: Cslib.BitString.finIdxBits (r * k) (Classical.choose h₂)
  else
    []

private theorem encodeHint_prefix_spec (i : Fin r) {y₁ y₂ : Fin N}
    (hy₁ : y₁ ∈ Set.range Y) (hy₂ : y₂ ∈ Set.range Y) {tail₁ tail₂ : List Bool}
    (hpref : encodeHint Y i y₁ ++ tail₁ <+: encodeHint Y i y₂ ++ tail₂) :
    y₁ = y₂ ∧ tail₁ <+: tail₂ := by
  have hY₁ : ∃ p : Fin (r * k), Y p = y₁ := hy₁
  have hY₂ : ∃ p : Fin (r * k), Y p = y₂ := hy₂
  have hstep {m : ℕ} (f : Fin m ↪ Fin N) (tag : Bool) (h₁ : ∃ j, f j = y₁) (h₂ : ∃ j, f j = y₂)
      (hp : (tag :: Cslib.BitString.finIdxBits m (Classical.choose h₁)) ++ tail₁ <+:
        (tag :: Cslib.BitString.finIdxBits m (Classical.choose h₂)) ++ tail₂) :
      y₁ = y₂ ∧ tail₁ <+: tail₂ := by
    obtain ⟨heq, htail⟩ := Cslib.BitString.prefix_append_of_length_eq
      (by simp [Cslib.BitString.length_finIdxBits]) hp
    exact ⟨by rw [← Classical.choose_spec h₁,
        Cslib.BitString.finIdxBits_injective m (List.cons.inj heq).2, Classical.choose_spec h₂],
      htail⟩
  by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = y₁ <;>
    by_cases h₂ : ∃ j : Fin k, batchEmbed Y i j = y₂
  · exact hstep (batchEmbed Y i) false h₁ h₂
      (by simpa only [encodeHint, h₁, h₂, ↓reduceDIte] using hpref)
  · simp [encodeHint, h₁, h₂, hY₂] at hpref
  · simp [encodeHint, h₁, h₂, hY₁] at hpref
  · exact hstep Y true hY₁ hY₂
      (by simpa only [encodeHint, h₁, h₂, hY₁, hY₂, ↓reduceDIte] using hpref)

open scoped Classical in
/-- Adaptive hint stream and updated known-input set produced by simulating a single query tree
on batch `i`. -/
private noncomputable def encodeTree {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r) :
    {q : ℕ} → QueryTree (Fin N) (Fin N) α q → Finset (Fin N) → SimState N
  | _, .ret _, K => ⟨[], K⟩
  | _, .query x next, K =>
      if x ∈ K then
        encodeTree π i (next (π x)) K
      else
        let res := encodeTree π i (next (π x)) (insert x K)
        ⟨encodeHint Y i (π x) ++ res.bits, res.known⟩

private theorem subset_encodeTree_known {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N)) :
    K ⊆ (encodeTree Y π i t K).known := by
  induction t generalizing K with
  | ret _ => exact Finset.Subset.rfl
  | query x next ih =>
      simp only [encodeTree]
      split_ifs
      exacts [ih (π x) K, (Finset.subset_insert x K).trans (ih (π x) (insert x K))]

/-- Mutual agreement established when two permutations emit compatible hint prefixes while
simulating a single query tree `t` from the same known set `K`. -/
private structure TreePrefixSpec {α : Type} (π₁ π₂ : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N))
    (tail₁ tail₂ : List Bool) : Prop where
  /-- Emitted hint bitstreams coincide. -/
  bits_eq : (encodeTree Y π₁ i t K).bits = (encodeTree Y π₂ i t K).bits
  /-- Resulting known-input sets coincide. -/
  known_eq : (encodeTree Y π₁ i t K).known = (encodeTree Y π₂ i t K).known
  /-- Both permutations produce the same query-tree output. -/
  eval_eq : t.eval π₁ = t.eval π₂
  /-- Both permutations agree on every newly and previously known input. -/
  agree_known : ∀ x ∈ (encodeTree Y π₁ i t K).known, π₁ x = π₂ x
  /-- The remaining suffixes remain prefix-related. -/
  tail_prefix : tail₁ <+: tail₂

private theorem encodeTree_prefix_spec {α : Type} (π₁ π₂ : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeTree Y π₁ i t K).bits ++ tail₁ <+: (encodeTree Y π₂ i t K).bits ++ tail₂) :
    TreePrefixSpec Y π₁ π₂ i t K tail₁ tail₂ := by
  induction t generalizing K with
  | ret val =>
      exact ⟨rfl, rfl, rfl, hAgree, by simpa only [encodeTree, List.nil_append] using hpref⟩
  | query x next ih =>
      have hstep : ∃ (hpx : π₁ x = π₂ x),
          TreePrefixSpec Y π₁ π₂ i (next (π₂ x)) (if x ∈ K then K else insert x K) tail₁ tail₂ := by
        by_cases hxK : x ∈ K
        · have hpx := hAgree x hxK
          simp only [encodeTree, hxK, ↓reduceIte, hpx] at hpref
          simp only [hxK, ↓reduceIte]
          exact ⟨hpx, ih (π₂ x) K hK₁ hK₂ hAgree hpref⟩
        · simp only [encodeTree, hxK, ↓reduceIte, List.append_assoc] at hpref ⊢
          obtain ⟨hpx, htail⟩ := encodeHint_prefix_spec Y i (hK₁ x hxK) (hK₂ x hxK) hpref
          exact ⟨hpx, ih (π₂ x) (insert x K)
            (fun z hz => hK₁ z fun h => hz (Finset.mem_insert_of_mem h))
            (fun z hz => hK₂ z fun h => hz (Finset.mem_insert_of_mem h))
            (fun z hz => (Finset.mem_insert.mp hz).elim (· ▸ hpx) (hAgree z)) (hpx ▸ htail)⟩
      obtain ⟨hpx, hrec⟩ := hstep
      by_cases hxK : x ∈ K <;>
      · simp only [hxK, ↓reduceIte] at hrec
        exact ⟨by simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.bits_eq],
          by simp only [encodeTree, hxK, ↓reduceIte, hpx, hrec.known_eq],
          by simp only [QueryTree.eval, hpx, hrec.eval_eq],
          fun z hz => hrec.agree_known z
            (by simpa only [encodeTree, hxK, ↓reduceIte, hpx] using hz),
          hrec.tail_prefix⟩

/-- Case-1 preimages for batch `i`: `{x | π x ∈ Set.range (batchEmbed Y i)}`. -/
private noncomputable def batchPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.image fun j : Fin k => π.symm (batchEmbed Y i j)

open scoped Classical in
/-- Case-2 preimages for batch `i`: `{x | π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)}`. -/
private noncomputable def otherPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.filter fun x => π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i)

private theorem card_batchPreimage (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (batchPreimage Y π i).card = k := by
  rw [batchPreimage,
    Finset.card_image_of_injective _ (fun _ _ h => (batchEmbed Y i).injective (π.symm.injective h)),
    Finset.card_fin]

private theorem mem_batchPreimage_iff (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ batchPreimage Y π i ↔ ∃ j : Fin k, batchEmbed Y i j = π x := by
  simp only [batchPreimage, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, by rw [← hj, π.apply_symm_apply]⟩,
    fun ⟨j, hj⟩ => ⟨j, by rw [hj, π.symm_apply_apply]⟩⟩

private theorem mem_otherPreimage_iff (π : Equiv.Perm (Fin N)) (i : Fin r) (x : Fin N) :
    x ∈ otherPreimage Y π i ↔ π x ∈ Set.range Y ∧ π x ∉ Set.range (batchEmbed Y i) := by
  classical simp [otherPreimage]

private theorem encodeTree_length_le {α : Type} (π : Equiv.Perm (Fin N)) (i : Fin r)
    {q : ℕ} (t : QueryTree (Fin N) (Fin N) α q) (K : Finset (Fin N)) :
    (encodeTree Y π i t K).bits.length ≤
      (batchPreimage Y π i \ K).card * (1 + Nat.clog 2 k) +
      ((t.queries π ∩ otherPreimage Y π i) \ K).card * (1 + Nat.clog 2 (r * k)) := by
  induction t generalizing K with
  | ret _ => simp only [encodeTree, List.length_nil, Nat.zero_le]
  | query x next ih =>
      classical
      have hqsub : (next (π x)).queries π ∩ otherPreimage Y π i ⊆
          (QueryTree.query x next).queries π ∩ otherPreimage Y π i := by
        simp only [QueryTree.queries]
        exact Finset.inter_subset_inter_right (Finset.subset_insert x _)
      by_cases hxK : x ∈ K
      · simp only [encodeTree, hxK, ↓reduceIte]
        have := ih (π x) K
        have := Finset.card_le_card (Finset.sdiff_subset_sdiff hqsub (Finset.Subset.rfl (s := K)))
        nlinarith
      · simp only [encodeTree, hxK, ↓reduceIte, List.length_append]
        have hdrop {S₁ S₂ : Finset (Fin N)} (hsub : S₁ ⊆ S₂) (hxS₂ : x ∈ S₂) :
            (S₁ \ insert x K).card + 1 ≤ (S₂ \ K).card := by
          have := Finset.card_le_card (show S₁ \ insert x K ⊆ (S₂ \ K).erase x from fun z hz => by
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or] at hz ⊢
            exact ⟨hz.2.1, hsub hz.1, hz.2.2⟩)
          have := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hxS₂, hxK⟩)
          omega
        have := ih (π x) (insert x K)
        have := Finset.card_le_card (Finset.sdiff_subset_sdiff (s := batchPreimage Y π i)
          Finset.Subset.rfl (Finset.subset_insert x K))
        have := Finset.card_le_card (Finset.sdiff_subset_sdiff hqsub (Finset.subset_insert x K))
        by_cases h₁ : ∃ j : Fin k, batchEmbed Y i j = π x
        · simp only [encodeHint, h₁, ↓reduceDIte, List.length_cons,
            Cslib.BitString.length_finIdxBits]
          have := hdrop Finset.Subset.rfl ((mem_batchPreimage_iff Y π i x).mpr h₁)
          nlinarith
        · by_cases h₂ : ∃ p : Fin (r * k), Y p = π x
          · simp only [encodeHint, h₁, h₂, ↓reduceDIte, List.length_cons,
              Cslib.BitString.length_finIdxBits]
            have := hdrop hqsub (Finset.mem_inter.mpr ⟨Finset.mem_insert_self x _,
              (mem_otherPreimage_iff Y π i x).mpr ⟨h₂, h₁⟩⟩)
            nlinarith
          · simp only [encodeHint, h₁, h₂, ↓reduceDIte, List.length_nil, zero_add]
            nlinarith

end TreeSimulation

section BatchSimulation

variable {N k r S Q : ℕ}
variable (advice : Equiv.Perm (Fin N) → BitString S)
variable (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)

/-- Sequentially simulate batches `0, …, t - 1`, emitting adaptive hints and updating `known`. -/
private noncomputable def encodeBatches (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    (t : ℕ) → t ≤ r → Finset (Fin N) → SimState N
  | 0, _, K => ⟨[], K⟩
  | t + 1, ht, K =>
      let prev := encodeBatches Y π t (Nat.le_of_succ_le ht) K
      let i : Fin r := ⟨t, ht⟩
      let tree := alg (advice π) (batchEmbed Y i)
      let cur := encodeTree Y π i tree prev.known
      ⟨prev.bits ++ cur.bits, cur.known ∪ Finset.univ.image (fun j : Fin k => tree.eval π j)⟩

private theorem subset_encodeBatches_known (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    K ⊆ (encodeBatches advice alg Y π t ht K).known := by
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
      exact (ih (Nat.le_of_succ_le ht)).trans
        ((subset_encodeTree_known Y π ⟨t, ht⟩ _ _).trans Finset.subset_union_left)

private theorem mem_encodeBatches_known_of_lt
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (i : Fin r) (hi : i.val < t) (j : Fin k) :
    π.symm (batchEmbed Y i j) ∈ (encodeBatches advice alg Y π t ht K).known := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ((subset_encodeTree_known Y π ⟨t, ht⟩ _ _).trans Finset.subset_union_left)
          (ih (Nat.le_of_succ_le ht) hlt)
      · obtain rfl : i = ⟨t, ht⟩ := Fin.ext heq
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, halg π (batchEmbed Y ⟨t, ht⟩) j⟩)

/-- Mutual agreement established when two permutations sharing the same advice produce compatible
hint prefixes across the first `t` batches. -/
private structure BatchesPrefixSpec (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) (tail₁ tail₂ : List Bool) : Prop where
  /-- Concatenated hint bitstreams coincide across the first `t` batches. -/
  bits_eq : (encodeBatches advice alg Y π₁ t ht K).bits =
    (encodeBatches advice alg Y π₂ t ht K).bits
  /-- Resulting known-input sets coincide. -/
  known_eq : (encodeBatches advice alg Y π₁ t ht K).known =
    (encodeBatches advice alg Y π₂ t ht K).known
  /-- Both permutations agree on every input known after `t` batches. -/
  agree_known : ∀ x ∈ (encodeBatches advice alg Y π₁ t ht K).known, π₁ x = π₂ x
  /-- The remaining suffixes remain prefix-related. -/
  tail_prefix : tail₁ <+: tail₂

private theorem encodeBatches_prefix_spec
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) (π₁ π₂ : Equiv.Perm (Fin N))
    (hadv : advice π₁ = advice π₂)
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N))
    (hK₁ : ∀ x ∉ K, π₁ x ∈ Set.range Y)
    (hK₂ : ∀ x ∉ K, π₂ x ∈ Set.range Y)
    (hAgree : ∀ x ∈ K, π₁ x = π₂ x)
    {tail₁ tail₂ : List Bool}
    (hpref : (encodeBatches advice alg Y π₁ t ht K).bits ++ tail₁ <+:
      (encodeBatches advice alg Y π₂ t ht K).bits ++ tail₂) :
    BatchesPrefixSpec advice alg Y π₁ π₂ t ht K tail₁ tail₂ := by
  induction t generalizing tail₁ tail₂ with
  | zero =>
      exact ⟨rfl, rfl, hAgree, by simpa only [encodeBatches, List.nil_append] using hpref⟩
  | succ t ih =>
      simp only [encodeBatches, List.append_assoc] at hpref
      have hprev := ih (Nat.le_of_succ_le ht) hpref
      have hK_sub := subset_encodeBatches_known advice alg Y π₁ t (Nat.le_of_succ_le ht) K
      set i : Fin r := ⟨t, ht⟩
      set tree := alg (advice π₁) (batchEmbed Y i)
      have hcur := encodeTree_prefix_spec Y π₁ π₂ i tree _
        (fun x hx => hK₁ x fun h => hx (hK_sub h))
        (fun x hx => hK₂ x fun h => hx (hK_sub h)) hprev.agree_known
        (by simpa only [← hprev.known_eq, ← hadv] using hprev.tail_prefix)
      refine ⟨?_, ?_, fun x hx => ?_, hcur.tail_prefix⟩
      · dsimp only [encodeBatches]
        rw [hprev.bits_eq, ← hprev.known_eq, ← hadv, hcur.bits_eq]
      · dsimp only [encodeBatches]
        rw [← hprev.known_eq, ← hadv, hcur.known_eq, hcur.eval_eq]
      rcases Finset.mem_union.mp hx with hxK₂ | hxImg
      · exact hcur.agree_known x hxK₂
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxImg
        calc π₁ (tree.eval π₁ j) = batchEmbed Y i j := by rw [halg, π₁.apply_symm_apply]
          _ = π₂ (tree.eval π₂ j) := by
                dsimp only [tree]
                rw [hadv, halg, π₂.apply_symm_apply]
          _ = π₂ (tree.eval π₁ j) := by rw [hcur.eval_eq]

private theorem encodeBatches_length_le (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N))
    (t : ℕ) (ht : t ≤ r) (K : Finset (Fin N)) :
    (encodeBatches advice alg Y π t ht K).bits.length ≤
      (t * k) * (1 + Nat.clog 2 k) +
      (∑ j : Fin t,
        ((alg (advice π) (batchEmbed Y ⟨j.val, lt_of_lt_of_le j.isLt ht⟩)).queries π ∩
          otherPreimage Y π ⟨j.val, lt_of_lt_of_le j.isLt ht⟩).card) *
        (1 + Nat.clog 2 (r * k)) := by
  induction t with
  | zero => simp only [encodeBatches, List.length_nil, Nat.zero_le]
  | succ t ih =>
      simp only [encodeBatches, List.length_append]
      let K' := (encodeBatches advice alg Y π t (Nat.le_of_succ_le ht) K).known
      have := ih (Nat.le_of_succ_le ht)
      have := encodeTree_length_le Y π ⟨t, ht⟩ (alg (advice π) (batchEmbed Y ⟨t, ht⟩)) K'
      have := (Finset.card_le_card (Finset.sdiff_subset (s := batchPreimage Y π ⟨t, ht⟩)
        (t := K'))).trans_eq (card_batchPreimage Y π ⟨t, ht⟩)
      have := Finset.card_le_card (Finset.sdiff_subset
        (s := (alg (advice π) (batchEmbed Y ⟨t, ht⟩)).queries π ∩ otherPreimage Y π ⟨t, ht⟩)
        (t := K'))
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith

/-- Full self-delimiting codeword for `π` relative to a shared sequence of `r` disjoint `k`-batches
`Y : Fin (r * k) ↪ Fin N`. -/
private noncomputable def encodePerm (Y : Fin (r * k) ↪ Fin N) (π : Equiv.Perm (Fin N)) :
    List Bool :=
  List.ofFn (advice π) ++
    Cslib.BitString.encodeFintype (extMap Y π) ++
    (encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits

private theorem encodePerm_eq_of_prefix
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) {π₁ π₂ : Equiv.Perm (Fin N)}
    (hpref : encodePerm advice alg Y π₁ <+: encodePerm advice alg Y π₂) :
    π₁ = π₂ := by
  simp only [encodePerm, List.append_assoc] at hpref
  obtain ⟨hadv_list, hpref2⟩ := Cslib.BitString.prefix_append_of_length_eq
    (by simp only [List.length_ofFn]) hpref
  obtain ⟨hext_bits, hpref3⟩ := Cslib.BitString.prefix_append_of_length_eq
    (by simp only [Cslib.BitString.length_encodeFintype]) hpref2
  obtain ⟨hKeq, hAgree0⟩ :=
    extMap_eq_imp_initKnown (Cslib.BitString.encodeFintype_injective hext_bits)
  rw [← hKeq] at hpref3
  have hspec := encodeBatches_prefix_spec advice alg halg Y π₁ π₂ (List.ofFn_injective hadv_list)
    r le_rfl (initKnown Y π₁)
    (fun x hx => not_not.mp ((mem_initKnown_iff Y π₁ x).not.mp hx))
    (fun x hx => not_not.mp ((mem_initKnown_iff Y π₂ x).not.mp (hKeq ▸ hx)))
    hAgree0 (tail₁ := []) (tail₂ := []) (by simpa only [List.append_nil] using hpref3)
  refine Equiv.ext fun x => hspec.agree_known x ?_
  by_cases hx : π₁ x ∈ Set.range Y
  · obtain ⟨p, hp⟩ := hx
    have hm := mem_encodeBatches_known_of_lt advice alg halg Y π₁ r le_rfl (initKnown Y π₁)
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).1.isLt (finProdFinEquiv.symm p).2
    change π₁.symm (Y (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2))) ∈
      _ at hm
    rwa [Prod.mk.eta, Equiv.apply_symm_apply, hp, π₁.symm_apply_apply] at hm
  · exact subset_encodeBatches_known advice alg Y π₁ r le_rfl (initKnown Y π₁)
      ((mem_initKnown_iff Y π₁ x).mpr hx)

end BatchSimulation

section CrossBatchDoubleCounting

/-- Positions in `Fin (r * k)` outside the `i`-th batch. -/
private abbrev OtherIdx (k r : ℕ) (i : Fin r) : Type :=
  {p : Fin (r * k) // (finProdFinEquiv.symm p).1 ≠ i}

/-- Domain elements of `Fin N` outside the range of a single `k`-batch `B`. -/
private abbrev OutsideRange {N k : ℕ} (B : Fin k ↪ Fin N) : Type :=
  {y : Fin N // y ∉ Set.range B}

/-- Double-counting lemma: for any finite types `α, β` and any fixed element `v₀ : β`, the number
of embeddings `g : α ↪ β` hitting `v₀` satisfies `#{g | v₀ ∈ range g} * |β| = |α| * |α ↪ β|`. -/
private theorem card_embedding_mem_range_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (v₀ : β) :
    (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β =
      Fintype.card α * Fintype.card (α ↪ β) := by
  classical
  have hconst (v : β) :
      (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card =
        (Finset.univ.filter fun g : α ↪ β => v ∈ Set.range g).card :=
    Finset.card_bij (fun g _ => g.trans (Equiv.swap v₀ v).toEmbedding)
      (fun g hg => by
        simpa [Set.mem_range] using (Finset.mem_filter.mp hg).2.imp fun a ha => by simp [ha])
      (fun _ _ _ _ heq => Function.Embedding.ext fun a =>
        (Equiv.swap v₀ v).injective (congrArg (fun f : α ↪ β => f a) heq))
      (fun g hg => ⟨g.trans (Equiv.swap v₀ v).toEmbedding,
        by simpa [Set.mem_range] using (Finset.mem_filter.mp hg).2.imp fun a ha => by simp [ha],
        Function.Embedding.ext fun a => by simp⟩)
  calc (Finset.univ.filter fun g : α ↪ β => v₀ ∈ Set.range g).card * Fintype.card β
      = ∑ v : β, ∑ g : α ↪ β, if v ∈ Set.range g then 1 else 0 := by
          rw [← Finset.card_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun v _ => (hconst v).trans (Finset.card_filter ..)
    _ = ∑ g : α ↪ β, ∑ v : β, if v ∈ Set.range g then 1 else 0 := Finset.sum_comm
    _ = Fintype.card α * Fintype.card (α ↪ β) := by
          simp only [← Finset.card_filter,
            show ∀ g : α ↪ β, (Finset.univ.filter fun v : β => v ∈ Set.range g).card =
                Fintype.card α from fun g => by
              rw [show Finset.univ.filter (fun v : β => v ∈ Set.range g) = Finset.univ.image g from
                  Finset.ext fun _ => by simp,
                Finset.card_image_of_injective _ g.injective, Finset.card_univ],
            Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open scoped Classical in
/-- Reassemble an embedding `Fin (r * k) ↪ Fin N` from its `i`-th batch `B` and the remaining
embedding `g : OtherIdx k r i ↪ OutsideRange B`. -/
private noncomputable def embeddingSplitInv {N k r : ℕ} (i : Fin r) :
    (Σ B : Fin k ↪ Fin N, (OtherIdx k r i ↪ OutsideRange B)) → Fin (r * k) ↪ Fin N
  | ⟨B, g⟩ =>
    ⟨fun p =>
      if h : (finProdFinEquiv.symm p).1 = i then
        B (finProdFinEquiv.symm p).2
      else
        (g ⟨p, h⟩).val,
    fun p₁ p₂ heq => by
      dsimp only at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact finProdFinEquiv.symm.injective (Prod.ext (h₁.trans h₂.symm) (B.injective heq))
      · exact False.elim ((g ⟨p₂, h₂⟩).property ⟨_, heq⟩)
      · exact False.elim ((g ⟨p₁, h₁⟩).property ⟨_, heq.symm⟩)
      · exact congrArg Subtype.val (g.injective (Subtype.ext heq))⟩

private theorem batchEmbed_embeddingSplitInv {N k r : ℕ} (i : Fin r)
    (B : Fin k ↪ Fin N) (g : OtherIdx k r i ↪ OutsideRange B) :
    batchEmbed (embeddingSplitInv i ⟨B, g⟩) i = B :=
  Function.Embedding.ext fun j => by
    change (if h : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i then
        B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 else _) = B j
    simp only [Equiv.symm_apply_apply, ↓reduceDIte]

open scoped Classical in
/-- Splitting `Y : Fin (r * k) ↪ Fin N` into its `i`-th batch `B : Fin k ↪ Fin N` and the
remaining `r * k - k` entries mapped into `OutsideRange B`. -/
private noncomputable def embeddingSplitEquiv {N k r : ℕ} (i : Fin r) :
    (Fin (r * k) ↪ Fin N) ≃ Σ B : Fin k ↪ Fin N, (OtherIdx k r i ↪ OutsideRange B) where
  toFun Y :=
    ⟨batchEmbed Y i,
      ⟨fun p => ⟨Y p.val, fun ⟨j, hj⟩ =>
        p.property (by rw [Y.injective hj.symm, Equiv.symm_apply_apply])⟩,
      fun _ _ h => Subtype.ext (Y.injective (congrArg Subtype.val h))⟩⟩
  invFun := embeddingSplitInv i
  left_inv Y := Function.Embedding.ext fun p => by
    change (if h : (finProdFinEquiv.symm p).1 = i then
        batchEmbed Y i (finProdFinEquiv.symm p).2 else Y p) = Y p
    split_ifs with h
    · change Y (finProdFinEquiv (i, (finProdFinEquiv.symm p).2)) = Y p
      rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl
  right_inv := fun ⟨B, g⟩ => by
    have hB := batchEmbed_embeddingSplitInv i B g
    refine Sigma.ext hB ?_
    have hheq : ∀ {B₁ B₂ : Fin k ↪ Fin N} (_ : B₁ = B₂)
        (f₁ : OtherIdx k r i ↪ OutsideRange B₁) (f₂ : OtherIdx k r i ↪ OutsideRange B₂),
        (∀ p, (f₁ p).val = (f₂ p).val) → HEq f₁ f₂ := by
      rintro B₁ _ rfl f₁ f₂ hval
      exact heq_of_eq (Function.Embedding.ext fun p => Subtype.ext (hval p))
    refine hheq hB _ g fun p => ?_
    change (if h : (finProdFinEquiv.symm p.val).1 = i then
        B (finProdFinEquiv.symm p.val).2 else (g ⟨p.val, h⟩).val) = (g p).val
    simp only [p.property, ↓reduceDIte]

private theorem card_otherIdx {k r : ℕ} (i : Fin r) :
    Fintype.card (OtherIdx k r i) = r * k - k := by
  classical
  let e : OtherIdx k r i ≃ {j : Fin r // j ≠ i} × Fin k :=
    ⟨fun p => (⟨(finProdFinEquiv.symm p.val).1, p.property⟩, (finProdFinEquiv.symm p.val).2),
      fun p => ⟨finProdFinEquiv (p.1.val, p.2), by simpa using p.1.property⟩,
      fun p => Subtype.ext
        (by simpa only [Prod.mk.eta] using finProdFinEquiv.apply_symm_apply p.val),
      fun p => by simp⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin, Nat.sub_mul, one_mul]

private theorem sum_otherPreimage_mul_le {N k r S Q : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (π : Equiv.Perm (Fin N)) (i : Fin r) :
    (N - k) * ∑ Y : Fin (r * k) ↪ Fin N,
        ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
      Q * (r * k - k) * Fintype.card (Fin (r * k) ↪ Fin N) := by
  classical
  let e := embeddingSplitEquiv (N := N) (k := k) (r := r) i
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma, Fintype.card_congr e, Fintype.card_sigma,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  set T := (alg (advice π) B).queries π
  let GType := OtherIdx k r i ↪ OutsideRange B
  have hB (g : GType) : batchEmbed (e.symm ⟨B, g⟩) i = B := batchEmbed_embeddingSplitInv i B g
  have hmem_iff (g : GType) (x : Fin N) :
      x ∈ otherPreimage (e.symm ⟨B, g⟩) π i ↔
        ∃ h : π x ∉ Set.range B, (⟨π x, h⟩ : OutsideRange B) ∈ Set.range g := by
    rw [mem_otherPreimage_iff, hB]
    refine ⟨fun ⟨⟨p, hp⟩, hnotB⟩ => ⟨hnotB, ?_⟩, fun ⟨hnotB, ⟨p, hp⟩⟩ => ⟨⟨p.val, ?_⟩, hnotB⟩⟩
    · change (if h : (finProdFinEquiv.symm p).1 = i then B (finProdFinEquiv.symm p).2
        else (g ⟨p, h⟩).val) = π x at hp
      split_ifs at hp with hpi
      · exact False.elim (hnotB ⟨_, hp⟩)
      · exact ⟨⟨p, hpi⟩, Subtype.ext hp⟩
    · change (if h : (finProdFinEquiv.symm p.val).1 = i then B (finProdFinEquiv.symm p.val).2
        else (g ⟨p.val, h⟩).val) = π x
      simpa only [p.property, ↓reduceDIte] using congrArg Subtype.val hp
  have hcard : Fintype.card (OutsideRange B) = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Fintype.card_congr (Equiv.ofInjective B B.injective)).symm.trans (Fintype.card_fin k)]
  simp only [hB, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => ?_).trans (by
    rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    exact Nat.mul_le_mul_right _ (QueryTree.card_queries_le _ π))
  rw [← Finset.card_filter]
  by_cases hxB : π x ∈ Set.range B
  · rw [Finset.filter_eq_empty_iff.mpr fun g _ h => ((hmem_iff g x).mp h).1 hxB,
      Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  · rw [show (Finset.univ.filter fun g : GType => x ∈ otherPreimage (e.symm ⟨B, g⟩) π i) =
        Finset.univ.filter fun g : GType => (⟨π x, hxB⟩ : OutsideRange B) ∈ Set.range g from
        Finset.filter_congr fun g _ => by simp [hmem_iff, hxB],
      mul_comm, ← hcard,
      card_embedding_mem_range_mul (⟨π x, hxB⟩ : OutsideRange B), card_otherIdx i]

end CrossBatchDoubleCounting

end CompressionCodec

/-- Kraft–Gibbs lower bound on the total encoding length of `encodePerm advice alg Y` summed over
all permutations `π : Equiv.Perm (Fin N)`. -/
private theorem sum_encodePerm_length_ge_kraft {N k S Q r : ℕ}
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j))
    (Y : Fin (r * k) ↪ Fin N) :
    (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
      ∑ π : Equiv.Perm (Fin N), ((encodePerm advice alg Y π).length : ℝ) := by
  classical
  have hperm_card : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hN_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hbound := Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))) (encodePerm advice alg Y)
    (fun _ _ _ _ heq => encodePerm_eq_of_prefix advice alg halg Y (heq ▸ List.prefix_refl _))
    (by rintro _ ⟨π₁, _, rfl⟩ _ ⟨π₂, _, rfl⟩ hpre
        exact congrArg (encodePerm advice alg Y) (encodePerm_eq_of_prefix advice alg halg Y hpre))
  simp only [Cslib.Probability.PMF.entropy_uniform, Cslib.Probability.PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, hperm_card, ← Finset.mul_sum] at hbound
  simpa only [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] using
    mul_le_mul_of_nonneg_left hbound hN_pos.le

/-- **Theorem 4 (Part 1, exact finite inequality, `k < N`)**: Any deterministic adaptive oracle
algorithm using `S` bits of advice on `π ∈ Equiv.Perm (Fin N)` and at most `Q` queries per
`k`-tuple to invert `π` on every `k`-tuple of distinct elements satisfies, for every multiple
`m = r * k` with `1 ≤ r` and `m ≤ N`:
`S + 1 ≥ log₂(m!) - m * (1 + ⌈log₂ k⌉) - (Q * m * (m - k)) / (k * (N - k)) * (1 + ⌈log₂ m⌉)`. -/
theorem oracle_batch_inversion_finite_lower_bound {N k r S Q : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) (hr : 1 ≤ r) (hm : r * k ≤ N)
    (advice : Equiv.Perm (Fin N) → BitString S)
    (alg : BitString S → (Fin k ↪ Fin N) → QueryTree (Fin N) (Fin N) (Fin k → Fin N) Q)
    (halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j)) :
    Real.logb 2 ((r * k).factorial : ℝ) - ((r * k : ℕ) : ℝ) * (1 + (Nat.clog 2 k : ℝ)) -
      ((Q * (r * k) * (r * k - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ) *
        (1 + (Nat.clog 2 (r * k) : ℝ)) ≤
      (S : ℝ) + 1 := by
  classical
  set m := r * k
  set cY : ℝ := (Fintype.card (Fin m ↪ Fin N) : ℝ)
  set C₀ : ℝ := (S : ℝ) + (Real.logb 2 (N.factorial : ℝ) - Real.logb 2 (m.factorial : ℝ) + 1) +
    (m : ℝ) * (1 + (Nat.clog 2 k : ℝ))
  set D : ℝ := ((Q * m * (m - k) : ℕ) : ℝ) / ((k * (N - k) : ℕ) : ℝ)
  set U : ℝ := C₀ + D * (1 + (Nat.clog 2 m : ℝ))
  have : Nonempty (Fin m ↪ Fin N) := ⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩⟩
  have hY_pos : (0 : ℝ) < cY := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let qSum (π : Equiv.Perm (Fin N)) (Y : Fin m ↪ Fin N) : ℝ :=
    ((∑ i : Fin r, ((alg (advice π) (batchEmbed Y i)).queries π ∩
      otherPreimage Y π i).card : ℕ) : ℝ)
  have hpi_upper (π : Equiv.Perm (Fin N)) :
      ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) ≤ cY * U := by
    have hcase2 : ∑ Y : Fin m ↪ Fin N, qSum π Y ≤ cY * D := by
      have hreal : ((N - k : ℕ) : ℝ) * ∑ Y : Fin m ↪ Fin N, qSum π Y ≤
          (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) * cY := by
        simpa only [qSum, Nat.cast_mul, Nat.cast_sum, mul_assoc, cY] using
          (Nat.cast_le (α := ℝ)).mpr
          (show (N - k) * ∑ Y : Fin m ↪ Fin N, ∑ i : Fin r,
              ((alg (advice π) (batchEmbed Y i)).queries π ∩ otherPreimage Y π i).card ≤
            r * (Q * (m - k) * Fintype.card (Fin m ↪ Fin N)) by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact (Finset.sum_le_sum fun i _ => sum_otherPreimage_mul_le advice alg π i).trans_eq
              (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]))
      rw [show D = (r : ℝ) * (Q : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) by
        dsimp only [D, m]
        push_cast
        field_simp [hk_pos.ne', hNk_pos.ne'], ← mul_div_assoc, le_div_iff₀ hNk_pos]
      linarith
    calc ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ)
        ≤ ∑ Y : Fin m ↪ Fin N, (C₀ + qSum π Y * (1 + (Nat.clog 2 m : ℝ))) :=
          Finset.sum_le_sum fun Y _ => by
            simp only [encodePerm, List.length_append, List.length_ofFn, Nat.cast_add]
            have := length_encodeFintype_extMap_le Y hm π
            have : ((encodeBatches advice alg Y π r le_rfl (initKnown Y π)).bits.length : ℝ) ≤
                (m : ℝ) * (1 + (Nat.clog 2 k : ℝ)) + qSum π Y * (1 + (Nat.clog 2 m : ℝ)) := by
              dsimp only [qSum, m]
              exact_mod_cast encodeBatches_length_le advice alg Y π r le_rfl (initKnown Y π)
            linarith
      _ = cY * C₀ + (∑ Y : Fin m ↪ Fin N, qSum π Y) * (1 + (Nat.clog 2 m : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_mul]
      _ ≤ cY * C₀ + (cY * D) * (1 + (Nat.clog 2 m : ℝ)) := by gcongr
      _ = cY * U := by ring
  linarith [le_of_mul_le_mul_left (show cY * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) ≤
    cY * (N.factorial : ℝ) * U by
      calc cY * (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ)
          = ∑ _Y : Fin m ↪ Fin N, (N.factorial : ℝ) * Real.logb 2 (N.factorial : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ π : Equiv.Perm (Fin N),
              ∑ Y : Fin m ↪ Fin N, ((encodePerm advice alg Y π).length : ℝ) := by
              rw [Finset.sum_comm]
              exact Finset.sum_le_sum fun Y _ => sum_encodePerm_length_ge_kraft advice alg halg Y
        _ ≤ cY * (N.factorial : ℝ) * U :=
              (Finset.sum_le_sum fun π _ => hpi_upper π).trans_eq (by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                  nsmul_eq_mul]
                ring)) (mul_pos hY_pos hN_pos)]

end Cslib.Circuits.Boolean.Iteration
