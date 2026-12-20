/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.List

/-!
# The block pumping lemma

Yu's chapter of the Handbook of Formal Languages states the **block pumping lemma** of
Ehrenfeucht, Parikh and Rozenberg without proof [Yu1997, §4.1, Lemma 4.4]. Over a finite alphabet,
a language `L` is regular if and only if there is a constant `k > 0` such that, for every
context `u _ v` and every division of a word `w` into `k` blocks `w₁, …, w_k`, some run of blocks
`y = w_{m+1} ⋯ w_n` with `1 ≤ m < n ≤ k` can be pumped: writing `w = x y z`, for all `i ≥ 0`,
`u w v ∈ L ↔ u x yⁱ z v ∈ L`. Yu adds that the case `i = 0` alone, a cancellation property,
already implies regularity.

## Main results

- `Cslib.ForMathlib.Language.HasBlockPumping L k`,
  `Cslib.ForMathlib.Language.HasBlockCancellation L k`: the two properties.
- `Cslib.ForMathlib.Language.IsRegular.hasBlockPumping`: every regular language has the block
  pumping property, over any alphabet. The constant is the number of states of a DFA plus one.
- `Cslib.ForMathlib.Language.HasBlockCancellation.isRegular`: over a finite alphabet, the block
  cancellation property implies regularity.
- `Cslib.ForMathlib.Language.isRegular_iff_hasBlockPumping`,
  `Cslib.ForMathlib.Language.isRegular_iff_hasBlockCancellation`: Lemma 4.4 and its cancellation
  form.

## Implementation notes

For sufficiency, a language with the cancellation property for `k` is determined by its words of
length less than `N = C(2k, k)`. For a longer word `w`, colour each pair `i < j < N` of
positions by whether the word `w` with the factor between positions `i` and `j` deleted lies in
`L`. The Erdős–Szekeres bound
`Cslib.ForMathlib.SimpleGraph.exists_isNClique_or_isNIndepSet_of_choose_le` gives
`k + 1` positions in which all pairs have the same colour. These positions cut `w` into `k` blocks,
and the cancellation property then decides `w ∈ L` from the common colour, which only depends on
shorter words. Each left quotient of `L` also has the property, so there are only finitely many
left quotients, one for each subset of the words of length less than `N`.
-/

@[expose] public section

namespace Cslib.ForMathlib.Language

open _root_.Language (mem_leftQuotient isRegular_iff_finite_range_leftQuotient)
open Cslib.ForMathlib.SimpleGraph (exists_isNClique_or_isNIndepSet_of_choose_le)

variable {α : Type*} {L L' : Language α} {k : ℕ}

/-- The **block pumping property** with constant `k` [Yu1997, §4.1, Lemma 4.4]: for every
context `u _ v` and every division of a word into `k` blocks `w₁, …, w_k`, some run of blocks
`y = w_{m+1} ⋯ w_n` with `1 ≤ m < n ≤ k` can be repeated any number of times `i ≥ 0` without
changing membership in `L`. -/
def HasBlockPumping (L : Language α) (k : ℕ) : Prop :=
  ∀ (u v : List α) (ws : List (List α)), ws.length = k →
    ∃ m n, 1 ≤ m ∧ m < n ∧ n ≤ k ∧ ∀ i : ℕ,
      (u ++ ws.flatten ++ v ∈ L ↔
        u ++ (ws.take m).flatten ++ (List.replicate i ((ws.take n).drop m).flatten).flatten ++
          (ws.drop n).flatten ++ v ∈ L)

/-- The **block cancellation property** with constant `k` [Yu1997, §4.1, remark after
Example 4.5]: the case `i = 0` of `HasBlockPumping`, where the run of blocks `w_{m+1} ⋯ w_n` is
deleted. -/
def HasBlockCancellation (L : Language α) (k : ℕ) : Prop :=
  ∀ (u v : List α) (ws : List (List α)), ws.length = k →
    ∃ m n, 1 ≤ m ∧ m < n ∧ n ≤ k ∧
      (u ++ ws.flatten ++ v ∈ L ↔ u ++ (ws.take m).flatten ++ (ws.drop n).flatten ++ v ∈ L)

theorem HasBlockPumping.hasBlockCancellation (h : HasBlockPumping L k) :
    HasBlockCancellation L k := by
  intro u v ws hws
  obtain ⟨m, n, h1, h2, h3, h4⟩ := h u v ws hws
  exact ⟨m, n, h1, h2, h3, by simpa using h4 0⟩

/-- **Block pumping is necessary** [Yu1997, §4.1, Lemma 4.4, "only if"]: every regular language
has the block pumping property, over any alphabet. -/
theorem IsRegular.hasBlockPumping (h : L.IsRegular) : ∃ k, 0 < k ∧ HasBlockPumping L k := by
  obtain ⟨σ, _, M, rfl⟩ := h
  refine ⟨Fintype.card σ + 1, by omega, fun u v ws hws => ?_⟩
  let state (j : ℕ) : σ := M.evalFrom (M.eval u) (ws.take j).flatten
  obtain ⟨m, n, hmn, hn, hm, he⟩ :
      ∃ m n, m < n ∧ n ≤ Fintype.card σ + 1 ∧ 1 ≤ m ∧ state m = state n := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (Fintype.card σ + 1) => state (j + 1)) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact ⟨a + 1, b + 1, by omega, by omega, by omega, he⟩
    · exact ⟨b + 1, a + 1, by omega, by omega, by omega, he.symm⟩
  refine ⟨m, n, hm, hmn, hn, fun i => ?_⟩
  set y := ((ws.take n).drop m).flatten
  have hy : M.evalFrom (state m) y = state m := by
    have hsplit : (ws.take n).flatten = (ws.take m).flatten ++ y := by
      rw [← List.flatten_append]
      conv_lhs => rw [← List.take_append_drop m (ws.take n)]
      rw [List.take_take, min_eq_left hmn.le]
    have : state n = M.evalFrom (state m) y := by
      simp only [state, hsplit, DFA.evalFrom_of_append]
    rw [← this, he]
  have hyi : ∀ i, M.evalFrom (state m) (List.replicate i y).flatten = state m := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, List.flatten_cons, DFA.evalFrom_of_append, hy, ih]
  have hw : ws.flatten = (ws.take n).flatten ++ (ws.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have e1 : M.eval (u ++ ws.flatten ++ v) = M.evalFrom (state n) ((ws.drop n).flatten ++ v) := by
    simp only [state, DFA.eval, hw, List.append_assoc, DFA.evalFrom_of_append]
  have e2 : M.eval (u ++ (ws.take m).flatten ++ (List.replicate i y).flatten ++
      (ws.drop n).flatten ++ v) =
      M.evalFrom (M.evalFrom (state m) (List.replicate i y).flatten)
        ((ws.drop n).flatten ++ v) := by
    simp only [state, DFA.eval, List.append_assoc, DFA.evalFrom_of_append]
  rw [DFA.mem_accepts, DFA.mem_accepts, e1, e2, hyi, he]

theorem HasBlockCancellation.leftQuotient (h : HasBlockCancellation L k) (x : List α) :
    HasBlockCancellation (L.leftQuotient x) k := by
  intro u v ws hws
  obtain ⟨m, n, h1, h2, h3, h4⟩ := h (x ++ u) v ws hws
  exact ⟨m, n, h1, h2, h3, by simpa [mem_leftQuotient, List.append_assoc] using h4⟩

/-- The blocks of `w` between consecutive positions `p 0 ≤ p 1 ≤ ⋯ ≤ p k`. -/
private def blocks (w : List α) (p : ℕ → ℕ) (k : ℕ) : List (List α) :=
  (List.range k).map fun i => w.extract (p i) (p (i + 1))

private theorem flatten_take_blocks {w : List α} {p : ℕ → ℕ} (hp : Monotone p) {j : ℕ}
    (hj : j ≤ k) : ((blocks w p k).take j).flatten = w.extract (p 0) (p j) := by
  rw [blocks, ← List.map_take, List.take_range, min_eq_left hj]
  clear hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.extract_append_extract w (hp (Nat.zero_le j)) (hp (Nat.le_succ j))

private theorem flatten_blocks {w : List α} {p : ℕ → ℕ} (hp : Monotone p) :
    (blocks w p k).flatten = w.extract (p 0) (p k) := by
  conv_lhs => rw [← List.take_of_length_le (i := k) (l := blocks w p k) (by simp [blocks])]
  exact flatten_take_blocks hp le_rfl

private theorem flatten_drop_blocks {w : List α} {p : ℕ → ℕ} (hp : Monotone p) {n : ℕ}
    (hn : n ≤ k) : ((blocks w p k).drop n).flatten = w.extract (p n) (p k) := by
  have h := congrArg List.flatten (List.take_append_drop n (blocks w p k))
  rw [List.flatten_append, flatten_take_blocks hp hn, flatten_blocks hp,
    ← List.extract_append_extract w (hp (Nat.zero_le n)) (hp hn)] at h
  exact List.append_cancel_left h

/-- Two languages with the block cancellation property for `k` that agree on all words of length
less than `C(2k, k)` are equal. -/
theorem HasBlockCancellation.eq (hL : HasBlockCancellation L k) (hL' : HasBlockCancellation L' k)
    (h : ∀ w : List α, w.length < (k + k).choose k → (w ∈ L ↔ w ∈ L')) : L = L' := by
  set N := (k + k).choose k
  suffices ∀ ℓ (w : List α), w.length = ℓ → (w ∈ L ↔ w ∈ L') from
    Set.ext fun w => this _ w rfl
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  rintro w rfl
  by_cases hw : w.length < N
  · exact h w hw
  push Not at hw
  -- deleting the factor between positions `i < j` gives a shorter word
  have short : ∀ i j, i < j → j ≤ w.length →
      (w.take i ++ w.drop j ∈ L ↔ w.take i ++ w.drop j ∈ L') := fun i j hij hj =>
    ih _ (by simp; omega) _ rfl
  -- the cancellation step, given `k + 1` positions of the same colour `c`
  have main : ∀ (t : Finset ℕ) (c : Prop), t ⊆ Finset.range N → t.card = k + 1 →
      (∀ i ∈ t, ∀ j ∈ t, i < j → (w.take i ++ w.drop j ∈ L ↔ c)) → (w ∈ L ↔ w ∈ L') := by
    intro t c hts hcard hc
    set e := t.orderEmbOfFin hcard
    let p : ℕ → ℕ := fun j => e ⟨min j k, by omega⟩
    have hp : Monotone p := fun i j hij => e.monotone (Fin.mk_le_mk.mpr (by omega))
    have hpt : ∀ j, p j ∈ t := fun j => t.orderEmbOfFin_mem hcard _
    have hplt : ∀ i j, i < j → j ≤ k → p i < p j := fun i j hij hj =>
      e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hpk : ∀ j, p j ≤ w.length := fun j => by
      have := Finset.mem_range.mp (hts (hpt j)); omega
    -- the blocks cut out by the positions, inside the context `u _ v`
    have hlen : (blocks w p k).length = k := by simp [blocks]
    have hW : w.take (p 0) ++ (blocks w p k).flatten ++ w.drop (p k) = w := by
      rw [flatten_blocks hp, ← List.take_eq_take_append_extract w (hp (Nat.zero_le k)),
        List.take_append_drop]
    have hC : ∀ m n, m ≤ n → n ≤ k →
        w.take (p 0) ++ ((blocks w p k).take m).flatten ++ ((blocks w p k).drop n).flatten ++
          w.drop (p k) = w.take (p m) ++ w.drop (p n) := fun m n hmn hn => by
      rw [flatten_take_blocks hp (hmn.trans hn), flatten_drop_blocks hp hn,
        ← List.take_eq_take_append_extract w (hp (Nat.zero_le m)), List.append_assoc,
        ← List.drop_eq_extract_append_drop w (hp hn)]
    obtain ⟨m, n, -, hmn, hn, hmem⟩ := hL _ _ _ hlen
    obtain ⟨m', n', -, hmn', hn', hmem'⟩ := hL' _ _ _ hlen
    rw [hW, hC m n hmn.le hn] at hmem
    rw [hW, hC m' n' hmn'.le hn'] at hmem'
    rw [hmem, hmem', ← short _ _ (hplt _ _ hmn' hn') (hpk _), hc _ (hpt _) _ (hpt _)
      (hplt _ _ hmn hn), hc _ (hpt _) _ (hpt _) (hplt _ _ hmn' hn')]
  let G : SimpleGraph ℕ := SimpleGraph.fromRel fun i j => i < j ∧ w.take i ++ w.drop j ∈ L
  have hG : ∀ i j, i < j → (G.Adj i j ↔ w.take i ++ w.drop j ∈ L) := fun i j hij => by
    simp [G, SimpleGraph.fromRel_adj, hij, hij.ne, not_lt_of_gt hij]
  obtain ⟨t, hts, ht⟩ | ⟨t, hts, ht⟩ :=
    exists_isNClique_or_isNIndepSet_of_choose_le G k k (Finset.range N) (by simp [N])
  · exact main t True hts ht.card_eq fun i hi j hj hij =>
      iff_true_intro ((hG i j hij).mp (ht.isClique hi hj hij.ne))
  · exact main t False hts ht.card_eq fun i hi j hj hij =>
      iff_false_intro fun hmem => ht.isIndepSet hi hj hij.ne ((hG i j hij).mpr hmem)

/-- **Block cancellation is sufficient** [Yu1997, §4.1, Lemma 4.4, "if", with the remark after
Example 4.5]: over a finite alphabet, a language with the block cancellation property is regular.
-/
theorem HasBlockCancellation.isRegular [Finite α] (h : HasBlockCancellation L k) :
    L.IsRegular := by
  set S := {w : List α | w.length < (k + k).choose k}
  refine isRegular_iff_finite_range_leftQuotient.mpr
    (Set.Finite.of_finite_image (f := fun K : Language α => {w | w ∈ S ∧ w ∈ K})
      ((Set.Finite.powerset (List.finite_length_lt α ((k + k).choose k))).subset ?_) ?_)
  · rintro _ ⟨K, -, rfl⟩ w hw
    exact hw.1
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    refine (h.leftQuotient x).eq (h.leftQuotient y) fun w hw => ?_
    have := Set.ext_iff.mp hxy w
    exact ⟨fun hx => (this.mp ⟨hw, hx⟩).2, fun hy => (this.mpr ⟨hw, hy⟩).2⟩

/-- **Block pumping lemma** [Yu1997, §4.1, Lemma 4.4]: over a finite alphabet, a language is
regular if and only if it has the block pumping property for some constant `k > 0`. -/
theorem isRegular_iff_hasBlockPumping [Finite α] :
    L.IsRegular ↔ ∃ k, 0 < k ∧ HasBlockPumping L k :=
  ⟨IsRegular.hasBlockPumping, fun ⟨_, _, h⟩ => h.hasBlockCancellation.isRegular⟩

/-- **Block cancellation lemma** [Yu1997, §4.1, remark after Example 4.5]: over a finite alphabet,
a language is regular if and only if it has the block cancellation property for some `k > 0`. -/
theorem isRegular_iff_hasBlockCancellation [Finite α] :
    L.IsRegular ↔ ∃ k, 0 < k ∧ HasBlockCancellation L k :=
  ⟨fun h => (IsRegular.hasBlockPumping h).imp fun _ ⟨hk, h⟩ => ⟨hk, h.hasBlockCancellation⟩,
    fun ⟨_, _, h⟩ => h.isRegular⟩

end Cslib.ForMathlib.Language

end
