/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.RealProtocol
import CslibFrontier.Foundations.Data.Finset.OrderedHalves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simulating comparisons by halving public rows

One split costs two bits. If one half holds too few private rows, Alice keeps its
complement and retries the comparison. Otherwise Bob chooses the half where the
comparison has a fixed answer on at least half of his current columns. Only the
second case consumes a comparison or discards any columns.
This original argument separates the protocol construction from the later choice
of suitable sets of private representatives.

## Main results

* `exists_split_of_bounds` simulates the real protocol on a rectangle. It allows
  the retry threshold and the growth rates of the exceptional list to vary.
  The public lists of possible row sets and exceptional sets are fixed before
  either private input is chosen.
* `exists_comparison_split` gives a bit protocol and a list of exceptional row sets.
  The list is fixed before the private rows and the column are chosen.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {X Y Z : Type*} [DecidableEq X]

private def sufficient (ε : ℝ) (S U : Finset X) (j c : ℕ) (L : Finset (Finset X)) : Prop :=
  ∀ T ∈ L,
    ((S ∩ T).card : ℝ) < (1 - ε) ^ j * ε ^ c * (S ∩ U).card

private def realizes (ε : ℝ) (S U : Finset X) (j c : ℕ) (H : Finset (Finset X))
    (p : RealProtocol X Y Z) (V : Finset Y) (z : Z) : Prop :=
  ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
    W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
    (1 - ε) ^ j * ε ^ c * (S ∩ U).card ≤ ((S ∩ T).card : ℝ) ∧
    ∀ x ∈ T, ∀ y ∈ W, p.run x y = z

private def simulates (ε : ℝ) (U : Finset X) (j c : ℕ) (L H : Finset (Finset X))
    (p : RealProtocol X Y Z) (q : Protocol (Finset X) (Finset Y) Z) : Prop :=
  ∀ S, sufficient ε S U j c L → ∀ V, realizes ε S U j c H p V (q.run S V)

private theorem realizes_step {ε : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ 1 - ε)
    {S U A : Finset X} {j c c' d : ℕ}
    {L H L' H' : Finset (Finset X)} {p p' : RealProtocol X Y Z}
    {q : Protocol (Finset X) (Finset Y) Z} {V V' : Finset Y}
    (hS : sufficient ε S U (j + 1) c L) (h : simulates ε A j c' L' H' p' q)
    (hL : L' ⊆ L) (hH : H' ⊆ H) (hs : A ⊆ U) (ha : 2 * A.card = U.card)
    (hd : c' + d = c) (hv : V' ⊆ V) (hV : V.card ≤ V'.card * 2 ^ d)
    (hA : (1 - ε) ^ (1 - d) * ε ^ d * (S ∩ U).card ≤ ((S ∩ A).card : ℝ))
    (he : ∀ x ∈ A, ∀ y ∈ V', p.run x y = p'.run x y) :
    realizes ε S U (j + 1) c H p V (q.run S V') := by
  have hbound : (1 - ε) ^ (j + 1) * ε ^ c * (S ∩ U).card ≤
      (1 - ε) ^ j * ε ^ c' * (S ∩ A).card := by
    rw [← hd, pow_add ε, pow_succ]
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hle : 1 - ε ≤ (1 - ε) ^ (1 - d) := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hε' (sub_le_self _ hε) (Nat.sub_le 1 d)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
      (Nat.cast_nonneg _)).trans hA
  obtain ⟨T, ht, W, hT, hcard, hW, hw, hm, hrun⟩ :=
    h S (fun T hT => (hS T (hL hT)).trans_le hbound) V'
  refine ⟨T, hH ht, W, hT.trans hs, ?_, hW.trans hv, ?_, hbound.trans hm,
    fun x hx y hy => (he x (hT hx) y (hW hy)).trans (hrun x hx y hy)⟩
  · rw [← ha, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ hcard
  · rw [← hd, pow_add, ← Nat.mul_assoc]
    exact hV.trans (Nat.mul_le_mul_right _ hw)

private theorem card_union_four_le {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ B ∪ (C ∪ D)).card ≤ A.card + B.card + (C.card + D.card) :=
  (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))

-- Each split has two retry branches and two branches consuming a comparison.
-- Thus R^j B₀^c bounds the exception count when 2 B₀ + 2 ≤ R B₀.
private theorem exception_count {R B₀ : ℝ} (hR : 0 < R) (hB₀ : 1 ≤ B₀)
    (hcount : 2 * B₀ + 2 ≤ R * B₀) {A B C D : Finset (Finset X)} {j c : ℕ}
    (ha : (A.card : ℝ) ≤ R ^ j * B₀ ^ (c + 1))
    (hb : (B.card : ℝ) ≤ R ^ j * B₀ ^ (c + 1))
    (hc : (C.card : ℝ) ≤ R ^ j * B₀ ^ c)
    (hd : (D.card : ℝ) ≤ R ^ j * B₀ ^ c) :
    ((A ∪ B ∪ (C ∪ D)).card : ℝ) ≤ R ^ (j + 1) * B₀ ^ (c + 1) := by
  refine (Nat.cast_le.mpr (card_union_four_le A B C D)).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, pow_succ, pow_succ _ c]
  rw [pow_succ] at ha hb
  have hpos : 0 ≤ R ^ j * B₀ ^ c := by positivity
  linarith only [ha, hb, hc, hd, mul_le_mul_of_nonneg_left hcount hpos]

private noncomputable def splitProtocol (ε : ℝ) (U A B : Finset X) (a : X → ℝ) (b : Y → ℝ)
    (retryA retryB advanceA advanceB : Protocol (Finset X) (Finset Y) Z) :
    Protocol (Finset X) (Finset Y) Z :=
  let small (S V : Finset X) := ((S ∩ V).card : ℝ) < ε * (S ∩ U).card
  let left (y : Y) := ∀ x ∈ A, a x < b y
  .alice (fun S => decide (small S A ∨ small S B))
    (.bob (fun V => decide (V.card ≤ (V.filter left).card * 2))
      (advanceB.comap id (fun V => V.filter fun y => ¬ left y))
      (advanceA.comap id (fun V => V.filter left)))
    (.alice (fun S => decide (small S A)) retryA retryB)

private theorem run_split {ε : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ 1 - ε)
    {j c : ℕ} {U A B : Finset X}
    {a : X → ℝ} {b : Y → ℝ} {p₀ p₁ : RealProtocol X Y Z}
    {r₀ r₁ q₀ q₁ : Protocol (Finset X) (Finset Y) Z}
    {L₀ L₁ M₀ M₁ H₀ H₁ G₀ G₁ : Finset (Finset X)}
    (hab : A ∪ B = U) (hsum : ∀ S, (S ∩ A).card + (S ∩ B).card = (S ∩ U).card)
    (ha : 2 * A.card = U.card) (hb : 2 * B.card = U.card)
    (hord : ∀ x ∈ A, ∀ x' ∈ B, a x ≤ a x')
    (hr₀ : simulates ε A j (c + 1) L₀ H₀ (.query a b p₀ p₁) r₀)
    (hr₁ : simulates ε B j (c + 1) L₁ H₁ (.query a b p₀ p₁) r₁)
    (hq₀ : simulates ε A j c M₀ G₀ p₀ q₀) (hq₁ : simulates ε B j c M₁ G₁ p₁ q₁) :
    simulates ε U (j + 1) (c + 1) (L₀ ∪ L₁ ∪ (M₀ ∪ M₁)) (H₀ ∪ H₁ ∪ (G₀ ∪ G₁))
      (.query a b p₀ p₁) (splitProtocol ε U A B a b r₀ r₁ q₀ q₁) := by
  intro S hS V
  have hA : A ⊆ U := hab ▸ subset_union_left
  have hB : B ⊆ U := hab ▸ subset_union_right
  have heq : ((S ∩ A).card : ℝ) + (S ∩ B).card = (S ∩ U).card := by
    exact_mod_cast hsum S
  simp only [splitProtocol, Protocol.run_alice, Protocol.run_bob, Bool.cond_decide,
    Protocol.run_comap, id_eq]
  split
  · rename_i hsmall
    split
    · rename_i hs
      exact realizes_step hε hε' (d := 0) hS hr₁ (subset_union_right.trans subset_union_left)
        (subset_union_right.trans subset_union_left) hB hb rfl Subset.rfl (by simp)
        (by simp only [Nat.sub_zero, pow_one, pow_zero, mul_one]; linarith) (fun _ _ _ _ => rfl)
    · rename_i hs
      have ht := hsmall.resolve_left hs
      exact realizes_step hε hε' (d := 0) hS hr₀ (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_left) hA ha rfl Subset.rfl (by simp)
        (by simp only [Nat.sub_zero, pow_one, pow_zero, mul_one]; linarith) (fun _ _ _ _ => rfl)
  · rename_i hlarge
    obtain ⟨h₀, h₁⟩ := not_or.mp hlarge
    split
    · rename_i hlt
      refine realizes_step hε hε' (d := 1) hS hq₀ (subset_union_left.trans subset_union_right)
        (subset_union_left.trans subset_union_right) hA ha rfl (filter_subset _ _) hlt
        (by simpa using le_of_not_gt h₀) ?_
      intro x hx y hy
      rw [RealProtocol.run, ite_eq_left ((mem_filter.mp hy).2 x hx)]
    · rename_i hge
      refine realizes_step hε hε' (d := 1) hS hq₁ (subset_union_right.trans subset_union_right)
        (subset_union_right.trans subset_union_right) hB hb rfl (filter_subset _ _) ?_
        (by simpa using le_of_not_gt h₁) ?_
      · have hsumV := card_filter_add_card_filter_not (s := V) (fun y => ∀ x ∈ A, a x < b y)
        rw [pow_one]
        omega
      · intro x hx y hy
        have hn := (mem_filter.mp hy).2
        push Not at hn
        obtain ⟨w, hw, hw'⟩ := hn
        rw [RealProtocol.run, ite_eq_right (not_lt.mpr (hw'.trans (hord w hw x hx)))]

/-- For `j` halvings and `c` comparisons, the simulator retains at least a fraction
`(1-ε)^j ε^c` of the private rows in `U` and a fraction `2^(-c)` of the private columns.
The guarantee holds whenever every exceptional row set contains strictly less than
the required number of private rows. The two retry and two advance branches account
for the condition `2 * B₀ + 2 ≤ R * B₀` on the growth of the exceptional list. -/
theorem exists_split_of_bounds {ε R B₀ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hB₀ : 1 ≤ B₀) (hcount : 2 * B₀ + 2 ≤ R * B₀)
    (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L H : Finset (Finset X)) (q : Protocol (Finset X) (Finset Y) Z),
      (L.card : ℝ) ≤ R ^ j * B₀ ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ H.card ≤ 4 ^ j ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X,
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (1 - ε) ^ j * ε ^ c * (S ∩ U).card) →
        ∀ V : Finset Y, ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
          W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
          (1 - ε) ^ j * ε ^ c * (S ∩ U).card ≤ ((S ∩ T).card : ℝ) ∧
          ∀ x ∈ T, ∀ y ∈ W, p.run x y = q.run S V := by
  have hε' := sub_nonneg.mpr hε₁
  have hR : 0 < R := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hcount) (by positivity)
  induction j generalizing p c U with
  | zero =>
    obtain ⟨z⟩ : Nonempty Z :=
      RealProtocol.rec (motive := fun _ => Nonempty Z) (fun z => ⟨z⟩) (fun _ _ _ _ ih _ => ih) p
    refine ⟨{U}, ∅, .output z, ?_, by simp, by simp, by simp, ?_⟩
    · simpa using (one_le_pow₀ (n := c) hB₀)
    · intro S hs _
      refine ((hs U (mem_singleton_self _)).not_ge ?_).elim
      simpa only [pow_zero, one_mul] using
        (mul_le_of_le_one_left (Nat.cast_nonneg (S ∩ U).card) (pow_le_one₀ hε hε₁))
  | succ j ih =>
    cases p with
    | output z =>
      refine ⟨∅, {U}, .output z, ?_, by simp, ?_, by simp, fun S _ V =>
        ⟨U, mem_singleton_self _, V, Subset.rfl,
          Nat.le_mul_of_pos_right _ (by positivity), Subset.rfl,
          Nat.le_mul_of_pos_right _ (by positivity), ?_, fun _ _ _ _ => rfl⟩⟩
      · rw [card_empty, Nat.cast_zero]
        positivity
      · rw [card_singleton]
        exact Nat.pow_pos (by decide)
      · exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((mul_le_of_le_one_left
          (by positivity) (pow_le_one₀ hε' (sub_le_self _ hε))).trans (pow_le_one₀ hε hε₁))
    | query a b p₀ p₁ =>
      have hdep := hc
      rw [RealProtocol.depth] at hdep
      cases c with
      | zero => omega
      | succ c =>
        rw [pow_succ'] at hU
        obtain ⟨A, B, hab, hsum, ha, hb, hord⟩ :=
          ForMathlib.Finset.exists_ordered_halves U (dvd_trans (dvd_mul_right _ _) hU) a
        have hd {T : Finset X} (ht : 2 * T.card = U.card) : 2 ^ j ∣ T.card :=
          Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ht.symm ▸ hU)
        have hdA := hd ha
        have hdB := hd hb
        obtain ⟨L₀, H₀, r₀, hl₀, hl₀', hh₀, hr₀, hr₀'⟩ := ih _ hc A hdA
        obtain ⟨L₁, H₁, r₁, hl₁, hl₁', hh₁, hr₁, hr₁'⟩ := ih _ hc B hdB
        obtain ⟨M₀, G₀, q₀, hm₀, hm₀', hg₀, hq₀, hq₀'⟩ := ih p₀ (c := c) (by omega) A hdA
        obtain ⟨M₁, G₁, q₁, hm₁, hm₁', hg₁, hq₁, hq₁'⟩ := ih p₁ (c := c) (by omega) B hdB
        refine ⟨L₀ ∪ L₁ ∪ (M₀ ∪ M₁), H₀ ∪ H₁ ∪ (G₀ ∪ G₁),
          splitProtocol ε U A B a b r₀ r₁ q₀ q₁,
          exception_count hR hB₀ hcount hl₀ hl₁ hm₀ hm₁, ?_, ?_, ?_,
          run_split hε hε' hab hsum ha hb hord hr₀' hr₁' hq₀' hq₁'⟩
        · intro T hT
          rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          simp only [mem_union] at hT
          rcases hT with (h | h) | (h | h) <;>
            first | rw [hl₀' T h, ha] | rw [hl₁' T h, hb] | rw [hm₀' T h, ha] | rw [hm₁' T h, hb]
        · rw [pow_succ]
          exact (card_union_four_le _ _ _ _).trans (by omega)
        · simp only [splitProtocol, Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_comap]
          omega

/-- For a real protocol of depth at most `c`, `j` halvings suffice on every private
set `S` whose intersections with the listed exceptional sets are small. The bit protocol
simulates the output uniformly over a public row set `T` of relative size at least
`2^(-j)` meeting `S`. This works for every column with the same list. -/
theorem exists_comparison_split (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L : Finset (Finset X)) (q : Protocol (Finset X) Y Z),
      (L.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, S ⊆ U → 0 < S.card →
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c * S.card) →
        ∀ y, ∃ T : Finset X, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧ 0 < (S ∩ T).card ∧
          ∀ x ∈ T, p.run x y = q.run S y := by
  obtain ⟨L, H, q, hL, hT, _, hq, h⟩ :=
    exists_split_of_bounds (ε := 1 / 32) (R := 9 / 4) (B₀ := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) p hc U hU
  rw [show (1 - 1 / 32 : ℝ) = 31 / 32 by norm_num] at h
  refine ⟨L, q.comap id (fun y => {y}), hL, hT, by simpa using hq, ?_⟩
  intro S hs hp he y
  specialize h S
  rw [inter_eq_left.mpr hs] at h
  obtain ⟨T, _, W, ht, hcard, hw, hsize, hm, hrun⟩ := h he {y}
  have hwpos : 0 < W.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul, card_singleton] at hsize
    omega
  obtain ⟨w, hw'⟩ := card_pos.mp hwpos
  have hy : w = y := mem_singleton.mp (hw hw')
  subst w
  refine ⟨T, ht, hcard, ?_, fun x hx => ?_⟩
  · exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  · simpa using hrun x hx y hw'

end Cslib.Communication.Lifting
