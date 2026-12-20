/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepInit
public import CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import Mathlib.Tactic.FinCases

/-!
# The generated graph pairs form a matching in packed processor slots

A gate or designated output consumes each original operand slot at most once.
The upstream endpoint is either a raw wire's output or its most recent fan-out
junction. This ordering ensures that all four endpoints emitted for each consumer
are distinct from all other occupied ports, both before and after packing.

## Main results

* `matchedPackedPorts`: an injection into the checked physical processor positions.
* `initializedCode_matching_terminal`: the complete native raw sweep writes endpoints that lower
  to exactly those physical slots.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

/-- The ordered circuit consumer table uses a valid wire for every use and assigns a distinct
gate argument or output slot in the original vertex region to every consumer. -/
structure ConsumerTable (L : Layout) (m : ℕ → ℕ) : Prop where
  /-- The source field is the ordinal of an original wire. -/
  wire : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount
  /-- A consuming slot belongs to an original gate or output vertex. -/
  owner : ∀ k < L.count, m (L.useBase + 2 * k + 1) < 3 * L.wireCount
  /-- Gate arguments and the designated outputs use ports zero or one. -/
  inputPort : ∀ k < L.count, m (L.useBase + 2 * k + 1) % 3 < 2
  /-- Each argument or designated output slot occurs once in the source descriptions. -/
  distinct : Function.Injective (fun k : Fin L.count => m (L.useBase + 2 * k.val + 1))

/-- Upstream is the original wire output until its first use, then the output of its
most recent fan-out junction. -/
theorem upstream_last (L : Layout) (m : ℕ → ℕ) (wire k : ℕ) :
    (upstream L m wire k = 3 * wire + 2 ∧ ∀ z < k, m (L.useBase + 2 * z) ≠ wire) ∨
      ∃ z < k, m (L.useBase + 2 * z) = wire ∧
        upstream L m wire k = 3 * (L.wireCount + z) + 2 ∧
        ∀ l, z < l → l < k → m (L.useBase + 2 * l) ≠ wire := by
  induction k with
  | zero => exact .inl ⟨rfl, by omega⟩
  | succ k ih =>
    by_cases h : m (L.useBase + 2 * k) = wire
    · exact .inr ⟨k, by omega, h, by grind, by omega⟩
    · rcases ih with ⟨he, hnone⟩ | ⟨z, hz, hmatch, he, hlast⟩
      · exact .inl ⟨by grind, fun l hl => by grind⟩
      · exact .inr ⟨z, by omega, hmatch, by grind, fun l hl hl' => by grind⟩

/-- Any upstream endpoint at prefix `k` lies within the first `wireCount + k` vertices. -/
theorem upstream_lt (L : Layout) (m : ℕ → ℕ) (wire k : ℕ) (hw : wire < L.wireCount) :
    upstream L m wire k < 3 * (L.wireCount + k) := by
  induction k with
  | zero => grind
  | succ k ih => grind

scoped grind_pattern upstream_lt => upstream L m wire k

/-- Every upstream endpoint is the third port (`% 3 = 2`) of its vertex. -/
theorem upstream_mod_three (L : Layout) (m : ℕ → ℕ) (wire k : ℕ) :
    upstream L m wire k % 3 = 2 := by
  induction k with
  | zero => grind
  | succ k ih => grind

scoped grind_pattern upstream_mod_three => upstream L m wire k

/-- The upstream endpoint is always the output port of an in-range vertex. -/
theorem upstream_bound (L : Layout) (m : ℕ → ℕ) (wire k : ℕ)
    (hw : wire < L.wireCount) (hk : k ≤ L.count) :
    upstream L m wire k < 3 * (L.wireCount + L.count) ∧ upstream L m wire k % 3 = 2 :=
  ⟨by grind, by grind⟩

private theorem upstream_pair_ne (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i k : Fin L.count) (hk : i.val < k.val) :
    upstream L m (m (L.useBase + 2 * i.val)) i.val ≠
      upstream L m (m (L.useBase + 2 * k.val)) k.val := by
  have hwi := h.wire i.val i.isLt
  have hwk := h.wire k.val k.isLt
  intro he
  rcases upstream_last L m (m (L.useBase + 2 * i.val)) i.val with
      ⟨h₁, _⟩ | ⟨j, hj, hm₁, h₁, _⟩ <;>
    rcases upstream_last L m (m (L.useBase + 2 * k.val)) k.val with
      ⟨h₂, hn₂⟩ | ⟨j', hj', hm₂, h₂, hn₂⟩
  · exact hn₂ i.val hk (by omega)
  · omega
  · omega
  · have hje : j = j' := by omega
    subst j'
    exact hn₂ i.val hj hk (hm₁.symm.trans hm₂)

private theorem pairWord_bound (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i : Fin L.count) (j : Fin 4) : pairWords L m i.val j < 3 * (L.wireCount + L.count) := by
  have := h.wire i.val i.isLt
  have := h.owner i.val i.isLt
  fin_cases j <;> grind

private theorem pairWord_injective (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) :
    Function.Injective (fun p : Fin L.count × Fin 4 => pairWords L m p.1.val p.2) := by
  rintro ⟨i, a⟩ ⟨k, b⟩ he
  dsimp only at he
  have := h.owner i.val i.isLt
  have := h.owner k.val k.isLt
  have := h.inputPort i.val i.isLt
  have := h.inputPort k.val k.isLt
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      pairWords_zero, pairWords_one, pairWords_two, pairWords_three] at he
  all_goals first
    | exact Prod.ext (Fin.ext (by grind)) rfl
    | grind
    | exact Prod.ext (h.distinct he) rfl
    | exact Prod.ext (Fin.ext (by
        by_contra hh
        obtain hlt | hgt := lt_or_gt_of_ne hh
        · exact upstream_pair_ne L m h i k hlt he
        · exact upstream_pair_ne L m h k i hgt he.symm)) rfl

/-- Every strand endpoint written by the fixed sweep occupies a different raw graph port. -/
def matchedPorts (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) :
    (Fin L.count × Fin 4) ↪ Fin (3 * (L.wireCount + L.count)) where
  toFun p := ⟨pairWords L m p.1.val p.2, pairWord_bound L m h p.1 p.2⟩
  inj' _ _ he := pairWord_injective L m h (congrArg Fin.val he)

/-- The matching uses the raw endpoints written by the pair sweep in their original order. -/
@[simp, scoped grind =]
theorem matchedPorts_val (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i : Fin L.count) (j : Fin 4) :
    (matchedPorts L m h (i, j)).val = pairWords L m i.val j := by rfl

open Jobs PackedAddress Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Split an index into its block and offset, with `arity` entries per block. -/
def rawCoordinates (arity count : ℕ) : Fin (arity * count) ≃ Fin count × Fin arity :=
  (finCongr (Nat.mul_comm arity count)).trans finProdFinEquiv.symm

/-- The block and offset recover the original index. -/
theorem rawCoordinates_val (arity count : ℕ) (a : Fin (arity * count)) :
    arity * (rawCoordinates arity count a).1.val +
      (rawCoordinates arity count a).2.val = a.val := by
  have hv := congrArg Fin.val
    (Equiv.apply_symm_apply finProdFinEquiv ((finCongr (Nat.mul_comm arity count)) a))
  simpa only [rawCoordinates, Equiv.trans_apply, finProdFinEquiv_apply_val, Nat.add_comm,
    finCongr_apply, Fin.val_cast] using hv

scoped grind_pattern rawCoordinates_val => rawCoordinates arity count a

open scoped Nat in
/-- Lower all distinct strand endpoints to their actual packed checker processor positions. -/
@[expose] def matchedPackedPorts (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) (program : Desc)
    (n : ℕ) (hn : 24 ≤ n) (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    (Fin L.count × Fin 4) ↪ Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24)) × Fin n :=
  (matchedPorts L m h).trans ((rawCoordinates 3 (L.wireCount + L.count)).toEmbedding.trans
    (packedIncidenceSlot program n (L.wireCount + L.count) hn hfit))

/-- Applying the native address computation to each emitted raw endpoint gives exactly the
distinct physical slots of the ordered graph's packed checkers. -/
theorem initializedCode_matching_terminal (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hs : L.Separated)
    (hw : Fits w (L.endBound + 2)) (h : ConsumerTable L m) (program : Desc)
    (n : ℕ) (hn : 24 ≤ n) (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    ∃ result : Data 16, Exec w initializedCode (initializedData L m) result
      (6 * L.wireCount + 21 * L.count + 4) ∧
      (∀ a < L.tableBase, result.mem a = m a) ∧
      TerminalTable L m result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let a := result.mem (L.pairBase + 4 * i.val + j.val)
        let p := matchedPackedPorts L m h program n hn hfit (i, j)
        Fits w a ∧ endpoint n (delimit (eDesc program)).length a = (p.1.val, p.2.val) := by
  obtain ⟨result, hx, hframe, ht, ho⟩ := initializedCode_pairs_terminal w L m hs hw h.wire
  refine ⟨result, hx, hframe, ht, fun i j => ?_⟩
  let a := matchedPorts L m h (i, j)
  have ha : result.mem (L.pairBase + 4 * i.val + j.val) = a.val := ho i j
  dsimp only
  rw [ha]
  refine ⟨hw.of_le (by grind), ?_⟩
  let v := rawCoordinates 3 (L.wireCount + L.count) a
  have hm := endpoint_eq_packedIncidenceSlot program n _ hn hfit v.1 v.2
  rwa [rawCoordinates_val] at hm

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
