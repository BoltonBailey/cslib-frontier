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
  | zero => exact .inl ⟨rfl, fun _ hz => (Nat.not_lt_zero _ hz).elim⟩
  | succ k ih =>
    by_cases h : m (L.useBase + 2 * k) = wire
    · exact .inr ⟨k, by omega, h, by simp [upstream, h], fun _ hl h' => by omega⟩
    · rcases ih with ⟨he, hnone⟩ | ⟨z, hz, hmatch, he, hlast⟩
      · left
        refine ⟨by simpa [upstream, h] using he, fun l hl => ?_⟩
        obtain hh | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl)
        · exact hnone l hh
        · exact h
      · right
        refine ⟨z, by omega, hmatch, by simpa [upstream, h] using he, fun l hl hl' => ?_⟩
        obtain hx | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl')
        · exact hlast l hl hx
        · exact h

/-- The upstream endpoint is always the output port of an in-range vertex. -/
theorem upstream_bound (L : Layout) (m : ℕ → ℕ) (wire k : ℕ)
    (hw : wire < L.wireCount) (hk : k ≤ L.count) :
    upstream L m wire k < 3 * (L.wireCount + L.count) ∧ upstream L m wire k % 3 = 2 := by
  rcases upstream_last L m wire k with ⟨he, _⟩ | ⟨z, hz, _, he, _⟩
  · rw [he]
    omega
  · rw [he]
    omega

private theorem upstream_pair_ne (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i k : Fin L.count) (hk : i.val < k.val) :
    upstream L m (m (L.useBase + 2 * i.val)) i.val ≠
      upstream L m (m (L.useBase + 2 * k.val)) k.val := by
  let wi := m (L.useBase + 2 * i.val)
  let wk := m (L.useBase + 2 * k.val)
  have hwi := h.wire i.val i.isLt
  have hwk := h.wire k.val k.isLt
  change upstream L m wi i.val ≠ upstream L m wk k.val
  change wi < L.wireCount at hwi
  change wk < L.wireCount at hwk
  intro he
  rcases upstream_last L m wi i.val with ⟨h₁, hn₁⟩ | ⟨j, hj, hm₁, h₁, hn₁⟩ <;>
    rcases upstream_last L m wk k.val with ⟨h₂, hn₂⟩ | ⟨j', hj', hm₂, h₂, hn₂⟩ <;>
    rw [h₁, h₂] at he
  · exact hn₂ i.val hk (by change wi = wk; omega)
  · omega
  · omega
  · have hje : j = j' := by omega
    subst j'
    have hw : wi = wk := hm₁.symm.trans hm₂
    exact hn₂ i.val hj hk hw

private theorem pairWord_bound (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i : Fin L.count) (j : Fin 4) : pairWords L m i.val j < 3 * (L.wireCount + L.count) := by
  have hi := i.isLt
  have hu := (upstream_bound L m _ i.val (h.wire i.val hi) hi.le).1
  have ho := h.owner i.val hi
  fin_cases j
  · exact hu
  · change 3 * (L.wireCount + i.val) < _
    omega
  · change 3 * (L.wireCount + i.val) + 1 < _
    omega
  · change m (L.useBase + 2 * i.val + 1) < _
    omega

private theorem pairWord_injective (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) :
    Function.Injective (fun p : Fin L.count × Fin 4 => pairWords L m p.1.val p.2) := by
  rintro ⟨i, a⟩ ⟨k, b⟩ he
  dsimp only at he
  let u (j : Fin L.count) := upstream L m (m (L.useBase + 2 * j.val)) j.val
  let f (j : Fin L.count) := 3 * (L.wireCount + j.val)
  let d (j : Fin L.count) := f j + 1
  let o (j : Fin L.count) := m (L.useBase + 2 * j.val + 1)
  have ui : u i % 3 = 2 := (upstream_bound L m _ i.val (h.wire i.val i.isLt) i.isLt.le).2
  have uk : u k % 3 = 2 := (upstream_bound L m _ k.val (h.wire k.val k.isLt) k.isLt.le).2
  have oi : o i < 3 * L.wireCount := h.owner i.val i.isLt
  have ok : o k < 3 * L.wireCount := h.owner k.val k.isLt
  have omi : o i % 3 < 2 := h.inputPort i.val i.isLt
  have omk : o k % 3 < 2 := h.inputPort k.val k.isLt
  have fi : f i = 3 * (L.wireCount + i.val) := rfl
  have fk : f k = 3 * (L.wireCount + k.val) := rfl
  have di : d i = f i + 1 := rfl
  have dk : d k = f k + 1 := rfl
  have coord (j : Fin L.count) (s : Fin 4) :
      pairWords L m j.val s = if s.val = 0 then u j else if s.val = 1 then f j
        else if s.val = 2 then d j else o j := by
    fin_cases s <;> rfl
  rw [coord, coord] at he
  fin_cases a <;> fin_cases b <;> norm_num at he
  all_goals first
    | have hval : i.val = k.val := by omega
      exact Prod.ext (Fin.ext hval) rfl
    | exfalso
      omega
    | exact Prod.ext (h.distinct he) rfl
    | have hk' : i.val = k.val := by
        by_contra hh
        obtain hlt | hgt := lt_or_gt_of_ne hh
        · exact upstream_pair_ne L m h i k hlt he
        · exact upstream_pair_ne L m h k i hgt he.symm
      exact Prod.ext (Fin.ext hk') rfl

/-- Every strand endpoint written by the fixed sweep occupies a different raw graph port. -/
def matchedPorts (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) :
    (Fin L.count × Fin 4) ↪ Fin (3 * (L.wireCount + L.count)) where
  toFun p := ⟨pairWords L m p.1.val p.2, pairWord_bound L m h p.1 p.2⟩
  inj' _ _ he := pairWord_injective L m h (congrArg Fin.val he)

/-- The matching uses the raw endpoints written by the pair sweep in their original order. -/
theorem matchedPorts_val (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (i : Fin L.count) (j : Fin 4) :
    (matchedPorts L m h (i, j)).val = pairWords L m i.val j := by rfl

open Jobs PackedAddress Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Decode a raw incidence number into its vertex index and port. -/
def rawCoordinates (count : ℕ) : Fin (3 * count) ≃ Fin count × Fin 3 :=
  (finCongr (Nat.mul_comm 3 count)).trans finProdFinEquiv.symm

/-- The raw port number is the vertex index times three plus the local port. -/
theorem rawCoordinates_val (count : ℕ) (a : Fin (3 * count)) :
    3 * (rawCoordinates count a).1.val + (rawCoordinates count a).2.val = a.val := by
  have h : finProdFinEquiv (rawCoordinates count a) = (finCongr (Nat.mul_comm 3 count)) a :=
    Equiv.apply_symm_apply finProdFinEquiv ((finCongr (Nat.mul_comm 3 count)) a)
  have hv := congrArg Fin.val h
  change (finProdFinEquiv (rawCoordinates count a)).val = a.val at hv
  rw [finProdFinEquiv_apply_val, Nat.add_comm] at hv
  exact hv

open scoped Nat in
/-- Lower all distinct strand endpoints to their actual packed checker processor positions. -/
@[expose] def matchedPackedPorts (L : Layout) (m : ℕ → ℕ) (h : ConsumerTable L m) (program : Desc)
    (n : ℕ) (hn : 24 ≤ n) (hfit : 2 * ((delimit (eDesc program)).length + 1) ≤ n) :
    (Fin L.count × Fin 4) ↪ Fin ((L.wireCount + L.count) ⌈/⌉ (n / 24)) × Fin n :=
  (matchedPorts L m h).trans ((rawCoordinates (L.wireCount + L.count)).toEmbedding.trans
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
  have ha : result.mem (L.pairBase + 4 * i.val + j.val) = a.val :=
    (ho i j).trans (matchedPorts_val L m h i j).symm
  have hb : 3 * (L.wireCount + L.count) ≤ L.endBound := le_max_right ..
  dsimp only
  rw [ha]
  refine ⟨hw.of_le ?_, ?_⟩
  · have := a.isLt
    omega
  · let v := rawCoordinates (L.wireCount + L.count) a
    have hv : 3 * v.1.val + v.2.val = a.val := rawCoordinates_val _ a
    have hm := endpoint_eq_packedIncidenceSlot program n _ hn hfit v.1 v.2
    rw [hv] at hm
    exact hm

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
