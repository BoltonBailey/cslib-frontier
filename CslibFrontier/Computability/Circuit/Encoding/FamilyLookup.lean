/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.ArgumentSlots
import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap

/-!
# Looking up entries of a shared-input circuit family

The blocks of `Circuit.appendCodes` may have different numbers of gates, outputs and
argument positions. A prefix sum locates a requested entry within a block. A second
prefix sum, counting only gates, determines the relocation of that entry.

This generalizes the gate lookup and uniform-output lookup used in the logspace
circuit encoding of Samuel Schlesinger.

## Main definitions

* `Circuit.IsCodePrefix` specifies the prefix sums of a selected list of entries.

## Main results

* `Circuit.getElem?_appendCodes_fst` and `Circuit.getElem?_appendCodes_snd` describe gates
  and outputs, including out-of-range positions.
* `Circuit.appendCodes_output_iff` characterizes an output by its block and local index.
* `Circuit.getElem?_argSlots_appendCodes` shifts just the gate index of an argument slot.
-/

public section

namespace Cslib.Circuits.Circuit

variable {Op α : Type*}

local notation "RawCode" => List (Op × List ℕ) × List ℕ

/-- `pref j` counts the entries of `part` in the first `j` codes. Its values past the
end of `codes` are unconstrained. -/
structure IsCodePrefix (codes : List RawCode) (part : RawCode → List α) (pref : ℕ → ℕ) : Prop where
  /-- No entries precede the first block. -/
  zero : pref 0 = 0
  /-- Each block contributes its own length. -/
  step : ∀ j (hj : j < codes.length), pref (j + 1) = pref j + (part codes[j]).length

/-- For a family indexed by natural numbers, summing each initial range gives the prefixes. -/
theorem isCodePrefix_range (B : ℕ → RawCode) (k : ℕ) (part : RawCode → List α) :
    IsCodePrefix ((List.range k).map B) part
      (fun j => ((List.range j).map fun t => (part (B t)).length).sum) := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp [List.range_succ]

variable {codes : List (List (Op × List ℕ) × List ℕ)} {g p : ℕ → ℕ}

/-- Counting a list of entries commutes with building any initial segment of the family. -/
private theorem length_take_codes (n : ℕ) (part : RawCode → List α)
    (hp : IsCodePrefix codes part p) (hnil : part ([], []) = [])
    (hadd : ∀ c d, (part (appendCode n c d)).length = (part c).length + (part d).length)
    (j : ℕ) (hj : j ≤ codes.length) : (part (appendCodes n (codes.take j))).length = p j := by
  induction j with
  | zero => simp [hnil, hp.zero]
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem hj, appendCodes_append_singleton, hadd,
      ih (Nat.le_of_lt hj), hp.step j hj]

/-- The total gate count of an appended family is its final gate prefix. -/
theorem length_appendCodes_eq_pref (n : ℕ) (hg : IsCodePrefix codes Prod.fst g) :
    (appendCodes n codes).1.length = g codes.length := by
  simpa only [List.take_length] using
    length_take_codes n Prod.fst hg rfl (length_appendCode n) codes.length le_rfl

private theorem lookup_appendCodes (n : ℕ) (hg : IsCodePrefix codes Prod.fst g)
    (part : RawCode → List α) (hp : IsCodePrefix codes part p)
    (move : ℕ → α → α) (hnil : part ([], []) = [])
    (hjoin : ∀ c d, part (appendCode n c d) = part c ++ (part d).map (move c.1.length))
    (i : ℕ) :
    (∀ j (hj : j < codes.length), p j ≤ i → i < p (j + 1) →
      (part (appendCodes n codes))[i]? = ((part codes[j])[i - p j]?).map (move (g j))) ∧
    (p codes.length ≤ i → (part (appendCodes n codes))[i]? = none) := by
  have hpref := length_take_codes n part hp hnil
    (fun c d => by rw [hjoin, List.length_append, List.length_map])
  refine ⟨fun j hj hlo hhi => ?_, fun hi => List.getElem?_eq_none ?_⟩
  · -- Once block j has been appended, all further appends preserve this entry.
    have h (k : ℕ) (hk : k ≤ codes.length) (hj' : j < k) :
        i < p k ∧ (part (appendCodes n (codes.take k)))[i]? =
          ((part codes[j])[i - p j]?).map (move (g j)) := by
      induction k with
      | zero => omega
      | succ k ih =>
        rw [List.take_succ_eq_append_getElem hk, appendCodes_append_singleton, hjoin]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj') with rfl | hjk
        · refine ⟨hhi, ?_⟩
          have hlen := hpref _ (Nat.le_of_lt hk)
          rw [List.getElem?_append_right (hlen.symm ▸ hlo), List.getElem?_map, hlen,
            length_take_codes n Prod.fst hg rfl (length_appendCode n) _ (Nat.le_of_lt hk)]
        · obtain ⟨hi, he⟩ := ih (Nat.le_of_lt hk) hjk
          refine ⟨by rw [hp.step k hk]; omega, ?_⟩
          rw [List.getElem?_append_left (by rw [hpref _ (Nat.le_of_lt hk)]; exact hi), he]
    simpa only [List.take_length] using (h _ le_rfl hj).2
  · simpa only [List.take_length] using (hpref _ le_rfl).trans_le hi

/-- A gate of a family is a gate of one block with all its argument wires relocated. -/
theorem getElem?_appendCodes_fst (n : ℕ) (hg : IsCodePrefix codes Prod.fst g) (i : ℕ) :
    (∀ j (hj : j < codes.length), g j ≤ i → i < g (j + 1) →
      (appendCodes n codes).1[i]? =
        codes[j].1[i - g j]?.map fun x => (x.1, x.2.map (shiftCodeWire n (g j)))) ∧
    (g codes.length ≤ i → (appendCodes n codes).1[i]? = none) :=
  lookup_appendCodes n hg Prod.fst hg
    (fun k x => (x.1, x.2.map (shiftCodeWire n k))) rfl (fun _ _ => rfl) i

/-- The output prefix selects the block. The gate prefix relocates its output wire. -/
theorem getElem?_appendCodes_snd (n : ℕ) (hg : IsCodePrefix codes Prod.fst g)
    (hp : IsCodePrefix codes Prod.snd p) (i : ℕ) :
    (∀ j (hj : j < codes.length), p j ≤ i → i < p (j + 1) →
      (appendCodes n codes).2[i]? = (codes[j].2[i - p j]?).map (shiftCodeWire n (g j))) ∧
    (p codes.length ≤ i → (appendCodes n codes).2[i]? = none) :=
  lookup_appendCodes n hg Prod.snd hp (shiftCodeWire n) rfl (fun _ _ => rfl) i

/-- Output `o` carries `w` precisely when a member has a local output whose wire relocates
to `w` and whose index becomes `o` after adding the preceding output count. -/
theorem appendCodes_output_iff {n w o : ℕ} (hg : IsCodePrefix codes Prod.fst g)
    (hp : IsCodePrefix codes Prod.snd p) :
    (o < (appendCodes n codes).2.length ∧ (appendCodes n codes).2[o]? = some w) ↔
      ∃ t, ∃ ht : t < codes.length, ∃ r, (r < codes[t].2.length ∧
        codes[t].2[r]?.map (shiftCodeWire n (g t)) = some w) ∧ p t + r = o := by
  have lookup := getElem?_appendCodes_snd n hg hp o
  constructor
  · rintro ⟨_, he⟩
    have ho : o < p codes.length := by
      by_contra! h
      rw [lookup.2 h] at he
      contradiction
    obtain ⟨ht, hlo, hhi⟩ :=
      Algorithms.Lean.locateBlock_spec ho (by simp [hp.zero])
    rw [lookup.1 _ ht hlo hhi] at he
    rw [hp.step _ ht] at hhi
    exact ⟨_, ht, _, ⟨by omega, he⟩, by omega⟩
  · rintro ⟨t, ht, r, ⟨hr, he⟩, ho⟩
    have hw : (appendCodes n codes).2[o]? = some w := by
      rw [lookup.1 t ht (by omega) (by rw [hp.step t ht]; omega), ← ho,
        Nat.add_sub_cancel_left, he]
    exact ⟨(List.getElem?_eq_some_iff.mp hw).1, hw⟩

/-- In a family, a slot retains its argument number and shifts its gate by the gate prefix. -/
theorem getElem?_argSlots_appendCodes (n : ℕ) (hg : IsCodePrefix codes Prod.fst g)
    (hp : IsCodePrefix codes (fun c => argSlots c.1) p) (i : ℕ) :
    (∀ j (hj : j < codes.length), p j ≤ i → i < p (j + 1) →
      (argSlots (appendCodes n codes).1)[i]? =
        ((argSlots codes[j].1)[i - p j]?).map (Prod.map (· + g j) _root_.id)) ∧
    (p codes.length ≤ i → (argSlots (appendCodes n codes).1)[i]? = none) :=
  lookup_appendCodes n hg _ hp (fun k => Prod.map (· + k) _root_.id) rfl (argSlots_appendCode n) i

end Cslib.Circuits.Circuit
