/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BudgetTuples
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The successor of a tuple of bounded weight in polynomial time

`Cslib.BudgetTuples.budgetNext` walks the tuples of weight below a budget, the mode exponents of
the Boolean tensor contraction proof of [OpenAI2026ETH] (§D.4.5, p. 63). This file certifies that
one step is polynomial-time, with the weights, the budget and the tuple in binary
(`computableInPolyTime_budgetNext`), through its left scan `budgetNextScan`. So the enumeration
has polynomial delay.

## Main definitions

* `Cslib.BudgetTuples.encScanState`, `Cslib.BudgetTuples.encBudgetInput`: encodings of the scan
  state and of the inputs.

## Main results

* `Cslib.BudgetTuples.computableInPolyTime_scanStep`: one step of the scan.
* `Cslib.BudgetTuples.computableInPolyTime_budgetNext`: the successor.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.5, the enumeration
  after (D.15), p. 63.
-/

public section

namespace Cslib.BudgetTuples

open Turing.MultiTapeTM

/-- The encoding of `ScanState`: the remaining budget in binary, the number of remaining weights in
unary, the coordinates read so far in binary, and the successor found so far in binary (using a
silent option), each field framed except the last. -/
enc_structure encScanState : ScanState where
  budget : encNat,
  remaining : encUnary,
  read : (encList encNat),
  best : (encSilentOption (encList encNat))

/-- The inputs `(ws, p, β)` of `budgetNext`, in binary. -/
@[expose] def encBudgetInput : List ℕ × ℕ × List ℕ ↪ List Bool :=
  encProd (encList encNat) (encProd encNat (encList encNat))

/-- **One step of the scan is polynomial-time.** -/
theorem computableInPolyTime_scanStep :
    ComputableInPolyTime (fun q : ScanState × (ℕ × ℕ) => scanStep q.1 q.2)
      (encProd encScanState (encProd encNat encNat)) encScanState := by
  let Q := ScanState × (ℕ × ℕ)
  let enc : Q ↪ List Bool := encProd encScanState (encProd encNat encNat)
  have _ : ComputableInPolyTime (fun q : Q => List.replicate (q.1.remaining - 1) 0)
      enc (encList encNat) :=
    ComputableInPolyTime.replicate (by polytime) (.const 0)
  have hbest : ComputableInPolyTime (fun q : Q =>
      if q.2.1 * (q.2.2 + 1) < q.1.budget then
        some (q.1.read ++ (q.2.2 + 1) :: List.replicate (q.1.remaining - 1) 0)
      else q.1.best) enc (encSilentOption (encList encNat)) :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_lt'
        (by polytime : ComputableInPolyTime (fun q : Q => q.2.1 * (q.2.2 + 1)) enc encNat)
        (by polytime : ComputableInPolyTime (fun q : Q => q.1.budget) enc encNat))
      ((ComputableInPolyTime.optionSome (encList encNat)).comp (by polytime)) (by polytime)
  exact (encScanState_mk_polyTime
    (by polytime : ComputableInPolyTime (fun q : Q => q.1.budget - q.2.1 * q.2.2) enc encNat)
    (by polytime : ComputableInPolyTime (fun q : Q => q.1.remaining - 1) enc encUnary)
    (by polytime : ComputableInPolyTime (fun q : Q => q.1.read ++ [q.2.2]) enc (encList encNat))
    hbest).of_enc_eq fun ⟨_, _, _⟩ => rfl

/-- The coordinates of the zipped pairs form a prefix of the tuple. -/
private theorem map_snd_zip_prefix (ws β : List ℕ) : (ws.zip β).map Prod.snd <+: β := by
  induction ws generalizing β with
  | nil => exact List.nil_prefix
  | cons w ws ih =>
    cases β with
    | nil => exact List.nil_prefix
    | cons b β => simpa [List.prefix_cons_inj] using ih β

/-- A prefix has a shorter encoding. -/
private theorem length_encList_le_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    (encList encNat l₁).length ≤ (encList encNat l₂).length := by
  rw [length_encList, length_encList]
  exact (h.sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The successor is polynomial-time**, with the weights, the budget and the tuple in binary:
the enumeration of the tuples of bounded weight has polynomial delay. -/
theorem computableInPolyTime_budgetNext :
    ComputableInPolyTime (fun x : List ℕ × ℕ × List ℕ => budgetNext x.1 x.2.1 x.2.2)
      encBudgetInput (encSilentOption (encList encNat)) := by
  have hproj : ComputableInPolyTime (fun s : ScanState => s.best) encScanState
      (encSilentOption (encList encNat)) := by polytime
  refine (hproj.comp (ComputableInPolyTime.foldl_spec (step := scanStep)
    (list := fun x : List ℕ × ℕ × List ℕ => x.1.zip x.2.2)
    (init := fun x : List ℕ × ℕ × List ℕ => (⟨x.2.1, x.1.length, [], none⟩ : ScanState))
    (by polytime [encBudgetInput]) (by polytime [encBudgetInput])
    computableInPolyTime_scanStep
    (fun x consumed s => s.budget ≤ x.2.1 ∧ s.remaining ≤ x.1.length ∧
      s.read = consumed.map Prod.snd ∧
      ∀ l, s.best = some l →
        (encList encNat l).length ≤ (encList encNat x.2.2).length + x.1.length + 2)
    (fun x => ⟨le_rfl, le_rfl, rfl, fun _ h => by cases h⟩) ?_
    (size := fun x => 4 * (encBudgetInput x).length + 8) (by growth_poly) ?_).1).of_enc_eq
    fun x => ?_
  · -- The invariant is preserved.
    rintro ⟨ws, p, β⟩ consumed s ⟨w, b⟩ hpre ⟨hr, hrest, hcons, hbest⟩
    have hprefix : s.read ++ [b] <+: β := by
      simpa [List.map_append, ← hcons] using (hpre.map Prod.snd).trans (map_snd_zip_prefix ws β)
    refine ⟨(Nat.sub_le _ _).trans hr, (Nat.sub_le _ _).trans hrest, by
      simp [scanStep, hcons], fun l hl => ?_⟩
    simp only [scanStep] at hl
    split_ifs at hl with hcond
    · cases hl
      have hle := length_encList_le_of_prefix hprefix
      have hsucc := length_encNat_add_le b 1
      simp only [length_encList, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_replicate, List.sum_replicate, List.map_nil, List.sum_nil, smul_eq_mul] at hle ⊢
      rw [show (encNat 0).length = 0 from rfl]
      have : s.remaining - 1 ≤ ws.length := (Nat.sub_le _ _).trans hrest
      omega
    · exact hbest l hl
  · -- The states are polynomially bounded.
    rintro ⟨ws, p, β⟩ consumed s hpre ⟨hr, hrest, hcons, hbest⟩
    obtain ⟨r, rest, pre, best⟩ := s
    simp only at hr hrest hcons hbest
    have hpreβ : pre <+: β := hcons ▸ (hpre.map _).trans (map_snd_zip_prefix ws β)
    have hpl := length_encList_le_of_prefix hpreβ
    have hrl := length_encNat_mono hr
    have hbl : (encSilentOption (encList encNat) best).length ≤
        (encList encNat β).length + ws.length + 3 := by
      cases best with
      | none => simp [encSilentOption_none]
      | some l => simp only [encSilentOption_some, List.length_cons]; have := hbest l rfl; omega
    have hlen : ws.length ≤ (encList encNat ws).length := length_le_length_encList encNat ws
    enc_len [encScanState_apply, encBudgetInput]
  · rw [← budgetNextScan_eq]
    rfl

end Cslib.BudgetTuples
