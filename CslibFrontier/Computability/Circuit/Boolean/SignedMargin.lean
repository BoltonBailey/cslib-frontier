/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SignedSampling
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Primitives
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# From a signed margin to a circuit with the same NOT budget

For each of two lists of zero-NOT tests, sort their answers once. Thresholds on
the number of true answers are then wires of the sorted list, or constants. The
strict gap from `exists_signed_sample` allows 2 ^ q buckets for the negative count,
including both endpoints. Invert all internal thresholds jointly with Fischer's
inverter. The resulting circuit pays for exactly q NOT gates.

This converse is an original argument using the existing Markov–Fischer circuit.

## Main results

* `separator_of_margin` gives the nonuniform converse to `margin_of_separator`.
-/

namespace Cslib.Circuits.Boolean.Signed
open Cslib.BitString Finset MarkovFischer MarkovFischer.WindowedInverter
variable {n s r k q : ℕ}

-- All prescribed functions run on the same input. Each implementation is paid once.
private theorem bank (f : Fin k → BitString n → Bool) (hf : ∀ i, IsTest s (f i)) :
    ∃ c : Circuit signature n k, c.size ≤ k * s ∧ c.program.cost notCost = 0 ∧
      ∀ x i, c.eval interpretation x i = f i x := by
  classical
  unfold IsTest at hf
  choose cs hcs hzero he using hf
  let fan := Circuit.wiring signature (fun i : Fin (k * n) => (finProdFinEquiv.symm i).2)
  let pick := Circuit.wiring signature (fun i : Fin k => finProdFinEquiv (i, (0 : Fin 1)))
  refine ⟨pick.comp ((Circuit.parallelFamily cs).comp fan), ?_, ?_, ?_⟩
  · simp only [pick, fan, Circuit.size_comp, Circuit.size_wiring, Circuit.size_parallelFamily,
      zero_add, add_zero]
    exact (sum_le_sum (fun i _ => hcs i)).trans_eq (by simp)
  · simp only [pick, fan, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_parallelFamily, hzero, sum_const_zero, zero_add]
  · intro x i
    have eq : block (fan.eval interpretation x) i = x := by
      funext j
      simp only [block_apply, fan, Circuit.eval_wiring, Function.comp_apply,
        Equiv.symm_apply_apply]
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring]
    exact (Circuit.eval_parallelFamily_apply cs interpretation _ i 0).trans
      (by rw [eq, he])

private def sorted (r : ℕ) :=
  (constPair _).comp (windowedInverterBundle r 0 1)

private theorem read_sorted (r : ℕ) (f : ℕ → Bool) (hf : Monotone f) :
    ∃ i, ∀ x, (sorted r).eval interpretation x i = f (weight x) := by
  let w := r + 2 + 2 ^ Nat.clog 2 r
  by_cases all : f 0 = true
  · refine ⟨⟨w + 1, by omega⟩, fun x => ?_⟩
    rw [sorted, Circuit.eval_comp, eval_constPair_true]
    exact (Bool.le_iff_imp.mp (hf (Nat.zero_le _)) all).symm
  by_cases none : f r = false
  · refine ⟨⟨w, by omega⟩, fun x => ?_⟩
    rw [sorted, Circuit.eval_comp, eval_constPair_false]
    exact le_antisymm (Bool.false_le _) ((hf (weight_le_length x)).trans_eq none)
  have ex : ∃ t, f t = true := ⟨r, by simpa using none⟩
  let t := Nat.find ex
  have pos : 0 < t := Nat.pos_of_ne_zero fun e =>
    all (e ▸ (show f t = true from Nat.find_spec ex))
  have cap : t ≤ r := Nat.find_min' ex (by simpa using none)
  let j : Fin (2 ^ Nat.clog 2 r) := ⟨t - 1, by
    have := Nat.le_pow_clog (by decide : 1 < 2) r
    omega⟩
  let l : Fin w := ⟨r + 2 + j.val, Nat.add_lt_add_left j.isLt _⟩
  refine ⟨l.castAdd 2, fun x => ?_⟩
  rw [sorted, Circuit.eval_comp, eval_constPair_left]
  refine ((windowedInverterBundle_spec (n := r) (t₁ := 0) (t₂ := 1)
    (by decide) (by omega)).eval_sorted x j).trans ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change t - 1 < weight x ↔ _
  exact ⟨fun h => Bool.le_iff_imp.mp (hf (show t ≤ weight x by omega)) (Nat.find_spec ex),
    fun h => by have : t ≤ weight x := Nat.find_min' ex h; omega⟩

private abbrev listCost (r s : ℕ) := r * s + windowedInverterBinaryBound r 1 + 4

private theorem thresholds (G : Fin r → Test n s)
    (f : Fin k → ℕ → Bool) (hf : ∀ i, Monotone (f i)) :
    ∃ c : Circuit signature n k, c.size ≤ listCost r s ∧ c.program.cost notCost = 0 ∧
      ∀ x i, c.eval interpretation x i = f i (weight (fun j => (G j).val x)) := by
  obtain ⟨p, hp, zp, ep⟩ := bank (fun j => (G j).val) (fun j => (G j).property)
  choose idx good using fun i => read_sorted r (f i) (hf i)
  have sort := windowedInverterBundle_spec (n := r) (t₁ := 0) (t₂ := 1) (by decide) (by omega)
  refine ⟨(Circuit.wiring signature idx).comp ((sorted r).comp p), ?_, ?_, ?_⟩
  · simp only [sorted, Circuit.size_comp, Circuit.size_wiring, size_constPair, sort.size_eq,
      Nat.sub_zero, Nat.clog_one_right]
    have : (windowedInverterBundle r 0 1).program.cost binaryCost ≤
        windowedInverterBinaryBound r 1 := sort.binaryCost_le
    unfold listCost
    omega
  · simp only [sorted, Circuit.cost_program_comp, Circuit.cost_program_wiring, cost_constPair,
      sort.notCost_eq, Nat.sub_zero, Nat.clog_one_right, zp, notCost_const, zero_add]
  · intro x i
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      good, show p.eval interpretation x = _ from funext (ep x)]

-- The last positive comparison has no upper guard. Read its wire
-- twice rather than introducing a constant or inverting a dummy bit.
private def term (i : Fin (k + 1)) (x : BitString (k + 1 + k)) :=
  x (i.castAdd k) && if h : i.val < k then x (Fin.natAdd (k + 1) ⟨i.val, h⟩)
    else x (i.castAdd k)

private theorem term_test (i : Fin (k + 1)) : IsTest 1 (term i) := by
  let j := if h : i.val < k then Fin.natAdd (k + 1) (⟨i.val, h⟩ : Fin k) else i.castAdd k
  let w := Circuit.wiring signature ![i.castAdd k, j]
  refine ⟨andGate.comp w, ?_, ?_, ?_⟩
  · simp [w]
  · rw [Circuit.cost_program_comp, cost_andGate, Circuit.cost_program_wiring]
    rfl
  · intro x
    rw [Circuit.eval_comp, eval_andGate, Circuit.eval_wiring]
    by_cases h : i.val < k <;> simp [term, h, j]

private theorem term_eval (u : BitString (k + 1)) (v : BitString k) (i : Fin (k + 1)) :
    term i (Fin.append u (fun j => !(v j))) = true ↔
      u i = true ∧ ∀ h : i.val < k, v ⟨i.val, h⟩ = false := by
  by_cases h : i.val < k
  · simp only [term, Fin.append_left, dite_eq_left h, Fin.append_right, Bool.and_eq_true]
    simp [h]
  · simp [term, h]

-- Cost of two sorted lists, one shared inverter, one AND per bucket and one OR tree.
private abbrev assembleCost (k s : ℕ) :=
  s + (s + windowedInverterBinaryBound k (k + 1) + Nat.clog 2 (k + 1) + 2) + (k + 1) + k

private theorem assemble (A : Circuit signature n (k + 1)) (B : Circuit signature n k)
    (aSize : A.size ≤ s) (bSize : B.size ≤ s)
    (aZero : A.program.cost notCost = 0) (bZero : B.program.cost notCost = 0) :
    ∃ c : Circuit signature n 1, c.size ≤ assembleCost k s ∧
      c.program.cost notCost = Nat.clog 2 (k + 1) ∧
      ∀ x, c.eval interpretation x 0 = true ↔
        ∃ i : Fin (k + 1), A.eval interpretation x i = true ∧
          ∀ h : i.val < k, B.eval interpretation x ⟨i.val, h⟩ = false := by
  have inv := markovFischer_inverter k
  have tree := orTree_spec k
  obtain ⟨pairs, ps, pz, pe⟩ := bank (term (k := k)) term_test
  let inputs := A.append ((windowedInverter k 0 (k + 1)).comp B)
  refine ⟨(orTree k).comp (pairs.comp inputs), ?_, ?_, ?_⟩
  · simp only [inputs, Circuit.size_comp, Circuit.size_append, tree.size_eq]
    have := inv.size_le
    have := inv.binaryCost_le
    unfold assembleCost
    omega
  · simp only [inputs, Circuit.cost_program_comp, Circuit.cost_program_append,
      tree.notCost_eq, pz, aZero, bZero, inv.notCost_eq, add_zero, zero_add]
  · intro x
    simp only [inputs, Circuit.eval_comp, Circuit.eval_append, tree.eval_eq, pe]
    have e : (windowedInverter k 0 (k + 1)).eval interpretation (B.eval interpretation x) =
        fun i => !(B.eval interpretation x i) := inv.computes _
    rw [e, decide_eq_true_eq]
    exact exists_congr fun i => term_eval (A.eval interpretation x) (B.eval interpretation x) i

/-- An explicit nonuniform size bound for the signed-margin compiler.
Here M = 2 ^ q. The sampling budget is polynomial in n and M, and each bank
contains r tests and a single sorter. The final inverter has M−1 inputs. -/
@[expose] public def marginSize (n s q : ℕ) : ℕ :=
  let M := 2 ^ q
  let r := trials n M
  2 * (r * s + 40 * (r + 1) ^ 3 + 4) + 48 * M ^ 3

private theorem inv_bound (r w : ℕ) (hw : w ≤ r + 1) :
    windowedInverterBinaryBound r w ≤ 40 * (r + 1) ^ 3 := by
  have pow : 2 ^ Nat.clog 2 r ≤ 2 * (r + 1) := by
    rcases eq_or_ne r 0 with e|ne
    · simp [e]
    exact (Nat.pow_clog_le_mul (by decide : 1 < 2) ne).trans (by omega)
  have lr : Nat.clog 2 r ≤ r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have lw : Nat.clog 2 w ≤ r + 1 :=
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hw
  unfold windowedInverterBinaryBound
  refine le_trans (b := 5 * (2 * (r + 1)) * r ^ 2 + 3 * (2 * (r + 1)) * r +
    6 * (2 * (r + 1)) + (r + 1) * (r + 1 + 3)) ?_ ?_
  · refine Nat.add_le_add (Nat.add_le_add ((Nat.div_le_self _ 2).trans ?_) ?_) ?_
    all_goals gcongr
    omega
  · nlinarith [Nat.zero_le (r ^ 3)]

/-- Compile a monotone test of the number of positive votes, charging each
voter once and using the cubic size estimate for the sorting circuit. -/
public theorem isTest_vote (G : Fin r → Test n s) (f : ℕ → Bool) (hf : Monotone f) :
    IsTest (r * s + 40 * (r + 1) ^ 3 + 4)
      (fun x => f (weight fun j => (G j).val x)) := by
  obtain ⟨c, hc, zc, ec⟩ := thresholds G (fun _ : Fin 1 => f) (fun _ => hf)
  refine ⟨c, ?_, zc, fun x => ec x 0⟩
  have := inv_bound r 1 (by omega)
  unfold listCost at hc
  omega

private theorem price (n s q : ℕ) :
    assembleCost (2 ^ q - 1) (listCost (trials n (2 ^ q)) s) ≤ marginSize n s q := by
  let r := trials n (2 ^ q)
  let k := 2 ^ q - 1
  have e : k + 1 = 2 ^ q := Nat.sub_add_cancel Nat.one_le_two_pow
  have u := inv_bound r 1 (by omega)
  have v := inv_bound k (k + 1) le_rfl
  have l : Nat.clog 2 (k + 1) ≤ k + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have cub : 3 * k + 4 ≤ 8 * (k + 1) ^ 3 := by nlinarith [Nat.zero_le (k ^ 3)]
  change assembleCost k (listCost r s) ≤ 2 * (r * s + 40 * (r + 1) ^ 3 + 4) + 48 * (2 ^ q) ^ 3
  rw [← e]
  unfold assembleCost listCost
  omega

private theorem bucket {L u k : ℕ} (h : u ≤ (k + 1) * L) :
    ∃ i : Fin (k + 1), i.val * L ≤ u ∧ u ≤ (i.val + 1) * L := by
  have ex : ∃ j : ℕ, u ≤ (j + 1) * L := ⟨k, h⟩
  let i := Nat.find ex
  have cap : i ≤ k := Nat.find_min' ex h
  refine ⟨⟨i, by omega⟩, ?_, Nat.find_spec ex⟩
  change i * L ≤ u
  by_cases e : i = 0
  · simp [e]
  have lt : i - 1 < Nat.find ex := Nat.sub_lt (Nat.pos_of_ne_zero e) (by decide)
  have low := Nat.find_min ex lt
  rw [Nat.sub_add_cancel (by omega)] at low
  omega

/-- Original size-controlled converse. Even if a promise class is empty, the
two-sided criterion gives a separator with exactly q NOT gates. The size
is polynomial in n, s and 2 ^ q. The test selection and all comparison cutoffs
are nonuniform. No assumption of monotonicity on the target is needed. -/
public theorem separator_of_margin (Y Z : Finset (BitString n))
    (hs : 1 ≤ s) (h : HasMargin Y Z s q) :
    ∃ c : Circuit signature n 1, c.size ≤ marginSize n s q ∧
      c.program.cost notCost = q ∧ (∀ y ∈ Y, c.eval interpretation y 0 = true) ∧
      (∀ z ∈ Z, c.eval interpretation z 0 = false) := by
  classical
  let M := 2 ^ q
  let k := M - 1
  let r := trials n M
  let L := r * k
  have e : k + 1 = M := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨G, T, sep⟩ := exists_signed_sample Y Z hs h
  let p (x : BitString n) := M * M * weight (fun i => (G i).val x)
  let v (x : BitString n) := M * k * weight (fun i => (T i).val x)
  have cap (x : BitString n) : v x ≤ (k + 1) * L := by
    rw [e]
    refine (Nat.mul_le_mul_left (M * k) (weight_le_length (fun i => (T i).val x))).trans_eq ?_
    change M * k * r = M * (r * k)
    ring
  -- A comparison on the positive count is determined by the worst NO
  -- score in the prefix of buckets. No NO input enters the circuit.
  let f (i : Fin (k + 1)) (w : ℕ) :=
    decide (∀ z ∈ Z, v z ≤ (i.val + 1) * L → p z < M * M * w)
  let g (i : Fin k) (w : ℕ) := decide ((i.val + 1) * L < M * k * w)
  have mf (i : Fin (k + 1)) : Monotone (f i) := by
    intro a b le
    exact Bool.le_iff_imp.mpr fun t => decide_eq_true fun z hz' ok =>
      lt_of_lt_of_le (of_decide_eq_true t z hz' ok) (Nat.mul_le_mul_left _ le)
  have mg (i : Fin k) : Monotone (g i) := by
    intro a b le
    exact Bool.le_iff_imp.mpr fun t =>
      decide_eq_true (lt_of_lt_of_le (of_decide_eq_true t) (Nat.mul_le_mul_left _ le))
  obtain ⟨A, sa, za, ea⟩ := thresholds G f mf
  obtain ⟨B, sb, zb, eb⟩ := thresholds T g mg
  obtain ⟨c, sc, zc, ec⟩ := assemble A B sa sb za zb
  refine ⟨c, sc.trans (price n s q), zc.trans ?_, ?_, ?_⟩
  · rw [e]
    exact Nat.clog_pow 2 q (by decide)
  · intro y yY
    obtain ⟨i, lo, hi⟩ := bucket (cap y)
    refine (ec y).mpr ⟨i, ?_, ?_⟩
    · rw [ea]
      apply decide_eq_true
      intro z zZ hv
      have step : p z + v y + L < p y + v z := sep y yY z zZ
      rw [Nat.succ_mul] at hv
      change p z < p y
      omega
    · intro hi'
      rw [eb]
      exact decide_eq_false (not_lt.mpr hi)
  · intro z zZ
    by_contra! on
    obtain ⟨i, yes, no⟩ := (ec z).mp (by simpa using on)
    have le : v z ≤ (i.val + 1) * L := by
      by_cases last : i.val < k
      · have comp := no last
        rw [eb] at comp
        exact le_of_not_gt (of_decide_eq_false comp)
      · rw [show i.val = k by omega]
        exact cap z
    rw [ea] at yes
    exact (lt_irrefl (p z)) (of_decide_eq_true yes z zZ le)

-- The downward one-bit promise admitted at q = 1 in SignedTranscript
-- fails at q = 0, even when the allowed test size is arbitrarily large.
example (hs : 1 ≤ s) :
    ¬ HasMargin {(fun _ : Fin 1 => false)} {(fun _ : Fin 1 => true)} s 0 := by
  intro h
  obtain ⟨c, size, zero, yes, no⟩ := separator_of_margin _ _ hs h
  have t : IsTest (marginSize 1 s 0) (fun x => c.eval interpretation x 0) :=
    ⟨c, size, zero, fun _ => rfl⟩
  have le : (fun _ : Fin 1 => false) ≤ (fun _ => true) := fun _ => Bool.false_le _
  have rise := Bool.le_iff_imp.mp (t.monotone le) (yes _ (mem_singleton_self _))
  exact Bool.noConfusion (rise.symm.trans (no _ (mem_singleton_self _)))

-- A separator for an empty YES class still pays the requested NOT budget.
private example :
    ∃ c : Circuit signature 1 1, c.program.cost notCost = 1 ∧
      c.eval interpretation (fun _ => false) 0 = false := by
  have margin : HasMargin (∅ : Finset (BitString 1)) {fun _ => false} 1 1 := by
    intro p
    have total := p.total_of_fintype
    simp at total
  obtain ⟨c, _, count, _, no⟩ := separator_of_margin _ _ (by decide) margin
  exact ⟨c, count, no _ (mem_singleton_self _)⟩

end Cslib.Circuits.Boolean.Signed
