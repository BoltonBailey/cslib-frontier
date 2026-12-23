/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Basic
import CslibFrontier.Computability.Circuit.Boolean.SignedTranscript

/-!
# Exhausting the transcript rank with control pairs

On a rejected seed input, set the first bit of a pair and then its second bit.
Each pair forces a strict increase of the transcript rank. At the all-ones
control setting the rank is therefore maximal for a circuit with at most `r`
negations and `2 ^ r - 1` pairs. It stays maximal on the whole copy of the
seed above this point. Freezing all NOT gates on this copy and sharing one
constant for all control inputs yields a zero-NOT test for the seed.

The saturation argument follows [Kardes2026, Lemma 6.2, pp. 11–12]. There a
parity prefix forces the NOT outputs to vanish at high Hamming weights. Here
the control pairs force saturation on a copy of the entire seed, and the
projection costs one gate in the native basis.

## References

* [Gülce Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*,
  arXiv:2612.00464v1, Lemma 6.2][Kardes2026]
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

variable {b n r : ℕ}

private theorem append_le {a a' : BitString b} {x x' : BitString n}
    (ha : a ≤ a') (hx : x ≤ x') : Fin.append a x ≤ Fin.append a' x' := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using ha i
  · simpa only [Fin.append_right] using hx i

-- One control pair already creates a decrease, even on a monotone seed.
private example : ¬ Monotone (attach 1 (fun x : BitString 1 => x 0)) := by
  intro hm
  let a : BitString 1 := fun _ => true
  let z : BitString 1 := fun _ => false
  have le : Fin.append a (Fin.append z z) ≤ Fin.append a (Fin.append a z) :=
    append_le le_rfl (append_le (fun _ => Bool.false_le _) le_rfl)
  have h := hm le
  rw [attach_diag, attach_append, Bool.le_iff_imp] at h
  exact Bool.noConfusion (h (by decide))

private theorem rank_ge_pairs {h : BooleanFunction n} {y : BitString n} (hy : h y = false)
    {rank : BitString (b + (b + n)) → ℕ} (hr : IsDescentRank id (attach b h) rank)
    {x : BitString n} (hyx : y ≤ x) :
    rank (Fin.append (fun _ => false) (Fin.append (fun _ => false) y)) + b ≤
      rank (Fin.append (fun _ => true) (Fin.append (fun _ => true) x)) := by
  let p (i : ℕ) : BitString b := fun j => decide (j.val < i)
  let step (i j : ℕ) := Fin.append (p i) (Fin.append (p j) y)
  have chain (i : ℕ) (hi : i ≤ b) : rank (step 0 0) + i ≤ rank (step i i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have inc : p i ≤ p (i + 1) := by
        intro j
        simp only [p, Bool.le_iff_imp, decide_eq_true_eq]
        exact Nat.lt_succ_of_lt
      have left : step i i ≤ step (i + 1) i := append_le inc le_rfl
      have right : step (i + 1) i ≤ step (i + 1) (i + 1) :=
        append_le le_rfl (append_le inc le_rfl)
      have up : attach b h (step (i + 1) i) = true := by
        dsimp only [step]
        rw [attach_append, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨⟨i, hi⟩, by simp [p]⟩
      have down : attach b h (step (i + 1) (i + 1)) = false := (attach_diag _ _ _).trans hy
      refine Nat.succ_le_of_lt (lt_of_le_of_lt ((ih (by omega)).trans (hr.monotone left))
        (lt_of_le_of_ne (hr.monotone right) ?_))
      intro heq
      have le : attach b h (step (i + 1) i) ≤ attach b h (step (i + 1) (i + 1)) :=
        hr.preserves_eq right heq
      simp [Bool.le_iff_imp, up, down] at le
  have init : p 0 = fun _ => false := by funext j; simp [p]
  rw [← init]
  apply (chain b le_rfl).trans
  apply hr.monotone
  exact append_le (fun _ => Bool.le_true _)
    (append_le (fun _ => Bool.le_true _) hyx)

/-- Share one true gate across both control blocks, leaving the seed inputs free. -/
private def fixControls (b n : ℕ) : Circuit signature n (b + (b + n)) :=
  ⟨(Circuit.oneGate (σ := signature) (n := n) (.const true) Fin.elim0).program,
    Fin.append (fun _ => .gate (0 : Fin 1)) (Fin.append (fun _ => .gate (0 : Fin 1)) Wire.input)⟩

private theorem eval_fixControls (b : ℕ) (x : BitString n) :
    (fixControls b n).eval interpretation x =
      Fin.append (fun _ => true) (Fin.append (fun _ => true) x) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Circuit.eval, fixControls, Function.comp_apply, Fin.append_left]
    rfl
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      simp only [Circuit.eval, fixControls, Function.comp_apply,
        Fin.append_left, Fin.append_right] <;> rfl

/-- At the lower budget the seed has a monotone test with at most one extra gate.
This direction holds for an arbitrary seed. Any rejected input forces the rank on
the all-zero controls to start at zero, so the all-zero seed input is also rejected. -/
theorem isTest_of_attach {h : BooleanFunction n}
    (c : Circuit signature ((2 ^ r - 1) + ((2 ^ r - 1) + n)) 1) (cost : c.program.cost notCost ≤ r)
    (correct : ∀ x, c.eval interpretation x 0 = attach (2 ^ r - 1) h x) :
    IsTest (c.size + 1) h := by
  let b := 2 ^ r - 1
  obtain ⟨hr, cap⟩ := transcriptRank_spec c.program
  have rank : IsDescentRank id (attach b h) (transcriptRank c.program) := by
    refine ⟨hr.monotone, ?_⟩
    intro x y le heq
    rw [← correct, ← correct]
    exact hr.preserves_eq le heq (c.outputs 0)
  have bound_rank (w) : transcriptRank c.program w ≤ b :=
    Nat.le_sub_one_of_lt ((cap w).trans_le (Nat.pow_le_pow_right (by decide) cost))
  by_cases all : ∀ x, h x = true
  · rw [show h = fun _ => true from funext all]
    exact (IsTest.const true).mono (by omega)
  obtain ⟨y, hy⟩ := not_forall.mp all
  have h0 : h (fun _ => false) = false := by
    let z : BitString b := fun _ => false
    let w (u : BitString n) := Fin.append z (Fin.append z u)
    let o : BitString n := fun _ => false
    have le : w o ≤ w y := append_le le_rfl (append_le le_rfl (fun _ => Bool.false_le _))
    have initial : transcriptRank c.program (w y) + b ≤ b :=
      (rank_ge_pairs (Bool.eq_false_iff.mpr hy) rank le_rfl).trans (bound_rank _)
    have mono : transcriptRank c.program (w o) ≤ transcriptRank c.program (w y) :=
      rank.monotone le
    have hle : attach b h (w o) ≤ attach b h (w y) :=
      rank.preserves_eq le (show transcriptRank c.program (w o) =
        transcriptRank c.program (w y) by omega)
    unfold w at hle
    rw [attach_diag, attach_diag, Bool.le_iff_imp] at hle
    exact Bool.eq_false_iff.mpr (fun h => hy (hle h))
  obtain ⟨f, ⟨d, bound, zero, eval⟩, agree⟩ := Signed.exists_test_on_rank c b
  refine ⟨d.comp (fixControls b n), ?_, ?_, ?_⟩
  · rw [Circuit.size_comp, add_comm]
    exact Nat.add_le_add_right bound 1
  · rw [Circuit.cost_program_comp, zero]
    rfl
  · intro x
    rw [Circuit.eval_comp, eval, eval_fixControls, agree, correct, attach_diag]
    exact le_antisymm (bound_rank _) ((Nat.le_add_left _ _).trans
      (rank_ge_pairs h0 rank (fun _ => Bool.false_le _)))

end Cslib.Circuits.Boolean.NegationTransfer
