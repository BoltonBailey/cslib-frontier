/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CarryChain
public import Cslib.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Topology

/-!
# A size lower bound for a carry chain and its zero cofactor

OpenGoat's Note 3 [OpenGoat2026CarryChain, §4] gives a graph argument for a monotone circuit
with two designated wires, namely the final carry and the carry-in-zero cofactor. FelixitoD's
formal proof of L-meta-98338 (open-goat/pequalnp-proofs #99852) uses circuit elimination. We adapt
the note's graph argument and extend the lower bound to all Boolean gate bases of fan-in at most
two. Size counts every gate,
including constants, and a native circuit designates both wires as outputs.

For each side input, follow its unique consumer until reaching a shared wire or an output.
The value of that first wire is the only information that the group of side inputs routed to it
can contribute to the outputs. A single flip from the neutral setting makes the output pair
agree on the flipped switch's colour. Two such flips are decided by the later switch. These
facts force the smaller label at each adjacent pair of switches to occur there at the edge of
its group. Counting the labels through their consumers gives the gate lower bound.

## Main results

* `Cslib.Circuits.Boolean.carryChainAndZero_le_size`: the joint output needs at least
  `3 * m - 1` gates of fan-in at most two.
* `Cslib.Circuits.Boolean.ecomplexity_carryChainAndZero`: this lower bound is attained over
  the monotone basis for every positive chain length.

## References

* [OpenGoat, *Exact circuit size 3m - 1 for the alternating AND/OR chain with its zero cofactor,
  and a lower bound proof*, Version 2, 1 December 2026][OpenGoat2026CarryChain]
-/

public section

namespace Cslib.Circuits.Boolean

private def sideColor {n : ℕ} (i : Fin n) : Bool := decide (i.val % 2 = 1)

/-- Side inputs are listed in deciding order: propagate, then generate, at each stage. -/
private def switchIndex {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m + 1) :=
  ⟨if i.val % 2 = 0 then i.val + 2 else i.val, by
    have hi := i.isLt
    split <;> lia⟩

private def inputOfFlips (m : ℕ) (initial : Bool) (flips : Fin (2 * m) → Bool) :
    BitString (2 * m + 1) := fun i =>
  if h : i.val = 0 then initial
  else if hpar : i.val % 2 = 0 then !(flips ⟨i.val - 2, by
      have := i.isLt
      lia⟩)
  else flips ⟨i.val, by
    have := i.isLt
    lia⟩

private theorem inputOfFlips_update_zero (m : ℕ) (initial : Bool) (flips : Fin (2 * m) → Bool) :
    Function.update (inputOfFlips m initial flips) 0 false = inputOfFlips m false flips := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp [inputOfFlips]
  · simp [inputOfFlips, hi]

private theorem carryChain_inputOfFlips_succ (m : ℕ) (x : Bool)
    (flips : Fin (2 * (m + 1)) → Bool) :
    carryChain (m + 1) (inputOfFlips (m + 1) x flips) =
      (flips (Fin.natAdd (2 * m) (1 : Fin 2)) ||
        (!flips (Fin.natAdd (2 * m) (0 : Fin 2)) &&
          carryChain m (inputOfFlips m x (flips ∘ Fin.castAdd 2)))) := by
  have hpre : inputOfFlips (m + 1) x flips ∘ Fin.castAdd 2 =
      inputOfFlips m x (flips ∘ Fin.castAdd 2) := by
    funext i
    simp only [Function.comp_apply, inputOfFlips, Fin.val_castAdd]
    split_ifs <;> rfl
  rw [carryChain_succ, hpre]
  simp only [inputOfFlips, Fin.val_natAdd, Fin.val_zero, Fin.val_one, Nat.add_zero]
  rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg (flips _ || · && _) (congrArg (fun j => !flips j) (Fin.ext (by simp)))

private theorem carryChain_inputOfFlips_empty (m : ℕ) (x : Bool) :
    carryChain m (inputOfFlips m x (fun _ => false)) = x := by
  induction m with
  | zero => simp [inputOfFlips]
  | succ m ih => simp [carryChain_inputOfFlips_succ, ih]

private theorem carryChain_inputOfFlips_last (m : ℕ) (x : Bool) (flips : Fin (2 * m) → Bool)
    (j : Fin (2 * m)) (hflip : flips j = true) (hlast : ∀ k, j < k → flips k = false) :
    carryChain m (inputOfFlips m x flips) = sideColor j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [carryChain_inputOfFlips_succ]
    by_cases h1 : j = Fin.natAdd (2 * m) (1 : Fin 2)
    · subst h1
      simp [hflip, sideColor, show (2 * m + 1) % 2 = 1 by omega]
    · have ha : flips (Fin.natAdd (2 * m) (1 : Fin 2)) = false :=
        hlast _ (lt_of_le_of_ne (by simp [Fin.le_iff_val_le_val]; omega) h1)
      by_cases h2 : j = Fin.natAdd (2 * m) (0 : Fin 2)
      · subst h2
        simp [ha, hflip, sideColor, show 2 * m % 2 = 0 by omega]
      · have hj : j.val < 2 * m := by
          simp only [Fin.ext_iff, Fin.val_natAdd, Fin.val_one, Fin.val_zero, Nat.add_zero] at h1 h2
          omega
        have hb : flips (Fin.natAdd (2 * m) (0 : Fin 2)) = false :=
          hlast _ (by simp [Fin.lt_def]; omega)
        simpa [ha, hb, sideColor] using ih (flips ∘ Fin.castAdd 2) (j.castLT hj) hflip fun k hk =>
          hlast (Fin.castAdd 2 k) hk

private theorem carryChainAndZero_inputOfFlips_empty (m : ℕ) (x : Bool) :
    carryChainAndZero m (inputOfFlips m x (fun _ => false)) = ![x, false] := by
  simp only [carryChainAndZero, inputOfFlips_update_zero, carryChain_inputOfFlips_empty]

private theorem carryChainAndZero_inputOfFlips_last {m : ℕ} (x : Bool)
    (flips : Fin (2 * m) → Bool) (j : Fin (2 * m))
    (hflip : flips j = true) (hlast : ∀ k, j < k → flips k = false) :
    carryChainAndZero m (inputOfFlips m x flips) = fun _ => sideColor j := by
  rw [carryChainAndZero, inputOfFlips_update_zero,
    carryChain_inputOfFlips_last m x flips j hflip hlast,
    carryChain_inputOfFlips_last m false flips j hflip hlast]
  funext i
  match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private theorem inputOfFlips_differences {m : ℕ} (x : Bool) (flips other : Fin (2 * m) → Bool)
    {i : Fin (2 * m + 1)} (h : inputOfFlips m x flips i ≠ inputOfFlips m x other i) :
    ∃ j : Fin (2 * m), i = switchIndex j ∧ flips j ≠ other j := by
  simp only [inputOfFlips] at h
  split_ifs at h with h0 hpar
  · exact (h rfl).elim
  · refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_, fun he => h (congrArg Bool.not he)⟩
    simp only [switchIndex, ite_eq_left (show (i.val - 2) % 2 = 0 by omega)]
    omega
  · exact ⟨⟨i.val, by omega⟩, Fin.ext (by simp [switchIndex, hpar]), h⟩

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Cslib.Circuits.Frontier.Compiler

namespace Sharing

variable {σ : Signature} {n : ℕ} {c : Circuit σ n 2}

private def soleSlot (w : Signal c) (a : Slot c) : Prop :=
  ∀ t : Consumer c, consumed t = w ↔ t = .inl a

private theorem soleSlot_measure_lt (w : Signal c) {a : Slot c} (ha : soleSlot w a) :
    n + c.size - (Wire.gate a.val.1 : Wire n c.size).toNat <
      n + c.size - w.val.toNat := by
  have h : ((c.program.lines a.val.1).wires a.val.2).toNat <
      (Wire.gate a.val.1 : Wire n c.size).toNat := c.isOrdered_topology a.val.1 a.val.2
  have heq : (c.program.lines a.val.1).wires a.val.2 = w.val :=
    congrArg Subtype.val ((ha (.inl a)).2 rfl)
  have hbound := (Wire.gate a.val.1 : Wire n c.size).toNat_lt
  rw [heq] at h
  omega

open Classical in
/-- Follow a wire so long as its only reader is a gate. -/
private noncomputable def firstBranch (w : Signal c) : Signal c :=
  if h : ∃ a, soleSlot w a then
    firstBranch ⟨.gate h.choose.val.1, h.choose.property⟩
  else w
termination_by n + c.size - w.val.toNat
decreasing_by exact soleSlot_measure_lt w h.choose_spec

private theorem firstBranch_of_soleSlot (w : Signal c) {a : Slot c} (ha : soleSlot w a) :
    firstBranch w = firstBranch (⟨.gate a.val.1, a.property⟩ : Signal c) := by
  have h : ∃ a, soleSlot w a := ⟨a, ha⟩
  rw [firstBranch, dite_eq_left h]
  have eq : h.choose = a := Sum.inl.inj ((ha _).1 ((h.choose_spec _).2 rfl))
  subst a
  rfl

private theorem firstBranch_of_not_soleSlot (w : Signal c) (h : ¬ ∃ a, soleSlot w a) :
    firstBranch w = w := by
  rw [firstBranch, dite_eq_right h]

private theorem firstBranch_terminal (w : Signal c) :
    ¬ ∃ a, soleSlot (firstBranch w) a := by
  fun_induction firstBranch w with
  | case1 _ _ ih => exact ih
  | case2 _ h => exact h

private def outputSignal (o : Fin 2) : Signal c := consumed (.inr o)

private theorem output_terminal (o : Fin 2) : ¬ ∃ a, soleSlot (outputSignal (c := c) o) a :=
  fun ⟨_, ha⟩ => nomatch (ha (.inr o)).1 rfl

private theorem firstBranch_of_arg {g : Fin c.size} (hg : Reach c (.gate g))
    (a : Fin (σ.Arity (c.program.lines g).op)) :
    let v : Signal c := ⟨.gate g, hg⟩
    let w := consumed (.inl ⟨⟨g, a⟩, hg⟩)
    w = firstBranch w ∨ firstBranch w = firstBranch v := by
  let t : Slot c := ⟨⟨g, a⟩, hg⟩
  by_cases h : ∃ s, soleSlot (consumed (.inl t)) s
  · obtain ⟨s, hs⟩ := h
    obtain rfl : t = s := Sum.inl.inj ((hs (.inl t)).1 rfl)
    exact Or.inr (firstBranch_of_soleSlot _ hs)
  · exact Or.inl (firstBranch_of_not_soleSlot _ h).symm

/-- A change confined to one branch group is invisible at any other branch up to that group’s
first shared wire. If the bit at the shared wire agrees, the change is invisible downstream too. -/
private theorem trace_eq_outside_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z : Signal c) (k : ℕ)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (shared : z.val.toNat ≤ k → c.program.trace I x z.val = c.program.trace I y z.val)
    (w : Wire n c.size) (hw : Reach c w) (hwk : w.toNat ≤ k)
    (eligible : firstBranch ⟨w, hw⟩ = z → w = z.val) :
    c.program.trace I x w = c.program.trace I y w := by
  induction w using c.program.wire_induction with
  | input i =>
    by_cases he : Wire.input i = z.val
    · simpa only [he] using shared (he ▸ hwk)
    · exact inputs i hw (he ∘ eligible)
  | gate g ih =>
    by_cases he : Wire.gate g = z.val
    · simpa only [he] using shared (he ▸ hwk)
    · rw [Program.trace_gate, Program.trace_gate]
      refine congrArg _ (funext fun a =>
        ih a (.arg a hw) ((c.isOrdered_topology g a).le.trans hwk) fun ha => ?_)
      rcases firstBranch_of_arg hw a with h | h
      · exact congrArg Subtype.val (h.trans ha)
      · exact False.elim (he (eligible (h.symm.trans ha)))

private theorem eval_eq_of_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z : Signal c)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (shared : c.program.trace I x z.val = c.program.trace I y z.val) :
    c.eval I x = c.eval I y :=
  funext fun o => trace_eq_outside_branch I x y z (n + c.size) inputs (fun _ => shared)
    _ (.output o) (c.outputs o).toNat_lt.le fun he =>
      congrArg Subtype.val ((firstBranch_of_not_soleSlot _ (output_terminal o)).symm.trans he)

private theorem trace_eq_of_later_branch {U : Type} (I : Interpretation σ U)
    (x y : Fin n → U) (z v : Signal c)
    (inputs : ∀ i (hi : Reach c (.input i)), firstBranch ⟨.input i, hi⟩ ≠ z → x i = y i)
    (later : v.val.toNat < z.val.toNat)
    (terminal : ¬ ∃ a, soleSlot v a) :
    c.program.trace I x v.val = c.program.trace I y v.val :=
  trace_eq_outside_branch I x y z v.val.toNat inputs
    (fun h => False.elim (not_le_of_gt later h)) v.val v.property le_rfl fun h =>
      congrArg Subtype.val ((firstBranch_of_not_soleSlot v terminal).symm.trans h)

private theorem reachableInput_of_mem_support {m : ℕ} (d : Circuit σ n m) {i : Fin n}
    (w : Wire n d.size) (hw : Reach d w) (hi : i ∈ d.program.wireSupport w) :
    Reach d (.input i) := by
  induction w using d.program.wire_induction with
  | input j =>
    rw [Program.wireSupport_input, Finset.mem_singleton] at hi
    rwa [hi]
  | gate g ih =>
    change i ∈ d.program.trace (supportInterpretation σ n) (fun j => {j}) (.gate g) at hi
    rw [Program.trace_gate] at hi
    obtain ⟨a, ha⟩ := Finset.mem_biUnion.mp hi
    exact ih a (.arg a hw) ha.2

private def mainOutput (c : Circuit σ n 2) : Circuit σ n 1 :=
  c.comapOutputs (fun _ => 0)

private theorem mainReach_to_reach {w : Wire n c.size} (h : Reach (mainOutput c) w) :
    Reach c w :=
  @Reach.rec _ _ _ (mainOutput c) (fun w _ => Reach c w)
    (fun _ => Reach.output (c := c) 0) (fun a _ ih => Reach.arg (c := c) a ih) _ h

private theorem mainReach_consumer (w : Signal c) (h : Reach (mainOutput c) w.val) :
    w = outputSignal 0 ∨ ∃ a : Slot c, consumed (.inl a) = w ∧
      Reach (mainOutput c) (.gate a.val.1) := by
  rcases @Reach.casesOn _ _ _ (mainOutput c) (fun v _ =>
      v = c.outputs 0 ∨ ∃ a : Slot c, (consumed (.inl a)).val = v ∧
        Reach (mainOutput c) (.gate a.val.1)) _ h
      (fun _ => Or.inl rfl) (fun {g} a hg => Or.inr ⟨⟨⟨g, a⟩, mainReach_to_reach hg⟩, rfl, hg⟩)
    with he | ⟨a, ha, hg⟩
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr ⟨a, Subtype.ext ha, hg⟩

private theorem firstBranch_main (w : Signal c) (hw : Reach (mainOutput c) w.val) :
    Reach (mainOutput c) (firstBranch w).val := by
  fun_induction firstBranch w with
  | case1 w h ih =>
    rcases mainReach_consumer w hw with rfl | ⟨t, ht, hg⟩
    · exact False.elim (output_terminal 0 h)
    · have he : t = h.choose := Sum.inl.inj ((h.choose_spec (.inl t)).1 ht)
      exact ih (he ▸ hg)
  | case2 _ _ => exact hw

private abbrev Branch (c : Circuit σ n 2) := {w : Signal c // 2 ≤ fanout c w}

private theorem firstBranch_is_branch_or_output {w : Wire n c.size}
    (hw : Reach (mainOutput c) w) :
    2 ≤ fanout c (firstBranch ⟨w, mainReach_to_reach hw⟩) ∨
      firstBranch ⟨w, mainReach_to_reach hw⟩ = outputSignal 0 := by
  let s : Signal c := ⟨w, mainReach_to_reach hw⟩
  by_cases hz : 2 ≤ fanout c (firstBranch s)
  · exact Or.inl hz
  · have hc : fanout c (firstBranch s) = 1 := by have := fanout_pos (firstBranch s); omega
    have hsub := (Nat.card_eq_one_iff_unique.mp hc).1
    rcases mainReach_consumer _ (firstBranch_main s hw) with he | ⟨t, ht, _⟩
    · exact Or.inr he
    · exact False.elim (firstBranch_terminal s ⟨t, fun u =>
        ⟨fun hu => congrArg Subtype.val (hsub.elim ⟨u, hu⟩ ⟨.inl t, ht⟩), fun h => h ▸ ht⟩⟩)

private theorem card_branch_bound (hfan : c.FanInAtMost 2)
    (hreach : ∀ i, Reach c (.input i)) :
    n + Nat.card (Branch c) ≤ c.size + 2 := by
  let Gate := {g : Fin c.size // Reach c (.gate g)}
  have hsignal : n + Nat.card Gate ≤ Nat.card (Signal c) := by
    let embed : Fin n ⊕ Gate → Signal c
      | .inl i => ⟨.input i, hreach i⟩
      | .inr g => ⟨.gate g.val, g.property⟩
    simpa only [Nat.card_sum, Nat.card_fin] using Nat.card_le_card_of_injective embed <| by
      rintro (i | g) (j | h) he <;>
        simp only [embed, Subtype.mk.injEq, Wire.input.injEq, Wire.gate.injEq, reduceCtorEq] at he
      · exact congrArg Sum.inl he
      · exact congrArg Sum.inr (Subtype.ext he)
  have hjunction : Nat.card (Signal c) + Nat.card (Branch c) ≤ Nat.card (Slot c) + 2 := by
    rw [← Nat.card_sum, show Nat.card (Slot c) + 2 = Nat.card (Consumer c) by
      rw [Nat.card_sum, Nat.card_fin], ← Nat.card_congr (junctionEquiv c)]
    refine Nat.card_le_card_of_injective (fun w : Signal c ⊕ Branch c => match w with
      | .inl z => (⟨z, ⟨0, fanout_pos z⟩⟩ : Junction c)
      | .inr z => ⟨z.val, ⟨1, z.property⟩⟩) ?_
    rintro (u | u) (v | v) he
    · exact congrArg Sum.inl (congrArg Sigma.fst he)
    · exact (Nat.zero_ne_one (congrArg (·.2.val) he)).elim
    · exact (Nat.one_ne_zero (congrArg (·.2.val) he)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst he))
  have hslot : Nat.card (Slot c) ≤ Nat.card Gate * 2 := by
    simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective
      (fun a : Slot c => ((⟨a.val.1, a.property⟩ : Gate),
        Fin.castLE (Program.fanInAtMost_iff.mp hfan a.val.1) a.val.2)) <| by
      rintro ⟨⟨g, a⟩, _⟩ ⟨⟨g', a'⟩, _⟩ he
      obtain rfl : g = g' := congrArg (·.1.val) he
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (·.2.val) he))))
  have hgate : Nat.card Gate ≤ c.size := (Finite.card_subtype_le _).trans_eq (Nat.card_fin _)
  omega

end Sharing
end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

private theorem sideColor_adjacent {n : ℕ} (j : Fin n) :
    sideColor j.castSucc ≠ sideColor j.succ := by
  simp only [sideColor, Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
  lia

/-- Charge each adjacent pair to its lower label. At most one edge can enter and one can
leave a label: any other charged edge would put a higher, opposite-coloured label between two
of its occurrences. The maximum label receives no charge. -/
private theorem alternatingLabel_card {n : ℕ} (label : Fin (n + 1) → ℕ)
    (color : ∀ i j, label i = label j → sideColor i = sideColor j)
    (between : ∀ i j k, i < j → j < k → label i = label k → sideColor i ≠ sideColor j →
      label j < label i) :
    n + 2 ≤ 2 * (Finset.univ.image label).card := by
  classical
  let labels := Finset.univ.image label
  have mem (i : Fin (n + 1)) : label i ∈ labels := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne : labels.Nonempty := ⟨label 0, mem 0⟩
  let charge (j : Fin n) : ℕ × Bool :=
    (min (label j.castSucc) (label j.succ), decide (label j.castSucc < label j.succ))
  have adj (j : Fin n) : label j.castSucc ≠ label j.succ :=
    fun h => sideColor_adjacent j (color _ _ h)
  have inj : Function.Injective charge := by
    intro a b h
    wlog hab : a ≤ b generalizing a b
    · exact (this h.symm (le_of_not_ge hab)).symm
    by_contra hne
    have hgap : a.succ ≤ b.castSucc := lt_of_le_of_ne hab hne
    rcases (adj a).lt_or_gt with ha | ha <;> rcases (adj b).lt_or_gt with hb | hb <;>
      simp only [charge, min_eq_left, min_eq_right, ha.le, hb.le, decide_true, decide_false, ha, hb,
        not_lt_of_ge ha.le, not_lt_of_ge hb.le, Prod.mk.injEq, and_true, Bool.true_eq_false,
        Bool.false_eq_true, and_false] at h
    · exact not_lt_of_ge ha.le (between _ _ _ (by simp)
        (lt_of_le_of_ne hgap fun he => adj a (h.trans (congrArg label he).symm))
        h (sideColor_adjacent a))
    · exact not_lt_of_ge (h.le.trans hb.le) (between _ _ _
        (lt_of_le_of_ne hgap fun he => adj b ((congrArg label he).symm.trans h))
        (by simp) h (color _ _ h ▸ (sideColor_adjacent b).symm))
  have range (j : Fin n) :
      charge j ∈ (labels.erase (labels.max' hne)) ×ˢ (Finset.univ : Finset Bool) := by
    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ?_, Finset.mem_univ _⟩
    rcases (adj j).lt_or_gt with h | h <;> simp only [charge, min_eq_left, min_eq_right, h.le]
    · exact ⟨ne_of_lt (h.trans_le (Finset.le_max' _ _ (mem j.succ))), mem _⟩
    · exact ⟨ne_of_lt (h.trans_le (Finset.le_max' _ _ (mem j.castSucc))), mem _⟩
  have bound :=
    Finset.card_le_card_of_injOn (s := Finset.univ) charge (fun j _ => range j) inj.injOn
  have hcard := Finset.card_erase_add_one (Finset.max'_mem labels hne)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_product, Fintype.card_bool] at bound
  change n + 2 ≤ 2 * labels.card
  omega

end Cslib.Circuits.Boolean

namespace Cslib.Circuits.Boolean

open Cslib.Circuits.Frontier.Compiler Sharing

/-- Computing both an `m`-stage carry chain and its carry-in-zero cofactor needs at least
`3 * m - 1` gates of fan-in at most two. This adapts OpenGoat Note 3, Section 4,
for native circuits and arbitrary Boolean gate interpretations. -/
theorem carryChainAndZero_le_size {σ : Signature} {I : Interpretation σ Bool} {m : ℕ}
    (c : Circuit σ (2 * m + 1) 2) (hfan : c.FanInAtMost 2)
    (hc : c.Computes I (carryChainAndZero m)) : 3 * m - 1 ≤ c.size := by
  classical
  rcases m with _ | m
  · simp
  · have hreach (i) : Reach (mainOutput c) (.input i) :=
      reachableInput_of_mem_support (mainOutput c) _ (.output 0) <|
      (essentialAt_carryChain _ i).mem_support fun x y hxy =>
      (congrFun (hc x) 0).symm.trans ((c.program.trace_congr I _ _ _ hxy).trans (congrFun (hc y) 0))
    let root (i) : Signal c := firstBranch ⟨.input (switchIndex i), mainReach_to_reach (hreach _)⟩
    let input (s : Finset (Fin (2 * (m + 1)))) := inputOfFlips (m + 1) true fun i => decide (i ∈ s)
    let value (s : Finset (Fin (2 * (m + 1)))) (z : Signal c) := c.program.trace I (input s) z.val
    have agrees {s t z} (h : ∀ j, root j ≠ z → (j ∈ s ↔ j ∈ t)) (i : Fin _)
        (hi : Reach c (.input i)) (hi' : firstBranch ⟨.input i, hi⟩ ≠ z) :
        input s i = input t i := by
      by_contra hne
      obtain ⟨j, rfl, hne'⟩ := inputOfFlips_differences true _ _ hne
      exact hne' (by simpa only [decide_eq_decide] using h j hi')
    have evalEq {s t z} (h : ∀ k, root k ≠ z → (k ∈ s ↔ k ∈ t)) (hv : value s z = value t z) :
        c.eval I (input s) = c.eval I (input t) := eval_eq_of_branch I _ _ z (agrees h) hv
    have last (s : Finset (Fin (2 * (m + 1)))) {j} (hj : j ∈ s) (hmax : ∀ i ∈ s, i ≤ j) :
        c.eval I (input s) = fun _ => sideColor j := (hc _).trans <|
      carryChainAndZero_inputOfFlips_last true _ j (decide_eq_true hj)
        fun k hk => decide_eq_false fun hs => not_le_of_gt hk (hmax k hs)
    have one (j) := last {j} (j := j) (by simp) (by simp)
    have two {i j} (hij : i < j) := last {i, j} (j := j) (by simp) (by simp [hij.le])
    have flip (j) : value {j} (root j) ≠ value ∅ (root j) := fun he => by
      have hev := evalEq (fun k hk => by grind) he
      rw [one, hc, show input ∅ = inputOfFlips (m + 1) true (fun _ => false) by simp [input],
        carryChainAndZero_inputOfFlips_empty] at hev
      exact Bool.noConfusion ((congrFun hev 0).symm.trans (congrFun hev 1))
    have sameValue {i j} (h : root i = root j) : value {i} (root i) = value {j} (root i) :=
      (Bool.eq_not_of_ne (flip i)).trans (Bool.eq_not_of_ne (h.symm ▸ flip j)).symm
    have groupColor {i j} (h : root i = root j) : sideColor i = sideColor j := by
      simpa only [one] using congrFun (evalEq (fun k hk => by grind) (sameValue h)) 0
    have ordered {i j k} (hij : i < j) (hjk : j < k) (h : root i = root k)
        (hcolor : sideColor i ≠ sideColor j) : (root j).val.toNat < (root i).val.toNat :=
      lt_of_not_ge fun hle => by
        have hlt : (root i).val.toNat < (root j).val.toNat := lt_of_le_of_ne hle
          fun e => hcolor (groupColor (Subtype.ext (Wire.toNat_injective e)))
        have rem {u} : value {u, j} (root i) = value {u} (root i) :=
          trace_eq_of_later_branch I _ _ (root j) (root i)
            (agrees fun v hv => by grind) hlt (firstBranch_terminal _)
        have he := evalEq (fun u hu => by grind) (rem.trans ((sameValue h).trans rem.symm))
        rw [two hij, Finset.pair_comm, two hjk] at he
        exact hcolor ((groupColor h).trans (congrFun he 0).symm)
    let label (i : Fin ((2 * m + 1) + 1)) := (root i).val.toNat
    have hlabels := alternatingLabel_card label
      (fun _ _ h => groupColor (Subtype.ext (Wire.toNat_injective h)))
      (fun _ _ _ hij hjk h => ordered hij hjk (Subtype.ext (Wire.toNat_injective h)))
    have hcard : (Finset.univ.image label).card ≤ Nat.card (Branch c) + 1 := by
      let _ : Fintype (Branch c) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine (Finset.card_le_card (t := insert (outputSignal (c := c) 0).val.toNat
        (Finset.univ.image fun b : Branch c => b.val.val.toNat)) <|
        Finset.image_subset_iff.mpr fun i _ => ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      rcases firstBranch_is_branch_or_output (hreach (switchIndex i)) with hb | ho
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨root i, hb⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (·.val.toNat) ho))
    have hbound := card_branch_bound hfan fun i => mainReach_to_reach (hreach i)
    omega

/-- The least size of a circuit in the monotone basis jointly computing the carry chain
and its zero cofactor is `3 * m - 1` for every positive chain length. -/
theorem ecomplexity_carryChainAndZero (m : ℕ) (hm : 0 < m) :
    ecomplexity Monotone.interpretation (carryChainAndZero m) = ↑(3 * m - 1 : ℕ) := by
  refine le_antisymm ?_ (le_ecomplexity_iff.mpr fun c hc => ?_)
  · obtain ⟨c, hc, hsize, -⟩ := exists_circuit_carryChainAndZero m hm
    simpa only [hsize] using ecomplexity_le_of_computes c hc
  · exact_mod_cast carryChainAndZero_le_size c
      (c.fanInAtMost_of_arity_le Monotone.arity_le_two) hc

end Cslib.Circuits.Boolean
