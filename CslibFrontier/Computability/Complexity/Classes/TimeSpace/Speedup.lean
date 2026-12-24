/-
Copyright (c) 2026 Samuel Schlesinger, Vhalan Anandarajah, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vhalan Anandarajah, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog

/-!
# The time–space speedup for a machine on a virtual input

A machine running in time `T` and work space `S` is simulated in two-quantifier alternating time by
guessing configurations. The existential player writes `b = ⌊√T⌋ + 1` configurations of the
universal machine (`Turing.MultiTapeTM.Universal`), at distance `b` steps from one another. The
universal player picks one block, and the verifier recomputes that block of `b` steps and compares
the result with the next guessed configuration (`Cslib.Complexity.mem_SigmaTwoTIME_of_chain`).

This is the speedup lemma of [Kannan][Kannan1984], in the form of Arora and Barak ([AroraBarak09],
§5.4) and of
[Fortnow, Lipton, van Melkebeek and Viglas, Lemma 3.1][FortnowLiptonVanMelkebeekViglas2005].

The simulation reads the input through an oracle `look` (`Turing.MultiTapeTM.Universal.lookStep`),
not from the instance. The input of the simulated machine is then any word `ι a` that `look`
describes from a short parameter `P a`. The lower bound `NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})` needs
exactly this: it simulates a machine on an input padded to a polynomial length, without writing the
padding.

**The bound is weaker than the textbook one.** The verifier recomputes a block step by step, and
each step copies the whole configuration of `O(s + log n)` bits, so a block of `√T` steps costs
`√T · s` rather than `√T + s`. For a machine that reads its own instance,
`Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed` replaces the block check by the windowed
simulation and gets `√(t · (min s t + min (log n) (log t))) · log t`, which matches the textbook
`√(t s)` up to a logarithmic factor when `log n ≤ s ≤ t`.

## Main results

* `Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`: the speedup for a machine on an input
  described by an oracle, with an explicit cost bound.
* `Cslib.Complexity.mem_SigmaTwoTIME_succ_pow_of_virtualRun`: the same with polynomial bounds on
  the input length, the time, the space and the cost of a symbol.
* `Cslib.Complexity.mem_TISP_succ_pow_of_virtualRun`: the deterministic run on such an input, with
  polynomial bounds.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### Honest runs of the simulation -/

section Honest

variable {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (M : MultiTapeTM k Bool State)

/-- **Honest configurations.** Along the simulation of the description of a machine within the
space `s`, the configuration is encoded within `O(s + log n)` bits, at most one symbol is
emitted while the machine computes a single bit, and the input head stays on the input. -/
lemma honest_bounds {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    (eCfg ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).1).length ≤
        (12 * descLen (desc eS eBit M) + 40) * (s + (encNat y.length).length + 2) ∧
      ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).2.length ≤ 1 ∧
      ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).1.inputPos ≤
        y.length + 1 := by
  set d := desc eS eBit M
  have hsim := simulate_desc eS eBit M y j
  have hout : ((stepOut d (y.map eBit))^[j] (init d, [])).2 =
      (M.runFrom (M.initCfg y) j).output.map eBit := congrArg Prod.fst hsim
  refine ⟨?_, ?_, ?_⟩
  · have hc := length_eCfg_le_space d (y.map eBit) j
    have hσ : simSpace d (y.map eBit) j ≤ s :=
      (simSpace_desc eS eBit M y j).trans_le (space_le_of_runsInSpace hM.2.2 j)
    have hE := length_encNat_add_le y.length 1
    have hk := tapes_le d
    simp only [List.length_map] at hc
    change (eCfg (run d (y.map eBit) j)).length ≤ _
    nlinarith
  · rw [hout, List.length_map]
    simpa using (hM.output_runFrom_prefix j).length_le
  · simpa using (inv_iterate d (y.map eBit) j).1.inputPos

/-- Along the same simulation, the emitted symbols are encoded within `2 D + 1` bits for a
description of length `D`. -/
lemma length_encList_output_stepOut_le {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    (encList encUnary
        ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).2).length ≤
      2 * descLen (desc eS eBit M) + 1 := by
  obtain ⟨-, hlen, -⟩ := honest_bounds eS M hM j
  have h := length_encList_le encUnary
    ((stepOut (desc eS eBit M) (y.map eBit))^[j] (init (desc eS eBit M), [])).2
    (b := descLen (desc eS eBit M)) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using
        (inv_iterate (desc eS eBit M) (y.map eBit) j).2.2 o ho
  have := Nat.mul_le_mul_right (2 * descLen (desc eS eBit M) + 1) hlen
  omega

/-- Combined encoded configuration-output, tape-count, input-position, and output-length bounds
along any honest run of a `MultiTapeTM` deciding a Boolean predicate in space `s`. -/
theorem honest_cfg_bounds {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    let d := desc eS eBit M
    let c := (stepOut d (y.map eBit))^[j] (init d, [])
    (encProd eCfg (encList encUnary) c).length ≤
        (26 * descLen d + 84) * (s + (encNat y.length).length + 2) ∧
      c.1.workTapes.length ≤ descLen d ∧
      c.1.inputPos ≤ y.length + 1 ∧
      c.2.length ≤ 1 := by
  obtain ⟨hcfg, hout_len, hpos⟩ := honest_bounds eS M hM j
  have hlist := length_encList_output_stepOut_le eS M hM j
  refine ⟨?_, (inv_iterate (desc eS eBit M) (y.map eBit) j).1.tapes, hpos, hout_len⟩
  simp only [length_encProd]
  nlinarith

/-- The constant of the cost of honest steps, for a description of length `D`. -/
private def honestK (D : ℕ) : ℕ :=
  (2 * D + 1) * (D + 1) * (4 * D + 12 + 4 * (12 * D + 40)) + 4 * (12 * D + 40) + 2 * D + 12

/-- **The cost of honest steps.** Along the run with a faithful oracle of the description of a
machine within the space `s`, every step with the oracle costs, and every configuration with its
output is encoded within, `honestK` times the space, the oracle cost `L`, the length of the
parameter and the square of the length of the input length. -/
private lemma honest_cost {π : Type} {encP : π ↪ List Bool} {look : π × ℕ → Option ℕ}
    {TL SL : π × ℕ → ℕ} {p : π} {y : List Bool} {b : Bool} {T s L : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s)
    (hlook : ∀ q ≤ y.length + 1, look (p, q) = inputSymbol (y.map eBit) q)
    (hL : ∀ q ≤ y.length + 1, TL (p, q) + SL (p, q) ≤ L) (j : ℕ) :
    lookStepTime (desc eS eBit M) look TL SL
        (p, (lookStep (desc eS eBit M) look p)^[j] (init (desc eS eBit M), [])) ≤
      honestK (descLen (desc eS eBit M)) *
        (s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2) ∧
    (encProd encP (encProd eCfg (encList encUnary))
        (p, (lookStep (desc eS eBit M) look p)^[j] (init (desc eS eBit M), []))).length ≤
      honestK (descLen (desc eS eBit M)) *
        (s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2) := by
  have hlook' : ∀ q ≤ (y.map eBit).length + 1, look (p, q) = inputSymbol (y.map eBit) q := by
    simpa only [List.length_map] using hlook
  rw [lookStep_iterate_eq_stepOut (desc eS eBit M) look (x := y.map eBit) hlook' j]
  obtain ⟨hc, -, hpos⟩ := honest_bounds eS M hM j
  have hlist := length_encList_output_stepOut_le eS M hM j
  have hinv := inv_iterate (desc eS eBit M) (y.map eBit) j
  set d := desc eS eBit M
  set c := (stepOut d (y.map eBit))^[j] (init d, [])
  have htapes : c.1.workTapes.length ≤ descLen d := hinv.1.tapes
  have houts : c.2.length ≤ 2 * descLen d + 1 := (length_le_length_encList _ _).trans hlist
  have hsym : (eSym (look (p, c.1.inputPos))).length ≤ 2 := by
    rw [hlook _ hpos]; exact length_eSym_inputSymbol_le y _
  have hw := wTime_le_of_tapes_add_table_le d c.1 _ hsym (K := 2 * descLen d + 1)
    (by have := table_le d; omega)
  have hposE : (encNat c.1.inputPos).length ≤ (encNat y.length).length + 1 :=
    (length_encNat_mono hpos).trans
      (length_encNat_add_le y.length 1)
  have hL' := hL _ hpos
  have hsq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤
      4 * ((encNat y.length).length + 1) ^ 2 := by
    have h₁ : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ ((encNat y.length).length + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hE1 : (encNat y.length).length + 1 ≤ ((encNat y.length).length + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  obtain ⟨W, hW⟩ : ∃ W, W = s + (encP p).length + L + ((encNat y.length).length + 1) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hW]
  have hW1 : 1 ≤ W := by
    have := Nat.one_le_pow 2 ((encNat y.length).length + 1) (Nat.succ_pos _)
    omega
  have hsW : s + (encNat y.length).length + 2 ≤ 2 * W := by omega
  -- the inner factor of the step without the input
  have hinner : 4 * descLen d + 2 * (eCfg c.1).length + 12 ≤
      (4 * descLen d + 12 + 4 * (12 * descLen d + 40)) * W := by
    linarith [Nat.mul_le_mul_left (4 * descLen d + 12) hW1,
      Nat.mul_le_mul_left (12 * descLen d + 40) hsW]
  have hA := Nat.mul_le_mul_left ((2 * descLen d + 1) * (descLen d + 1)) hinner
  have hDW := Nat.mul_le_mul_left (2 * descLen d) hW1
  have h₀ : 0 ≤ (4 * (12 * descLen d + 40) + 2 * descLen d) * W := Nat.zero_le _
  have h₁ := Nat.mul_le_mul_left (12 * descLen d + 40) hsW
  unfold honestK
  simp only [lookStepTime, length_encProd]
  exact ⟨by linarith, by linarith⟩

end Honest

/-- The numeric core of the speedup: a block of `b + 1` steps of width `W + 1`, with
`b + 1 ≤ 2 (r + 1)` and `(r + 1) W ≤ C τ + C`, costs at most `4 K C (τ + 1)`. -/
private lemma speedup_arith {K b r W C τ : ℕ} (hb : b + 1 ≤ 2 * (r + 1)) (hW : 1 ≤ W)
    (hτ : (r + 1) * W ≤ C * τ + C) : K * ((b + 1) * (W + 1)) ≤ 4 * K * C * τ + 4 * K * C := by
  have h₁ : (b + 1) * (W + 1) ≤ (2 * (r + 1)) * (2 * W) := Nat.mul_le_mul hb (by omega)
  have h₂ : (2 * (r + 1)) * (2 * W) = 4 * ((r + 1) * W) := by ring
  calc K * ((b + 1) * (W + 1))
      ≤ K * (4 * (C * τ + C)) :=
        Nat.mul_le_mul_left K (h₁.trans (h₂ ▸ Nat.mul_le_mul_left 4 hτ))
    _ = 4 * K * C * τ + 4 * K * C := by ring

/-- The arithmetic of a checked block: with `X` the cost of a configuration (`X ≤ K W`), the
block of `b` steps with a counter of `z` bits (`(z + 1)² ≤ 4 W`) costs `O((b + 1) (W + 1))`. -/
private lemma block_arith {K W b z p X : ℕ} (hW : 1 ≤ W) (hp : p ≤ W) (hX : X ≤ K * W)
    (hz : (z + 1) ^ 2 ≤ 4 * W) :
    2 * p + 1 + (2 * X + 1 + (2 * z + 1)) + (b + 1) * (2 * (K * W) + (z + 1) ^ 2) +
        (2 * p + 1 + (2 * X + 1 + (2 * z + 1))) ≤
      (8 * K + 24) * ((b + 1) * (W + 1)) := by
  have _ := hW
  have hz1 : z + 1 ≤ (z + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h₃ : W + 1 ≤ (b + 1) * (W + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have h₄ := Nat.mul_le_mul_left K ((Nat.le_succ W).trans h₃)
  have h₅ : (b + 1) * (2 * (K * W) + (z + 1) ^ 2) ≤ (2 * K + 4) * ((b + 1) * (W + 1)) :=
    calc (b + 1) * (2 * (K * W) + (z + 1) ^ 2)
        ≤ (b + 1) * (2 * (K * W) + 4 * W) := by gcongr
      _ = (2 * K + 4) * ((b + 1) * W) := by ring
      _ ≤ (2 * K + 4) * ((b + 1) * (W + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ W))
  linarith

/-- The certificate: `b` configurations, each of cost `≤ K W`, and a counter of `z` bits. -/
private lemma cert_arith {K W b z X : ℕ} (hz : (z + 1) ^ 2 ≤ 4 * W)
    (hX : X ≤ b * (2 * (K * W) + 1)) :
    2 * z + 1 + X ≤ (8 * K + 24) * ((b + 1) * (W + 1)) := by
  have hz1 : z + 1 ≤ (z + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h₃ : W + 1 ≤ (b + 1) * (W + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have h₇ : b * W ≤ (b + 1) * (W + 1) := Nat.mul_le_mul (Nat.le_succ b) (Nat.le_succ W)
  have h₈ : b ≤ (b + 1) * (W + 1) :=
    (Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos W))
  nlinarith [Nat.mul_le_mul_left (2 * K) h₇]

/-- Blocks of `ofBits bw` steps compose. -/
private lemma iterate_lookRun {π : Type} (d : Desc) (look : π × ℕ → Option ℕ) (p : π)
    (bw : List Bool) (c : SCfg × List ℕ) (i : ℕ) :
    (fun s => lookRun d look (p, (s, bw)))^[i] c = (lookStep d look p)^[ofBits bw * i] c := by
  rw [Function.iterate_mul]
  rfl

/-- **The test of a chain's last state**: whether the output list of a state `(p, (c, o))` is
`[1]`, in linear time. -/
theorem computableInO_decide_one_eq_output {π X : Type} (eP : π ↪ List Bool)
    (eX : X ↪ List Bool) :
    ComputableInOWithOutput (fun x : π × (X × List ℕ) => decide ([1] = x.2.2))
      (encProd eP (encProd eX (encList encUnary))) encBool
      (fun x => (encProd eP (encProd eX (encList encUnary)) x).length)
      (fun x => (encProd eP (encProd eX (encList encUnary)) x).length) := by
  have h := (ComputableInOWithOutput.const (encIn := encProd eP (encProd eX (encList encUnary)))
    (encMid := encList encUnary) [1]).eq'
    (ComputableInOWithOutput.snd eP (encProd eX (encList encUnary))).snd'
  have h1 : (encList encUnary [1]).length ≤ 4 := by decide
  have h2 (x : π × (X × List ℕ)) : (encList encUnary x.2.2).length ≤
      (encProd eP (encProd eX (encList encUnary)) x).length := by
    enc_len
  refine h.mono 64 (fun x => ?_) (fun x => ?_)
  · nlinarith [h2 x]
  · enc_len

/-- The run with a symbol oracle is computable within bounds `R` and `B` that are at most any
bound on the time of a step and on the length of a configuration along the run. -/
private theorem exists_lookRun_inO_of_forall_le {π : Type} [Inhabited π] {eP : π ↪ List Bool}
    (d : Desc) (look : π × ℕ → Option ℕ) {TL SL : π × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd eP encNat) eSym TL SL) :
    ∃ R B : π × (SCfg × List ℕ) × List Bool → ℕ,
      ComputableInOWithOutput (lookRun d look)
        (encProd eP (encProd (encProd eCfg (encList encUnary)) encBits))
        (encProd eCfg (encList encUnary))
        (fun q => (encProd eP (encProd (encProd eCfg (encList encUnary)) encBits) q).length +
          (ofBits q.2.2 + 1) * (R q + B q + (q.2.2.length + 1) ^ 2))
        (fun q => (encProd eP (encProd (encProd eCfg (encList encUnary)) encBits) q).length +
          R q + B q) ∧
      ∀ (q : π × (SCfg × List ℕ) × List Bool) (K : ℕ),
        (∀ j, lookStepTime d look TL SL (q.1, (lookStep d look q.1)^[j] q.2.1) ≤ K ∧
          (encProd eP (encProd eCfg (encList encUnary))
            (q.1, (lookStep d look q.1)^[j] q.2.1)).length ≤ K) →
        R q ≤ K ∧ B q ≤ K :=
  ⟨fun q => (Finset.range (ofBits q.2.2 + 1)).sup fun k =>
      lookStepTime d look TL SL (q.1, (lookStep d look q.1)^[k] q.2.1),
    fun q => (Finset.range (ofBits q.2.2 + 1)).sup fun k =>
      (encProd eP (encProd eCfg (encList encUnary)) (q.1, (lookStep d look q.1)^[k] q.2.1)).length,
    lookRun_inO d look hlook
      (fun q _ hk => Finset.le_sup (f := fun k =>
        lookStepTime d look TL SL (q.1, (lookStep d look q.1)^[k] q.2.1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (fun q _ hk => Finset.le_sup (f := fun k =>
        (encProd eP (encProd eCfg (encList encUnary))
          (q.1, (lookStep d look q.1)^[k] q.2.1)).length)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))),
    fun _ _ h => ⟨Finset.sup_le fun k _ => (h k).1, Finset.sup_le fun k _ => (h k).2⟩⟩

variable {α : Type} {enc : α ↪ List Bool}

/-- **The speedup by a virtual run.** Let `M` compute the bit `g a` from the input `ι a` within
the time `T a` and the work space `S a`, and let the input be available through an oracle `look`
on a linear parameter `P a`, faithful on the positions the input head reaches and within the
cost `L a`. Then `{a | g a}` is in `Σ₂TIME(τ)` for every `τ` with
`(√T + 1) · (S + |P| + L + (log |ι a|)² + (log T)²) = O(τ)`: the existential player writes `√T`
configurations at distance `√T` steps, and the universal player checks one block of `√T` steps.
The logarithm is of the length `|ι a|` of the simulated input, not of the length `n = |enc a|` of
the instance; for a virtually padded input `|ι a|` is much larger than `n`. -/
theorem mem_SigmaTwoTIME_of_virtualRun {π : Type} [Inhabited π] {eP : π ↪ List Bool} {k : ℕ}
    {State : Type} [Finite State] {M : MultiTapeTM k Bool State} {ι : α → List Bool}
    {g : α → Bool} {T S : α → ℕ} (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [g a] (T a) (S a))
    {P : α → π}
      (hP : ComputableInOWithOutput P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd eP encNat) eSym TL SL)
    (hlookEq : ∀ a q, q ≤ (ι a).length + 1 → look (P a, q) = inputSymbol ((ι a).map eBit) q)
    {L : α → ℕ} (hL : ∀ a q, q ≤ (ι a).length + 1 → TL (P a, q) + SL (P a, q) ≤ L a)
    {τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ a, (Nat.sqrt (T a) + 1) * (S a + (eP (P a)).length + L a +
      ((ι a).length.size + 1) ^ 2 + ((T a).size + 1) ^ 2) ≤ C * τ (enc a).length + C) :
    {a | g a = true} ∈ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := desc eS eBit M
  let K := honestK (descLen d)
  -- the bounds of a block from a configuration
  obtain ⟨R, B, hrun, hRB⟩ := exists_lookRun_inO_of_forall_le d look hlook
  have hnext := hrun.prod (ComputableInOWithOutput.const (encMid := encBool) true)
  -- the test: the output is the bit `1`
  have hgoal := computableInO_decide_one_eq_output eP eCfg
  refine mem_SigmaTwoTIME_of_chain (eS := encProd eCfg (encList encUnary)) (t := τ)
    (s₀ := (init d, [])) (next := lookRun d look) hP hnext hgoal ?_ ?_
  · intro a bw m h
    rw [iterate_lookRun] at h
    have hfaith : ∀ q ≤ ((ι a).map eBit).length + 1,
        look (P a, q) = inputSymbol ((ι a).map eBit) q := by
      simpa only [List.length_map] using hlookEq a
    rw [lookStep_iterate_eq_stepOut d look hfaith] at h
    have hsim := congrArg Prod.fst (simulate_desc eS eBit M (ι a) (ofBits bw * m))
    simp only [simulate] at hsim
    rw [hsim] at h
    have h' : [1] = (M.runFrom (M.initCfg (ι a)) (ofBits bw * m)).output.map eBit :=
      of_decide_eq_true h
    obtain ⟨b, hb, h1⟩ := List.map_eq_singleton_iff.mp h'.symm
    have hpre := (hM a).output_runFrom_prefix (ofBits bw * m)
    rw [hb] at hpre
    have hbg : b = g a := by
      have := hpre.eq_of_length (by simp)
      simpa using this
    change g a = true
    rw [← hbg]
    cases b
    · exact absurd h1 (by decide)
    · rfl
  · refine ⟨4 * (8 * K + 24) * C + 1, fun a ha => ?_⟩
    have ha : g a = true := ha
    have hfaith : ∀ q ≤ ((ι a).map eBit).length + 1,
        look (P a, q) = inputSymbol ((ι a).map eBit) q := by
      simpa only [List.length_map] using hlookEq a
    obtain ⟨W, hW⟩ : ∃ W, W = S a + (eP (P a)).length + L a +
        ((encNat (ι a).length).length + 1) ^ 2 + ((T a).size + 1) ^ 2 := ⟨_, rfl⟩
    have hCW : (Nat.sqrt (T a) + 1) * W ≤ C * τ (enc a).length + C := by
      rw [hW, length_encNat_eq_size]; exact hC a
    have hW1 : 1 ≤ W := by
      have := Nat.one_le_pow 2 ((T a).size + 1) (Nat.succ_pos _); omega
    have hcost : ∀ j, lookStepTime d look TL SL
          (P a, (lookStep d look (P a))^[j] (init d, [])) ≤ K * W ∧
        (encProd eP (encProd eCfg (encList encUnary))
          (P a, (lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := by
      intro j
      obtain ⟨h₁, h₂⟩ := honest_cost eS M (encP := eP) (hM a) (hlookEq a) (hL a) j
      have h₃ : K * (S a + (eP (P a)).length + L a + ((encNat (ι a).length).length + 1) ^ 2) ≤
          K * W := Nat.mul_le_mul_left _ (by omega)
      exact ⟨h₁.trans h₃, h₂.trans h₃⟩
    have hcfg : ∀ j, (encProd eCfg (encList encUnary)
        ((lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := fun j => by
      have := (hcost j).2
      enc_len at this ⊢
    set b := Nat.sqrt (T a) + 1 with hb
    have hob : ofBits b.bits = b := Nat.foldr_bit_bits b
    have hiter : ∀ i, (fun s => lookRun d look (P a, (s, b.bits)))^[i] (init d, []) =
        (lookStep d look (P a))^[b * i] (init d, []) := fun i => by
      rw [iterate_lookRun, hob]
    -- the final arithmetic
    have hfin : ∀ X, X ≤ (8 * K + 24) * ((b + 1) * (W + 1)) →
        X ≤ (4 * (8 * K + 24) * C + 1) * τ (enc a).length + (4 * (8 * K + 24) * C + 1) := by
      intro X hX
      have := speedup_arith (K := 8 * K + 24) (b := b) (r := Nat.sqrt (T a)) (by omega) hW1 hCW
      nlinarith
    have hKW : K * W ≤ (8 * K + 24) * ((b + 1) * (W + 1)) := by
      have h₁ : W ≤ (b + 1) * (W + 1) :=
        (Nat.le_succ W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      exact Nat.mul_le_mul (by omega) h₁
    -- the length of the counter
    have hz : (b.bits.length + 1) ^ 2 ≤ 4 * W := by
      have hbT : b ≤ T a + 1 := by have := Nat.sqrt_le_self (T a); omega
      have h₂ : (encNat b).length ≤ (encNat (T a)).length + 1 :=
        (length_encNat_mono hbT).trans
          (length_encNat_add_le (T a) 1)
      rw [length_encNat_eq_size (T a)] at h₂
      have h₅ : b.bits.length = (encNat b).length := rfl
      have h₃ : (b.bits.length + 1) ^ 2 ≤ ((T a).size + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h₄ : ((T a).size + 2) ^ 2 ≤ 4 * ((T a).size + 1) ^ 2 := by nlinarith
      omega
    refine ⟨b.bits, b, ?_, fun i hi => ?_, ?_, ?_⟩
    · -- the run accepts
      have hJ : T a ≤ b * b := (Nat.lt_succ_sqrt (T a)).le
      change decide ([1] = _) = true
      rw [hiter, lookStep_iterate_eq_stepOut d look hfaith]
      have hsim := congrArg Prod.fst (simulate_desc eS eBit M (ι a) (b * b))
      simp only [simulate] at hsim
      rw [hsim, ((hM a).runFrom_of_le hJ).2, ha]
      rfl
    · -- a checked block
      refine (hfin _ ?_).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)
      rw [hiter]
      dsimp only
      rw [hob]
      set c := (lookStep d look (P a))^[b * i] (init d, [])
      obtain ⟨hR, hB⟩ := hRB (P a, (c, b.bits)) (K * W) fun j => by
        change lookStepTime d look TL SL (P a, (lookStep d look (P a))^[j] c) ≤ K * W ∧
          (encProd eP (encProd eCfg (encList encUnary))
            (P a, (lookStep d look (P a))^[j] c)).length ≤ K * W
        rw [← Function.iterate_add_apply]; exact hcost _
      have hX : (encProd eCfg (encList encUnary) c).length ≤ K * W := hcfg (b * i)
      have hblk := block_arith (K := K) (b := b) (p := (eP (P a)).length) hW1 (by omega) hX hz
      have hmul : (b + 1) * (R (P a, (c, b.bits)) + B (P a, (c, b.bits)) +
          (b.bits.length + 1) ^ 2) ≤ (b + 1) * (2 * (K * W) + (b.bits.length + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (by omega)
      enc_len at hblk ⊢
    · -- the final test
      refine (hfin _ ?_).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)
      refine le_trans ?_ hKW
      change (encProd eP (encProd eCfg (encList encUnary)) (P a, _)).length ≤ K * W
      rw [hiter]
      exact (hcost _).2
    · -- the certificate
      apply hfin
      rw [length_encProd, encBits_apply]
      have hl := length_encList_le (encProd eCfg (encList encUnary))
        ((List.range b).map fun i => (fun s => lookRun d look (P a, (s, b.bits)))^[i + 1]
          (init d, [])) (b := K * W) fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        rw [hiter]
        exact hcfg _
      rw [List.length_map, List.length_range] at hl
      exact cert_arith hz hl

/-! ### Polynomial bounds -/

/-- `(size n + 1)² ≤ 8 * (n + 1)`. -/
theorem size_succ_sq_le_linear (n : ℕ) : (n.size + 1) ^ 2 ≤ 8 * (n + 1) := by
  have h1 : (n.size + 1) ^ 2 ≤ 4 * 2 ^ n.size := by
    induction n.size with
    | zero => decide
    | succ k ih =>
      rcases k with _ | k
      · decide
      · have := Nat.lt_two_pow_self (n := k + 1)
        have : (k + 1 + 1 + 1) ^ 2 = (k + 1 + 1) ^ 2 + 2 * k + 5 := by ring
        rw [pow_succ 2 (k + 1)]; omega
  have h2 : 2 ^ n.size ≤ 2 * (n + 1) := by
    simpa only [length_encNat_eq_size] using two_pow_length_encNat_le n
  omega

/-- Squaring `a ≤ D * (size n + 1)` yields `a² ≤ 8 * D² * (n + 1)`. -/
theorem sq_le_eight_mul_of_le_mul_size_succ {a D n : ℕ}
    (h : a ≤ D * (n.size + 1)) : a ^ 2 ≤ 8 * D ^ 2 * (n + 1) := by
  calc a ^ 2 ≤ (D * (n.size + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = D ^ 2 * (n.size + 1) ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * (8 * (n + 1)) := Nat.mul_le_mul_left _ (size_succ_sq_le_linear n)
    _ = 8 * D ^ 2 * (n + 1) := by ring

/-- Binary length of `A * (n + 1) ^ d + A` is linear in `n.size + 1`. -/
theorem size_mul_pow_add_le (A d n : ℕ) :
    (A * (n + 1) ^ d + A).size + 1 ≤ (2 * A + d + 2) * (n.size + 1) := by
  have h1 : (n + 1).size ≤ n.size + 1 := by nat_log
  have h2 : ((n + 1) ^ d).size ≤ d * (n + 1).size + 1 := by nat_log
  have h3 : (A * (n + 1) ^ d + A).size ≤ ((n + 1) ^ d).size + A + A := by
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · simp
    · nat_log
  have hd1 := Nat.mul_le_mul_left d h1
  have hA1 := Nat.le_mul_of_pos_right (2 * A + 2) (by omega : 0 < n.size + 1)
  have hr : (2 * A + d + 2) * (n.size + 1) = d * (n.size + 1) + (2 * A + 2) * (n.size + 1) := by
    ring
  omega

/-- A polynomially bounded number has a squared binary length that is linear. -/
private theorem sq_size_succ_le_of_le_mul_pow {K b n m : ℕ} (hm : m ≤ K * (n + 1) ^ b) :
    (m.size + 1) ^ 2 ≤ 8 * (2 * K + b + 2) ^ 2 * (n + 1) :=
  sq_le_eight_mul_of_le_mul_size_succ <|
    (Nat.add_le_add_right (Nat.size_le_size (hm.trans (Nat.le_add_right _ _))) 1).trans
      (size_mul_pow_add_le K b n)

/-- An oracle whose cost is independent of `x` cannot inspect past the framing of `x`, so
long enough inputs encode `ι x = []`. -/
private theorem virtual_nil_of_const_oracle {ι : List Bool → List Bool}
    {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd encBits encNat) eSym TL SL)
    (hlookEq : ∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j)
    {G : ℕ} (hL : ∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G) :
    ∃ B, ∀ x : List Bool, B ≤ x.length → ι x = [] := by
  obtain ⟨c, ⟨_, _, _, M_L, hML⟩, _⟩ := hlook
  refine ⟨c * (G + 1), fun x hx => ?_⟩
  have hrun (j : ℕ) (hj : j ≤ 1) :
      (M_L.runFrom (M_L.initCfg (delimit x)) (c * (G + 1))).output = eSym (look (x, j)) := by
    have hfin := (hML (x, j)).runFrom_of_le (J := c * (G + 1))
      (Nat.mul_le_mul_left c (by have := hL x j (by omega); omega))
    simpa only [encProd_apply, encBits_apply] using (M_L.matches_runFrom_append
      (delimit x) (encNat j) (by rw [length_delimit]; omega)).output.trans hfin.2
  have hinp := (hlookEq x 0 (by omega)).symm.trans
    ((eSym.injective ((hrun 0 (by omega)).symm.trans (hrun 1 le_rfl))).trans
      (hlookEq x 1 (by omega)))
  rcases hxnil : ι x with _ | _ <;> simp [inputSymbol, hxnil] at hinp ⊢

/-- When `D = 0`, a constant-cost oracle forces `ι x = []` on all long inputs, so `g` is
constant outside a finite set and `{x | g x = true}` lies in every `Σ₂TIME` class. -/
private theorem mem_SigmaTwoTIME_of_virtualRun_zero {k : ℕ} {State : Type}
    {M : MultiTapeTM k Bool State} {ι : List Bool → List Bool} {g : List Bool → Bool}
    {T S : List Bool → ℕ} (hM : ∀ x, M.ComputesInTimeAndSpace (ι x) [g x] (T x) (S x))
    {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd encBits encNat) eSym TL SL)
    (hlookEq : ∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j)
    {G : ℕ} (hL : ∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G) (t : ℕ → ℕ) :
    {x | g x = true} ∈ SigmaTwoTIME encBits t := by
  obtain ⟨B, hnil⟩ := virtual_nil_of_const_oracle hlook hlookEq hL
  obtain ⟨cg, hgTM⟩ := computableInTimeAndSpace_of_exists_finite_ne (encIn := encBits)
    (encOut := encBool) ⟨g (List.replicate B false),
      (Set.finite_iUnion fun m : Fin B => List.finite_length_eq Bool m.val).subset fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x.length, Nat.lt_of_not_ge fun hge =>
          hx <| List.singleton_injective
            (((hnil x hge ▸ hM x).runFrom_of_le (le_max_left (T x) _)).2.symm.trans
              ((hnil (List.replicate B false) (by simp) ▸
                hM (List.replicate B false)).runFrom_of_le (le_max_right (T x) _)).2)⟩, rfl⟩⟩
  exact mem_SigmaTwoTIME_iff.mpr ⟨fun p => g p.1, 0,
    (ComputableInOWithOutput.of_bounds hgTM (cg + 1) (fun _ => by nlinarith)
      (fun _ => Nat.zero_le _)
      fun x => by rw [show (encBool (g x)).length = 1 from rfl]; nlinarith).comp_linear
        (ComputableInOWithOutput.fst encBits (encProd encBits encBits)), fun _ L _ =>
    ⟨fun h => ⟨List.replicate L false, List.length_replicate, fun _ _ => h⟩,
      fun ⟨_, _, hv⟩ => hv (List.replicate L false) List.length_replicate⟩⟩

/-- **The speedup by a virtual run, with polynomial bounds.** Let `M` compute the bit `g x` from an
input `ι x` of length `O(n ^ a)`, where `n` is the length of `x`, within time `O(n ^ (2 u))` and
work space `O(n ^ v)`, and let a symbol of `ι x` be computable from `x` and its position within time
and space `O(n ^ D)`. Then `{x | g x}` is in `Σ₂TIME(n ^ (u + v + D))`: the square root of the
time, times the space and the cost of a symbol. -/
theorem mem_SigmaTwoTIME_succ_pow_of_virtualRun {k : ℕ} {State : Type} [Finite State]
    {M : MultiTapeTM k Bool State} {ι : List Bool → List Bool} {g : List Bool → Bool}
    {T S : List Bool → ℕ} (hM : ∀ x, M.ComputesInTimeAndSpace (ι x) [g x] (T x) (S x))
    {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd encBits encNat) eSym TL SL)
    (hlookEq : ∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j)
    {G N Kt Ks a u v D : ℕ}
    (hL : ∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ D)
    (hN : ∀ x, (ι x).length ≤ N * (x.length + 1) ^ a)
    (hT : ∀ x, T x ≤ Kt * (x.length + 1) ^ (2 * u))
    (hS : ∀ x, S x ≤ Ks * (x.length + 1) ^ v) :
    {x | g x = true} ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ (u + v + D)) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact mem_SigmaTwoTIME_of_virtualRun_zero hM hlook hlookEq
      (fun x j hj => by simpa only [pow_zero, Nat.mul_one] using hL x j hj) _
  let DN := 8 * (2 * N + a + 2) ^ 2
  let DT := 8 * (2 * Kt + 2 * u + 2) ^ 2
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (T := T) (S := S)
    hM (ComputableInOWithOutput.of_eq (f := id) (encMid := encBits) fun _ => rfl)
    hlook hlookEq (L := fun x => G * (x.length + 1) ^ D) hL ?_
  let K := Ks + 1 + G + DN + DT
  refine ⟨(Kt + 1) * K, fun x => ?_⟩
  let n := x.length + 1
  let U := n ^ u
  let W := n ^ (v + D)
  have hflat : 1 ≤ U := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
  have hroot : (T x).sqrt + 1 ≤ (Kt + 1) * U := by
    have ht' : T x ≤ (Kt * U) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm u 2]
      exact (hT x).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero Kt))
    have hsqrt := Nat.sqrt_le_sqrt ht'
    rw [Nat.sqrt_eq'] at hsqrt
    nlinarith
  have hW (d : ℕ) (hd : d ≤ v + D) : n ^ d ≤ W := Nat.pow_le_pow_right (Nat.succ_pos x.length) hd
  have hw1 : n ≤ W := (pow_one n).symm ▸ hW 1 (by omega)
  have hspace := (hS x).trans (Nat.mul_le_mul_left Ks (hW v (by omega)))
  have hlen := (sq_size_succ_le_of_le_mul_pow (hN x)).trans (Nat.mul_le_mul_left DN hw1)
  have htlen := (sq_size_succ_le_of_le_mul_pow (hT x)).trans (Nat.mul_le_mul_left DT hw1)
  have hlook' := Nat.mul_le_mul_left G (hW D (by omega))
  have hsum : S x + x.length + G * n ^ D + ((ι x).length.size + 1) ^ 2 +
      ((T x).size + 1) ^ 2 ≤ K * W := by
    dsimp [K]
    nlinarith [show x.length ≤ W from (Nat.le_succ x.length).trans hw1]
  simp only [encBits_apply]
  calc
    _ ≤ ((Kt + 1) * U) * (K * W) := Nat.mul_le_mul hroot hsum
    _ = ((Kt + 1) * K) * n ^ (u + v + D) := by
      dsimp [U, W]
      rw [Nat.add_assoc, pow_add]
      ring
    _ ≤ _ := Nat.le_add_right _ _

/-! ### The deterministic run on a virtual input -/

section

variable {α : Type} {enc : α ↪ List Bool}

/-- **A virtual run, deterministically.** Let `M` compute the bit `g a` from the input `ι a` within
the time `T a` and the work space `S a`, let the input be available through an oracle `look` on a
parameter `P a`, faithful on the positions the input head reaches and within the cost `L a`, and let
the word `w a` write in binary a number of steps that is at least `T a`. Then `{a | g a}` is in
`TISP(t, s)` for all `t` and `s` that pay for the parameter, for the word and for that number of
steps, each of which copies a configuration of `O(S + log |ι a|)` bits and queries the oracle. -/
private theorem mem_TISP_of_virtualRun {π : Type} [Inhabited π] {eP : π ↪ List Bool} {k : ℕ}
    {State : Type} [Finite State] {M : MultiTapeTM k Bool State} {ι : α → List Bool}
    {g : α → Bool} {T S : α → ℕ} (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [g a] (T a) (S a))
    {P : α → π} {TP SP : α → ℕ} (hP : ComputableInOWithOutput P enc eP TP SP)
    {w : α → List Bool} {TW SW : α → ℕ} (hw : ComputableInOWithOutput w enc encBits TW SW)
    (hTw : ∀ a, T a ≤ ofBits (w a))
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd eP encNat) eSym TL SL)
    (hlookEq : ∀ a q, q ≤ (ι a).length + 1 → look (P a, q) = inputSymbol ((ι a).map eBit) q)
    {L : α → ℕ} (hL : ∀ a q, q ≤ (ι a).length + 1 → TL (P a, q) + SL (P a, q) ≤ L a)
    {t s : ℕ → ℕ}
    (ht : ∃ C, ∀ a, TP a + TW a + (ofBits (w a) + 1) * ((enc a).length + (eP (P a)).length +
      S a + L a + ((ι a).length.size + 1) ^ 2 + ((w a).length + 1) ^ 2) ≤
        C * t (enc a).length + C)
    (hs : ∃ C, ∀ a, SP a + SW a + ((enc a).length + (eP (P a)).length + S a + L a +
      ((ι a).length.size + 1) ^ 2 + (w a).length) ≤ C * s (enc a).length + C) :
    {a | g a = true} ∈ TISP enc t s := by
  obtain ⟨Ct, hCt⟩ := ht
  obtain ⟨Cs, hCs⟩ := hs
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := desc eS eBit M
  let K := honestK (descLen d)
  obtain ⟨R, B, hrun, hRB⟩ := exists_lookRun_inO_of_forall_le d look hlook
  have hin := hP.prod ((ComputableInOWithOutput.const (encIn := enc)
    (encMid := encProd eCfg (encList encUnary)) (init d, [])).prod hw)
  have hall := (computableInO_decide_one_eq_output eP eCfg).comp' (hP.prod (hrun.comp' hin))
  have hg (a : α) : decide ([1] = (lookRun d look (P a, ((init d, []), w a))).2) = g a := by
    have hfaith : ∀ q ≤ ((ι a).map eBit).length + 1,
        look (P a, q) = inputSymbol ((ι a).map eBit) q := by
      simpa only [List.length_map] using hlookEq a
    change decide ([1] = ((lookStep d look (P a))^[ofBits (w a)] (init d, [])).2) = g a
    rw [lookStep_iterate_eq_stepOut d look hfaith]
    have hsim := congrArg Prod.fst (simulate_desc eS eBit M (ι a) (ofBits (w a)))
    simp only [simulate] at hsim
    rw [hsim, ((hM a).runFrom_of_le (hTw a)).2]
    cases g a <;> rfl
  have hfinal := hall.of_enc_eq (encC := encBool) (g := g) fun a => congrArg encBool (hg a).symm
  rw [mem_TISP_iff_computableInO, indicator_eq_iff.mpr fun _ => Iff.rfl]
  refine hfinal.mono ((5 * K + 10) * (Ct + Cs + 1)) (fun a => ?_) fun a => ?_
  all_goals
    set n := (enc a).length with hn
    set p := (eP (P a)).length with hp
    set z := (w a).length with hz
    set W := S a + p + L a + ((ι a).length.size + 1) ^ 2 with hW
    have hcost (j : ℕ) : lookStepTime d look TL SL
          (P a, (lookStep d look (P a))^[j] (init d, [])) ≤ K * W ∧
        (encProd eP (encProd eCfg (encList encUnary))
          (P a, (lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := by
      have h := honest_cost eS M (encP := eP) (hM a) (hlookEq a) (hL a) j
      rw [length_encNat_eq_size] at h
      exact h
    have hstate (j : ℕ) : (encProd eCfg (encList encUnary)
        ((lookStep d look (P a))^[j] (init d, []))).length ≤ K * W := by
      have := (hcost j).2
      enc_len at this ⊢
    obtain ⟨hR, hB⟩ := hRB (P a, ((init d, []), w a)) (K * W) hcost
    have hI : (encProd eP (encProd (encProd eCfg (encList encUnary)) encBits)
        (P a, ((init d, []), w a))).length ≤ 2 * p + 2 + 2 * (K * W) + z := by
      have : (encProd eCfg (encList encUnary) (init d, [])).length ≤ K * W := hstate 0
      enc_len at this ⊢
    have hO : (encProd eP (encProd eCfg (encList encUnary))
        (P a, lookRun d look (P a, ((init d, []), w a)))).length ≤ 2 * p + 1 + K * W := by
      have : (encProd eCfg (encList encUnary)
          (lookRun d look (P a, ((init d, []), w a)))).length ≤ K * W := hstate (ofBits (w a))
      enc_len at this ⊢
    have hW1 : 1 ≤ ((ι a).length.size + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  · set V := n + p + S a + L a + ((ι a).length.size + 1) ^ 2 + (z + 1) ^ 2 with hV
    have hz1 : z + 1 ≤ (z + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hKW : K * W ≤ K * V := Nat.mul_le_mul_left _ (by omega)
    have hloop : (ofBits (w a) + 1) * (R (P a, ((init d, []), w a)) + B (P a, ((init d, []), w a)) +
        (z + 1) ^ 2) ≤ (2 * K + 1) * ((ofBits (w a) + 1) * V) := by
      rw [Nat.mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      have : (2 * K + 1) * V = 2 * (K * V) + V := by ring
      omega
    have hVm : V ≤ (ofBits (w a) + 1) * V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hrest : n + 4 * p + 3 + 3 * (K * W) + z ≤ (3 * K + 9) * ((ofBits (w a) + 1) * V) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hVm)
      have : (3 * K + 9) * V = 3 * (K * V) + 9 * V := by ring
      omega
    have hpay := Nat.mul_le_mul_left (5 * K + 10) (hCt a)
    have htwice : 2 * TP a + TW a ≤ (5 * K + 10) * (TP a + TW a) :=
      (show 2 * TP a + TW a ≤ 2 * (TP a + TW a) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    have hC : (5 * K + 10) * (Ct * t n + Ct) ≤ (5 * K + 10) * (Ct + Cs + 1) * (t n + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    dsimp only
    nlinarith
  · set U := n + p + S a + L a + ((ι a).length.size + 1) ^ 2 + z with hU
    have hKW : K * W ≤ K * U := Nat.mul_le_mul_left _ (by omega)
    have hrest : n + 4 * p + 3 + 5 * (K * W) + z ≤ (5 * K + 9) * U := by
      have : (5 * K + 9) * U = 5 * (K * U) + 9 * U := by ring
      omega
    have hpay := Nat.mul_le_mul_left (5 * K + 10) (hCs a)
    have htwice : 2 * SP a + SW a ≤ (5 * K + 10) * (SP a + SW a) :=
      (show 2 * SP a + SW a ≤ 2 * (SP a + SW a) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    have hC : (5 * K + 10) * (Cs * s n + Cs) ≤ (5 * K + 10) * (Ct + Cs + 1) * (s n + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith

end

/-- The cost of the run on a virtual input, as one polynomial: the sum of the lengths of the
input, the space and time of the symbol lookups, the length of the virtual input and the length of
the step counter is at most `Kv * (n + 1) ^ (v + D)`. -/
private lemma exists_padded_cost_bound {ι : List Bool → List Bool} {S : List Bool → ℕ}
    {G N Ks a u v D s₁ : ℕ} (hD : 0 < D) (hN : ∀ x, (ι x).length ≤ N * (x.length + 1) ^ a)
    (hS : ∀ x, S x ≤ Ks * (x.length + 1) ^ v) :
    ∃ Kv : ℕ, ∀ x : List Bool, x.length + x.length + S x + G * (x.length + 1) ^ D +
      ((ι x).length.size + 1) ^ 2 + (u * (x.length + 1).size + s₁ + 1) ^ 2 ≤
        Kv * (x.length + 1) ^ (v + D) := by
  set DN := 8 * (2 * N + a + 2) ^ 2 with hDN
  set Dz := 8 * (2 * 1 + 1 + 2) ^ 2 with hDz
  set Kv := 2 + Ks + G + DN + Dz * (u + s₁ + 1) ^ 2 with hKv
  refine ⟨Kv, fun x => ?_⟩
  set n := x.length with hn
  set X := n + 1 with hX
  have hX1 : 1 ≤ X := Nat.succ_pos n
  have hpow (j : ℕ) (hj : j ≤ v + D) : X ^ j ≤ X ^ (v + D) := Nat.pow_le_pow_right hX1 hj
  have hXD : X ≤ X ^ (v + D) := by
    have := hpow 1 (by omega)
    rwa [pow_one] at this
  have hSx : S x ≤ Ks * X ^ (v + D) := (hS x).trans (Nat.mul_le_mul_left _ (hpow v (by omega)))
  have hLx : G * X ^ D ≤ G * X ^ (v + D) := Nat.mul_le_mul_left _ (hpow D (by omega))
  have hι : ((ι x).length.size + 1) ^ 2 ≤ DN * X ^ (v + D) :=
    (sq_size_succ_le_of_le_mul_pow (hN x)).trans (Nat.mul_le_mul_left _ hXD)
  have hz : (u * X.size + s₁ + 1) ^ 2 ≤ Dz * (u + s₁ + 1) ^ 2 * X ^ (v + D) := by
    have h1 : u * X.size + s₁ + 1 ≤ (u + s₁ + 1) * (X.size + 1) := by nlinarith
    have h2 : (X.size + 1) ^ 2 ≤ Dz * X :=
      sq_size_succ_le_of_le_mul_pow (K := 1) (b := 1) (n := n) (m := X) (by simp [hX])
    calc (u * X.size + s₁ + 1) ^ 2 ≤ ((u + s₁ + 1) * (X.size + 1)) ^ 2 :=
          Nat.pow_le_pow_left h1 2
      _ = (u + s₁ + 1) ^ 2 * (X.size + 1) ^ 2 := mul_pow _ _ _
      _ ≤ (u + s₁ + 1) ^ 2 * (Dz * X) := Nat.mul_le_mul_left _ h2
      _ ≤ (u + s₁ + 1) ^ 2 * (Dz * X ^ (v + D)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXD)
      _ = Dz * (u + s₁ + 1) ^ 2 * X ^ (v + D) := by ring
  have hnn : n ≤ X ^ (v + D) := (Nat.le_succ n).trans hXD
  have e : Kv * X ^ (v + D) = 2 * X ^ (v + D) + Ks * X ^ (v + D) + G * X ^ (v + D) +
      DN * X ^ (v + D) + Dz * (u + s₁ + 1) ^ 2 * X ^ (v + D) := by
    rw [hKv]
    ring
  rw [e]
  omega

/-- **A virtual run, deterministically, with polynomial bounds.** There is a degree `c` such that
the following holds for every `D ≥ c`. Let `M` compute the bit `g x` from an input `ι x` of length
`O(n ^ a)`, where `n` is the length of `x`, within time `O(n ^ u)` and work space `O(n ^ v)`, and
let a symbol of `ι x` be computable from `x` and its position within time and space `O(n ^ D)`.
Then `{x | g x}` is in `TISP(n ^ (u + v + D), n ^ (v + D))`: the run goes on for the number of steps
written by a counter of `O(log n)` bits, which is computable within degree `c`. -/
theorem mem_TISP_succ_pow_of_virtualRun : ∃ c : ℕ, ∀ {k : ℕ} {State : Type} [Finite State]
    {M : MultiTapeTM k Bool State} {ι : List Bool → List Bool} {g : List Bool → Bool}
    {T S : List Bool → ℕ}, (∀ x, M.ComputesInTimeAndSpace (ι x) [g x] (T x) (S x)) →
    ∀ {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ},
    ComputableInOWithOutput look (encProd encBits encNat) eSym TL SL →
    (∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j) →
    ∀ {G N Kt Ks a u v D : ℕ}, c ≤ D →
    (∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ D) →
    (∀ x, (ι x).length ≤ N * (x.length + 1) ^ a) →
    (∀ x, T x ≤ Kt * (x.length + 1) ^ u) →
    (∀ x, S x ≤ Ks * (x.length + 1) ^ v) →
    {x | g x = true} ∈
      TISP encBits (fun n => (n + 1) ^ (u + v + D)) fun n => (n + 1) ^ (v + D) := by
  obtain ⟨c, hc0, hc⟩ := exists_computableInO_replicate_size
  refine ⟨c, ?_⟩
  intro k State _ M ι g T S hM look TL SL hlook hlookEq G N Kt Ks a u v D hcD hL hN hT hS
  have hD : 0 < D := hc0.trans_le hcD
  set s₁ := Kt.size with hs₁
  have hw :
    ComputableInOWithOutput
    (fun x : List Bool => List.replicate (u * (x.length + 1).size + s₁) true)
      encBits encBits (fun x => x.length + (x.length + 1) ^ c)
      fun x => x.length + (x.length + 1) ^ c :=
    (hc u s₁).comp' ComputableInOWithOutput.lengthUnary
  set A := 2 ^ u * 2 ^ s₁ with hA
  obtain ⟨Kv, hV⟩ := exists_padded_cost_bound (G := G) (u := u) (s₁ := s₁) hD hN hS
  have hP :
    ComputableInOWithOutput (fun x : List Bool => x) encBits encBits (fun x => (encBits x).length)
      fun x => (encBits x).length := ComputableInOWithOutput.of_eq fun _ => rfl
  refine mem_TISP_of_virtualRun (enc := encBits) (eP := encBits) (ι := ι) (g := g) (T := T)
    (S := S) hM hP hw ?_ hlook hlookEq (L := fun x => G * (x.length + 1) ^ D) hL ?_ ?_
  · -- the counter writes enough steps
    intro x
    set n := x.length with hn
    have h1 := ofBits_replicate_true (u * (n + 1).size + s₁)
    have h2 := (polynomialPaddingPower_bounds u n).1
    have : Kt + 1 ≤ 2 ^ s₁ := Nat.lt_size_self Kt
    have h4 : (n + 1) ^ u * (Kt + 1) ≤ 2 ^ (u * (n + 1).size + s₁) := by nat_log
    have h5 : 1 ≤ (n + 1) ^ u := Nat.pow_pos (Nat.succ_pos _)
    have := hT x
    nlinarith
  · -- the time
    refine ⟨3 + A * Kv, fun x => ?_⟩
    simp only [encBits_apply, List.length_replicate]
    set n := x.length with hn
    set X := n + 1 with hX
    have hX1 : 1 ≤ X := Nat.succ_pos n
    have hE (j : ℕ) (hj : j ≤ u + v + D) : X ^ j ≤ X ^ (u + v + D) :=
      Nat.pow_le_pow_right hX1 hj
    have hnX : n + (n + X ^ c) ≤ 3 * X ^ (u + v + D) := by
      have h1 := hE 1 (by omega)
      have h2 := hE c (by omega)
      rw [pow_one] at h1
      omega
    have hsteps : ofBits (List.replicate (u * X.size + s₁) true) + 1 ≤ A * X ^ u := by
      rw [ofBits_replicate_true, pow_add, hA, Nat.mul_assoc, Nat.mul_comm (2 ^ s₁),
        ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (polynomialPaddingPower_bounds u n).2
    have hVx : n + n + S x + G * X ^ D + ((ι x).length.size + 1) ^ 2 +
        (u * X.size + s₁ + 1) ^ 2 ≤ Kv * X ^ (v + D) := hV x
    have hprod := Nat.mul_le_mul hsteps hVx
    have hE' : A * X ^ u * (Kv * X ^ (v + D)) = A * Kv * X ^ (u + v + D) := by
      rw [Nat.add_assoc, pow_add]
      ring
    rw [hE'] at hprod
    have h3 : (3 + A * Kv) * X ^ (u + v + D) = 3 * X ^ (u + v + D) + A * Kv * X ^ (u + v + D) :=
      Nat.add_mul _ _ _
    change n + (n + X ^ c) + (ofBits (List.replicate (u * X.size + s₁) true) + 1) *
      (n + n + S x + G * X ^ D + ((ι x).length.size + 1) ^ 2 + (u * X.size + s₁ + 1) ^ 2) ≤
        (3 + A * Kv) * X ^ (u + v + D) + (3 + A * Kv)
    omega
  · -- the space
    refine ⟨3 + Kv, fun x => ?_⟩
    simp only [encBits_apply, List.length_replicate]
    set n := x.length with hn
    set X := n + 1 with hX
    have hX1 : 1 ≤ X := Nat.succ_pos n
    have hE (j : ℕ) (hj : j ≤ v + D) : X ^ j ≤ X ^ (v + D) := Nat.pow_le_pow_right hX1 hj
    have h1 := hE 1 (by omega)
    have h2 := hE c (by omega)
    rw [pow_one] at h1
    have hz1 : u * X.size + s₁ ≤ (u * X.size + s₁ + 1) ^ 2 := by
      have := Nat.le_self_pow two_ne_zero (u * X.size + s₁ + 1)
      omega
    have hVx : n + n + S x + G * X ^ D + ((ι x).length.size + 1) ^ 2 +
        (u * X.size + s₁ + 1) ^ 2 ≤ Kv * X ^ (v + D) := hV x
    have h3 : (3 + Kv) * X ^ (v + D) = 3 * X ^ (v + D) + Kv * X ^ (v + D) := Nat.add_mul _ _ _
    change n + (n + X ^ c) + (n + n + S x + G * X ^ D + ((ι x).length.size + 1) ^ 2 +
      (u * X.size + s₁)) ≤ (3 + Kv) * X ^ (v + D) + (3 + Kv)
    omega

end Cslib.Complexity
