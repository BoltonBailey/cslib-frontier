/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The universal machine

The universal function takes a description of a multi-tape machine, an input given by symbol
numbers, and a number of steps in binary, and returns the output of the described machine after
that many steps and whether it has halted by then. One machine computes it for every multi-tape
machine, whatever its number of work tapes, states and symbols
(`Turing.MultiTapeTM.Universal.universal_desc`).

For `t` steps, a description of encoded length `D`, an input of encoded length `N`, and a binary
clock of length `L`, the time certificate is
`O((t + 1) * (stepBound D N t + runBound D N t + (L + 1)^2) + (I + 1)^2)`,
where `I` is the complete encoded input length. The space certificate is `O(runBound D N t + I)`.
The simulation iterates a step, counting down `t` in binary, and keeps the description, the input,
the configuration and the output so far. The setup term is included even when the clock is zero.

## Main definitions

* `Turing.MultiTapeTM.Universal.universal`: the universal function.

## Main results

* `Turing.MultiTapeTM.Universal.computableInO_universal`: the time and space of the universal
  function.
* `Turing.MultiTapeTM.Universal.universal_desc`: on descriptions of machines, it returns their
  output.
-/

namespace Turing.MultiTapeTM.Universal

/-- The output and halt flag for a machine description, input and step count. -/
@[expose] public def universal (i : Desc × List ℕ × ℕ) : List ℕ × Bool :=
  let (d, x, t) := i
  simulate d x t

/-- The encoding of inputs of the universal function, with the number of steps in binary. -/
public abbrev eIn : Desc × List ℕ × ℕ ↪ List Bool :=
  encPair eDesc (encPair (encList encUnary) encNat)

/-- The encoding of outputs of the universal function. -/
public abbrev eOut : List ℕ × Bool ↪ List Bool := encPair (encList encUnary) encBool

/-- The state of the simulation: the context of a step and the output so far. -/
public abbrev eRun : Ctx × List ℕ ↪ List Bool := encPair eCtx (encList encUnary)

/-- A round of the simulation: a step, collecting the emitted symbol. -/
@[expose] public def round (s : Ctx × List ℕ) : Ctx × List ℕ :=
  let ctx := s.1
  let next := stepOut ctx.desc ctx.input (ctx.cfg, s.2)
  (((ctx.desc, ctx.input), next.1), next.2)

lemma round_iterate (d : Desc) (x : List ℕ) (k : ℕ) :
    round^[k] (((d, x), init d), []) =
      (((d, x), ((stepOut d x)^[k] (init d, [])).1), ((stepOut d x)^[k] (init d, [])).2) := by
  have h : Function.Semiconj (fun s : SCfg × List ℕ => (((d, x), s.1), s.2))
      (stepOut d x) round := fun _ => rfl
  exact (h.iterate_right k (init d, [])).symm

open ComputableInO

/-- A round, within the time of a step and linear space. -/
lemma round_inO : ComputableInO round eRun eRun (fun s => stepTime s.1 + (eRun s).length)
    fun s => (eRun s).length := by
  -- bridge for #862: tidy client of the plain `step_inO`
  have hstep := step_inO.comp' (fst eCtx (encList encUnary))
  refine .mono (by unfold round stepOut; dsimp only [Ctx.desc, Ctx.input, Ctx.cfg]; fun_prop)
    8 (fun s => ?_) fun s => ?_
  all_goals
    have h₁ := length_le_encPair_left eCtx (encList encUnary) s
    dsimp only [eRun] at *
    omega

lemma iterate_snoc_blank (k : ℕ) :
    (fun acc : List Tape => acc ++ [Tape.blank])^[k] [] = List.replicate k Tape.blank := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ']

lemma length_blanks (k : ℕ) : (encList eTape (List.replicate k Tape.blank)).length = 9 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, encList_cons, List.length_append, length_frame, ih]
    simp [Tape.blank]
    omega

/-- `n` blank work tapes, within time quadratic and space linear in `n`. -/
lemma blanks_inO : ComputableInO (fun n => List.replicate n Tape.blank) encUnary
    (encList eTape) (fun n => (n + 1) ^ 2) fun n => n + 1 := by
  have hstep := ((ComputableInDegree.snoc eTape).comp
    ((ComputableInDegree.fst (encList eTape) encBool).prod
      (ComputableInDegree.const Tape.blank))).inO_one
  have hacc (n i : ℕ) : (((List.replicate n true).take i).foldl
      (fun acc _ => acc ++ [Tape.blank]) []) = List.replicate (min i n) Tape.blank := by
    rw [List.foldl_const, iterate_snoc_blank, List.length_take, List.length_replicate]
  refine ((foldl (encA := encBool) (encL := encBits) (list := fun n => List.replicate n true)
    (step := fun acc _ => acc ++ [Tape.blank])
    (of_linear (.of_eq fun _ => rfl)) (const []) hstep
    (R := fun n => 18 * n + 4) (Q := fun n => 18 * n + 4) (B := fun n => 9 * n)
    (fun n i hi => ?_) (fun n i hi => ?_) (fun n i hi => ?_)).mono 64 (fun n => ?_)
      fun n => ?_).of_enc_eq fun n => ?_
  all_goals simp only [hacc, length_encPair, length_blanks, encUnary_apply, encBits_apply,
    List.length_replicate, encBool_apply, List.length_singleton] at *
  · omega
  · omega
  · omega
  · nlinarith
  · omega
  · rw [List.foldl_const, iterate_snoc_blank, List.length_replicate]

/-- The initial configuration, within time quadratic and space linear in the length of the
description. -/
public lemma init_inO : ComputableInO init eDesc eCfg (fun d => ((eDesc d).length + 1) ^ 2)
    fun d => (eDesc d).length + 1 := by
  have hf := (of_linear (.of_eq (f := fun d : Desc => (d.tapes, d.q₀, d.table)) (encIn := eDesc)
    (encMid := encPair encUnary (encPair encUnary (encList (encPair eKey eAct)))) fun _ => rfl))
  have hq := (ComputableInDegree.optionSome (enc₁ := encUnary) (enc := eSym)).inO_one
    |>.comp_linear hf.snd'.fst'
  have ht := blanks_inO.comp hf.fst'
  refine ((hq.prod ((const (encMid := encNat) 1).prod ht)).mono 4 (fun d => ?_)
    fun d => ?_).of_enc_eq fun _ => rfl
  all_goals
    have : d.tapes ≤ (eDesc d).length := by
      simp only [eDesc_apply, length_encPair, encUnary_apply, List.length_replicate]; omega
  · nlinarith
  · omega

/-- The bound on the state of the simulation after `t` steps: the context and the output. -/
public abbrev runBound (D N t : ℕ) : ℕ := 2 * ctxBound D N t + 1 + t * (2 * D + 1)

lemma ctxBound_mono {D N j j' : ℕ} (h : j ≤ j') : ctxBound D N j ≤ ctxBound D N j' := by
  unfold ctxBound cfgBound tapeBound
  gcongr

lemma length_eRun_le (d : Desc) (x : List ℕ) {k t : ℕ} (hk : k ≤ t) :
    (eRun (round^[k] (((d, x), init d), []))).length ≤
      runBound (descLen d) (encList encUnary x).length t := by
  obtain ⟨h₁, h₂, h₃⟩ := inv_iterate d x k
  have h₄ := (length_eCtx_le d x h₁).trans (ctxBound_mono hk)
  have h₅ := (length_encList_le encUnary _ (b := descLen d) fun o ho => by
    simpa using h₃ o ho).trans (Nat.mul_le_mul_right (2 * descLen d + 1) (h₂.trans hk))
  rw [round_iterate]
  simp only [length_encPair, runBound] at *
  omega

/-- **The time and space of the universal function**, for a description of length `D`, an input of
encoded length `N` and `t` steps: time `O((t + 1) * (stepBound D N t + runBound D N t))` and space
`O(runBound D N t)`, plus terms in the length of the encoded input. -/
public theorem computableInO_universal :
    ComputableInO universal eIn eOut
      (fun (d, x, t) =>
        let N := (encList encUnary x).length
        (t + 1) * (stepBound (descLen d) N t + runBound (descLen d) N t +
          ((encNat t).length + 1) ^ 2) + ((eIn (d, x, t)).length + 1) ^ 2)
      (fun (d, x, t) =>
        runBound (descLen d) (encList encUnary x).length t + (eIn (d, x, t)).length) := by
  have hd := fst eDesc (encPair (encList encUnary) encNat)
  have hx := (snd eDesc (encPair (encList encUnary) encNat)).fst'
  have ht := (snd eDesc (encPair (encList encUnary) encNat)).snd'
  have hinit := (((hd.prod hx).prod (init_inO.comp hd)).prod
    (const (encMid := encList encUnary) [])).of_enc_eq (encOut := eRun)
    (g := fun i : Desc × List ℕ × ℕ => (((i.1, i.2.1), init i.1), ([] : List ℕ))) fun _ => rfl
  let runSize (i : Desc × List ℕ × ℕ) :=
    runBound (descLen i.1) (encList encUnary i.2.1).length i.2.2
  have hiter := (ComputableInO.iterate (encB := eRun) (step := round) (n := fun i => i.2.2)
    ht hinit round_inO
    (R := fun i => stepBound (descLen i.1) (encList encUnary i.2.1).length i.2.2 + runSize i)
    (Q := runSize) (B := runSize)
    (fun i k hk => by
      have h₁ := length_eRun_le i.1 i.2.1 hk
      have h₂ := (stepTime_iterate_le i.1 i.2.1 k).trans (stepBound_mono le_rfl le_rfl hk)
      rw [round_iterate] at h₁
      simp only [round_iterate]
      exact Nat.add_le_add h₂ h₁)
    (fun i _ hk => length_eRun_le i.1 i.2.1 hk)
    (fun i _ hk => length_eRun_le i.1 i.2.1 hk))
  have hhalted := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    (fun b : Bool => !b)).inO_one.comp_linear
      ((ComputableInDegree.isSome encUnary).inO_one
      -- bridge for #862: tidy client of the plain `state_inO`
      |>.comp_linear (state_inO.comp_linear hiter.fst'.snd'))
  refine ((hiter.snd'.prod hhalted).mono 16 ?_ ?_).of_enc_eq ?_
  · rintro ⟨d, x, t⟩
    let i := (d, x, t)
    have h₁ := length_le_encPair_left eDesc (encPair (encList encUnary) encNat) i
    have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 2
    have h₃ : (eIn i).length + 1 ≤ ((eIn i).length + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    let stepCost := stepBound (descLen d) (encList encUnary x).length t
    let clockCost := ((encNat t).length + 1) ^ 2
    have h₄ := Nat.mul_le_mul_left (t + 1)
      (show stepCost + runSize i + runSize i + clockCost ≤
        2 * (stepCost + runSize i + clockCost) by omega)
    rw [Nat.mul_left_comm] at h₄
    dsimp only [i, eIn, descLen, runSize, stepCost, clockCost] at *
    omega
  · rintro ⟨d, x, t⟩
    have h₁ := length_le_encPair_left eDesc (encPair (encList encUnary) encNat) (d, x, t)
    have h₂ : (encNat t).length ≤ (eIn (d, x, t)).length :=
      (length_le_encPair_right _ _ (x, t)).trans (length_le_encPair_right _ _ (d, x, t))
    dsimp only [eIn, descLen, runSize] at *
    omega
  · rintro ⟨d, x, t⟩
    apply congrArg eOut
    simp only [universal, simulate, Function.comp_apply, round_iterate, Option.not_isSome]

/-- On the description of a machine, the universal function returns the numbered output of the
machine after the given number of steps, and whether it has halted. -/
public theorem universal_desc {k : ℕ} {Symbol S : Type} [Fintype S] [Fintype Symbol]
    (eS : S ↪ ℕ) (eY : Symbol ↪ ℕ) (tm : MultiTapeTM k Symbol S) (x : List Symbol) (t : ℕ) :
    universal (desc eS eY tm, x.map eY, t) =
      ((tm.runFrom (tm.initCfg x) t).output.map eY,
        (tm.runFrom (tm.initCfg x) t).state.isNone) :=
  simulate_desc eS eY tm x t

end Turing.MultiTapeTM.Universal
