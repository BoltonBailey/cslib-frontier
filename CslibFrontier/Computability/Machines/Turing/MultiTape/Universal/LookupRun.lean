/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Tactic.EncLen

/-!
# Running the simulation from a configuration, with an input oracle

`Turing.MultiTapeTM.Universal.lookStep d look p` is a step of the simulation of the machine
described by `d` that asks the *oracle* `look p` for the symbol under the input head instead of
reading an input list, and collects the emitted symbol. When the oracle answers as
`Turing.MultiTapeTM.Universal.inputSymbol x` does on the positions the input head can reach, its
runs are the runs of the simulation on `x`
(`Turing.MultiTapeTM.Universal.lookStep_iterate_eq_stepOut`). The oracle need not hold `x`: it can
compute the symbols of an input that is never written down, such as a padded input.

`Turing.MultiTapeTM.Universal.lookRun d look (p, (c, w))` runs `lookStep` from the configuration
`c` for the number of steps written in binary by `w`. It is computable from any configuration
within the time of the counter and of every step along the run
(`Turing.MultiTapeTM.Universal.lookRun_inO`), and a step costs the description lookup and the
configuration passes of `Turing.MultiTapeTM.Universal.stepWith_inO` plus one query to the oracle
(`Turing.MultiTapeTM.Universal.lookStep_inO`). Unlike `Turing.MultiTapeTM.Universal.simulate`,
neither starts from the initial configuration, so a run can be cut into blocks.

## Main definitions

* `Turing.MultiTapeTM.Universal.lookStep`: a step with an input oracle.
* `Turing.MultiTapeTM.Universal.lookStepTime`: its time bound.
* `Turing.MultiTapeTM.Universal.lookRun`: a binary number of steps from a configuration.

## Main results

* `Turing.MultiTapeTM.Universal.lookStep_iterate_eq_stepOut`: with a faithful oracle, the run of
  the simulation.
* `Turing.MultiTapeTM.Universal.lookStep_inO`, `Turing.MultiTapeTM.Universal.lookRun_inO`: the
  costs.
-/

public section

namespace Turing.MultiTapeTM.Universal

variable {π : Type} (d : Desc) (look : π × ℕ → Option ℕ)

/-! ### Steps with an input oracle -/

/-- A step of the machine described by `d`, asking the oracle `look p` for the symbol under the
input head at position `c.1.inputPos`, and appending the emitted symbol to the output `c.2`. -/
@[expose] def lookStep (p : π) (c : SCfg × List ℕ) : SCfg × List ℕ :=
  ((stepWith d c.1 (look (p, c.1.inputPos))).1,
    c.2 ++ (stepWith d c.1 (look (p, c.1.inputPos))).2.toList)

/-- With the right answer, a step with an oracle is a step of the simulation. -/
theorem lookStep_eq_stepOut {p : π} {x : List ℕ} {c : SCfg × List ℕ}
    (h : look (p, c.1.inputPos) = inputSymbol x c.1.inputPos) :
    lookStep d look p c = stepOut d x c := by
  simp only [lookStep, stepOut, step_eq_stepWith, h]

/-- **Runs with a faithful oracle.** If the oracle answers as `inputSymbol x` on the positions up
to `x.length + 1`, which are all the positions the input head reaches, the runs with the oracle
from the initial configuration are those of the simulation on `x`. -/
theorem lookStep_iterate_eq_stepOut {p : π} {x : List ℕ}
    (h : ∀ q ≤ x.length + 1, look (p, q) = inputSymbol x q) (j : ℕ) :
    (lookStep d look p)^[j] (init d, []) = (stepOut d x)^[j] (init d, []) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact lookStep_eq_stepOut d look (h _ (inv_iterate d x j).1.inputPos)

/-! ### The cost of a step -/

/-- The time bound of a step with the oracle, for an oracle within the time `TL` and the space
`SL`: the oracle query, the step without the input
(`Turing.MultiTapeTM.Universal.wTime`) and the length of the arguments. -/
@[expose] def lookStepTime (TL SL : π × ℕ → ℕ) (q : π × (SCfg × List ℕ)) : ℕ :=
  let (p, cfg, out) := q
  TL (p, cfg.inputPos) + SL (p, cfg.inputPos) +
    wTime ((d, cfg), look (p, cfg.inputPos)) + out.length + 1

private lemma length_eWCtx_le_wTime (c : WCtx) : (eWCtx c).length ≤ wTime c := by
  unfold wTime
  have h : 1 ≤ (c.cfg.workTapes.length + c.desc.table.length + 1) * ((eDesc c.desc).length + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  nlinarith

/-- The time of a step without the input, in the length of the description, of the configuration
and of the position of the input head, for any bound `K` on the number of work tapes and table
entries. -/
lemma wTime_le_of_tapes_add_table_le (d : Desc) (c : SCfg) (o : Option ℕ)
    (ho : (eSym o).length ≤ 2) {K : ℕ} (hK : c.workTapes.length + d.table.length + 1 ≤ K) :
    wTime ((d, c), o) ≤ K * (descLen d + 1) * (4 * descLen d + 2 * (eCfg c).length + 12) +
      ((encNat c.inputPos).length + 1) ^ 2 := by
  have hl : (eWCtx ((d, c), o)).length + 1 ≤ 4 * descLen d + 2 * (eCfg c).length + 12 := by
    enc_len [eWCtx, descLen]
  unfold wTime
  simp only [WCtx.cfg, WCtx.desc]
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hK (le_refl ((eDesc d).length + 1))) hl
  exact Nat.add_le_add_right h₂ _

variable {encP : π ↪ List Bool}

/-- **The cost of a step with an oracle**: if the oracle is computable within the time `TL` and
the space `SL`, a step is computable within the time `lookStepTime`, up to a constant, in the
length of the arguments as well. -/
theorem lookStep_inO {TL SL : π × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd encP encNat) eSym TL SL) :
    ComputableInOWithOutput (fun q : π × (SCfg × List ℕ) => lookStep d look q.1 q.2)
      (encProd encP (encProd eCfg (encList encUnary))) (encProd eCfg (encList encUnary))
      (fun q => (encProd encP (encProd eCfg (encList encUnary)) q).length +
        lookStepTime d look TL SL q)
      (fun q => (encProd encP (encProd eCfg (encList encUnary)) q).length +
        lookStepTime d look TL SL q) := by
  have hp := ComputableInOWithOutput.fst encP (encProd eCfg (encList encUnary))
  have hsnd := ComputableInOWithOutput.snd encP (encProd eCfg (encList encUnary))
  have hcfg := hsnd.fst'
  have hpos := (hcfg.of_enc_eq (encC := eCfgFields)
    (g := fun q : π × (SCfg × List ℕ) => (q.2.1.state, q.2.1.inputPos, q.2.1.workTapes))
    fun _ => rfl).snd'.fst'
  have hsw := stepWith_inO.comp' (((ComputableInOWithOutput.const
    (encIn := encProd encP (encProd eCfg (encList encUnary))) (encMid := eDesc) d).prod hcfg).prod
    (hlook.comp' (hp.prod hpos)))
  refine (hsw.fst'.prod (hsnd.snd'.listAppend' hsw.snd'.optionToList')).mono 16
    (fun ⟨p, cfg, out⟩ => ?_) fun ⟨p, cfg, out⟩ => ?_
  all_goals
    have hw := length_eWCtx_le_wTime ((d, cfg), look (p, cfg.inputPos))
    dsimp only [lookStepTime, Function.comp_apply, WCtx.desc, WCtx.cfg, WCtx.sym] at hw ⊢
    omega

/-! ### Runs from a configuration -/

/-- The run with the oracle from the configuration `c`, for the number of steps written in binary
by `w` (`Turing.MultiTapeTM.ofBits`). -/
@[expose] def lookRun (q : π × (SCfg × List ℕ) × List Bool) : SCfg × List ℕ :=
  let (p, c, w) := q
  (lookStep d look p)^[ofBits w] c

private lemma iterate_step_eq (p : π) (c : SCfg × List ℕ) (k : ℕ) :
    (fun s : π × (SCfg × List ℕ) => (s.1, lookStep d look s.1 s.2))^[k] (p, c) =
      (p, (lookStep d look p)^[k] c) := by
  have h : Function.Semiconj (Prod.mk p) (lookStep d look p)
      (fun s => (s.1, lookStep d look s.1 s.2)) := fun _ => rfl
  exact (h.iterate_right k c).symm

/-- **The cost of a run from a configuration.** If the oracle is computable within the time `TL`
and the space `SL`, and along the run from `c` for `ofBits w` steps every step is within the time
`R` (`Turing.MultiTapeTM.Universal.lookStepTime`) and every configuration with its output is encoded
within `B` bits, the run is computable within the arguments and, for every step, `R`, `B` and the
square of the length of the counter. -/
theorem lookRun_inO [Inhabited π] {R B : π × (SCfg × List ℕ) × List Bool → ℕ}
    {TL' SL' : π × ℕ → ℕ}
    (hlook : ComputableInOWithOutput look (encProd encP encNat) eSym TL' SL')
    (hR : ∀ q k,
      let (p, c, w) := q
      k ≤ ofBits w → lookStepTime d look TL' SL' (p, (lookStep d look p)^[k] c) ≤ R q)
    (hB : ∀ q k,
      let (p, c, w) := q
      k ≤ ofBits w →
        (encProd encP (encProd eCfg (encList encUnary))
          (p, (lookStep d look p)^[k] c)).length ≤ B q) :
    ComputableInOWithOutput (lookRun d look)
      (encProd encP (encProd (encProd eCfg (encList encUnary)) encBits))
      (encProd eCfg (encList encUnary))
      (fun q => (encProd encP (encProd (encProd eCfg (encList encUnary)) encBits) q).length +
        (ofBits q.2.2 + 1) * (R q + B q + (q.2.2.length + 1) ^ 2))
      (fun q => (encProd encP (encProd (encProd eCfg (encList encUnary)) encBits) q).length +
        R q + B q) := by
  have hsnd := ComputableInOWithOutput.snd encP (encProd (encProd eCfg (encList encUnary)) encBits)
  have hn := ComputableInOWithOutput.bitsToNat.comp' hsnd.snd'
  have hinit :=
    (ComputableInOWithOutput.fst encP (encProd (encProd eCfg (encList encUnary)) encBits)).prod
    hsnd.fst'
  have hstep := (ComputableInOWithOutput.fst encP (encProd eCfg (encList encUnary))).prod
    (lookStep_inO d look hlook)
  have hit := by
    refine ComputableInOWithOutput.iterate
      (n := fun q : π × (SCfg × List ℕ) × List Bool => ofBits q.2.2)
      (init := fun q => (q.1, q.2.1)) (step := fun s => (s.1, lookStep d look s.1 s.2))
      (R := fun q => 2 * B q + R q) (Q := fun q => 2 * B q + R q) (B := B) hn hinit hstep
      ?_ ?_ (fun q k hk => iterate_step_eq d look q.1 q.2.1 k ▸ hB q k hk)
    all_goals
      rintro ⟨p, c, w⟩ k hk
      dsimp only
      rw [iterate_step_eq]
      have := hR (p, c, w) k hk
      have := hB (p, c, w) k hk
      omega
  refine (hit.snd'.of_enc_eq fun q => by rw [iterate_step_eq]; rfl).mono 8
    (fun q => ?_) fun q => ?_
  all_goals
    have hwL : q.2.2.length ≤
        (encProd encP (encProd (encProd eCfg (encList encUnary)) encBits) q).length := by enc_len
    have hn := length_encNat_ofBits_le q.2.2
  · have hX : ((encNat (ofBits q.2.2)).length + 1) ^ 2 ≤ (q.2.2.length + 1) ^ 2 := by gcongr
    have h₂ := (Nat.mul_le_mul_left (ofBits q.2.2 + 1)
      (by omega : 2 * B q + R q + B q + ((encNat (ofBits q.2.2)).length + 1) ^ 2 ≤
        3 * (R q + B q + (q.2.2.length + 1) ^ 2))).trans_eq (Nat.mul_left_comm _ 3 _)
    omega
  · omega

end Turing.MultiTapeTM.Universal
