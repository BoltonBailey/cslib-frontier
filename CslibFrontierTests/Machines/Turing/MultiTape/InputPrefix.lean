/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputPrefix

/-!
# Stored-prefix simulation boundary cases
-/

set_option linter.privateModule false

namespace CslibFrontierTests.InputPrefix

open Turing Turing.MultiTapeTM

private def shuttleAction (q : Fin 3) (inp : Option Bool) : Action 0 Bool (Fin 3) :=
  ⟨if q = 0 then .pos else .neg, Fin.elim0, inp, if q = 2 then none else some (q + 1)⟩

private def shuttle : MultiTapeTM 0 Bool (Fin 3) :=
  MultiTapeTM.ofTr 0 fun q inp _ => shuttleAction q inp

private theorem shuttle_run (word : List Bool) :
    shuttle.runFrom (shuttle.initCfg word) 3 =
      let c₀ := Cfg.init (0 : Fin 3) word
      let c₁ := (shuttleAction 0 c₀.inputSymbol).apply c₀
      let c₂ := (shuttleAction 1 c₁.inputSymbol).apply c₁
      (shuttleAction 2 c₂.inputSymbol).apply c₂ := by
  let c₀ : Cfg 0 Bool (Fin 3) word := Cfg.init 0 word
  let c₁ := (shuttleAction 0 c₀.inputSymbol).apply c₀
  let c₂ := (shuttleAction 1 c₁.inputSymbol).apply c₁
  have hstep (cfg : Cfg 0 Bool (Fin 3) word) (q : Fin 3) (h : cfg.state = some q) :
      shuttle.step cfg = (shuttleAction q cfg.inputSymbol).apply cfg := by
    rw [step_of_state h, shuttle, tr_ofTr]
  rw [runFrom_succ, runFrom_succ, runFrom_one]
  change shuttle.step (shuttle.step (shuttle.step c₀)) =
    (shuttleAction 2 c₂.inputSymbol).apply c₂
  rw [show shuttle.step c₀ = c₁ from hstep c₀ 0 rfl,
    show shuttle.step c₁ = c₂ from hstep c₁ 1 rfl, hstep c₂ 2 rfl]

-- Moving right into the original input and then left back to the prefix reads each side.
example :
    ((InputPrefix.machine shuttle).runFrom
      (InputPrefix.config [false] (shuttle.initCfg [false, true])) 6).output =
      [false, true, false] := by
  rw [show 6 = 2 * 3 by decide, InputPrefix.runFrom_config, InputPrefix.config_output]
  rw [shuttle_run [false, true]]
  rfl

-- With an empty suffix, the same moves reach the far blank and then return to the prefix.
example :
    ((InputPrefix.machine shuttle).runFrom
      (InputPrefix.config (input := []) [false] (shuttle.initCfg [false])) 6).output =
      [false, false] := by
  rw [show 6 = 2 * 3 by decide, InputPrefix.runFrom_config, InputPrefix.config_output]
  rw [shuttle_run [false]]
  rfl

-- With an empty prefix, the simulation starts on the physical input.
example :
    ((InputPrefix.machine shuttle).runFrom
      (InputPrefix.config (input := [false, true]) [] (shuttle.initCfg [false, true])) 6).output =
      [false, true, false] := by
  rw [show 6 = 2 * 3 by decide, InputPrefix.runFrom_config, InputPrefix.config_output]
  rw [shuttle_run [false, true]]
  rfl

end CslibFrontierTests.InputPrefix
