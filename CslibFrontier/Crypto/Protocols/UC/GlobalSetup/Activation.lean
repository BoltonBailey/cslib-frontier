/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Direct environment calls to a shared setup

The setup runs from the state left by earlier calls. In the authenticated view,
`GlobalPort.install` retains the request's origin while erasing its permission proof.
The protocol uses its reservation. The adversary uses `GlobalPort.access`. A surrounding
environment uses the broader `GlobalPort.outside` view, which includes the adversary's
origins so that absorption can preserve them. The law applies after installation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {n : ℕ} {In Out NQ NR AQ AR Q : Type} {B : Q → Type}
    (G : GlobalSetup B) (π : GlobalProtocol n In Out NQ NR B)
    (A : GlobalExecAdversary n In Out NQ NR AQ AR B) (k : ℕ) (C : Finset (Fin n))

/-- A direct request returns the setup reply and changes only the setup state. -/
theorem gExecMachine_handle_setup (q : Q) (s : (gExecMachine G π A k C).State) :
    ((gExecMachine G π A k C).handle (.inr q)).run s =
      (fun x => (x.1, s.1, x.2)) <$> (((G k).handle q).run s.2) := by
  uc_norm [gExecMachine, Machine.comp, gLiftAdversary, shareRight, StateT.run, StateT.lift,
    Equiv.prodAssoc_apply, bind_pure_comp]

end Cslib.Crypto.Protocols.UC
