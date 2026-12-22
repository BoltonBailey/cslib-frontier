/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Tactic.PolyTime

/-!
# Reading sources of local recipes in polynomial time

A source selects a hidden bit, a received bit or a constant. The two index constructors
carry unary positions. An out-of-range position returns false. Reading a list of sources
produces a raw word in list order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a source: a constructor tag, then the bit index in unary or the constant bit. -/
enc_inductive eSrc : Src where
  | hid : encUnary
  | recv : encUnary
  | const : encBool

attribute [nolint defsWithUnderscore] eSrc_toSum eSrc_elim

/-- Encoding of an environment: the hidden word, framed, followed by the received bits. -/
abbrev encEnv : Env ↪ List Bool := encProd encBits encBits

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_read :
    ComputableInPolyTime (fun p : Env × Src => Src.read p.1 p.2) (encProd encEnv eSrc)
      encBool := by
  have h := eSrc_elim_polyTime (encP := encEnv) (encE := encBool)
    (g0 := fun q : Env × ℕ => q.1.1.getD q.2 false)
    (g1 := fun q : Env × ℕ => q.1.2.getD q.2 false)
    (g2 := fun q : Env × Bool => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.of_enc_eq fun ⟨_, s⟩ => by cases s <;> rfl

/-- Reading a computed source in a computed environment. -/
@[fun_prop]
theorem Src.read_polyTime {env : γ → Env} {s : γ → Src}
    (henv : ComputableInPolyTime env encIn encEnv) (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => Src.read (env x) (s x)) encIn encBool :=
  computableInPolyTime_read.comp (henv.prod hs)

/-- Reading a computed list of sources, as a raw word. -/
@[fun_prop]
theorem Src.readAll_polyTime {env : γ → Env} {s : γ → List Src}
    (henv : ComputableInPolyTime env encIn encEnv)
    (hs : ComputableInPolyTime s encIn (encList eSrc)) :
    ComputableInPolyTime (fun x => Src.readAll (env x) (s x)) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (by polytime)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
