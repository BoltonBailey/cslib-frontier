/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Quantum subroutine routing with a shared setup

An outer protocol calls a child protocol. Both can also call a shared setup.
The outer protocol and the child simulator each have their own view of that
setup. The maps `f` and `g` translate requests from those views into the common
request type. The reply type and the loan of wires follow the translated
request. Neither map needs to be injective.

* `wrap` runs the outer protocol and forwards calls on the child network.
* `controller` runs the child simulator and forwards outer party and network calls.
* `isBounded_wrap` and `isBounded_controller` bound initialization and each
  activation by `max t 1` when the original machine has call budget `t`.

The two machines have complementary roles. The wrapper relays precisely the
network calls that enter the simulator. The controller relays the other calls
without invoking the simulator. Each relay makes one call and leaves the
machine state unchanged. Caller permissions are supplied later by choosing
the two request maps.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}
  {G U T : Type} {LG B : G → Type}

/-- Embed a child party call or translate an outer setup request along `f`. -/
@[expose] def feed {V : Type} (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) :
    (q : QOp V ⊕ (Σ j, Sum.elim LS (fun u => LG (f u)) j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
        ((QPorts V (Sum.elim LS (fun u => LG (f u)))
        (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u)))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inl (.inl j), e⟩)
  | .inr ⟨.inr u, e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inr (f u), e⟩)

/-- Extract the child reply on the network branch and translate setup requests along `g`. -/
@[expose] def raiseChild {V : Type} (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G) :
    (q : QOp V ⊕ (Σ j, Sum.elim L₂ (fun u => LG (g u)) j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        ((QPorts V (Sum.elim L₂ (fun u => LG (g u)))
        (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inl op)
  | .inr ⟨.inl j, e⟩ => subReply <$> ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inr ⟨.inl (.inr (.inr j)), e⟩)
  | .inr ⟨.inr u, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
      (.inr ⟨.inr (g u), e⟩)

/-- Forward child network calls. Only ordinary outer activations can use the outer view. -/
@[expose] def wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    QMachine O (Sum.elim (Sum.elim LS L₂) LG)
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B)
      (Sum.elim LP (Sum.elim LN L₂))
      (protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
        (NetR ⊕ RoutedNetR SubOut NR₂)) where
  State := M.State
  init := M.init
  handle
    | .inl x => fun s => ProbOracleComp.simulate (feed L₂ NR₂ LG B f)
        ((M.handle (.inl x)).run s)
    | .inr (.inl j) => fun s => (fun v => (Sum.inl v.1, v.2)) <$>
        ProbOracleComp.simulate (feed L₂ NR₂ LG B f) ((M.handle (.inr j)).run s)
    | .inr (.inr j) => StateT.lift (Sum.inr <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ L₂ j) (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
        (.inr ⟨.inl (.inr j), Function.Embedding.inr⟩))

/-- Only child traffic enters the simulator. -/
@[expose] def controller (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    QMachine D (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B) (Sum.elim LP (Sum.elim LN L₁))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := S.State
  init := S.init
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inr (.inl q) => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inr (.inl q)), Function.Embedding.inr⟩))
    | .inr (.inr j) => fun s => (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) ((S.handle j).run s)

/-- Only the child network relay needs a call when the outer budget is zero. -/
theorem isBounded_wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (f : U → G) {M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)} {t : ℕ}
    (h : M.IsBounded t) : (wrap L₂ NR₂ LG B f M).IsBounded (max t 1) := by
  have one {V : Type} (q : QOp V ⊕ (Σ j, Sum.elim LS (fun u => LG (f u)) j ↪ V)) :
      OracleComp.IsQueryBounded (feed (LS := LS) (SubOut := SubOut) L₂ NR₂ LG B f q) 1 := by
    rcases q with op | ⟨p | u, e⟩ <;> exact OracleComp.IsCostBounded.query _
  refine ⟨h.1.mono (le_max_left _ _), ?_⟩
  rintro (x | q | j) s
  · exact (ProbOracleComp.isQueryBounded_simulate_withSamples one
      (h.2 (.inl x) s)).mono (le_max_left _ _)
  · dsimp only [wrap, StateT.run]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isQueryBounded_simulate_withSamples one
        (h.2 (.inr q) s)).mono (le_max_left _ _))
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (le_max_right _ _)

/-- Only the outer party and network relays need a call at zero simulator budget. -/
theorem isBounded_controller (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) (LG B : G → Type) (g : T → G)
    {S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))} {t : ℕ}
    (h : S.IsBounded t) : (controller LP LN Out NetR LG B g S).IsBounded (max t 1) := by
  have one {V : Type} (q : QOp V ⊕ (Σ j, Sum.elim L₂ (fun u => LG (g u)) j ↪ V)) :
      OracleComp.IsQueryBounded (raiseChild (L₂ := L₂) (SubOut := SubOut)
        (NR₂ := NR₂) LP LN Out NetR LG B g q) 1 := by
    rcases q with op | ⟨j | u, e⟩
    · exact OracleComp.IsCostBounded.query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · exact OracleComp.IsCostBounded.query _
  refine ⟨h.1.mono (le_max_left _ _), ?_⟩
  rintro (p | q | j) s
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (le_max_right _ _)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (le_max_right _ _)
  · dsimp only [controller, StateT.run]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isQueryBounded_simulate_withSamples one (h.2 j s)).mono (le_max_left _ _))

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
