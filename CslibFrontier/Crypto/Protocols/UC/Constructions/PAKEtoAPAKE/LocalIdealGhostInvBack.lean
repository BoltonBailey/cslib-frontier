/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B2b): Full-Step Ghost Invariant Preservation

Combines the per-operation `GhostInv` preservation lemmas from `LocalIdealGhostInv.lean`
into the single full-step theorem `ghostStep_preserves_ghostInv`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_preserves_ghostInv`: preservation of
  `GhostInv` across all `ghostStep` queries while `saltBad = false`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-- Every `ghostStep` query preserves `GhostInv` as long as `saltBad` remains `false`. -/
theorem ghostStep_preserves_ghostInv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (g : GhostState)
    (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec q) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support)
    (hgood' : g'.saltBad = false) :
    GhostInv C g' := by
  rcases q with ⟨i, qi⟩ | ⟨_ | ⟨oq | ⟨idx, sq⟩⟩⟩
  · cases qi with
    | storePwdFile _ _ => exact ghostStep_storePwdFile_inv _ _ _ _ _ _ _ _ _ _ hinv _ _ hm hgood'
    | serverSession _ _ => exact ghostStep_serverSession_inv _ _ _ _ _ _ _ _ _ _ hinv _ _ hm
    | clientSession _ _ _ => exact ghostStep_clientSession_inv _ _ _ _ _ _ _ _ _ _ _ hinv _ _ hm
    | compromiseFile _ | poll _ =>
      dsimp only [ghostStep] at hm
      supp_cases hm <;> exact hinv
  · dsimp only [ghostStep] at hm
    supp_cases hm
    exact hinv
  · cases oq with
    | deliverSalt _ _ => exact ghostStep_deliverSalt_inv _ _ _ _ _ _ _ _ _ hinv _ _ hm
    | deliverServerConfirm _ _ =>
      exact ghostStep_deliverServerConfirm_inv _ _ _ _ _ _ _ _ _ hinv _ _ hm
    | deliverClientConfirm _ _ =>
      exact ghostStep_deliverClientConfirm_inv _ _ _ _ _ _ _ _ _ hinv _ _ hm
    | _ =>
      dsimp only [ghostStep] at hm
      supp_cases hm <;> exact hinv
  · fin_cases idx
    · rcases sq with _ | bq
      · dsimp only [ghostStep] at hm
        supp_cases hm
        exact hinv
      · cases bq with
        | testPwd _ p _ =>
          rcases eq_or_ne p 0 with rfl | hp
          · exact ghostStep_testPwd_server_inv _ _ _ _ _ _ _ _ _ hinv _ _ hm
          · exact ghostStep_testPwd_client_inv _ _ _ _ _ _ _ _ hp _ _ hinv _ _ hm
        | newKey _ p _ =>
          rcases eq_or_ne p 0 with rfl | hp
          · exact ghostStep_newKey_server_inv _ _ _ _ _ _ _ _ _ hinv _ _ hm
          · exact ghostStep_newKey_client_inv _ _ _ _ _ _ _ _ hp _ _ hinv _ _ hm
        | _ =>
          dsimp only [ghostStep] at hm
          supp_cases hm
          exact hinv
    · rcases sq with ⟨i, hq⟩ | hq
      · by_cases hmem : i ∈ C <;> simp only [ghostStep, hmem, ↓reduceIte] at hm
        · supp_cases hm with ⟨⟨v, g1⟩, h1, rfl, rfl⟩
          exact ghostEvalRO_preserves_ghostInv outLen κ C hq g hinv v g1 h1
        · supp_cases hm
          exact hinv
      · dsimp only [ghostStep] at hm
        supp_cases hm with ⟨⟨v, g1⟩, h1, rfl, rfl⟩
        exact ghostEvalRO_preserves_ghostInv outLen κ C hq g hinv v g1 h1

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
