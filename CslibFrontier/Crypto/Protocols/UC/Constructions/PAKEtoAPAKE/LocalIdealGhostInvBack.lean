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
  cases q with
  | inl iq =>
    rcases iq with ⟨i, qi⟩
    cases qi with
    | storePwdFile uid pw =>
      exact ghostStep_storePwdFile_inv saltLen outLen keyLen kcLen κ C i uid pw g hinv
        a g' hm hgood'
    | serverSession sid uid =>
      exact ghostStep_serverSession_inv saltLen outLen keyLen kcLen κ C i sid uid g hinv a g' hm
    | clientSession sid uid pw =>
      exact ghostStep_clientSession_inv saltLen outLen keyLen kcLen κ C i sid uid pw g hinv
        a g' hm
    | compromiseFile _ | poll _ =>
      dsimp only [ghostStep] at hm
      supp_cases hm <;> exact hinv
  | inr rq =>
    cases rq with
    | inl oq =>
      dsimp only [ghostStep] at hm
      supp_cases hm
      exact hinv
    | inr aq =>
      cases aq with
      | outer oq =>
        cases oq with
        | deliverSalt sid salt =>
          exact ghostStep_deliverSalt_inv saltLen outLen keyLen kcLen κ C sid salt g hinv a g' hm
        | deliverServerConfirm sid tagS =>
          exact ghostStep_deliverServerConfirm_inv saltLen outLen keyLen kcLen κ C sid tagS g
            hinv a g' hm
        | deliverClientConfirm sid tagC =>
          exact ghostStep_deliverClientConfirm_inv saltLen outLen keyLen kcLen κ C sid tagC g
            hinv a g' hm
        | _ =>
          dsimp only [ghostStep] at hm
          supp_cases hm <;> exact hinv
      | sub idx sq =>
        fin_cases idx
        · cases sq with
          | inl pq =>
            dsimp only [ghostStep] at hm
            supp_cases hm
            exact hinv
          | inr bq =>
            cases bq with
            | testPwd sid p rwGuess =>
              by_cases hp : p = 0
              · subst hp
                exact ghostStep_testPwd_server_inv saltLen outLen keyLen kcLen κ C sid rwGuess g
                  hinv a g' hm
              · exact ghostStep_testPwd_client_inv saltLen outLen keyLen kcLen κ C sid p hp
                  rwGuess g hinv a g' hm
            | newKey sid p chosen? =>
              by_cases hp : p = 0
              · subst hp
                exact ghostStep_newKey_server_inv saltLen outLen keyLen kcLen κ C sid chosen? g
                  hinv a g' hm
              · exact ghostStep_newKey_client_inv saltLen outLen keyLen kcLen κ C sid p hp
                  chosen? g hinv a g' hm
            | _ =>
              dsimp only [ghostStep] at hm
              supp_cases hm
              exact hinv
        · cases sq with
          | inl pq =>
            dsimp only [ghostStep] at hm
            by_cases hmem : pq.1 ∈ C
            · simp only [hmem, ↓reduceIte] at hm
              supp_cases hm with ⟨⟨v, g1⟩, h1, rfl, rfl⟩
              exact ghostEvalRO_preserves_ghostInv outLen κ C pq.2 g hinv v g1 h1
            · simp only [hmem, ↓reduceIte] at hm
              supp_cases hm
              exact hinv
          | inr bq =>
            dsimp only [ghostStep] at hm
            supp_cases hm with ⟨⟨v, g1⟩, h1, rfl, rfl⟩
            exact ghostEvalRO_preserves_ghostInv outLen κ C bq g hinv v g1 h1

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
