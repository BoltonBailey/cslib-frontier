/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# UC anonymous credit token and anonymous channel NIZK tests
-/

set_option linter.privateModule false

/-!
## Behavioral and Strict-PPT Tests for `fact` (`AnonymousCreditToken`)

Dedicated test suite for the note-faithful `(V4)` ideal anonymous credit token functionality
`fact` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken.lean`), covering:

1. Positive-grant issuance (`1 ≤ amt < maxCredit κ`) and zero-grant rejection (`amt = 0`).
2. Exact `(V4)` separate credit/refund range boundary (`maxCredit = 16`, `newCredit = 15`,
   `refund = 1` accepted; `newCredit = 16` rejected; `refund = 16` rejected).
3. Overdraft rejection and reachable zero-balance note vs. absent consumed handle distinction.
4. Single-use note consumption blocking concurrent double-spends on the same note handle.
5. Context isolation across distinct contexts.
6. Corrupt-client credential pool sharing, honest-client isolation, and `ACTState.Inv` conservation.
7. Reachable immediate spend-view equality under matched admissible submissions (with differing
   private spend entries, nonempty backdoor/issuer views before and after `spendRefund`, and
   relabeled successor state equality via `factOnInput_zero_spendRefund_none_mapSpendPrivate`).
8. Binary `WordPort` concrete wire encodings, empty-word decoder conventions, and `fact_isPPT` with
   exponential `maxCredit κ = 2 ^ κ`.
-/
namespace Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditToken

open Turing.MultiTapeTM

private def testMax (_ : ℕ) : ℕ := 16
private def testCtx (_ : ℕ) : ℕ := 4

private theorem fact_issue_spend_refund_and_zero_grant_rejected :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let zeroGrant := factOnInput testMax testCtx 1 (.issueReq ctx 0) s0
    let tooLarge := factOnInput testMax testCtx 1 (.issueReq ctx 16) s0
    let absentSpend := factOnInput testMax testCtx 1 (.spendReq 0 ctx 1) s0
    let rIss := factOnInput testMax testCtx 1 (.issueReq ctx 10) s0
    let sDec := (factOnInput testMax testCtx 0 (.issueDecide 0 true) rIss.2).2
    let sFunded := (factOnBackdoor testMax (.deliverIssue 0) sDec).2
    let issRes := (factOnInput testMax testCtx 1 (.pollIssue 0) sFunded).1
    let overdraft := factOnInput testMax testCtx 1 (.spendReq 0 ctx 11) sFunded
    let rSp := factOnInput testMax testCtx 1 (.spendReq 0 ctx 6) sFunded
    let issSpendView := (factOnInput testMax testCtx 0 .pollPendingSpend rSp.2).1
    let sRef := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 3)) rSp.2).2
    let sSpent := (factOnBackdoor testMax (.deliverSpend 0) sRef).2
    let spRes := (factOnInput testMax testCtx 1 (.pollSpend 0) sSpent).1
    zeroGrant = (none, s0) ∧
    tooLarge = (none, s0) ∧
    absentSpend = (none, s0) ∧
    s0.noteOf 1 0 ctx = none ∧
    rIss.1 = some (.issueId 0) ∧
    issRes = some (.issueResult (some 0)) ∧
    sFunded.noteOf 1 0 ctx = some ⟨0, some 1, 10, 0, ctx, true⟩ ∧
    sFunded.totalOutstanding = 10 ∧
    overdraft = (none, sFunded) ∧
    rSp.1 = some (.spendId 0) ∧
    issSpendView = some (.pendingSpend 0 ctx 6) ∧
    spRes = some (.spendResult (some ⟨1, 3⟩)) ∧
    sSpent.noteOf 1 0 ctx = none ∧
    sSpent.noteOf 1 1 ctx = some ⟨1, some 1, 4, 3, ctx, true⟩ ∧
    sSpent.totalSpent = 6 ∧
    sSpent.totalGranted = 13 ∧
    sSpent.totalOutstanding = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_v4_separate_credit_refund_boundary :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 15) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let rSp0 := factOnInput testMax testCtx 1 (.spendReq 0 ctx 0) s3
    let badRef := factOnInput testMax testCtx 0 (.spendRefund 0 (some 16)) rSp0.2
    let s4 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) rSp0.2).2
    let s5 := (factOnBackdoor testMax (.deliverSpend 0) s4).2
    let badChange := factOnInput testMax testCtx 1 (.spendReq 1 ctx 0) s5
    let rSp1 := factOnInput testMax testCtx 1 (.spendReq 1 ctx 1) s5
    let s6 := (factOnInput testMax testCtx 0 (.spendRefund 1 (some 15)) rSp1.2).2
    let s7 := (factOnBackdoor testMax (.deliverSpend 1) s6).2
    rSp0.1 = some (.spendId 0) ∧
    badRef = (none, rSp0.2) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 0) s5).1 = some (.spendResult (some ⟨1, 1⟩)) ∧
    s5.noteOf 1 1 ctx = some ⟨1, some 1, 15, 1, ctx, true⟩ ∧
    s5.totalOutstanding = 16 ∧
    badChange = (none, s5) ∧
    rSp1.1 = some (.spendId 1) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) s7).1 = some (.spendResult (some ⟨3, 15⟩)) ∧
    s7.noteOf 1 3 ctx = some ⟨3, some 1, 15, 15, ctx, true⟩ ∧
    s7.totalOutstanding = 30 ∧
    s7.Inv testMax := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true] 15)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [true] 0)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 1))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  have h7 := h6.onInput (ctxBound := testCtx) 1 (.spendReq 1 [true] 1)
  have h8 := h7.onInput (ctxBound := testCtx) 0 (.spendRefund 1 (some 15))
  have h9 := h8.onBackdoor (.deliverSpend 1)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h9⟩

private theorem fact_concurrent_double_spend_blocked :
    let ctx : List Bool := [false]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let s4 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 3) s3).2
    let s5 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 3) s4).2
    let s6 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 0)) s5).2
    let replayBeforeDeliver := factOnInput testMax testCtx 1 (.spendReq 0 ctx 3) s6
    let changeBeforeDeliver := factOnInput testMax testCtx 1 (.spendReq 1 ctx 0) s6
    let s7 := (factOnInput testMax testCtx 0 (.spendRefund 1 (some 0)) s6).2
    let s8 := (factOnBackdoor testMax (.deliverSpend 0) s7).2
    let s9 := (factOnBackdoor testMax (.deliverSpend 1) s8).2
    -- Immediately after `spendRefund 0 (some 0)` (before `deliverSpend 0`):
    s6.noteOf 1 0 ctx = none ∧
    s6.totalSpent = 3 ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s6).1 = none ∧
    replayBeforeDeliver = (none, s6) ∧
    changeBeforeDeliver = (none, s6) ∧
    s7 = s6 ∧
    -- After delivery, only `sid = 0` succeeds and `sid = 1` is finalized to `none`:
    (factOnInput testMax testCtx 1 (.pollSpend 0) s9).1 = some (.spendResult (some ⟨1, 0⟩)) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) s9).1 = some (.spendResult none) ∧
    s9.totalOutstanding = 7 ∧
    s9.totalSpent = 3 ∧
    s9.totalSpent ≤ s9.totalGranted := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [false] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [false] 3)
  have h5 := h4.onInput (ctxBound := testCtx) 1 (.spendReq 0 [false] 3)
  have hcons := h5.spendRefund_consumes_note (ctxBound := testCtx) (sid := 0) (noteId := 0)
    (debit := 3) (r := 0) (idx := 0) (ctx := [false]) (client := 1)
    (old := ⟨0, some 1, 10, 0, [false], true⟩) rfl rfl rfl (by decide)
  have h6 := h5.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 0))
  have h7 := h6.onInput (ctxBound := testCtx) 0 (.spendRefund 1 (some 0))
  have h8 := h7.onBackdoor (.deliverSpend 0)
  have h9 := h8.onBackdoor (.deliverSpend 1)
  exact ⟨hcons.2.1 1 [false], hcons.2.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    h9.spent_le_granted⟩

/-- Negative witness against refund-shopping and sequential replay with withheld delivery under
`C = {1}`: approving `sid = 0` with `r_0 = 1` immediately burns note `0`, sets `totalGranted = 11`
and `totalSpent = 10`, resolves concurrent `sid = 1` to `.finalized none`, blocks subsequent
`.spendReq 0 [] 10`, and prevents issuer `0` from approving `r_1 = 9`. -/
private example :
    let s0 : ACTState 1 := { secParam := 2, corrupt := {1} }
    let sIss := (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq [] 10) s0).2).2).2
    let sP0 := (factOnInput testMax testCtx 1 (.spendReq 0 [] 10) sIss).2
    let sP1 := (factOnInput testMax testCtx 1 (.spendReq 0 [] 10) sP0).2
    let sAcc := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) sP1).2
    let sShop := (factOnInput testMax testCtx 0 (.spendRefund 1 (some 9)) sAcc).2
    let sDel1 := (factOnBackdoor testMax (.deliverSpend 1) sShop).2
    let sDel0 := (factOnBackdoor testMax (.deliverSpend 0) sDel1).2
    sAcc.noteOf 1 0 [] = none ∧
    sAcc.totalGranted = 11 ∧
    sAcc.totalSpent = 10 ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend sAcc).1 = none ∧
    (factOnInput testMax testCtx 1 (.spendReq 0 [] 10) sAcc).1 = none ∧
    sShop = sAcc ∧
    (factOnBackdoor testMax .poll sShop).1 = .snapshot [] [⟨0, [], 10, some (some 1)⟩] ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) sDel1).1 = some (.spendResult none) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 0) sDel0).1 = some (.spendResult (some ⟨1, 1⟩)) ∧
    sDel0.totalGranted = 11 ∧
    sDel0.totalSpent = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_context_isolation :
    let ctx₁ : List Bool := [true]
    let ctx₂ : List Bool := [false]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx₁ 8) s0).2).2).2
    let s2 := (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx₂ 5) s1).2).2).2
    let wrongCtx := factOnInput testMax testCtx 1 (.spendReq 0 ctx₂ 2) s2
    let s3 := (factOnBackdoor testMax (.deliverSpend 0)
      (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1))
        (factOnInput testMax testCtx 1 (.spendReq 0 ctx₁ 3) s2).2).2).2
    wrongCtx = (none, s2) ∧
    s3.noteOf 1 1 ctx₁ = some ⟨1, some 1, 5, 1, ctx₁, true⟩ ∧
    s3.noteOf 1 2 ctx₂ = some ⟨2, some 1, 5, 0, ctx₂, true⟩ ∧
    s3.totalOutstanding = 11 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fact_corrupt_pool_transfer_and_conservation :
    let ctx : List Bool := [true, true]
    let s0 : ACTState 3 := { secParam := 2, corrupt := {1, 2} }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let honestBlocked := factOnInput testMax testCtx 3 (.spendReq 0 ctx 1) s3
    let s4 := (factOnInput testMax testCtx 2 (.spendReq 0 ctx 7) s3).2
    let s5 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 2)) s4).2
    let s6 := (factOnBackdoor testMax (.deliverSpend 0) s5).2
    s3.noteOf 2 0 ctx = some ⟨0, none, 10, 0, ctx, true⟩ ∧
    honestBlocked = (none, s3) ∧
    (factOnInput testMax testCtx 2 (.pollSpend 0) s6).1 = some (.spendResult (some ⟨1, 2⟩)) ∧
    s6.noteOf 1 1 ctx = some ⟨1, none, 3, 2, ctx, true⟩ ∧
    s6.totalOutstanding = 5 ∧
    s6.totalSpent = 7 ∧
    s6.totalGranted = 12 ∧
    s6.totalSpent ≤ s6.totalGranted := by
  have h0 : ({ secParam := 2, corrupt := ({1, 2} : Finset (Fin 4)) } : ACTState 3).Inv testMax :=
    ACTState.inv_init testMax 2 {1, 2}
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true, true] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 2 (.spendReq 0 [true, true] 7)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 2))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h6.spent_le_granted⟩

private theorem fact_zero_balance_note_vs_absent_handle :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let s4 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 10) s3).2
    let s5 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 0)) s4).2
    let sZero := (factOnBackdoor testMax (.deliverSpend 0) s5).2
    sZero.Inv testMax ∧
    sZero.noteOf 1 1 ctx = some ⟨1, some 1, 0, 0, ctx, true⟩ ∧
    sZero.noteOf 1 0 ctx = none ∧
    sZero.totalOutstanding = 0 ∧
    (factOnInput testMax testCtx 1 (.spendReq 1 ctx 0) sZero).1 = some (.spendId 1) ∧
    factOnInput testMax testCtx 1 (.spendReq 0 ctx 0) sZero = (none, sZero) := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [true] 10)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 0))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  exact ⟨h6, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_immediate_spend_views_swap_equal :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let sA := (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2).2).2
    let sFunded := (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 2 (.issueReq ctx 7) sA).2).2).2
    let s12 := (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4)
      (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4) sFunded).2).2
    let s21 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4)
      (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4) sFunded).2).2
    let s12' := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) s12).2
    let s21' := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) s21).2
    let s12Rej := (factOnInput testMax testCtx 0 (.spendRefund 0 none) s12).2
    sFunded.Inv testMax ∧
    s12.spendReqs ≠ s21.spendReqs ∧
    (factOnBackdoor testMax .poll s12).1 = (factOnBackdoor testMax .poll s21).1 ∧
    (factOnBackdoor testMax .poll s12).1 =
      .snapshot [] [⟨0, ctx, 4, none⟩, ⟨1, ctx, 4, none⟩] ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12).1 =
      (factOnInput testMax testCtx 0 .pollPendingSpend s21).1 ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12).1 = some (.pendingSpend 0 ctx 4) ∧
    s12'.spendReqs[0]? = some ⟨.decided (some 1) ctx 4, 1⟩ ∧
    s21'.spendReqs[0]? = some ⟨.decided (some 1) ctx 4, 2⟩ ∧
    (factOnBackdoor testMax .poll s12').1 = (factOnBackdoor testMax .poll s21').1 ∧
    (factOnBackdoor testMax .poll s12').1 =
      .snapshot [] [⟨0, ctx, 4, some (some 1)⟩, ⟨1, ctx, 4, none⟩] ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12').1 = some (.pendingSpend 1 ctx 4) ∧
    (factOnInput testMax testCtx 0 (.spendRefund 0 none)
        (s12.mapSpendPrivate (fun _ => 0) (fun _ => 0))).2 =
      s12Rej.mapSpendPrivate (fun _ => 0) (fun _ => 0) := by
  dsimp only
  let ctx : List Bool := [true]
  let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
  have h0 : s0.Inv testMax := ACTState.inv_init testMax 2 ∅
  have h1 := ((h0.onInput (ctxBound := testCtx) 1 (.issueReq ctx 10)).onInput
    (ctxBound := testCtx) 0 (.issueDecide 0 true)).onBackdoor (.deliverIssue 0)
  have hFunded := ((h1.onInput (ctxBound := testCtx) 2 (.issueReq ctx 7)).onInput
    (ctxBound := testCtx) 0 (.issueDecide 1 true)).onBackdoor (.deliverIssue 1)
  let sALit : ACTState 2 :=
    { secParam := 2, corrupt := ∅, totalGranted := 10,
      issueReqs := [⟨.finalized (some 0), 1⟩], notes := [⟨0, some 1, 10, 0, ctx, true⟩] }
  have hsA : (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2).2).2 = sALit := rfl
  let sLit : ACTState 2 :=
    { secParam := 2, corrupt := ∅, totalGranted := 17,
      issueReqs := [⟨.finalized (some 0), 1⟩, ⟨.finalized (some 2), 2⟩],
      notes := [⟨2, some 2, 7, 0, ctx, true⟩, ⟨0, some 1, 10, 0, ctx, true⟩] }
  have hsF : (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 2 (.issueReq ctx 7) sALit).2).2).2 = sLit := rfl
  rw [hsA, hsF] at hFunded ⊢
  have hsw := factOnInput_spendReq_swap_views testMax testCtx sLit
    (i := 1) (j := 2) (by decide) (by decide) (nid₁ := 0) (nid₂ := 2)
    (ctx := ctx) (debit := 4)
    (note₁ := ⟨0, some 1, 10, 0, ctx, true⟩) (note₂ := ⟨2, some 2, 7, 0, ctx, true⟩)
    (by decide) rfl rfl (by decide) (by decide)
  let s12Lit : ACTState 2 :=
    { sLit with spendReqs := [⟨.pending 0 ctx 4, 1⟩, ⟨.pending 2 ctx 4, 2⟩] }
  let s21Lit : ACTState 2 :=
    { sLit with spendReqs := [⟨.pending 2 ctx 4, 2⟩, ⟨.pending 0 ctx 4, 1⟩] }
  have hs12 : (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4)
      (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4) sLit).2).2 = s12Lit := rfl
  have hs21 : (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4)
      (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4) sLit).2).2 = s21Lit := rfl
  rw [hs12, hs21] at hsw ⊢
  have hne : s12Lit.spendReqs ≠ s21Lit.spendReqs := fun h => by
    have hc := congrArg (fun l : List (ACTSpendEntry 2) =>
      l[0]?.map fun e : ACTSpendEntry 2 => e.client.val) h
    simp [s12Lit, s21Lit] at hc
  exact ⟨hFunded, hne, hsw.1, rfl, hsw.2, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [factOnInput_zero_spendRefund_none_mapSpendPrivate]⟩

-- Pin concrete wire bit-lists, reply lengths, and empty-word decoder conventions via the public
-- module API (without `meta import` or `#guard`).
private theorem fact_wordPort_wire_and_reply_len :
    (actBackPort 2).query .poll = [false] ∧
    (actBackPort 2).query (.deliverIssue 1) = [true, false, true] ∧
    (actBackPort 2).query (.deliverSpend 2) = [true, true, false, true] ∧
    (actInputPort 2).query (.issueReq [true] 1) = [false, true, true, false, true] ∧
    (actInputPort 2).reply (.issueResult (some 2)) = [true, false, true, false, true] ∧
    (actInputPort 2).reply (.spendResult (some ⟨1, 3⟩)) =
      [true, true, true, false, true, true, true, false, true, true] ∧
    ((actBackPort 2).reply .ack).length = 1 ∧
    ((actPartyPort 2).reply (some (.issueId 0))).length = 2 ∧
    (actBackPort 2).queryDecoder.decode [] = .poll ∧
    (actInputPort 2).queryDecoder.decode [] = .issueReq [] 0 ∧
    (actBackPort 2).queryDecoder.decode [true, true, false, true] = .deliverSpend 2 ∧
    (actInputPort 2).replyDecoder.decode
      [true, true, true, false, true, true, true, false, true, true] =
      .spendResult (some ⟨1, 3⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_exponential_isPPT :
    (fact 2 (fun κ => 2 ^ κ) (fun κ => κ + 8)).toProtocol.IsPPT
      (actPartyPort 2) (actBackPort 2) :=
  (fact_isPPT 2 ComputableInPolyTime.binary_two_pow (by fun_prop)).toProtocol

end Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditToken

/-!
## Behavioral and Strict-PPT Tests for `fanon` and `fnizk`

Non-vacuous behavioral tests, concurrency and anonymity checks, and concrete strict-PPT
instantiations for:

1. `fanon` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean`): anonymous
   handles, client-identity stripping, private reply routing, request/reply domain cutoffs, and
   concrete `fanon_isPPT` instantiation.
2. `fnizk` (`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`): valid/invalid witness
   gating, completeness without re-extraction, consistency, witness extractability, mismatched and
   overlength fresh verification witnesses, rejected-pair delivery guard, interleaved two-client
   concurrent proving and verifying (from empty initial state) with completed-but-unread
   persistence, prover-anonymity backdoor equality, and concrete `fnizk_isPPT` instantiation.
-/
namespace Cslib.Crypto.Protocols.UC.Tests.UCAnonNIZK

open Turing.MultiTapeTM

/-! ### 1. `fanon` behavioral and domain-cutoff tests -/

private def lenLe (b : ℕ → ℕ) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ b κ)

private theorem fanon_two_clients_anonymous_and_routed :
    let dom := lenLe (fun κ => κ + 4)
    let s0 : AnonState 2 := { secParam := 2 }
    let r1 := fanonOnInput dom dom 1 (.sendReq [true, false]) s0
    let r2 := fanonOnInput dom dom 2 (.sendReq [true, false]) r1.2
    let sSwap1 := (fanonOnInput dom dom 2 (.sendReq [true, false]) s0).2
    let sSwap2 := (fanonOnInput dom dom 1 (.sendReq [true, false]) sSwap1).2
    let backA := (fanonOnBackdoor .poll r2.2).1
    let backB := (fanonOnBackdoor .poll sSwap2).1
    let d0 := (fanonOnBackdoor (.deliverReq 0) r2.2).2
    let d1 := (fanonOnBackdoor (.deliverReq 1) d0).2
    let iss0 := (fanonOnInput dom dom 0 .pollReq d1).1
    let rep0 := (fanonOnInput dom dom 0 (.sendReply 0 [false]) d1).2
    let iss1 := (fanonOnInput dom dom 0 .pollReq rep0).1
    let rep1 := (fanonOnInput dom dom 0 (.sendReply 1 [true]) rep0).2
    let rel0 := (fanonOnBackdoor (.deliverReply 0) rep1).2
    let rel1 := (fanonOnBackdoor (.deliverReply 1) rel0).2
    r1.1 = some (.handle 0) ∧
    r2.1 = some (.handle 1) ∧
    backA = backB ∧
    backA = .snapshot [(0, [true, false]), (1, [true, false])] [] ∧
    iss0 = some (.req 0 [true, false]) ∧
    iss1 = some (.req 1 [true, false]) ∧
    (fanonOnInput dom dom 1 (.pollReply 0) rel1).1 = some (.reply [false]) ∧
    (fanonOnInput dom dom 2 (.pollReply 0) rel1).1 = none ∧
    (fanonOnInput dom dom 2 (.pollReply 1) rel1).1 = some (.reply [true]) ∧
    (fanonOnInput dom dom 1 (.pollReply 1) rel1).1 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fanon_rejects_oversized_request_and_reply :
    let dom := lenLe (fun _ => 1)
    let s0 : AnonState 2 := { secParam := 0 }
    let s1 := (fanonOnInput dom dom 1 (.sendReq [true]) s0).2
    let s2 := (fanonOnBackdoor (.deliverReq 0) s1).2
    fanonOnInput dom dom 1 (.sendReq [true, false]) s0 = (none, s0) ∧
    fanonOnInput dom dom 0 (.sendReply 0 [true, false]) s2 = (none, s2) :=
  ⟨rfl, rfl⟩

/-! ### 2. `fnizk` three-rule, concurrency, persistence, and anonymity tests -/

/-- Concrete NP relation: `wit` equals `stmt`. -/
private def eqRel (_ : ℕ) (stmt wit : List Bool) : Bool :=
  decide (stmt = wit)

private theorem fnizk_three_rule_lifecycle :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let badProve := fnizkOnInput eqRel b b b 1 (.prove [true] [false]) s0
    let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
    let back1 := (fnizkOnBackdoor eqRel b b .poll r1.2).1
    let s2 := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false, true]) r1.2).2
    let p1 := (fnizkOnInput eqRel b b b 1 (.pollProof 0) s2).1
    let p2 := (fnizkOnInput eqRel b b b 2 (.pollProof 0) s2).1
    let r3 := fnizkOnInput eqRel b b b 2 (.verify [true] [false, true]) s2
    let s4 := (fnizkOnBackdoor eqRel b b (.deliverVerify 0 none) r3.2).2
    let vComp := (fnizkOnInput eqRel b b b 2 (.pollVerify 0) s4).1
    let s5 := (fnizkOnInput eqRel b b b 2 (.verify [true] [true, true]) s4).2
    let s6 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 none) s5).2
    let vSoundNone := (fnizkOnInput eqRel b b b 2 (.pollVerify 1) s6).1
    let s7 := (fnizkOnInput eqRel b b b 2 (.verify [true] [true, true]) s6).2
    let s8 := (fnizkOnBackdoor eqRel b b (.deliverVerify 2 (some [true])) s7).2
    let vCons := (fnizkOnInput eqRel b b b 2 (.pollVerify 2) s8).1
    let s9 := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s8).2
    let s10 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, true]) s9).2
    let s11 := (fnizkOnInput eqRel b b b 2 (.verify [false] [true]) s10).2
    let s12 := (fnizkOnBackdoor eqRel b b (.deliverVerify 3 (some [false])) s11).2
    let vExt := (fnizkOnInput eqRel b b b 2 (.pollVerify 3) s12).1
    badProve = (none, s0) ∧
    r1.1 = some (.proveHandle 0) ∧
    back1 = .pending [(0, [true])] [] ∧
    p1 = some (.proof [false, true]) ∧
    p2 = none ∧
    r3.1 = some (.verifyHandle 0) ∧
    vComp = some (.verified true) ∧
    vSoundNone = some (.verified false) ∧
    vCons = some (.verified false) ∧
    s10.pendingProves = [(1, [true])] ∧
    vExt = some (.verified true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fnizk_mismatched_and_overlength_fresh_witness :
    let sb := fun _ => 4
    let wb := fun _ => 1
    let pb := fun _ => 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let s1 := (fnizkOnInput eqRel sb wb pb 2 (.verify [true] [false]) s0).2
    let s2 := (fnizkOnBackdoor eqRel wb pb (.deliverVerify 0 (some [false])) s1).2
    let s3 := (fnizkOnInput eqRel sb wb pb 2 (.verify [true, false] [false]) s2).2
    let s4 := (fnizkOnBackdoor eqRel wb pb (.deliverVerify 1 (some [true, false])) s3).2
    (fnizkOnInput eqRel sb wb pb 2 (.pollVerify 0) s2).1 = some (.verified false) ∧
    (fnizkOnInput eqRel sb wb pb 2 (.pollVerify 1) s4).1 = some (.verified false) :=
  ⟨rfl, rfl⟩

private theorem fnizk_concurrent_prove_interleaved_and_unread_persistence :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
    let r2 := fnizkOnInput eqRel b b b 2 (.prove [false] [false]) r1.2
    let backBoth := (fnizkOnBackdoor eqRel b b .poll r2.2).1
    let s3 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, false]) r2.2).2
    let r4 := fnizkOnInput eqRel b b b 1 (.prove [true, true] [true, true]) s3
    let s5 := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false, true]) r4.2).2
    r1.1 = some (.proveHandle 0) ∧
    r2.1 = some (.proveHandle 0) ∧
    backBoth = .pending [(0, [true]), (1, [false])] [] ∧
    r4.1 = some (.proveHandle 1) ∧
    s5.proveEntries[1]? = some { owner := 2, phase := .delivered [true, false] } ∧
    (s5.partyProveEntries 2)[0]? = some { owner := 2, phase := .delivered [true, false] } ∧
    (fnizkOnInput eqRel b b b 2 (.pollProof 0) s5).1 = some (.proof [true, false]) ∧
    (fnizkOnInput eqRel b b b 1 (.pollProof 1) s5).1 = none ∧
    (fnizkOnInput eqRel b b b 1 (.pollProof 0) s5).1 = some (.proof [false, true]) := by
  let b := fun κ => κ + 4
  let s0 : NIZKState 2 := { secParam := 2 }
  let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
  let r2 := fnizkOnInput eqRel b b b 2 (.prove [false] [false]) r1.2
  let s3 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, false]) r2.2).2
  have hp3 : s3.proveEntries[1]? = some { owner := 2, phase := .delivered [true, false] } := rfl
  have hp4 := NIZKState.delivered_prove_onInput eqRel b b b hp3 1 (.prove [true, true] [true, true])
  have hp5 := NIZKState.delivered_prove_onBackdoor eqRel b b hp4 (.deliverProof 0 [false, true])
  have hlp3 : (s3.partyProveEntries 2)[0]? =
      some { owner := 2, phase := .delivered [true, false] } := rfl
  have hlp4 :=
    NIZKState.delivered_partyProve_onInput eqRel b b b hlp3 1 (.prove [true, true] [true, true])
  have hlp5 :=
    NIZKState.delivered_partyProve_onBackdoor eqRel b b hlp4 (.deliverProof 0 [false, true])
  exact ⟨rfl, rfl, rfl, rfl, hp5, hlp5, rfl, rfl, rfl⟩

private theorem fnizk_concurrent_verify_interleaved_and_unread_persistence :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let rv0 := fnizkOnInput eqRel b b b 1 (.verify [true] [false, true]) s0
    let rv1 := fnizkOnInput eqRel b b b 2 (.verify [false] [true, false]) rv0.2
    let backBoth := (fnizkOnBackdoor eqRel b b .poll rv1.2).1
    let sv1 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 (some [false])) rv1.2).2
    let rv2 := fnizkOnInput eqRel b b b 1 (.verify [true, true] [true]) sv1
    let sv3 := (fnizkOnBackdoor eqRel b b (.deliverVerify 0 none) rv2.2).2
    rv0.1 = some (.verifyHandle 0) ∧
    rv1.1 = some (.verifyHandle 0) ∧
    backBoth = .pending [] [(0, [true], [false, true]), (1, [false], [true, false])] ∧
    rv2.1 = some (.verifyHandle 1) ∧
    sv3.verifyEntries[1]? = some { owner := 2, phase := .settled true } ∧
    (sv3.partyVerifyEntries 2)[0]? = some { owner := 2, phase := .settled true } ∧
    (fnizkOnInput eqRel b b b 2 (.pollVerify 0) sv3).1 = some (.verified true) ∧
    (fnizkOnInput eqRel b b b 1 (.pollVerify 0) sv3).1 = some (.verified false) ∧
    (fnizkOnInput eqRel b b b 1 (.pollVerify 1) sv3).1 = none ∧
    (fnizkOnInput eqRel b b b 2 (.pollVerify 1) sv3).1 = none := by
  let b := fun κ => κ + 4
  let s0 : NIZKState 2 := { secParam := 2 }
  let rv0 := fnizkOnInput eqRel b b b 1 (.verify [true] [false, true]) s0
  let rv1 := fnizkOnInput eqRel b b b 2 (.verify [false] [true, false]) rv0.2
  let sv1 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 (some [false])) rv1.2).2
  have hv1 : sv1.verifyEntries[1]? = some { owner := 2, phase := .settled true } := rfl
  have hv2 := NIZKState.settled_verify_onInput eqRel b b b hv1 1 (.verify [true, true] [true])
  have hv3 := NIZKState.settled_verify_onBackdoor eqRel b b hv2 (.deliverVerify 0 none)
  have hlv1 : (sv1.partyVerifyEntries 2)[0]? = some { owner := 2, phase := .settled true } := rfl
  have hlv2 :=
    NIZKState.settled_partyVerify_onInput eqRel b b b hlv1 1 (.verify [true, true] [true])
  have hlv3 := NIZKState.settled_partyVerify_onBackdoor eqRel b b hlv2 (.deliverVerify 0 none)
  exact ⟨rfl, rfl, rfl, rfl, hv3, hlv3, rfl, rfl, rfl, rfl⟩

/-- Negative witness against cross-party handle covert channels: party `1`'s verify handle counter
is invariant to an intervening `.verify [] []` by party `0`, and party `1` cannot read party `2`'s
delivered proof via `pollProof 0`. -/
private example :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let sAfter0 := (fnizkOnInput eqRel b b b 0 (.verify [] []) s0).2
    let p2 := fnizkOnInput eqRel b b b 2 (.prove [false] [false]) s0
    let p2Del := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [true]) p2.2).2
    (fnizkOnInput eqRel b b b 1 (.verify [] []) s0).1 = some (.verifyHandle 0) ∧
    (fnizkOnInput eqRel b b b 1 (.verify [] []) sAfter0).1 = some (.verifyHandle 0) ∧
    (fnizkOnInput eqRel b b b 2 (.pollProof 0) p2Del).1 = some (.proof [true]) ∧
    (fnizkOnInput eqRel b b b 1 (.pollProof 0) p2Del).1 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fnizk_prover_anonymity_backdoor :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let sA := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0).2
    let sB := (fnizkOnInput eqRel b b b 2 (.prove [true] [true]) s0).2
    (fnizkOnBackdoor eqRel b b .poll sA).1 = (fnizkOnBackdoor eqRel b b .poll sB).1 :=
  rfl

/-! ### 3. Concrete strict-PPT instantiations -/

private theorem fanon_concrete_isPPT :
    (fanon 2 (lenLe (fun κ => κ + 4)) (lenLe (fun κ => κ + 4))).toProtocol.IsPPT
      (anonPartyPort 2) anonBackPort := by
  have hdom : ComputableInPolyTime (fun p : ℕ × List Bool => lenLe (fun κ => κ + 4) p.1 p.2)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
  exact (fanon_isPPT 2 hdom hdom).toProtocol

private theorem fnizk_concrete_isPPT :
    (fnizk 2 eqRel (fun κ => κ + 4) (fun κ => κ + 4) (fun κ => κ + 4)).toProtocol.IsPPT
      (nizkPartyPort 2) nizkBackPort := by
  have hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => eqRel κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hb : ComputableInPolyTime (fun κ : ℕ => κ + 4) encUnary encUnary := by fun_prop
  exact (fnizk_isPPT 2 hR hb hb hb).toProtocol

end Cslib.Crypto.Protocols.UC.Tests.UCAnonNIZK

/-!
## Concrete Invariants, Monitor Equivalence, and Broken-Variant Separations for `fact`

Consolidated tests for
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditTokenConcrete.lean`, covering:

1. Multi-query reachable invariant trace (`multiQueryTrace`, `execMachine_fact_inv`,
   `ACTState.Inv maxCap`, `totalSpent = 1`, `totalGranted = 2`).
2. Concrete passive-monitor execution equivalence and zero-violation safety (`factMonitor`,
   `eval_exec_factMonitor_eq_fact`, `factMonitorGame_eq_pure_false`).
3. Sharp `Game.SuccWithin.not_of_lt` separations against private broken variants (`factNoConsume`
   omitting `spendRefund` note consumption; `factNoIssuerAuth` omitting the `i = 0` guard on
   `issueDecide`) under both `Game.WithinQueries` and per-stage `Within` predicates, contrasted
   with `fact_doubleSpend_succWithin` and `fact_unauthSpend_succWithin` at error `0`.
-/
namespace Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditTokenConcrete

open Cslib.Crypto.Protocols.UC
open scoped NNReal

private def maxCap : ℕ → ℕ := fun _ => 10

private def ctxCap : ℕ → ℕ := fun _ => 4

private def multiQueryTrace :
    ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Unit := do
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 1 (.issueReq [] 2)
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.issueDecide 0 true)
  let _ ← queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr (.deliverIssue 0))
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 1 (.spendReq 0 [] 1)
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.spendRefund 0 (some 0))
  let _ ← queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr (.deliverSpend 0))
  pure ()

private def badIssuePrep :
    ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) ACTUnauthSpendParams := do
  let _ ← queryParty (n := 3) (Out := ACTOutput 2) 0 (.issueDecide 0 true)
  return ⟨0, [], 1⟩

private def monitorTestProg :
    ℕ → List Bool → ProbOracleComp (actExecSpec 2 (RoutedNetQ 3 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Unit :=
  fun _ _ => multiQueryTrace

private def monitorEnv : Environment 3 ACTInput (ACTOutput 2)
    (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2)) :=
  fun _ _ => multiQueryTrace >>= fun _ => pure true

private theorem runFrom_queryParty_fact_bind {β : Type} {i : Fin 3}
    (hi : i ∉ ({2} : Finset (Fin 3))) (x : ACTInput)
    (st : (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).State)
    (k : Option (ACTOutput 2) → ProbOracleComp (actExecSpec 2
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) β) :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (queryParty i x >>= k) st =
      (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (k (factOnInput maxCap ctxCap i x st.2).1)
        (st.1, (factOnInput maxCap ctxCap i x st.2).2) := by
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem _ (dummyAdversary 3 _ _) 2 {2} hi]
  dsimp only [fact, IdealFunctionality.toProtocol]
  uc_norm

private theorem runFrom_dummyAdv_fact_bind {β : Type} (bq : ACTBackQ)
    (st : (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).State)
    (k : RoutedNetR (ACTOutput 2) (ACTBackR 2) → ProbOracleComp (actExecSpec 2
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) β) :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (queryAdv (n := 3) (In := ACTInput) (Out := ACTOutput 2) (.inr bq) >>= k) st =
      (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        (k (.inr (factOnBackdoor maxCap bq st.2).1))
        (st.1, (factOnBackdoor maxCap bq st.2).2) := by
  rw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr]
  dsimp only [dummyAdversary, Machine.liftRight, Machine.liftRightProgram]
  uc_norm [corruptRouter_handle_inr_inr]

private def multiQueryTraceFinal : ACTState 2 :=
  let s0 : ACTState 2 := { secParam := 2, corrupt := {2} }
  let s1 := (factOnInput maxCap ctxCap 1 (.issueReq [] 2) s0).2
  let s2 := (factOnInput maxCap ctxCap 0 (.issueDecide 0 true) s1).2
  let s3 := (factOnBackdoor maxCap (.deliverIssue 0) s2).2
  let s4 := (factOnInput maxCap ctxCap 1 (.spendReq 0 [] 1) s3).2
  let s5 := (factOnInput maxCap ctxCap 0 (.spendRefund 0 (some 0)) s4).2
  (factOnBackdoor maxCap (.deliverSpend 0) s5).2

private theorem multiQueryTrace_run :
    (execMachine (fact 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) 2 {2}).runFrom
        multiQueryTrace ((), { secParam := 2, corrupt := {2} }) =
      pure ((), ((), multiQueryTraceFinal)) := by
  have hc1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have hc0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  exact (runFrom_queryParty_fact_bind hc1 _ _ _).trans
    ((runFrom_queryParty_fact_bind hc0 _ _ _).trans
      ((runFrom_dummyAdv_fact_bind _ _ _).trans
        ((runFrom_queryParty_fact_bind hc1 _ _ _).trans
          ((runFrom_queryParty_fact_bind hc0 _ _ _).trans
            ((runFrom_dummyAdv_fact_bind _ _ _).trans
              (Machine.runFrom_pure _ _ _))))))

-- Reachable multi-query trace via `execMachine_fact_inv` preserving `ACTState.Inv maxCap`
-- with `totalSpent = 1` and `totalGranted = 2`, plus concrete monitor execution parity.
example :
    let pi : ACTProtocol 2 := (fact 2 maxCap ctxCap).toProtocol
    let st₀ : (execMachine pi (dummyAdversary 3 _ _) 2 {2}).State :=
      ((), { secParam := 2, corrupt := {2} })
    ∃ stFin, ((), stFin) ∈ (Machine.closeEval
        ((execMachine pi (dummyAdversary 3 _ _) 2 {2}).runFrom multiQueryTrace st₀)).support ∧
      stFin.2.Inv maxCap ∧ stFin.2.totalSpent = 1 ∧ stFin.2.totalGranted = 2 ∧
      (exec (factMonitor 2 maxCap ctxCap).toProtocol (dummyAdversary 3 _ _) {2}
        monitorEnv 2 []).eval =
      (exec pi (dummyAdversary 3 _ _) {2} monitorEnv 2 []).eval ∧
      factMonitorGame maxCap ctxCap (dummyAdversary 3 _ _) {2} [] monitorTestProg 2 =
        PMF.pure false := by
  intro pi st₀
  let stFin : (execMachine pi (dummyAdversary 3 _ _) 2 {2}).State := ((), multiQueryTraceFinal)
  have hmem : ((), stFin) ∈ (Machine.closeEval
      ((execMachine pi (dummyAdversary 3 _ _) 2 {2}).runFrom multiQueryTrace st₀)).support := by
    dsimp only [pi, st₀, stFin]
    rw [multiQueryTrace_run]
    exact (Machine.mem_support_closeEval_pure).mpr rfl
  have hInv : stFin.2.Inv maxCap := by
    have hmem' := hmem
    dsimp only [pi, st₀] at hmem'
    exact (execMachine_fact_inv maxCap ctxCap (dummyAdversary 3 _ _) 2 {2} multiQueryTrace
      ⟨ACTState.inv_init maxCap 2 {2}, rfl⟩ hmem').1
  exact ⟨stFin, hmem, hInv, rfl, rfl,
    eval_exec_factMonitor_eq_fact maxCap ctxCap (dummyAdversary 3 _ _) {2} monitorEnv 2 [],
    factMonitorGame_eq_pure_false maxCap ctxCap (dummyAdversary 3 _ _) {2} [] monitorTestProg 2⟩

/-! ### Private broken-variant definitions and `succProbability = 1` separations -/

private theorem runFrom_corruptRouter_bind_inl_mem {n : ℕ} {In Out BackQ BackR β : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (κ : ℕ) (C : Finset (Fin n)) {j : Fin n} (hj : j ∈ C) (x : In) (s : F.State)
    (k : RoutedNetR Out BackR → ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom
        (queryAdv (n := n) (In := In) (Out := Out) (.inl (j, x)) >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom
        (k (.inl (stepIn j x s).1)) (stepIn j x s).2 := by
  let s' : (corruptRouter C (F.toProtocol κ C)).State := s
  change (corruptRouter C (F.toProtocol κ C)).runFrom
      (queryAdv (n := n) (In := In) (Out := Out) (.inl (j, x)) >>= k) s' = _
  rw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inl_of_mem _ _ hj]
  dsimp only [IdealFunctionality.toProtocol, StateT.run, StateT.map, Functor.map]
  rw [show s' = s from rfl, hStep j x s]
  uc_norm

private theorem runFrom_corruptRouter_bind_inr {n : ℕ} {In Out BackQ BackR β : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hStep : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (κ : ℕ) (C : Finset (Fin n)) (bq : BackQ) (s : F.State)
    (k : RoutedNetR Out BackR → ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom
        (queryAdv (n := n) (In := In) (Out := Out) (.inr bq) >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom
        (k (.inr (stepBack bq s).1)) (stepBack bq s).2 := by
  let s' : (corruptRouter C (F.toProtocol κ C)).State := s
  change (corruptRouter C (F.toProtocol κ C)).runFrom
      (queryAdv (n := n) (In := In) (Out := Out) (.inr bq) >>= k) s' = _
  rw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  dsimp only [IdealFunctionality.toProtocol, StateT.run, StateT.map, Functor.map]
  rw [show s' = s from rfl, hStep bq s]
  uc_norm

private theorem runFrom_corruptRouter_bind_queryParty {n : ℕ} {In Out BackQ BackR β : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hStep : ∀ j x s, (F.onInput j x).run s = pure (stepIn j x s))
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In) (s : F.State)
    (k : Option Out → ProbOracleComp (execSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom (k (stepIn i x s).1) (stepIn i x s).2 := by
  let s' : (corruptRouter C (F.toProtocol κ C)).State := s
  change (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x >>= k) s' = _
  rw [Machine.runFrom_bind, runFrom_corruptRouter_toProtocol_queryParty_pure F κ C hi x s'
    (stepIn i x s) (hStep i x s)]
  rfl

private theorem runFrom_corruptRouter_spendCycle {n : ℕ}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (stepIn : Fin (n + 1) → ACTInput → F.State → Option (ACTOutput n) × F.State)
    (stepBack : ACTBackQ → F.State → ACTBackR n × F.State)
    (hIn : ∀ j x s, (F.onInput j x).run s = pure (stepIn j x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (stepBack q s))
    (κ : ℕ) {C : Finset (Fin (n + 1))} {c : Fin (n + 1)} (hc : c ∉ C) (h0 : (0 : Fin (n + 1)) ∉ C)
    (noteId : ℕ) (ctx : List Bool) (debit sid : ℕ) (s sReq sRef sDel : F.State)
    {res : ACTSpendResult}
    {onId onPoll : Option (ACTOutput n) → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool}
    {cont : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool}
    (hReq1 : (stepIn c (.spendReq noteId ctx debit) s).1 = some (.spendId sid))
    (hReq2 : (stepIn c (.spendReq noteId ctx debit) s).2 = sReq)
    (hRef2 : (stepIn 0 (.spendRefund sid (some 0)) sReq).2 = sRef)
    (hDel2 : (stepBack (.deliverSpend sid) sRef).2 = sDel)
    (hPoll1 : (stepIn c (.pollSpend sid) sDel).1 = some (.spendResult (some res)))
    (hPoll2 : (stepIn c (.pollSpend sid) sDel).2 = sDel)
    (hOnId : onId (some (.spendId sid)) =
      (queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid (some 0)) >>= fun _ =>
        queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n)
          (.inr (.deliverSpend sid)) >>= fun _ =>
        queryParty c (.pollSpend sid) >>= onPoll))
    (hOnPoll : onPoll (some (.spendResult (some res))) = cont) :
    (corruptRouter C (F.toProtocol κ C)).runFrom
        (queryParty c (.spendReq noteId ctx debit) >>= onId) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom cont sDel := by
  rw [runFrom_corruptRouter_bind_queryParty F stepIn hIn κ C hc _ s, hReq1, hReq2, hOnId,
    runFrom_corruptRouter_bind_queryParty F stepIn hIn κ C h0 _ sReq, hRef2,
    runFrom_corruptRouter_bind_inr F stepBack hBack κ C _ sRef, hDel2,
    runFrom_corruptRouter_bind_queryParty F stepIn hIn κ C hc _ sDel, hPoll1, hPoll2, hOnPoll]

private theorem isQueryBounded_twoQueries_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (q₁ q₂ : ι) (x : α) :
    (ProbOracleComp.query (spec := spec) q₁ >>= fun _ =>
      ProbOracleComp.query (spec := spec) q₂ >>= fun _ => pure x).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_threeQueries_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (q₁ q₂ q₃ : ι) (x : α) :
    (ProbOracleComp.query (spec := spec) q₁ >>= fun _ =>
      ProbOracleComp.query (spec := spec) q₂ >>= fun _ =>
        ProbOracleComp.query (spec := spec) q₃ >>= fun _ => pure x).IsQueryBounded 3 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => isQueryBounded_twoQueries_pure q₂ q₃ x

private theorem isQueryBounded_settle_poll {n : ℕ} {AdvQ AdvR : Type}
    (c : Fin (n + 1)) (sid : ℕ)
    (settle : ProbOracleComp (actExecSpec n AdvQ AdvR) Unit)
    (hSettle : settle.IsQueryBounded 2)
    (onSpend : ACTSpendResult → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) {m : ℕ}
    (hSpend : ∀ res, (onSpend res).IsQueryBounded m) :
    (settle >>= fun _ => queryParty (n := n + 1) (Out := ACTOutput n) c (.pollSpend sid) >>=
      fun res =>
        match res with
        | some (.spendResult (some r)) => onSpend r
        | _ => return false).IsQueryBounded (3 + m) := by
  rw [show (3 + m : ℕ) = 2 + (1 + m) by omega]
  refine OracleComp.IsCostBounded.bind (n := 2) (m := 1 + m) hSettle fun _ =>
    OracleComp.IsCostBounded.bind (n := 1) (m := m) (ProbOracleComp.IsQueryBounded.query _) ?_
  rintro (_ | (_ | _ | _ | (_ | r))) <;>
    first | exact hSpend r | exact OracleComp.IsCostBounded.pure _ m

private theorem isQueryBounded_spendReq_bind {n : ℕ} {AdvQ AdvR : Type}
    (c : Fin (n + 1)) (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    (onId : ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) {m : ℕ}
    (hId : ∀ sid, (onId sid).IsQueryBounded m) :
    (queryParty (n := n + 1) (Out := ACTOutput n) c (.spendReq noteId ctx debit) >>= fun out =>
      match out with
      | some (.spendId sid) => onId sid
      | _ => return false).IsQueryBounded (1 + m) := by
  refine OracleComp.IsCostBounded.bind (n := 1) (m := m) (ProbOracleComp.IsQueryBounded.query _) ?_
  rintro (_ | (_ | _ | s | _)) <;>
    first | exact hId s | exact OracleComp.IsCostBounded.pure _ m

private def attackNote0 {n : ℕ} (c : Fin (n + 1)) : ACTNote n :=
  { id := 0, owner := some c, credit := 1, refund := 0, ctx := [] }

private theorem attackNote0_canSpend {n : ℕ} (c : Fin (n + 1)) {maxCredit : ℕ}
    (hmax : 1 < maxCredit) : ACTNote.canSpend maxCredit 1 (attackNote0 c) = true := by
  have hzeroLt : 0 < maxCredit := Nat.zero_lt_of_lt hmax
  simp [attackNote0, ACTNote.canSpend, ACTNote.balance, hmax, hzeroLt]

private def attackIssuedState {n : ℕ} (κ : ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) :
    ACTState n :=
  { secParam := κ, corrupt := C, totalGranted := 1,
    issueReqs := [{ phase := .finalized (some 0), client := c }],
    notes := [attackNote0 c] }

private def attackSpend0ReqState {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) : ACTState n :=
  (factOnInput maxCredit ctxBound c (.spendReq 0 [] 1) (attackIssuedState κ C c)).2

private def attackSpend0RefundState {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) : ACTState n :=
  (factOnInput maxCredit ctxBound 0 (.spendRefund 0 (some 0))
    (attackSpend0ReqState maxCredit ctxBound κ C c)).2

private theorem succProbability_dummy_corruptRouter_pure_true {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality (n + 1) In Out BackQ BackR) (C : Finset (Fin (n + 1))) (κ : ℕ)
    (s0 : F.State) (hs0 : F.init κ C = pure s0)
    (prog : ProbOracleComp (execSpec (n + 1) In Out (RoutedNetQ (n + 1) In BackQ)
      (RoutedNetR Out BackR)) Bool)
    (h : (Machine.closeProgram (Prod.fst <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom prog s0)).eval = PMF.pure true) :
    Game.succProbability ((execMachine F.toProtocol (dummyAdversary (n + 1) _ _) κ C).run
      prog).eval = 1 := by
  change Game.succProbability (exec F.toProtocol (dummyAdversary (n + 1) _ _) C
    (fun _ _ => prog) κ []).eval = 1
  rw [congrArg ProbComp.eval (exec_dummyAdversary F.toProtocol C (fun _ _ => prog) κ [])]
  have hinit : (ProbOracleComp.sample ((corruptRouter C (F.toProtocol κ C)).init) :
      ProbOracleComp OracleSpec.empty _) = pure s0 := by
    dsimp only [corruptRouter, IdealFunctionality.toProtocol]
    rw [hs0, ProbOracleComp.sample_pure]
  have h' := h
  uc_norm at h'
  rw [Machine.run, Machine.link]
  uc_norm [hinit, h']
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private def factNoConsumeOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  if i = 0 then
    match x with
    | .spendRefund sid (some r) =>
      if decide (r < maxCredit s.secParam) then
        match s.spendReqs[sid]? with
        | some { phase := .pending _ ctx debit, client } =>
          (none, { s with
            totalGranted := s.totalGranted + r
            totalSpent := s.totalSpent + debit
            spendReqs := s.spendReqs.set sid ⟨.decided (some r) ctx debit, client⟩ })
        | _ => (none, s)
      else (none, s)
    | _ => factOnInput maxCredit ctxBound i x s
  else factOnInput maxCredit ctxBound i x s

private def factNoConsumeOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ) (q : ACTBackQ)
    (s : ACTState n) : ACTBackR n × ACTState n :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]? with
    | some { phase := .decided (some r) _ _, client } =>
      (.ack, { s with
        spendReqs := s.spendReqs.set sid ⟨.finalized (some ⟨2 * sid + 1, r⟩), client⟩ })
    | _ => factOnBackdoor maxCredit q s
  | _ => factOnBackdoor maxCredit q s

private def factNoConsume (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init := fun κ C => pure { secParam := κ, corrupt := C }
  onInput := fun i x => StateT.mk fun s => pure (factNoConsumeOnInput maxCredit ctxBound i x s)
  onBackdoor := fun q => StateT.mk fun s => pure (factNoConsumeOnBackdoor maxCredit q s)

private def actDoubleSpendAttack (n : ℕ) (c : Fin (n + 1)) :
    ACTDoubleSpendAdv n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)) where
  prep := fun _ _ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) c (.issueReq [] 1)
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.issueDecide 0 true)
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverIssue 0))
    return ⟨0, [], 1, [], 1⟩
  settle₁ := fun _ _ sid₁ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid₁ (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid₁))
    return ()
  settle₂ := fun _ _ sid₂ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid₂ (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid₂))
    return ()

private theorem actDoubleSpendAttack_isQueryBounded (n : ℕ) (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (sid₁ sid₂ : ℕ) :
    ((actDoubleSpendAttack n c).prep κ z).IsQueryBounded 3 ∧
      ((actDoubleSpendAttack n c).settle₁ κ z sid₁).IsQueryBounded 2 ∧
      ((actDoubleSpendAttack n c).settle₂ κ z sid₂).IsQueryBounded 2 ∧
      (actDoubleSpendProgram c κ z (actDoubleSpendAttack n c)).IsQueryBounded 11 := by
  have hPrep : ((actDoubleSpendAttack n c).prep κ z).IsQueryBounded 3 :=
    isQueryBounded_threeQueries_pure _ _ _ _
  have hS₁ : ∀ sid, ((actDoubleSpendAttack n c).settle₁ κ z sid).IsQueryBounded 2 := fun _ =>
    isQueryBounded_twoQueries_pure _ _ _
  have hS₂ : ∀ sid, ((actDoubleSpendAttack n c).settle₂ κ z sid).IsQueryBounded 2 := fun _ =>
    isQueryBounded_twoQueries_pure _ _ _
  refine ⟨hPrep, hS₁ sid₁, hS₂ sid₂, ?_⟩
  refine OracleComp.IsCostBounded.bind (n := 3) (m := 8) hPrep fun _ => ?_
  refine isQueryBounded_spendReq_bind (m := 7) c _ _ _ _ fun s₁ => ?_
  refine isQueryBounded_settle_poll (m := 4) c s₁ _ (hS₁ s₁) _ fun _ => ?_
  refine isQueryBounded_spendReq_bind (m := 3) c _ _ _ _ fun s₂ => ?_
  exact isQueryBounded_settle_poll (m := 0) c s₂ _ (hS₂ s₂) _ fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private theorem succProbability_actDoubleSpendAttack_factNoConsume_eq_one (n : ℕ)
    (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (κ : ℕ) (hc0 : c ≠ 0) (h0 : (0 : Fin (n + 1)) ∉ C) (hc : c ∉ C)
    (hmax : 1 < maxCredit κ) :
    Game.succProbability
      (actDoubleSpendGame (factNoConsume n maxCredit ctxBound).toProtocol
        (dummyAdversary (n + 1) _ _) C c z (actDoubleSpendAttack n c) κ) = 1 := by
  have hzeroLt : 0 < maxCredit κ := Nat.zero_lt_of_lt hmax
  have hcan := attackNote0_canSpend c hmax
  dsimp only [attackNote0] at hcan
  let F := factNoConsume n maxCredit ctxBound
  let s0 : F.State := { secParam := κ, corrupt := C }
  let s1 := (factNoConsumeOnInput maxCredit ctxBound c (.issueReq [] 1) s0).2
  let s2 := (factNoConsumeOnInput maxCredit ctxBound 0 (.issueDecide 0 true) s1).2
  let s3 : F.State := attackIssuedState κ C c
  let s4 : F.State := attackSpend0ReqState maxCredit ctxBound κ C c
  let s5 : F.State := (factNoConsumeOnInput maxCredit ctxBound 0 (.spendRefund 0 (some 0)) s4).2
  let s6 : F.State := (factNoConsumeOnBackdoor maxCredit (.deliverSpend 0) s5).2
  let s7 : F.State := (factNoConsumeOnInput maxCredit ctxBound c (.spendReq 0 [] 1) s6).2
  let s8 : F.State := (factNoConsumeOnInput maxCredit ctxBound 0 (.spendRefund 1 (some 0)) s7).2
  let s9 : F.State := (factNoConsumeOnBackdoor maxCredit (.deliverSpend 1) s8).2
  have hs3 : (factNoConsumeOnBackdoor maxCredit (.deliverIssue 0) s2).2 = s3 := by
    simp [s3, s2, s1, s0, attackIssuedState, attackNote0, factNoConsumeOnBackdoor,
      factNoConsumeOnInput, factOnBackdoor, factOnInput, hc0, hmax, ACTState.settleIssue,
      actOwnerOf, hc]
  have hs6 : s6.notes = [attackNote0 c] ∧ s6.corrupt = C ∧ s6.secParam = κ ∧ s6.spendReqs =
      [{ phase := .finalized (some { noteId := 1, refund := 0 }), client := c }] := by
    simp [s6, s5, s4, attackSpend0ReqState, attackIssuedState, factNoConsumeOnBackdoor,
      factNoConsumeOnInput, factOnInput, findACTNoteIdx, ACTState.noteOf, attackNote0, hc0, hcan,
      hzeroLt, actOwnerOf, hc]
  rcases hs6 with ⟨hs6_notes, hs6_cor, hs6_sec, hs6_spends⟩
  have hs9 : s9.spendReqs[1]? =
      some { phase := .finalized (some { noteId := 3, refund := 0 }), client := c } := by
    simp [s9, s8, s7, factNoConsumeOnBackdoor, factNoConsumeOnInput, factOnInput,
      findACTNoteIdx, ACTState.noteOf, hs6_notes, hs6_cor, hs6_sec, hs6_spends, attackNote0, hc0,
      hcan, hzeroLt, actOwnerOf, hc]
  refine succProbability_dummy_corruptRouter_pure_true F C κ s0 rfl _ ?_
  simp only [actDoubleSpendProgram, actDoubleSpendAttack, bind_assoc, pure_bind]
  rw [runFrom_corruptRouter_bind_queryParty F (factNoConsumeOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) κ C hc _ s0,
    runFrom_corruptRouter_bind_queryParty F (factNoConsumeOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) κ C h0 _ s1,
    runFrom_corruptRouter_bind_inr F (factNoConsumeOnBackdoor maxCredit) (fun _ _ => rfl) κ C _ s2,
    hs3]
  rw [runFrom_corruptRouter_spendCycle F (factNoConsumeOnInput maxCredit ctxBound)
      (factNoConsumeOnBackdoor maxCredit) (fun _ _ _ => rfl) (fun _ _ => rfl) κ hc h0 0 [] 1 0
      s3 s4 s5 s6 (res := { noteId := 1, refund := 0 })
      (by simp [s3, factNoConsumeOnInput, factOnInput, hc0, attackIssuedState, ACTState.noteOf,
        findACTNoteIdx, attackNote0, actOwnerOf, hc, hcan])
      (by simp [s3, s4, attackSpend0ReqState, factNoConsumeOnInput, hc0]) rfl rfl
      (by simp only [factNoConsumeOnInput, factOnInput, hc0, ↓reduceIte, hs6_spends,
        List.getElem?_cons_zero, beq_self_eq_true])
      (by simp [factNoConsumeOnInput, factOnInput, hc0, hs6_spends])]
  all_goals try rfl
  rw [runFrom_corruptRouter_spendCycle F (factNoConsumeOnInput maxCredit ctxBound)
      (factNoConsumeOnBackdoor maxCredit) (fun _ _ _ => rfl) (fun _ _ => rfl) κ hc h0 0 [] 1 1
      s6 s7 s8 s9 (res := { noteId := 3, refund := 0 })
      (by simp [factNoConsumeOnInput, factOnInput, hc0, ACTState.noteOf, findACTNoteIdx, hs6_notes,
        hs6_cor, hs6_sec, hs6_spends, attackNote0, actOwnerOf, hc, hcan]) rfl rfl rfl
      (by simp only [factNoConsumeOnInput, factOnInput, hc0, ↓reduceIte, hs9, beq_self_eq_true])
      (by simp [factNoConsumeOnInput, factOnInput, hc0, hs9])]
  all_goals try rfl
  uc_norm

-- Positive monitor-latch witness plus double-spend soundness on `fact` vs
-- `Game.SuccWithin.not_of_lt` refutation on `factNoConsume`.
example :
    actStateSafe (n := 2) maxCap { secParam := 2, corrupt := ∅, totalGranted := 1 } = false ∧
    (factMonitorOnInput (n := 2) maxCap ctxCap 1 (.issueReq [] 1)
      { act := { secParam := 2, corrupt := ∅, totalGranted := 1 } }).2.violated = true ∧
    spendRefundConsumed (n := 2) 0 (.spendRefund 0 (some 0))
      (attackSpend0ReqState maxCap ctxCap 2 ∅ 1)
      (factNoConsumeOnInput (n := 2) maxCap ctxCap 0 (.spendRefund 0 (some 0))
        (attackSpend0ReqState maxCap ctxCap 2 ∅ 1)).2 = false ∧
    let WithinQ : ℕ → ℕ → ACTDoubleSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => Game.WithinQueries κ q (fun k z => actDoubleSpendProgram 1 k z adv)
    let WithinStage : ℕ → ℕ → ACTDoubleSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => (adv.prep κ []).IsQueryBounded q ∧
        (∀ sid, (adv.settle₁ κ [] sid).IsQueryBounded q) ∧
        (∀ sid, (adv.settle₂ κ [] sid).IsQueryBounded q)
    (∀ b ∈ (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
      {2} 1 [] (actDoubleSpendAttack 2 1) 2).support, b = false) ∧
    Game.SuccWithin
      (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinQ (fun _ _ => 0) ∧
    Game.SuccWithin
      (actDoubleSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinStage (fun _ _ => 0) ∧
    Game.succProbability (actDoubleSpendGame
      (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actDoubleSpendAttack 2 1) 2) = 1 ∧
    ¬ Game.SuccWithin
      (actDoubleSpendGame (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinQ (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (actDoubleSpendGame (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinStage (fun _ _ => 1 / 2) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro WithinQ WithinStage
  obtain ⟨hqbPrep, _, _, hqbProg⟩ := actDoubleSpendAttack_isQueryBounded 2 1 2 [] 0 0
  have hS₁ : ∀ sid, ((actDoubleSpendAttack 2 1).settle₁ 2 [] sid).IsQueryBounded 3 := by
    intro sid
    obtain ⟨_, h, _, _⟩ := actDoubleSpendAttack_isQueryBounded 2 1 2 [] sid 0
    exact h.mono (by omega)
  have hS₂ : ∀ sid, ((actDoubleSpendAttack 2 1).settle₂ 2 [] sid).IsQueryBounded 3 := by
    intro sid
    obtain ⟨_, _, h, _⟩ := actDoubleSpendAttack_isQueryBounded 2 1 2 [] 0 sid
    exact h.mono (by omega)
  have hsucc : Game.succProbability (actDoubleSpendGame
      (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actDoubleSpendAttack 2 1) 2) = 1 :=
    succProbability_actDoubleSpendAttack_factNoConsume_eq_one 2 maxCap ctxCap {2} 1 [] 2
      (by simp) (by decide) (by decide) (by decide)
  have hlt : ((fun _ _ => (1 / 2 : ℝ≥0)) 2 11) <
      Game.succProbability (actDoubleSpendGame
        (factNoConsume 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
        (actDoubleSpendAttack 2 1) 2) := by
    rw [hsucc]
    norm_num
  refine ⟨fun b hb => fact_doubleSpend_support_false maxCap ctxCap
        (dummyAdversary (2 + 1) _ _) {2} 1 [] (actDoubleSpendAttack 2 1) 2 hb,
    fact_doubleSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinQ,
    fact_doubleSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinStage,
    hsucc,
    Game.SuccWithin.not_of_lt 2 11 (actDoubleSpendAttack 2 1) hqbProg hlt,
    Game.SuccWithin.not_of_lt 2 3 (actDoubleSpendAttack 2 1)
      ⟨hqbPrep.mono (by omega), hS₁, hS₂⟩ hlt⟩

private def factNoIssuerAuthOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  match x with
  | .issueDecide reqId accept =>
    match s.issueReqs[reqId]? with
    | some { phase := .pending ctx amt, client } =>
      (none, { s with
        issueReqs := s.issueReqs.set reqId { phase := .decided accept ctx amt, client := client } })
    | _ => (none, s)
  | _ => factOnInput maxCredit ctxBound i x s

private def factNoIssuerAuth (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init := fun κ C => pure { secParam := κ, corrupt := C }
  onInput := fun i x => StateT.mk fun s => pure (factNoIssuerAuthOnInput maxCredit ctxBound i x s)
  onBackdoor := fun q => StateT.mk fun s => pure (factOnBackdoor maxCredit q s)

private def actUnauthSpendAttack (n : ℕ) (c j : Fin (n + 1)) :
    ACTUnauthSpendAdv n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)) where
  prep := fun _ _ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) c (.issueReq [] 1)
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n)
      (.inl (j, .issueDecide 0 true))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverIssue 0))
    return ⟨0, [], 1⟩
  settle := fun _ _ sid => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid))
    return ()

private theorem queriesSatisfy_probQuery {ι : Type} {spec : OracleSpec ι}
    {p : ι → Prop} {q : ι} (hq : p q) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) p)
      (ProbOracleComp.query (spec := spec) q) := by
  classical
  simpa [OracleComp.QueriesSatisfy, ProbOracleComp.query, hq] using
    OracleComp.IsCostBounded.query
      (cost := fun x => if Sum.elim (fun _ => True) p x then 0 else 1) (Sum.inr q)

private theorem actUnauthSpendAttack_noIssueAccept (n : ℕ) (c j : Fin (n + 1))
    (κ : ℕ) (z : List Bool) (sid : ℕ) :
    ACTProgNoIssueAccept ((actUnauthSpendAttack n c j).prep κ z) ∧
      ACTProgNoIssueAccept ((actUnauthSpendAttack n c j).settle κ z sid) := by
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
      fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
        fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
          fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
      fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
        fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem actUnauthSpendAttack_isQueryBounded (n : ℕ) (c j : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (sid : ℕ) :
    ((actUnauthSpendAttack n c j).prep κ z).IsQueryBounded 3 ∧
      ((actUnauthSpendAttack n c j).settle κ z sid).IsQueryBounded 2 ∧
      (actUnauthSpendProgram c κ z (actUnauthSpendAttack n c j)).IsQueryBounded 7 := by
  have hPrep : ((actUnauthSpendAttack n c j).prep κ z).IsQueryBounded 3 :=
    isQueryBounded_threeQueries_pure _ _ _ _
  have hSettle : ∀ s, ((actUnauthSpendAttack n c j).settle κ z s).IsQueryBounded 2 := fun _ =>
    isQueryBounded_twoQueries_pure _ _ _
  refine ⟨hPrep, hSettle sid, ?_⟩
  refine OracleComp.IsCostBounded.bind (n := 3) (m := 4) hPrep fun _ => ?_
  refine isQueryBounded_spendReq_bind (m := 3) c _ _ _ _ fun s => ?_
  exact isQueryBounded_settle_poll (m := 0) c s _ (hSettle s) _ fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private theorem succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one (n : ℕ)
    (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (c j : Fin (n + 1)) (z : List Bool)
    (κ : ℕ) (hc0 : c ≠ 0) (h0 : (0 : Fin (n + 1)) ∉ C) (hc : c ∉ C) (hj : j ∈ C)
    (hmax : 1 < maxCredit κ) :
    Game.succProbability
      (actUnauthSpendGame (factNoIssuerAuth n maxCredit ctxBound).toProtocol
        (dummyAdversary (n + 1) _ _) C c z (actUnauthSpendAttack n c j) κ) = 1 := by
  have hcan := attackNote0_canSpend c hmax
  dsimp only [attackNote0] at hcan
  let F := factNoIssuerAuth n maxCredit ctxBound
  let s0 : F.State := { secParam := κ, corrupt := C }
  let s1 := (factNoIssuerAuthOnInput maxCredit ctxBound c (.issueReq [] 1) s0).2
  let s2 := (factNoIssuerAuthOnInput maxCredit ctxBound j (.issueDecide 0 true) s1).2
  let s3 : F.State := attackIssuedState κ C c
  let s4 : F.State := attackSpend0ReqState maxCredit ctxBound κ C c
  let s5 : F.State := attackSpend0RefundState maxCredit ctxBound κ C c
  let s6 : F.State := (factOnBackdoor maxCredit (.deliverSpend 0) s5).2
  have hs3 : (factOnBackdoor maxCredit (.deliverIssue 0) s2).2 = s3 := by
    simp [s3, s2, s1, s0, attackIssuedState, attackNote0, factNoIssuerAuthOnInput, factOnBackdoor,
      factOnInput, hc0, hmax, ACTState.settleIssue, actOwnerOf, hc]
  have hs6 : s6.spendReqs[0]? =
      some { phase := .finalized (some { noteId := 1, refund := 0 }), client := c } := by
    simp [s6, s5, attackSpend0RefundState, attackSpend0ReqState, attackIssuedState, factOnBackdoor,
      factOnInput, hc0, findACTNoteIdx, findUndeliveredACTNoteIdx, ACTState.noteOf,
      ACTState.acceptSpend, ACTState.settleSpend, resolveConflictingSpends, attackNote0, hcan,
      Nat.zero_lt_of_lt hmax, actOwnerOf, hc]
  refine succProbability_dummy_corruptRouter_pure_true F C κ s0 rfl _ ?_
  simp only [actUnauthSpendProgram, actUnauthSpendAttack, bind_assoc, pure_bind]
  rw [runFrom_corruptRouter_bind_queryParty F (factNoIssuerAuthOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) κ C hc _ s0,
    runFrom_corruptRouter_bind_inl_mem F (factNoIssuerAuthOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) κ C hj (.issueDecide 0 true) s1,
    runFrom_corruptRouter_bind_inr F (factOnBackdoor maxCredit) (fun _ _ => rfl) κ C
      (.deliverIssue 0) s2, hs3]
  rw [runFrom_corruptRouter_spendCycle F (factNoIssuerAuthOnInput maxCredit ctxBound)
    (factOnBackdoor maxCredit) (fun _ _ _ => rfl) (fun _ _ => rfl) κ hc h0 0 [] 1 0
    s3 s4 s5 s6 (res := { noteId := 1, refund := 0 })
    (by simp [s3, factNoIssuerAuthOnInput, factOnInput, hc0, attackIssuedState, ACTState.noteOf,
      findACTNoteIdx, attackNote0, actOwnerOf, hc, hcan]) rfl rfl rfl
    (by simp only [factNoIssuerAuthOnInput, factOnInput, hc0, ↓reduceIte, hs6, beq_self_eq_true])
    (by simp [factNoIssuerAuthOnInput, factOnInput, hc0, hs6])]
  all_goals try rfl
  uc_norm

-- `ACTProgNoIssueAccept` separation, `fact_unauthSpend_succWithin` soundness, and sharp
-- `Game.SuccWithin.not_of_lt` refutation on `factNoIssuerAuth` under `Game.WithinQueries` and
-- custom `Within`.
example :
    ¬ ACTProgNoIssueAccept badIssuePrep ∧
    ACTProgNoIssueAccept ((actUnauthSpendAttack 2 1 2).prep 2 []) ∧
    (∀ sid, ACTProgNoIssueAccept ((actUnauthSpendAttack 2 1 2).settle 2 [] sid)) ∧
    let WithinQ : ℕ → ℕ → ACTUnauthSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => ACTProgNoIssueAccept (adv.prep κ []) ∧
        Game.WithinQueries κ q (fun k z => actUnauthSpendProgram 1 k z adv)
    let WithinStage : ℕ → ℕ → ACTUnauthSpendAdv 2 (RoutedNetQ 3 ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput 2) (ACTBackR 2)) → Prop :=
      fun κ q adv => ACTProgNoIssueAccept (adv.prep κ []) ∧
        (adv.prep κ []).IsQueryBounded q ∧ (∀ sid, (adv.settle κ [] sid).IsQueryBounded q)
    (∀ b ∈ (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
      {2} 1 [] (actUnauthSpendAttack 2 1 2) 2).support, b = false) ∧
    Game.SuccWithin
      (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinQ (fun _ _ => 0) ∧
    Game.SuccWithin
      (actUnauthSpendGame (fact 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 [])
      WithinStage (fun _ _ => 0) ∧
    Game.succProbability (actUnauthSpendGame
      (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actUnauthSpendAttack 2 1 2) 2) = 1 ∧
    ¬ Game.SuccWithin
      (actUnauthSpendGame (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinQ (fun _ _ => 1 / 2) ∧
    ¬ Game.SuccWithin
      (actUnauthSpendGame (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _)
        {2} 1 []) WithinStage (fun _ _ => 1 / 2) := by
  have hbad : ¬ ACTProgNoIssueAccept badIssuePrep := by
    intro h
    exact (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1 rfl
  obtain ⟨hno, _⟩ := actUnauthSpendAttack_noIssueAccept 2 1 2 2 [] 0
  refine ⟨hbad, hno, fun sid => (actUnauthSpendAttack_noIssueAccept 2 1 2 2 [] sid).2, ?_⟩
  intro WithinQ WithinStage
  obtain ⟨hqbPrep0, _, hqbProg⟩ := actUnauthSpendAttack_isQueryBounded 2 1 2 2 [] 0
  have hqbSettle : ∀ sid, ((actUnauthSpendAttack 2 1 2).settle 2 [] sid).IsQueryBounded 3 := by
    intro sid
    obtain ⟨_, h, _⟩ := actUnauthSpendAttack_isQueryBounded 2 1 2 2 [] sid
    exact h.mono (by omega)
  have hsucc : Game.succProbability (actUnauthSpendGame
      (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
      (actUnauthSpendAttack 2 1 2) 2) = 1 :=
    succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one 2 maxCap ctxCap {2} 1 2 [] 2
      (by simp) (by decide) (by decide) (by decide) (by decide)
  have hlt : ((fun _ _ => (1 / 2 : ℝ≥0)) 2 7) <
      Game.succProbability (actUnauthSpendGame
        (factNoIssuerAuth 2 maxCap ctxCap).toProtocol (dummyAdversary (2 + 1) _ _) {2} 1 []
        (actUnauthSpendAttack 2 1 2) 2) := by
    rw [hsucc]
    norm_num
  refine ⟨fun b hb => fact_unauthSpend_support_false maxCap ctxCap
        (dummyAdversary (2 + 1) _ _) {2} 1 [] (actUnauthSpendAttack 2 1 2) 2 (by decide) hno hb,
    fact_unauthSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinQ
      (by decide) (fun _ _ _ hw => hw.1),
    fact_unauthSpend_succWithin maxCap ctxCap (dummyAdversary (2 + 1) _ _) {2} 1 [] WithinStage
      (by decide) (fun _ _ _ hw => hw.1),
    hsucc,
    Game.SuccWithin.not_of_lt 2 7 (actUnauthSpendAttack 2 1 2) ⟨hno, hqbProg⟩ hlt,
    Game.SuccWithin.not_of_lt 2 3 (actUnauthSpendAttack 2 1 2)
      ⟨hno, hqbPrep0.mono (by omega), hqbSettle⟩ hlt⟩

-- Negative monitor witnesses for `spendRefundConsumed` (already-consumed pre-state note and
-- illegal phase jumps) and `deliverSpendSettled` (missing undelivered change note, illegal
-- phase jumps, and deleting a zero-balance change note instead of marking it delivered),
-- contrasted with valid `factOnInput`/`factOnBackdoor` steps.
example :
    let n1 : ACTNote 1 :=
      { id := 1, owner := some 1, credit := 0, refund := 0, ctx := [], delivered := true }
    let n3 : ACTNote 1 :=
      { id := 3, owner := some 1, credit := 0, refund := 1, ctx := [], delivered := false }
    let n1Undel : ACTNote 1 :=
      { id := 1, owner := some 1, credit := 0, refund := 0, ctx := [], delivered := false }
    let sConsumed : ACTState 1 :=
      { secParam := 0, corrupt := ∅, totalGranted := 1, totalSpent := 1, notes := [n1],
        spendReqs := [⟨.finalized (some ⟨1, 0⟩), 1⟩, ⟨.pending 0 [] 0, 1⟩] }
    let sFaultyAccept : ACTState 1 :=
      { sConsumed with
        totalGranted := 2, notes := n3 :: sConsumed.notes,
        spendReqs := [⟨.finalized (some ⟨1, 0⟩), 1⟩, ⟨.decided (some 1) [] 0, 1⟩] }
    let sDecNone : ACTState 1 :=
      { secParam := 0, corrupt := ∅, spendReqs := [⟨.decided none [] 1, 1⟩] }
    let sDecSome : ACTState 1 :=
      { secParam := 0, corrupt := ∅, spendReqs := [⟨.decided (some 0) [] 1, 1⟩] }
    let sFinSome : ACTState 1 :=
      { secParam := 0, corrupt := ∅, spendReqs := [⟨.finalized (some ⟨1, 0⟩), 1⟩] }
    let sPend : ACTState 1 :=
      { secParam := 0, corrupt := ∅, spendReqs := [⟨.pending 0 [] 1, 1⟩] }
    let sValidPre : ACTState 1 :=
      { secParam := 0, corrupt := ∅, notes := [n1Undel],
        spendReqs := [⟨.decided (some 0) [] 1, 1⟩] }
    spendRefundConsumed 0 (.spendRefund 1 (some 1)) sConsumed sFaultyAccept = false ∧
    spendRefundConsumed 0 (.spendRefund 0 (some 0)) sDecNone sDecSome = false ∧
    spendRefundConsumed 0 (.spendRefund 0 (some 0)) { secParam := 0, corrupt := ∅ } sDecSome =
      false ∧
    spendRefundConsumed 0 (.spendRefund 0 (some 0)) sPend sFinSome = false ∧
    spendRefundConsumed 0 (.spendRefund 0 (some 0)) sDecSome sDecSome = true ∧
    deliverSpendSettled (.deliverSpend 0) sPend sFinSome = false ∧
    deliverSpendSettled (.deliverSpend 0) sDecNone sFinSome = false ∧
    deliverSpendSettled (.deliverSpend 0) { secParam := 0, corrupt := ∅ } sFinSome = false ∧
    deliverSpendSettled (.deliverSpend 0) sDecSome sFinSome = false ∧
    actStateSafe (fun _ => 10) sFinSome = true ∧
    deliverSpendSettled (.deliverSpend 0) sValidPre sFinSome = false ∧
    deliverSpendSettled (.deliverSpend 0) sValidPre
      (factOnBackdoor (fun _ => 10) (.deliverSpend 0) sValidPre).2 = true := by
  simp [actStateSafe, ACTState.totalOutstanding, spendRefundConsumed, deliverSpendSettled,
    factOnBackdoor, ACTState.settleSpend, findUndeliveredACTNoteIdx, ACTState.noteOf,
    findACTNoteIdx, actOwnerOf]

end Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditTokenConcrete
