/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib

/-! Registry references resolve through imports; failed commands do not add partial records. -/

register_result "registry-fixture" where
  title := "Parameterized mapping"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := "Fixture only", locator := unverified }]
  theorems := [Turing.MultiTapeTM.ComputableInSpaceWithOutput.mapWith]
  scope := "A checked existing theorem used to exercise registry elaboration."

/-- error: result ID must contain lowercase letters, digits or hyphens -/
#guard_msgs in
register_result "bad--id" where
  title := "Malformed ID"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [Nat.succ]
  scope := "Rejected before registration."

/-- error: duplicate result ID: registry-fixture -/
#guard_msgs in
register_result "registry-fixture" where
  title := "Duplicate"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [Turing.MultiTapeTM.ComputableInSpaceWithOutput.mapWith]
  scope := "Rejected."

/-- error: duplicate registered theorem: Turing.MultiTapeTM.ComputableInSpaceWithOutput.mapWith -/
#guard_msgs in
register_result "registry-duplicate" where
  title := "Duplicate theorem"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [Turing.MultiTapeTM.ComputableInSpaceWithOutput.mapWith]
  scope := "Rejected."

/-- error: Unknown constant `Missing.registryTheorem` -/
#guard_msgs in
register_result "registry-missing" where
  title := "Missing name"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [Missing.registryTheorem]
  scope := "Rejected."

/-- error: registered declarations must be propositions -/
#guard_msgs in
register_result "registry-nonprop" where
  title := "A function is not a theorem"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [Nat.succ]
  scope := "Rejected."

private theorem hiddenRegistry : True := True.intro

/-- error: private declarations cannot be registered -/
#guard_msgs in
register_result "registry-private" where
  title := "A private declaration"
  topic := "regression fixture"
  sources := [{ paper := AroraBarak09, theorem := unverified, locator := unverified }]
  theorems := [hiddenRegistry]
  scope := "Rejected."

register_result "registry-original-fixture" where
  title := "Source-free original fixture with cross-module corollary and provenance"
  topic := "regression fixture"
  original := true
  sources := []
  theorems := [Nat.add_comm]
  corollaries := [Turing.MultiTapeTM.ComputableInSpaceWithOutput.mapWith]
  review := .agentReviewed
  reviewNote := "Fixture check by test suite."
  scope := "Exercises original := true, cross-module corollaries, review and reviewNote."

/-- error: a recorded result needs a source reference -/
#guard_msgs in
register_result "registry-cited-empty-sources" where
  title := "Cited result missing sources"
  topic := "regression fixture"
  sources := []
  theorems := [Nat.mul_comm]
  scope := "Rejected when original is false."

/-- error: expected `true` or `false` for `original` -/
#guard_msgs in
register_result "registry-bad-original" where
  title := "Invalid original flag"
  topic := "regression fixture"
  original := maybe
  theorems := [Nat.mul_comm]
  scope := "Rejected."

/-- error: duplicate result field: original -/
#guard_msgs in
register_result "registry-dup-original" where
  title := "Duplicate original clause"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  scope := "Rejected."
  original := false

/-- error: duplicate result field: corollaries -/
#guard_msgs in
register_result "registry-dup-corollaries" where
  title := "Duplicate corollaries clause"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  corollaries := [Nat.add_assoc]
  scope := "Rejected."
  corollaries := [Nat.mul_assoc]

/-- error: duplicate corollary theorem: Nat.mul_comm -/
#guard_msgs in
register_result "registry-dup-corollary-thm" where
  title := "Corollary repeating a primary theorem"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  corollaries := [Nat.mul_comm]
  scope := "Rejected."

/-- error: non-recorded review status requires a nonempty reviewNote naming the reviewer -/
#guard_msgs in
register_result "registry-agent-no-note" where
  title := "Agent review without note"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  review := .agentReviewed
  scope := "Rejected."

/-- error: non-recorded review status requires a nonempty reviewNote naming the reviewer -/
#guard_msgs in
register_result "registry-ext-agent-no-note" where
  title := "External agent review without note"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  review := .externalAgentReviewed
  scope := "Rejected."

/-- error: non-recorded review status requires a nonempty reviewNote naming the reviewer -/
#guard_msgs in
register_result "registry-human-no-note" where
  title := "Human review without note"
  topic := "regression fixture"
  original := true
  theorems := [Nat.mul_comm]
  review := .humanReviewed
  scope := "Rejected."

open Lean Elab Command in
run_cmd do
  let registered := CslibFrontierResults.entries.getState (← getEnv)
  unless (registered.filter (·.id == "registry-fixture")).size == 1 do
    throwError "the valid fixture was not registered exactly once"
  let origHits := registered.filter (·.id == "registry-original-fixture")
  let some orig := origHits[0]?
    | throwError "the original fixture was not registered"
  unless origHits.size == 1 && orig.original && orig.sources.isEmpty &&
      orig.corollaries.size == 1 && orig.review == .agentReviewed &&
      orig.reviewNote == "Fixture check by test suite." &&
      orig.registryFile == "CslibFrontierTests/ResultsRegistry.lean" &&
      orig.registryLine > 1 do
    throwError "the original fixture recorded unexpected metadata"
  let rejected := ["registry-duplicate", "registry-missing", "registry-nonprop",
    "registry-private", "registry-cited-empty-sources", "registry-bad-original",
    "registry-dup-original", "registry-dup-corollaries", "registry-dup-corollary-thm",
    "registry-agent-no-note", "registry-ext-agent-no-note", "registry-human-no-note"]
  if registered.any (fun entry => rejected.contains entry.id) then
    throwError "a rejected command left a partial registry record"
