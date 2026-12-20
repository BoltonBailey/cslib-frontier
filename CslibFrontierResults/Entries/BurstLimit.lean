/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CyclicBurst

/-!
# Burst detection and erasure recovery for cyclic codes
-/

register_result "cyclic-burst-limit" where
  title := "Sharp burst detection and burst erasure recovery for cyclic codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Problem 8.4(1)–(2)",
      locator := "Ch. 8, Problems, p. 257" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.detects_bursts_iff,
    Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.recovers_burst_erasures_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-burst-source-1 (Codex GPT-6, authoring fleet) checked \
    Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, Problem 8.4, \
    p. 257, and the detection and recovery conventions. See the statement comparison at \
    https://github.com/brandonweeks/cslib-frontier/commit/c7e43370ebfc82cc514e4d3b1d56259700dcf705"
  scope := "For a cyclic linear code of length n and dimension k over any field and 0 ≤ t \
    ≤ n, every nonzero error within a nonwrapping interval of length at most t is \
    detected iff t ≤ n - k. The same threshold gives unique recovery from a known \
    erased interval. The cap includes the empty block and gives n for the zero code, \
    which otherwise has no largest threshold. No algorithm or cost claim."
