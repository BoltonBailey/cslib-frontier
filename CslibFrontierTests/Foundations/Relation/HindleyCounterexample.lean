/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Relation.HindleyCounterexample

assert_not_exists Real

open Relation Cslib.ForMathlib.Relation

-- `leftLoop` reaches both distinct normal forms `leftNF` and `rightNF`.
example : ReflTransGen HindleyStep .leftLoop .leftNF := .single .leftExit

example : ReflTransGen HindleyStep .leftLoop .rightNF :=
  .head .leftToRight (.single .rightExit)

-- Negative witness: `leftNF` has no outgoing step.
example : ¬ HindleyStep .leftNF .leftLoop := fun h => by cases h
