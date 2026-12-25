/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Brouwer.Contractible
import CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction

/-!
# Collected results: Brouwer no-retraction theorem and topological consequences
-/

register_result "brouwer-no-retraction" where
  title := "No-retraction theorem for compact sets and closed balls, with sphere \
    non-contractibility and frontier-fixing surjectivity"
  topic := "topology"
  original := true
  sources := []
  theorems := [
    Cslib.Brouwer.subset_image_of_eqOn_frontier,
    Cslib.Brouwer.not_exists_retraction_frontier,
    Cslib.Brouwer.not_exists_retraction_sphere
  ]
  corollaries := [
    Cslib.Brouwer.not_contractibleSpace_frontier,
    Cslib.Brouwer.not_contractibleSpace_sphere
  ]
  review := .recorded
  reviewNote := "Classical topology theorems recorded with original := true and sources := [] \
    because no external reference source was consulted during formalization. Not yet reviewed by \
    a non-author."
  scope := "Formalizes frontier-fixing surjectivity (Cslib.Brouwer.subset_image_of_eqOn_frontier) \
    and the no-retraction theorem for any compact subset with nonempty interior in a real normed \
    space (Cslib.Brouwer.not_exists_retraction_frontier), as well as for positive-radius closed \
    balls in finite-dimensional real normed spaces (Cslib.Brouwer.not_exists_retraction_sphere), \
    deriving finite-dimensionality locally from compactness and nonempty interior via ClosedBall \
    compactness and reducing via Cslib.Brouwer.surjective_of_eq_id_off_bounded without assuming \
    convexity. Downstream consequences in Brouwer/Contractible.lean establish non-contractibility \
    of the frontier of any compact set with nonempty interior (not_contractibleSpace_frontier, \
    via Tietze extension, Urysohn's lemma, and subset_image_of_eqOn_frontier) and of \
    positive-radius spheres (not_contractibleSpace_sphere)."
