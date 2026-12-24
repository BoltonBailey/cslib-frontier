/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound

/-!
# Collected results: Carlitz's Kloosterman Frobenius extension-field power-sum identity
-/

register_result "carlitz-kloosterman-frobenius-power-sum" where
  title := "Frobenius eigenvalue power-sum identity for Kloosterman sums over finite field \
    extensions"
  topic := "number theory"
  sources := [
    { paper := Carlitz1969,
      theorem := "§5, (5.2) and (5.5)",
      locator := "Acta Arith. 16 (1969), §5, p. 187" }
  ]
  theorems := [
    Cslib.NumberTheory.exists_kloosterman_frobenius_roots
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet Codex agent review by codex-carlitz-power-sum-21765 \
    (@edemaine, agent review, not human review) at commit \
    1303534e144a55115e973bd86e25551393eda193 on 2026-12-24 \
    (https://github.com/cslib-community/cslib-frontier/pull/21765#issuecomment-8022843640) \
    verified Carlitz1969 §5, (5.2) and (5.5), p. 187 \
    (https://matwbn.icm.edu.pl/ksiazki/aa/aa16/aa1625.pdf) directly against the unchanged \
    statement of exists_kloosterman_frobenius_roots (canonical trace character, unit inversion, \
    Vieta equations, and degree-n extension power sum). The original Weil (1948) passage for the \
    root-norm equalities was not verified in that check."
  scope := "For any finite field F of prime characteristic p and any nonzero a : F, \
    exists_kloosterman_frobenius_roots exhibits complex roots α, β satisfying the Vieta \
    equations α + β = -K(1, a; traceAddChar p F) and α * β = |F| together with the \
    extension-field power-sum formula K(1, algebraMap F E a; traceAddChar p E) = \
    -(α ^ Module.finrank F E + β ^ Module.finrank F E) for every finite field extension E / F \
    (matching Carlitz1969 §5, (5.2) and (5.5), p. 187, with the canonical trace character \
    traceAddChar p and unit inversion). The theorem also proves the Weil root-norm equalities \
    ‖α‖ = ‖β‖ = √|F| (consumed by norm_kloostermanSum_le_two_mul_sqrt); those root-norm \
    equalities belong to the Weil (1948) bound (proved via Stepanov extension-tower bounds and \
    pole blowup rather than from Carlitz's recurrence alone), and this entry records source \
    correspondence only for Carlitz1969 §5, (5.2) and (5.5). At a = 0 the Vieta data and \
    extension-field power-sum identity cannot hold simultaneously (checked witness over ZMod 2 \
    and GaloisField 2 2). No machine, adversary, or computational bound."
