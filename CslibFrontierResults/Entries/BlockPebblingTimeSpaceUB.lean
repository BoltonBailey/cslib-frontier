/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebblingTimeSpaceUB

/-!
# Collected results: Block-pebbling time-to-space simulation for multi-bit transducers

Independent formulation (`original := true`, `sources := []`) of deterministic multi-tape Turing
machine transducer simulations via block pebbling. Credits Hopcroft-Paul-Valiant
([HopcroftPaulValiant1977], JACM 24(2), 1977, pp. 332-337, §2 Theorem 1 and Corollary 1, p. 336)
for the underlying deterministic length-indexed language-inclusion construction; arbitrary encoded
outputs, per-input clocks, uncharged write-only output, and the charged short-output corollary are
additional Lean content.
-/

register_result "block-pebbling-transducer-time-space-ub" where
  title := "Block-pebbling O(M / (log₂ M + 1) + 1) workspace simulation (M = max |encIn a| \
    (t a)) and generic pebbling bridges for multi-bit deterministic multi-tape Turing machine \
    transducers"
  topic := "space complexity"
  original := true
  sources := []
  theorems := [
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInO.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator
  ]
  corollaries := [
    Turing.MultiTapeTM.blockPebblingSpace_dyadic_le
  ]
  scope := "Independent formulation (original := true, sources := []; makes no claim of \
    historical novelty or verified external source coverage). Credits Hopcroft-Paul-Valiant \
    (JACM 24(2), 1977, pp. 332-337, §2 Theorem 1 and Corollary 1, p. 336) for the underlying \
    deterministic length-indexed language-inclusion construction (first for tape-constructible \
    clocks and then for all clocks by successive guesses); arbitrary encoded outputs \
    (encIn, encOut), per-input clocks t : α → ℕ (requiring neither |encIn a| ≤ t a nor \
    time-constructibility), uncharged write-only output streaming, and the charged short-output \
    corollary are additional Lean content. The fixed-hpvParameters div-log workspace claim \
    belongs specifically to the four corollaries ComputableInTimeAndSpace.exists_space_div_log, \
    ComputableInTimeAndSpaceOfLength.exists_space_div_log, ComputableInO.exists_space_div_log, \
    and ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le: each gives work-tape \
    space c * (M / (Nat.log2 M + 1) + 1) for a constant c with M = max (encIn a).length (t a) \
    (resp. max n (t n) or max (encIn a).length (T a)), which is o(M) as M → ∞, reduces to \
    O(t a / (Nat.log2 (t a) + 1) + 1) = o(t a) as t a → ∞ when (encIn a).length ≤ O(t a), and is \
    dominated by the input-length bound O((encIn a).length / (Nat.log2 (encIn a).length + 1) + 1) \
    when t a ≤ (encIn a).length (even though the initial input scan itself stores only a \
    logarithmic-length counter). Outputs are streamed bit-by-bit onto the uncharged write-only \
    output tape via a virtual-input QueryMachine and an amortized linear-time output-bit probe; \
    computableInSpace_div_log_of_length_le produces a charged ComputableInSpaceWithOutput \
    certificate under the pointwise ≼ hypothesis \
    hlen : (fun a => (encOut (f a)).length) ≼ fun a => M / (Nat.log2 M + 1), meaning \
    (encOut (f a)).length ≤ c₀ * (M / (Nat.log2 M + 1) + 1) for a constant c₀. The two generic \
    theorems are ingredients rather than div-log bounds: \
    ComputableInTimeAndSpace.exists_space_of_evaluator is a generic bridge giving workspace \
    c * S a under supplied log-floor and evaluator driver-space premises (with no sublinearity \
    premise on S), and ComputableInTimeAndSpace.exists_space_blockPebbling instantiates the HPV \
    evaluator for an arbitrary block schedule P : OuterSearch.Parameters, giving the schedule \
    envelope c * blockPebblingSpace P (encIn a).length (32 * max (encIn a).length (t a) + 32) \
    (which can be quadratic in the horizon when block width is 1 and horizon equals the guess; \
    corollary blockPebblingSpace_dyadic_le bounds this envelope for dyadic HPV schedules)."
