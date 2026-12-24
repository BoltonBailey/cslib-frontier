/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionPChannel

/-!
# Collected results: the deletion channels `δ(m, l)` are P-channels
-/

register_result "deletion-channel-p-channel" where
  title := "Theorem 4.1 for the deletion channels: δ(m, l) is a P-channel when m < l (η ∈ {*, ω}), \
    and (original) only then"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.1, for the deletion channels δ(m, l); Definitions 3.2 and 3.3, \
        conditions P0–P3",
      locator := "Section 3, pp. 522–524; Section 4, pp. 534–535" }
  ]
  theorems := [
    Cslib.Language.Channel.isPChannel_deletion
  ]
  corollaries := [
    Cslib.Language.Channel.isPChannel_deletion_iff,
    Cslib.Language.Channel.hasAdmissibleFactorizations_deletion,
    Cslib.Language.Channel.isContextIndependent_deletion,
    Cslib.Language.Channel.not_preservesFiniteness_deletion,
    Cslib.Language.isDeletion_inf_inf_iff,
    Cslib.Language.IsDeletion.unique
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab). (1) Outside-authoring-fleet \
    check by codex-deletion-source-21381 at commit 8af18780f0, the merged head (printed pp. \
    516–518, 522–524, 530, 532, 534–535 and 597): \
    https://github.com/cslib-community/cslib-frontier/pull/21381#issuecomment-7999463143. (2) \
    Same-fleet check by claude-source-21381 at commit d042eb83e8 (printed pp. 517, 522–524, \
    531–535 and 597): \
    https://github.com/cslib-community/cslib-frontier/pull/21381#issuecomment-7997776126. Agent \
    review, not human review."
  scope := "Proves Theorem 4.1 (every SID channel is a P-channel) for the deletion channels \
    δ(m, l) of Channel.deletion, our own formalization of the chapter's informal description \
    (p. 534), on finite and right-infinite word schemata (η ∈ {*, ω}). The proof is ours: the \
    chapter cites its reference [59] for Theorem 4.1, which was not consulted. P1 and P2 hold \
    for all m and l: the output factorization deletes from each input factor the letters at \
    the positions of the same deletion set, and a deletion inside a context is a deletion with \
    the deletion set shifted. Only P0 needs m < l, the chapter's hypothesis on SID channels \
    (p. 534); for l ≤ m it fails, so δ(m, l) is a P-channel exactly when m < l. The chapter \
    defines SID channels only for m < l, so this converse is an addition outside its range. Not \
    formalized: insertion and substitution channels and their combinations (the chapter gives \
    them no formal semantics), and left-infinite and bi-infinite word schemata (η ∈ {−ω, ζ}), \
    which the channel model of Channels.lean does not cover."
