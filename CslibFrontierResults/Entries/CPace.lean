/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec

/-!
# Collected results: CPace PAKE honest agreement and passive transcript password hiding
-/

register_result "cpace-pake-agreement-and-transcript-uniformity" where
  title := "CPace achieves exact initiator–responder key agreement and unconditional passive \
    transcript password hiding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PAKE.CPace.finish_respond_eq,
    Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_uniform_nonzero,
    Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_distrib_eq_of_ne_zero
  ]
  scope := "Library-original formalization of the initiator–responder core of \
    draft-irtf-cfrg-cpace over an abstract prime-order additive ZMod q-module G with \
    Fintype.card G = q: finish_respond_eq proves exact matching intermediate session key isk \
    whenever calcGenerator p inp ≠ 0 and both parties share (PRS, CI, sid); \
    passiveTranscript_uniform_nonzero proves the two-message passive transcript (Ya, Yb) is \
    distributed as two independent uniform elements of G \\ {0}; \
    passiveTranscript_distrib_eq_of_ne_zero deduces unconditional zero-information passive \
    password hiding across any two nonzero-generator inputs. Active-adversary UC PAKE security \
    and concrete ciphersuite test vectors remain open."
