/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Codec

/-!
# Cancellation of `OracleCodec.adapt` against `ProbOracleComp.simulate`

Library infrastructure (no cited result): when a word-level oracle program answers each typed
query `q` by encoding `embed q` through `codec.encodeQuery`, issuing the word query, and decoding
the reply with a left inverse `dec q` of `codec.encodeReply (embed q)`, adapting the resulting
word program back through `codec.adapt` recovers `ProbOracleComp.simulate` along `embed`
(`adapt_simulate_embed`), and in particular recovers the original typed program when `embed = id`
(`adapt_simulate_id`).

## Main results

* `Cslib.OracleCodec.adapt_simulate_embed`: `codec.adapt` cancels word-encoded simulation along
  an arbitrary query embedding `embed` into a dependent reply family `spec`.
* `Cslib.OracleCodec.adapt_simulate_id`: specialization to `embed = id`, recovering the typed
  program unchanged.
-/

public section

namespace Cslib.OracleCodec

/-- Adapting a word oracle program that simulates typed queries via `codec.encodeQuery ∘ embed` and
reply decoder `dec` recovers simulation along `embed` whenever `dec` inverts `codec.encodeReply`. -/
theorem adapt_simulate_embed {Op Query Q : Type} {spec : Query → Type} {α : Type}
    (codec : OracleCodec Op Query spec) (embed : Q → Query)
    (dec : (q : Q) → List Bool → spec (embed q))
    (hdec : ∀ q r, dec q (codec.encodeReply (embed q) r) = r)
    (prog : ProbOracleComp (fun q : Q => spec (embed q)) α) :
    codec.adapt (ProbOracleComp.simulate
        (fun q => dec q <$> ProbOracleComp.query (codec.encodeQuery (embed q))) prog) =
      ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := spec) (embed q)) prog := by
  rw [OracleCodec.adapt, ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    codec.functionOracle_encodeQuery, ← LawfulFunctor.comp_map]
  have hid : dec q ∘ codec.encodeReply (embed q) = id := funext (hdec q)
  rw [hid, id_map]

/-- Adapting a word oracle program that simulates typed queries through `codec.encodeQuery` and
inverts `codec.encodeReply` with `dec` recovers the typed program unchanged. -/
theorem adapt_simulate_id {Op Query : Type} {spec : Query → Type} {α : Type}
    (codec : OracleCodec Op Query spec)
    (dec : (q : Query) → List Bool → spec q)
    (hdec : ∀ q r, dec q (codec.encodeReply q r) = r)
    (prog : ProbOracleComp spec α) :
    codec.adapt (ProbOracleComp.simulate
        (fun q => dec q <$> ProbOracleComp.query (codec.encodeQuery q)) prog) = prog :=
  (adapt_simulate_embed codec id dec hdec prog).trans (ProbOracleComp.simulate_query_self prog)

end Cslib.OracleCodec
