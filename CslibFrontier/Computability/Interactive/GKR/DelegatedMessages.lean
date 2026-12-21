/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Multiplexing delegated line queries with ordinary GKR messages

Every delegated request carries the equation and a request for its stateless honest prover.
The initial delimiter encodes a noncanonical binary natural, and the final bit is false.
This makes these requests distinguishable from both kinds of GKR challenge and from a
request for the next prover polynomial.

## Main definitions

* `LineEquation.requestWord`: framed delegated request word distinguishing delegated queries from
  core GKR messages.
* `LineEquation.decodeRequestWord`: computable total parser inverting `requestWord` and returning
  `none` on `encNat`, `encNatList`, and all non-image words.
* `LineEquation.combinedRespond`: prover response dispatcher routing delegated requests and core
  GKR messages.

## Main results

* `LineEquation.decodeRequestWord_requestWord`, `LineEquation.decodeRequestWord_eq_some_iff`:
  exact inversion characterization of `decodeRequestWord`.
* `LineEquation.computableInPolyTime_decodeRequestWord`: polynomial-time computability of
  `decodeRequestWord` for any polynomial-time decoder of the index type `I`.
* `LineEquation.combinedRespond_eq_decodeRequestWord`: equivalence between the classical
  `combinedRespond` dispatch and the computable `decodeRequestWord` parser.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

variable {I : Type} (encI : I ↪ List Bool)

namespace LineEquation

/-- Framed `LineEquation I` paired with an optional raw bit-word subprotocol message
(empty word for `none`, `true :: msg` for `some msg`). -/
abbrev encRequestPayload (I : Type) (encI : I ↪ List Bool) :
    LineEquation I × Option (List Bool) ↪ List Bool :=
  encProd (encLineEquation I encI) (encSilentOption encBits)

/-- Optional delegated request payload: empty word for `none`, `true :: payload` for `some`. -/
abbrev encDecodedRequest (I : Type) (encI : I ↪ List Bool) :
    Option (LineEquation I × Option (List Bool)) ↪ List Bool :=
  encSilentOption (encRequestPayload I encI)

/-- A delegated request. The absence of a payload asks the prover whether it endorses the
equation. A present payload is one of the subprotocol's ordinary word requests. -/
def requestWord (q : LineEquation I) (msg : Option (List Bool)) : List Bool :=
  delimit [false] ++ encRequestPayload I encI (q, msg) ++ [false]

theorem requestWord_injective : Function.Injective
    (fun x : LineEquation I × Option (List Bool) => requestWord encI x.1 x.2) := fun _ _ h => by
  simpa only [requestWord, List.append_cancel_right_eq, List.append_cancel_left_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.eta] using h

theorem length_encLineEquation_le_requestWord (q : LineEquation I) (msg : Option (List Bool)) :
    (encLineEquation I encI q).length ≤ (requestWord encI q msg).length := by
  simp only [requestWord, encRequestPayload, List.length_append, length_encProd,
    List.length_singleton]
  omega

private theorem last_bits_ne_false (n : ℕ) : n.bits.getLast? ≠ some false := by
  have h := List.rdropWhile_eq_self_iff.mp
    ((bits_ofBits n.bits).symm.trans (congrArg Nat.bits (Nat.foldr_bit_bits n)))
  by_cases hn : n.bits = []
  · simp [hn]
  · simpa [List.getLast?_eq_some_getLast hn] using h hn

theorem requestWord_ne_encNat (q : LineEquation I) (msg : Option (List Bool)) (n : ℕ) :
    requestWord encI q msg ≠ encNat n := fun h =>
  last_bits_ne_false n <| by
    simpa only [requestWord, encNat_apply, List.getLast?_concat] using
      (congrArg List.getLast? h).symm

theorem requestWord_ne_encNatList (q : LineEquation I) (msg : Option (List Bool)) (ns : List ℕ) :
    requestWord encI q msg ≠ encNatList ns := by
  cases ns with
  | nil => simp [requestWord]
  | cons n ns =>
    intro h
    simp only [requestWord, encNatList, encList_cons, encNat_apply, List.append_assoc] at h
    exact last_bits_ne_false n (by rw [← (delimit_append_inj h).1]; rfl)

/-- Total polynomial-time decoder for `encLineEquation I encI`, given a decoder for `encI`. -/
def lineEquationDecoder {I : Type} {encI : I ↪ List Bool} (D : Decoder encI) :
    Decoder (encLineEquation I encI) :=
  let dL := Decoder.list Decoder.nat
  (D.pair (Decoder.nat.pair (Decoder.nat.pair (dL.pair (dL.pair (dL.pair
    (Decoder.nat.pair (Decoder.nat.pair Decoder.nat)))))))).map
    (fun ⟨idx, layer, modulus, pt, l, r, claim, a0, a1⟩ =>
      ⟨idx, layer, modulus, pt, l, r, claim, a0, a1⟩)
    (fun q => (q.index, q.layer, q.modulus, q.point, q.left, q.right, q.claim, q.atZero, q.atOne))
    (fun _ => rfl)
    (fun _ => by simp [encLineEquation_apply, encLineEquationFields])

/-- Computable exact inverter for `requestWord encI`. Strips the leading `delimit [false]` prefix
and trailing `false` bit, decodes the payload with `D`, and checks exact round-trip equality with
`requestWord encI` so every word outside its range returns `none`. -/
def decodeRequestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (word : List Bool) : Option (LineEquation I × Option (List Bool)) :=
  let body := (word.drop 3).take ((word.drop 3).length - 1)
  let cand := (Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).decode body
  if decide (requestWord encI cand.1 cand.2 = word) then some cand else none

theorem decodeRequestWord_requestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (q : LineEquation I) (msg : Option (List Bool)) :
    decodeRequestWord D (requestWord encI q msg) = some (q, msg) := by
  simp only [decodeRequestWord, requestWord, delimit, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left,
    (Decoder.pair (lineEquationDecoder D) (Decoder.option Decoder.bits)).decode_enc (q, msg),
    decide_true, ↓reduceIte]

theorem decodeRequestWord_eq_some_iff {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (word : List Bool) (p : LineEquation I × Option (List Bool)) :
    decodeRequestWord D word = some p ↔ requestWord encI p.1 p.2 = word := by
  refine ⟨fun h => ?_, fun h => h ▸ decodeRequestWord_requestWord D p.1 p.2⟩
  simp only [decodeRequestWord] at h
  split_ifs at h with heq
  exact (Option.some.inj h) ▸ of_decide_eq_true heq

theorem decodeRequestWord_encNat {I : Type} {encI : I ↪ List Bool} (D : Decoder encI) (n : ℕ) :
    decodeRequestWord D (encNat n) = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun p hp =>
    requestWord_ne_encNat encI p.1 p.2 n ((decodeRequestWord_eq_some_iff D _ p).mp hp)

theorem decodeRequestWord_encNatList {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (ns : List ℕ) :
    decodeRequestWord D (encNatList ns) = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun p hp =>
    requestWord_ne_encNatList encI p.1 p.2 ns ((decodeRequestWord_eq_some_iff D _ p).mp hp)

/-- Exact inversion of `requestWord encI` is computable in polynomial time. -/
theorem computableInPolyTime_decodeRequestWord {I : Type} {encI : I ↪ List Bool}
    (D : Decoder encI) :
    ComputableInPolyTime (decodeRequestWord D) encBits (encDecodedRequest I encI) := by
  realize_ppt [decodeRequestWord, requestWord]

/-- Forward a verifier request to the line prover and read its bounded reply. -/
private noncomputable def queryMsg (q : LineEquation I) (lim : ℕ) (msg : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take lim <$> ProbOracleComp.query ((), requestWord encI q (some msg.2))

/-- Ask for an endorsement bit, then run the amplified verifier with each request identified by
the equation. An honest prover can decline a false claim before the subprotocol starts. -/
noncomputable def withMessages (V : LineEquation I → FunctionOracleComp Unit Bool)
    (limit : LineEquation I → ℕ) (q : LineEquation I) : FunctionOracleComp Unit Bool := do
  let endorsement ← List.take 1 <$> ProbOracleComp.query ((), requestWord encI q none)
  if endorsement = [true] then
    ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)
  else
    pure false

theorem isOraclePPTOn_withMessages {V : LineEquation I → FunctionOracleComp Unit Bool}
    {limit : LineEquation I → ℕ} (hV : IsOraclePPTOn (encLineEquation I encI) encBool V)
    (hl : ComputableInPolyTime limit (encLineEquation I encI) encUnary) :
    IsOraclePPTOn (encLineEquation I encI) encBool (withMessages encI V limit) := by
  have hbody : IsOraclePPTOn (encLineEquation I encI) encBool
      (fun q => ProbOracleComp.simulate (queryMsg encI q (limit q)) (V q)) :=
    hV.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit) (prepare := id) (by fun_prop)
      (by realize_ppt [queryMsg, requestWord])
  realize_ppt [withMessages, requestWord]

/-- Framing preserves soundness, including for a prover which changes its state when asked
whether it endorses the equation. -/
theorem withMessages_sound {V : LineEquation I → FunctionOracleComp Unit Bool}
    (limit : LineEquation I → ℕ) (q : LineEquation I) (δ : ℝ≥0∞)
    (hs : ∀ P, acceptProb (V q) P ≤ δ) (P : Complexity.Prover Unit) :
    acceptProb (withMessages encI V limit q) P ≤ δ := by
  rw [acceptProb, withMessages, Prover.run_bind, PMF.map_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun a => ?_
  by_cases ha : a.1 = [true]
  · simpa only [ha, ↓reduceIte, acceptProb, Prover.run_eq_runWith,
      ProbOracleComp.runWith_simulate] using
      hs { P with
        init := a.2
        respond := fun r => ProbOracleComp.runWith P.respond (queryMsg encI q (limit q) r) }
  · simp [ha]

open Classical in
/-- The message handler used by the combined prover. -/
noncomputable def combinedRespond (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Unit × List Bool → StateT P.State PMF (List Bool) := fun (op, word) s =>
  Function.extend (fun a : LineEquation I × Option (List Bool) => requestWord encI a.1 a.2)
    (fun a => PMF.pure (a.2.elim [decide (a.1.Correct C)] (answer a.1), s))
    (fun w => P.respond (op, w) s) word

/-- Use the original prover for GKR exchanges. Answer each framed request using its own
equation, leaving the outer prover state unchanged. -/
noncomputable abbrev combinedProver (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) :
    Complexity.Prover Unit :=
  { P with respond := combinedRespond encI C answer P }

open Classical in
theorem combinedProver_request (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit)
    (q : LineEquation I) (msg : Option (List Bool)) (s : P.State) :
    combinedRespond encI C answer P ((), requestWord encI q msg) s =
      PMF.pure (msg.elim [decide (q.Correct C)] (answer q), s) := by
  unfold combinedRespond
  exact (requestWord_injective encI).extend_apply _ _ (q, msg)

theorem combinedProver_ordinary (C : I → LayeredCircuit)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit) (w : List Bool)
    (hw : (∃ n, encNat n = w) ∨ ∃ ns, encNatList ns = w) (s : P.State) :
    combinedRespond encI C answer P ((), w) s = P.respond ((), w) s := by
  unfold combinedRespond
  exact Function.extend_apply' _ _ _ fun ⟨_, ha⟩ =>
    hw.elim (fun ⟨_, h⟩ => requestWord_ne_encNat encI _ _ _ (ha.trans h.symm))
      (fun ⟨_, h⟩ => requestWord_ne_encNatList encI _ _ _ (ha.trans h.symm))

/-- A delegated line check run against any prover oracle that endorses `q` and answers framed
subprotocol requests with `answer q` returns `true` with certainty, preserving the outer state. -/
theorem runWith_withMessages_of_respond
    (V : LineEquation I → FunctionOracleComp Unit Bool)
    (answer : LineEquation I → List Bool → List Bool)
    (limit : LineEquation I → ℕ)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool))
    (q : LineEquation I) (s : State) (hb : ∀ m, (answer q m).length ≤ limit q)
    (hc : acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1)
    (hnone : respond ((), requestWord encI q none) s = PMF.pure ([true], s))
    (hsome : ∀ m s, respond ((), requestWord encI q (some m)) s = PMF.pure (answer q m, s)) :
    ProbOracleComp.runWith respond (withMessages encI V limit q) s = PMF.pure (true, s) := by
  simp only [withMessages, queryMsg, runWith_norm, pmf_norm, hnone, hsome, List.take_succ_cons,
    List.take_zero, ↓reduceIte, List.take_of_length_le (hb _)]
  simp only [acceptProb, Prover.stateless, Prover.run_eq_runWith, runWith_norm, pmf_norm] at hc
  refine Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_
  rw [(PMF.apply_eq_one_iff _ true).mp hc] at hb
  exact Prod.ext hb rfl

open Classical in
/-- A line check run against the combined prover returns the truth value of the equation with
certainty, while leaving the outer state untouched. -/
theorem combinedProver_withMessages (C : I → LayeredCircuit)
    (V : LineEquation I → FunctionOracleComp Unit Bool)
    (answer : LineEquation I → List Bool → List Bool)
    (limit : LineEquation I → ℕ) (hb : ∀ q m, (answer q m).length ≤ limit q)
    (hc : ∀ q, q.Correct C → acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1)
    (P : Complexity.Prover Unit) (q : LineEquation I) (s : P.State) :
    (combinedProver encI C answer P).run (withMessages encI V limit q) s =
      PMF.pure (decide (q.Correct C), s) := by
  by_cases h : q.Correct C
  · simpa only [h, decide_true, Prover.run_eq_runWith] using
      runWith_withMessages_of_respond (encI := encI) V answer limit
        (combinedProver encI C answer P).respond q s (hb q) (hc q h)
        (by simp [combinedProver_request, h]) (fun _ _ => combinedProver_request ..)
  · simp [withMessages, Prover.run_eq_runWith, runWith_norm, pmf_norm, combinedProver_request, h]

open Classical in
/-- Dispatching via `decodeRequestWord D` and any decider `check` for `LineEquation.Correct C`
agrees with `combinedRespond` on every word. -/
theorem combinedRespond_eq_decodeRequestWord {I : Type} {encI : I ↪ List Bool} (D : Decoder encI)
    (C : I → LayeredCircuit) (check : LineEquation I → Bool)
    (hcheck : ∀ q, check q = true ↔ q.Correct C)
    (answer : LineEquation I → List Bool → List Bool) (P : Complexity.Prover Unit)
    (word : List Bool) (s : P.State) :
    combinedRespond encI C answer P ((), word) s =
      match decodeRequestWord D word with
      | some (q, msg) => PMF.pure (msg.elim [check q] (answer q), s)
      | none => P.respond ((), word) s := by
  cases h : decodeRequestWord D word with
  | some p =>
    rw [← (decodeRequestWord_eq_some_iff D word p).mp h, combinedProver_request,
      Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hcheck p.1).symm)]
  | none =>
    unfold combinedRespond
    exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => by
      simp [(decodeRequestWord_eq_some_iff D word a).mpr ha] at h

end LineEquation
end Cslib.Interactive.GKR
