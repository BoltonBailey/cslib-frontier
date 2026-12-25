/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT closure of UC linking

This module proves that linking a strict-PPT UC environment with a strict-PPT machine family
preserves `Environment.IsPPT` when a polynomial-time computable cap covers every reply on their
interaction. A machine-wide reply bound (`Machine.IsReplyBounded`) gives such a cap for every
caller. All definitions and results in this module are original library infrastructure (no cited
definition or result).

## Modelling decisions and restrictions

* **Reply-length bound (`Machine.IsReplyBounded`).** Unlike [Canetti2020]'s cumulative import-based
  runtime budgets (Section 3.2), `PPTCertificate` truncates imported replies per activation at
  `PPTParam.replyBound` while leaving internal typed messages untruncated. `Machine.IsReplyBounded`
  requires every encoded reply exported by `M` to fit within a polynomial in the encoded activation
  parameter `PPTParam` alone (not in the request word or state). This gives a state-independent
  internal truncation cap `L(e)` at which the outer environment's `PPT` certificate is instantiated
  via `Environment.IsPPT.isOraclePPTOn_run_wordHandle`, ensuring no internal reply is truncated.
  Protocols that export payloads of unbounded environment-chosen length back to an outer caller are
  excluded from this global hypothesis. The tests in `CslibFrontierTests.Crypto.UCPPTLink`
  include a strict-PPT lifted adversary whose linked environment fails `Environment.IsPPT`.

The caller-relative theorem below also admits machine families with unbounded exports when
the specified caller reaches only replies covered by an efficiently computable cap.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded`: every supported exported reply word fits in
  a polynomial of `(encPPTParam n p).length`.

* `Cslib.Crypto.Protocols.UC.RepliesFitOn`: a cap on the replies along the supported
  continuations of one caller linked to one machine.
* `Cslib.Crypto.Protocols.UC.Computational.ReplyCapOn` and
  `Cslib.Crypto.Protocols.UC.Computational.ReplyCap`: one computable cap covers the reachable
  replies for a given caller (over an arbitrary exported `WordInterface` or a UC `Environment`),
  machine family, and corruption set.

## Main results

* `Cslib.Crypto.Protocols.UC.RepliesFitOn.query_of_run_eq_pure`,
  `Cslib.Crypto.Protocols.UC.RepliesFitOn.of_inv`,
  `Cslib.Crypto.Protocols.UC.RepliesFitOn.map_runWith_window_of_frozen`: deterministic step,
  state-invariant induction, and frozen-observation reply-window invariance for `RepliesFitOn`.
* `Cslib.Crypto.Protocols.UC.Machine.comp_handle_of_pure`,
  `Cslib.Crypto.Protocols.UC.Machine.comp_handle_of_query`,
  `Cslib.Crypto.Protocols.UC.wordHandle_canonical`: single-step reduction equations for composed
  machines and canonical word-level activations.
* `Cslib.Crypto.Protocols.UC.Machine.isOraclePPTOn_lowerWith_link_of_reachable` and
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.isOraclePPTOn_lowerWith_link_of_reachable`:
  a caller-specific cap on supported replies suffices for strict oracle-PPT linking.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.link_of_reachable`: the linked UC environment is
  strict PPT under the same caller-specific cap.
* `Cslib.Crypto.Protocols.UC.WordInterface.exists_word_of_mem_support_lowerWith_query`,
  `Cslib.Crypto.Protocols.UC.WordInterface.exists_polyBounded_reply_take`,
  `Cslib.Crypto.Protocols.UC.Machine.isReplyBounded_id`: polynomial reply-length bound for
  truncated replies and for the forwarding machine `Machine.id`.
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.routeCorrupt`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.liftRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.hybridWrapWith`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.hybridWrap`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.hybridSim`: structural transfer lemmas for
  static-corruption routing, right-side interface lifting, hybrid protocol wrapping, and hybrid
  simulator lifting.
* `Cslib.Crypto.Protocols.UC.Computational.ReplyCap.compSim`: composing an adversary with a
  globally reply-bounded simulator preserves `Computational.ReplyCap` on `liftAdversary`.
* `Cslib.Crypto.Protocols.UC.Machine.isOraclePPTOn_lowerWith_link` and
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.isOraclePPTOn_lowerWith_link`: linking a strict-PPT
  distinguisher or environment with any reply-bounded strict-PPT machine family yields a uniform
  strict oracle-PPT program over the machine's lowered imported interface.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.link`: linking a strict-PPT environment with a
  reply-bounded strict-PPT machine family preserves `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.UC.WordPort.isPPTOn_run_constReply`: running a uniform strict
  oracle-PPT program family over a single lowered `WordPort` against a polynomial-time computable
  constant reply is uniform strict PPT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Message-bound predicates -/

/-- Every encoded reply that the machine family `M` exports, in any activation from any state with
imported replies read up to `p.replyBound` bits, has length at most a polynomial in
`(encPPTParam n p).length` alone. -/
@[expose] def Machine.IsReplyBounded {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  ∃ bound : PPTParam n → ℕ,
    PolyBounded (fun p => (encPPTParam n p).length) bound ∧
    ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State),
      ∀ x ∈ OracleComp.support
          (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam p.corrupted).handle q).run s)),
        (iE.reply q x.1).length ≤ bound p

/-! ### Transfer lemmas -/

/-- Static-corruption routing preserves `Machine.IsReplyBounded`; every routed reply is either a
party/network reply from `M` (possibly tagged with one sum bit) or a constant `none` reply. -/
theorem Machine.IsReplyBounded.routeCorrupt {n : ℕ} {ιI : Type} {I : ιI → Type}
    {In Out NetQ NetR : Type} {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    (h : Machine.IsReplyBounded M iI (WordInterface.protocol party netPort)) :
    Machine.IsReplyBounded (fun κ C => routeCorrupt C (M κ C))
      iI (WordInterface.protocol party (WordPort.sum party netPort)) := by
  obtain ⟨bound, hpoly, hle⟩ := h
  refine ⟨fun p => bound p + (party.reply none).length + 1, by growth_poly, fun p q => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq <;> simp only [UC.routeCorrupt, UC.routeNet,
    WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum] <;> intro s x hx
  · split_ifs at hx with hi
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, StateT.run_pure]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · exact (hle p (.inl (i, inp)) s x hx).trans (by omega)
  · split_ifs at hx with hi
    · supp_cases hx [StateT.run_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
        ⟨y, hy, rfl⟩
      rw [encSum_inl, List.length_cons]
      exact Nat.succ_le_succ ((hle p (.inl (i, inp)) s y hy).trans (Nat.le_add_right _ _))
    · supp_cases hx [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, StateT.run_pure]
      enc_len
  · supp_cases hx [StateT.run_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] with
      ⟨y, hy, rfl⟩
    rw [encSum_inr, List.length_cons]
    exact Nat.succ_le_succ ((hle p (.inr nq) s y hy).trans (Nat.le_add_right _ _))

/-- A reply word truncated at `p.replyBound`, decoded and re-encoded through a `WordInterface`, has
length at most a polynomial in `(encPPTParam n p).length`. -/
theorem WordInterface.exists_polyBounded_reply_take {n : ℕ} {ι : Type} {E : ι → Type}
    (I : WordInterface E) :
    ∃ bound : PPTParam n → ℕ, PolyBounded (fun p => (encPPTParam n p).length) bound ∧
      ∀ (p : PPTParam n) (q : ι) (w : List Bool),
        (I.reply q (I.decodeReply q (List.take p.replyBound w))).length ≤ bound p := by
  obtain ⟨c, d, hnorm⟩ := I.computable_replyNormalize.polyBounded_length.exists_le
  refine ⟨fun p => c * (2 * Nat.card I.Channel + 2 + p.replyBound) ^ d, by growth_poly,
    fun p q w => ?_⟩
  rw [I.reply_decodeReply]
  have hch := length_encFinite_lt (I.channel q)
  exact (hnorm (I.channel q, List.take p.replyBound w)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [List.length_take]) d))

/-- Every supported result of a single lowered `WordInterface` query decodes a reply word of
length at most `limit`. -/
theorem WordInterface.exists_word_of_mem_support_lowerWith_query
    {ι : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) (q : ι) {r : E q}
    (hr : r ∈ OracleComp.support
      (ProbOracleComp.lowerWith I limit (ProbOracleComp.query q))) :
    ∃ u : List Bool, u.length ≤ limit ∧ I.decodeReply q u = r := by
  supp_cases hr [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery]
  exact ⟨_, List.length_take_le limit _, rfl⟩

/-- Every supported output of forwarding a single lowered query and keeping state `s` decodes a
reply word truncated at `limit`. -/
theorem exists_word_of_mem_support_lowerWith_query_bind_pure
    {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) (limit : ℕ) (q : ι) (s : σ) {x : E q × σ}
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith I limit (ProbOracleComp.query q >>= fun r => pure (r, s)))) :
    ∃ w : List Bool, x.1 = I.decodeReply q (List.take limit w) := by
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] at hx
  obtain ⟨r, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  rw [OracleComp.eq_of_mem_supportWith_pure hret]
  obtain ⟨u, hu, hdec⟩ := I.exists_word_of_mem_support_lowerWith_query limit q hr
  exact ⟨u, by rw [List.take_of_length_le hu, hdec]⟩

/-- The forwarding machine `Machine.id` is `Machine.IsReplyBounded`: each exported reply is an
imported reply truncated at `p.replyBound` and re-encoded. -/
theorem Machine.isReplyBounded_id {n : ℕ} {ι : Type} {E : ι → Type} (I : WordInterface E) :
    Machine.IsReplyBounded (n := n) (fun _ _ => Machine.id E) I I := by
  obtain ⟨bound, hpoly, hle⟩ := I.exists_polyBounded_reply_take (n := n)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure I p.replyBound q s hx
  exact hw ▸ hle p q w

/-- Lifting a reply-bounded machine family past a left pass-through interface preserves
`Machine.IsReplyBounded`; forwarded left-channel replies are normalized from at most `p.replyBound`
bits in polynomial time, and right-channel replies are bounded by `M`'s bound. -/
theorem Machine.IsReplyBounded.liftRight {n : ℕ} {ιL ιR ιE : Type}
    {L : ιL → Type} {R : ιR → Type} {E : ιE → Type}
    {iL : WordInterface L} {iR : WordInterface R} {iE : WordInterface E}
    {M : ℕ → Finset (Fin n) → Machine R E}
    (h : Machine.IsReplyBounded M iR iE) :
    Machine.IsReplyBounded (fun κ C => Machine.liftRight L (M κ C)) (iL.sum iR) (iL.sum iE) := by
  obtain ⟨bound, hpoly, hle⟩ := h
  obtain ⟨boundL, hpolyL, hleL⟩ := iL.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + boundL p, hpoly.add hpolyL, fun p q s x hx => ?_⟩
  let s' : (M p.secParam p.corrupted).State := s
  cases q with
  | inl qL =>
    obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure
      (iL.sum iR) p.replyBound (.inl qL) s' hx
    simpa only [WordInterface.sum] using (hw ▸ hleL p qL w).trans (Nat.le_add_left _ _)
  | inr qE =>
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith (iL.sum iR) p.replyBound
      (Machine.liftRightProgram L (((M p.secParam p.corrupted).handle qE).run s'))) at hx
    rw [support_lowerWith_liftRightProgram iL iR] at hx
    exact (hle p qE s' x hx).trans (Nat.le_add_right _ _)

/-- `UC.hybridWrapWith` preserves `Machine.IsReplyBounded` for any composed network port `compNet`
whose reply encoding agrees with `WordPort.sum net nq`, whenever `lift` commutes with `Functor.map`,
preserves lowered support, and `subQuery` forwards directly to an imported `iO` query. -/
theorem Machine.IsReplyBounded.hybridWrapWithEquiv
    {n : ℕ} {In Out NetQ NetR CompNetQ NQ NR : Type}
    {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I} {iO : WordInterface O}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR} {nq : WordPort NQ NR}
    (compNet : WordPort CompNetQ (NetR ⊕ NR))
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (splitNet : CompNetQ → NetQ ⊕ NQ)
    (subQuery : NQ → ProbOracleComp O NR)
    (hreply : ∀ r, compNet.reply r = (WordPort.sum net nq).reply r)
    (hlift_map : ∀ {α β : Type} (f : α → β) (prog : ProbOracleComp I α),
      lift (f <$> prog) = f <$> lift prog)
    (hlift_supp : ∀ {α : Type} (limit : ℕ) (prog : ProbOracleComp I α),
      OracleComp.support (ProbOracleComp.lowerWith iO limit (lift prog)) =
        OracleComp.support (ProbOracleComp.lowerWith iI limit prog))
    (fwd : NQ → ιO)
    (hsub : ∀ (limit : ℕ) (qs : NQ),
      nq.reply <$> ProbOracleComp.lowerWith iO limit (subQuery qs) =
        iO.reply (fwd qs) <$> ProbOracleComp.lowerWith iO limit (ProbOracleComp.query (fwd qs)))
    (h : Machine.IsReplyBounded M iI (WordInterface.protocol party net)) :
    Machine.IsReplyBounded
      (fun κ C => UC.hybridWrapWith lift splitNet subQuery (M κ C))
      iO (WordInterface.protocol party compNet) := by
  obtain ⟨bM, hbM, hle⟩ := h
  obtain ⟨bO, hbO, hleO⟩ := iO.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bM p + 1 + bO p, by growth_poly, fun p q => ?_⟩
  rcases q with qp | qc
  · simp only [UC.hybridWrapWith]
    intro s x hx
    rw [StateT.run, hlift_supp] at hx
    exact (hle p (.inl qp) s x hx).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · simp only [UC.hybridWrapWith]
    cases hsq : splitNet qc with
    | inl qm =>
      intro s x hx
      simp only [StateT.run_map] at hx
      supp_cases hx [StateT.run, hlift_map, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map] with ⟨y, hy, rfl⟩
      rw [← OracleComp.support, ← ProbOracleComp.lowerWith, hlift_supp] at hy
      have h1 := hle p (.inr qm) s y hy
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net] at h1 ⊢
      rw [hreply]
      enc_len [WordPort.sum] at h1 ⊢
    | inr qs =>
      intro s x hx
      supp_cases hx [StateT.run_lift, bind_map_left, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨r, hr, rfl⟩
      have hmem : nq.reply r ∈ OracleComp.support
          (nq.reply <$> ProbOracleComp.lowerWith iO p.replyBound (subQuery qs)) :=
        OracleComp.mem_supportWith_map_iff.mpr ⟨r, hr, rfl⟩
      rw [hsub p.replyBound qs] at hmem
      supp_cases hmem [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, Functor.map_map] with ⟨w, -, hw⟩
      have h1 : (nq.reply r).length ≤ bO p := hw ▸ hleO p (fwd qs) w
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
      rw [hreply]
      enc_len [WordPort.sum] at h1 ⊢

/-- `UC.hybridWrapWith` (for `splitNet = id`) preserves `Machine.IsReplyBounded` whenever `lift`
commutes with `Functor.map`, preserves lowered support, and `subQuery` forwards directly to an
imported `iO` query. -/
theorem Machine.IsReplyBounded.hybridWrapWith
    {n : ℕ} {In Out NetQ NetR NQ NR : Type}
    {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I} {iO : WordInterface O}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR} {nq : WordPort NQ NR}
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (subQuery : NQ → ProbOracleComp O NR)
    (hlift_map : ∀ {α β : Type} (f : α → β) (prog : ProbOracleComp I α),
      lift (f <$> prog) = f <$> lift prog)
    (hlift_supp : ∀ {α : Type} (limit : ℕ) (prog : ProbOracleComp I α),
      OracleComp.support (ProbOracleComp.lowerWith iO limit (lift prog)) =
        OracleComp.support (ProbOracleComp.lowerWith iI limit prog))
    (fwd : NQ → ιO)
    (hsub : ∀ (limit : ℕ) (qs : NQ),
      nq.reply <$> ProbOracleComp.lowerWith iO limit (subQuery qs) =
        iO.reply (fwd qs) <$> ProbOracleComp.lowerWith iO limit (ProbOracleComp.query (fwd qs)))
    (h : Machine.IsReplyBounded M iI (WordInterface.protocol party net)) :
    Machine.IsReplyBounded
      (fun κ C => UC.hybridWrapWith (CompNetQ := NetQ ⊕ NQ) lift (fun x => x) subQuery (M κ C))
      iO (WordInterface.protocol party (WordPort.sum net nq)) :=
  h.hybridWrapWithEquiv (WordPort.sum net nq) lift (fun x => x) subQuery (fun _ => rfl)
    hlift_map hlift_supp fwd hsub

/-- `hybridWrap` preserves `Machine.IsReplyBounded`; network replies gain one sum bit, and forwarded
subroutine-network replies are bounded as for `Machine.id`. -/
theorem Machine.IsReplyBounded.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (h : Machine.IsReplyBounded ρ (WordInterface.net subParty) (WordInterface.protocol party net)) :
    Machine.IsReplyBounded (fun κ C => UC.hybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.protocol subParty nq)
      (WordInterface.protocol party (WordPort.sum net nq)) :=
  h.hybridWrapWith liftParty queryAdv (fun _ _ => liftParty_map _ _)
    (fun _ _ => support_lowerWith_liftParty subParty nq _ _) Sum.inr (fun _ _ => rfl)

private theorem hybridSim_pass_reply_le
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {bOut : PPTParam n → ℕ}
    (hleOut : ∀ (p : PPTParam n) (_ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (w : List Bool),
      ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).reply
        ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).replyDecoder.decode
          (List.take p.replyBound w))).length ≤ bOut p)
    {p : PPTParam n} {σ : Type} {s : σ}
    {q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)}
    {y : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × σ}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))))
      p.replyBound ((fun r =>
        (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) r, s)) <$> queryNet q₂))) :
    ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))).reply y.1).length ≤
      bOut p + ((party.reply none).length + 1) := by
  let net₁ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
  let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
  supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] with
    ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
  have hle := hleOut p q₂ w
  cases hdec : net₂.replyDecoder.decode (List.take p.replyBound w) with
  | inl o =>
    rw [hdec] at hle
    exact (show (net₁.reply (outerReply
        (OuterR₁ := RoutedNetR SubOut NR₁)
        (OuterR₂ := RoutedNetR SubOut NR₂) (.inl o))).length =
      (net₂.reply (.inl (β := NetR ⊕ RoutedNetR SubOut NR₂) o)).length from rfl) ▸
      hle.trans (Nat.le_add_right _ _)
  | inr rm =>
    cases rm with
    | inl rm' =>
      rw [hdec] at hle
      exact (show (net₁.reply (outerReply
          (OuterR₁ := RoutedNetR SubOut NR₁)
          (OuterR₂ := RoutedNetR SubOut NR₂) (.inr (.inl rm')))).length =
        (net₂.reply (.inr (.inl (β := RoutedNetR SubOut NR₂) rm'))).length from rfl) ▸
        hle.trans (Nat.le_add_right _ _)
    | inr rs =>
      exact Nat.le_add_left _ _

/-- `hybridSim` preserves `Machine.IsReplyBounded`; forwarded outer replies are re-encoded from the
`replyBound`-truncated reply word, and subroutine replies add 2 sum-tag bits. -/
theorem Machine.IsReplyBounded.hybridSim
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    Machine.IsReplyBounded (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁)))) := by
  let subPort₁ := WordPort.sum sub subNet₁
  let subPort₂ := WordPort.sum sub subNet₂
  let c₀ := (subPort₂.reply (.inl none)).length
  obtain ⟨bS, hbS, hleS⟩ := hS
  obtain ⟨bOut, hbOut, hleOut⟩ := WordInterface.exists_polyBounded_reply_take (n := n)
    (WordInterface.net (WordPort.sum party (WordPort.sum raw subPort₂)))
  refine ⟨fun p => bS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + 2 +
      (bOut p + ((party.reply none).length + 1)),
    by growth_poly, fun p q s y hy => ?_⟩
  rcases q with qp | qm | qs
  · uc_norm [UC.hybridSim, hybridSimMachine, bind_pure_comp] at hy
    exact (hybridSim_pass_reply_le party raw sub subNet₁ subNet₂ hleOut hy).trans
      (Nat.le_add_left _ _)
  · uc_norm [UC.hybridSim, hybridSimMachine, bind_pure_comp] at hy
    exact (hybridSim_pass_reply_le party raw sub subNet₁ subNet₂ hleOut hy).trans
      (Nat.le_add_left _ _)
  · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
    supp_cases hy [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with
      ⟨z, hz, rfl⟩
    have hz' : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net subPort₂)
        (p.replyBound + c₀) (((S p.secParam p.corrupted).handle qs).run s)) :=
      support_lowerWith_liftSubNet party raw sub subNet₂ p.replyBound _ hz
    have hlen := hleS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ qs s z hz'
    dsimp only [WordInterface.net, subPort₁] at hlen
    change (true :: true :: (WordPort.sum sub subNet₁).reply z.1).length ≤ _
    simp only [List.length_cons] at hlen ⊢
    omega

/-! ### Linking -/

/-- Every actually returned exported word fits the cap along this typed execution. The
imported oracle and its state are shared by the handler and the continuation. -/
inductive RepliesFitOn
    {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (m : Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (b L : ℕ) {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool)) :
    ProbOracleComp E α → m.State → State → Prop where
  | pure (a : α) (s0 : m.State) (s : State) :
      RepliesFitOn m iI iE b L oracle (PFunctor.FreeM.pure a) s0 s
  | coin {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp E α} {s0 : m.State} {s : State}
      (next : ∀ a, RepliesFitOn m iI iE b L oracle (cont a) s0 s) :
      RepliesFitOn m iI iE b L oracle
        (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont) s0 s
  | query {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
      (fits : ∀ x ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
        let (reply, _) := x.1
        (iE.reply q reply).length ≤ L)
      (next : ∀ x ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
        let ((reply, nextMachine), nextOracle) := x
        RepliesFitOn m iI iE b L oracle (cont reply) nextMachine nextOracle) :
      RepliesFitOn m iI iE b L oracle
        (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont) s0 s

/-- The typed execution visits the same continuations when its proof uses a larger cap. -/
theorem RepliesFitOn.mono_cap
    {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L L' : ℕ}
    {State : Type} {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle prog s0 s) (larger : L ≤ L') :
    RepliesFitOn m iI iE b L' oracle prog s0 s := by
  induction h with
  | pure a st t => exact .pure a st t
  | coin _ ih => exact .coin ih
  | query fits _ ih => exact .query (fun x hx => (fits x hx).trans larger) ih

/-- Invariant-induction principle proving `RepliesFitOn` from a single-step reply-length and
state-invariant preservation bound. -/
theorem RepliesFitOn.of_inv
    {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (m : Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (b L : ℕ) (inv : m.State → Prop)
    (step : ∀ q s0 (x : E q × m.State), inv s0 →
        x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L ∧ inv x.2)
    {State : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s0 : m.State) (h0 : inv s0) (s : State) :
    RepliesFitOn m iI iE b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind q cont ih =>
    cases q with
    | inl _ => exact .coin fun a => ih a s0 h0 s
    | inr q =>
      exact .query
        (fun x hx => (step q s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 x.1.2
          (step q s0 x.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

/-- The global reply-length premise from Frontier's existing linking theorem suffices
on every supported continuation, for every imported stateful oracle. -/
theorem RepliesFitOn.of_global
    {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (m : Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (b L : ℕ) {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (bound : ∀ q s0 (x : E q × m.State),
        x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) →
        (iE.reply q x.1).length ≤ L)
    (prog : ProbOracleComp E α) (s0 : m.State) (s : State) :
    RepliesFitOn m iI iE b L oracle prog s0 s :=
  RepliesFitOn.of_inv m iI iE b L (fun _ => True)
    (fun q st x _ hx => ⟨bound q st x hx, trivial⟩) oracle prog s0 trivial s

/-- Lowering a closed program (`OracleSpec.empty`) through `WordInterface.empty` and running it
against any stateful function oracle leaves the oracle state untouched and agrees with
`Machine.closeEval`. -/
theorem runWith_lowerWith_empty {α State : Type} (b : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp OracleSpec.empty α) (sO : State) :
    ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b prog) sO =
      (Machine.closeEval prog).map fun a => (a, sO) := by
  induction prog with
  | pure a =>
    change ProbOracleComp.runWith oracle (pure a) sO = (Machine.closeEval (pure a)).map (·, sO)
    uc_norm [ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Empty) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      uc_norm [heq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
      exact congrArg (PMF.bind _) (funext ih)
    | inr e => exact e.elim

/-- Deterministic step for `RepliesFitOn` on a closed machine (`OracleSpec.empty`): when
`(m.handle q).run s0 = pure (r, s')` and `iE.reply q r` fits in `L`, stepping past `query q >>= k`
reduces directly to `RepliesFitOn` on `k r` at `s'`. -/
theorem RepliesFitOn.query_of_run_eq_pure
    {ιE α : Type} {E : ιE → Type}
    {m : Machine OracleSpec.empty E} {iE : WordInterface E}
    {State : Type} {b L : ℕ}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (q : ιE) (s0 : m.State) {r : E q} (s' : m.State)
    {k : E q → ProbOracleComp E α}
    (hEq : (m.handle q).run s0 = Pure.pure (r, s'))
    (hLen : (iE.reply q r).length ≤ L)
    (hk : RepliesFitOn m WordInterface.empty iE b L oracle (k r) s' sO) :
    RepliesFitOn m WordInterface.empty iE b L oracle
      (ProbOracleComp.query q >>= k) s0 sO :=
  .query
    (fun x hx => by
      supp_cases hx [runWith_lowerWith_empty, hEq, Machine.closeEval_pure, PMF.pure_map]
      exact hLen)
    (fun x hx => by
      supp_cases hx [runWith_lowerWith_empty, hEq, Machine.closeEval_pure, PMF.pure_map]
      exact hk)

/-- Truncating every reply of a stateful step function `step` to `L` bits does not change an
observation `obs` at the end of a run when an invariant `inv` holds, `step` matches a reference
machine `mR` on supports while `live` holds, `mR`'s replies fit in `L` bits along the run
(`RepliesFitOn`), and once `¬ live` the observation is frozen regardless of replies. -/
theorem RepliesFitOn.map_runWith_window_of_frozen
    {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {mR : Machine I E} {iI : WordInterface I} (iE : WordInterface E) {b L : ℕ}
    {StateO : Type} {oracle : iI.Channel × List Bool → StateT StateO PMF (List Bool)}
    {T Ω : Type} (step : (q : ιE) → StateT T PMF (E q)) (inv live : T → Prop)
    (toR : T → mR.State) (obs : T → Ω)
    (hinv : ∀ q t, inv t → ∀ r t', (r, t') ∈ (step q t).support → inv t')
    (hlive : ∀ q t, inv t → live t → ∀ r t' sO, (r, t') ∈ (step q t).support →
      ((r, toR t'), sO) ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((mR.handle q).run (toR t))) sO).support)
    (hdead : ∀ q t, ¬ live t → ∀ r t', (r, t') ∈ (step q t).support →
      ¬ live t' ∧ obs t' = obs t)
    {prog : ProbOracleComp E α} {sR : mR.State} {sO : StateO}
    (hfit : RepliesFitOn mR iI iE b L oracle prog sR sO) (t : T) (ht : toR t = sR)
    (hi : inv t) (hl : live t) :
    (ProbOracleComp.runWith
        (fun q t => (step q t).map fun x => (iE.decodeReply q ((iE.reply q x.1).take L), x.2))
        prog t).map (fun x => obs x.2) =
      (ProbOracleComp.runWith step prog t).map (fun x => obs x.2) := by
  let winStep : (q : ιE) → StateT T PMF (E q) :=
    fun q t => (step q t).map fun x => (iE.decodeReply q ((iE.reply q x.1).take L), x.2)
  have hdeadW : ∀ q t, ¬ live t → ∀ a t', (a, t') ∈ (winStep q t).support →
      ¬ live t' ∧ obs t' = obs t := by
    intro q t h a t' hmem
    obtain ⟨⟨r, t''⟩, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain rfl := (Prod.mk.inj heq).2
    exact hdead q t h r t'' hy
  change (ProbOracleComp.runWith winStep prog t).map (fun x => obs x.2) = _
  induction hfit generalizing t with
  | pure a s0 s => uc_norm [runWith_norm]
  | @coin k cont s0 s _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    uc_norm [hk, runWith_norm]
    exact congrArg (PMF.bind _) (funext fun a => ih a t ht hi hl)
  | @query q cont s0 s fits _ ih =>
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    subst ht
    uc_norm [hq, winStep, runWith_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, t'⟩ hx => ?_
    have hmem := hlive q t hi hl r t' s hx
    have hwin : iE.decodeReply q ((iE.reply q r).take L) = r := by
      rw [List.take_of_length_le (fits _ hmem), iE.decodeReply_reply]
    dsimp only [Function.comp_def]
    rw [hwin]
    by_cases hl' : live t'
    · exact ih _ hmem t' rfl (hinv q t hi r t' hx) hl'
    · rw [ProbOracleComp.map_runWith_of_frozen winStep (fun u => ¬ live u) obs hdeadW _ _ hl',
        ProbOracleComp.map_runWith_of_frozen step (fun u => ¬ live u) obs hdead _ _ hl']

/-- An activation of a machine composition `A.comp P` whose outer activation returns immediately
leaves `P`'s state unchanged. -/
theorem Machine.comp_handle_of_pure {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) {q : ιE} {sA : A.State}
    {x : E q × A.State} (h : (A.handle q).run sA = pure x) (sP : P.State) :
    ((A.comp P).handle q).run (sA, sP) = pure (x.1, (x.2, sP)) := by
  change Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP = _
  uc_norm [h]

/-- An activation of a machine composition `A.comp P` whose outer activation makes a single query
`rq` and returns `f r` evaluates `(P.handle rq).run sP` and feeds its reply into `f`. -/
theorem Machine.comp_handle_of_query {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) {q : ιE} {sA : A.State} {rq : ιJ}
    {f : J rq → E q × A.State}
    (h : (A.handle q).run sA = ProbOracleComp.query rq >>= fun r => pure (f r))
    (sP : P.State) :
    ((A.comp P).handle q).run (sA, sP) =
      (P.handle rq).run sP >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) := by
  change Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP = _
  uc_norm [h]

/-- A word-level activation `wordHandle` at the canonical channel and request of a typed query `q`,
from an encoded state `enc s`, equals the lowered typed activation with its reply and next state
encoded. -/
theorem wordHandle_canonical {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (codec : StateCodec M) (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State) :
    wordHandle M iI iE codec p (iE.channel q, iE.request q)
        ((codec p.secParam p.corrupted).enc s) =
      (fun res => (iE.reply q res.1, (codec p.secParam p.corrupted).enc res.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle q).run s) := by
  dsimp only [wordHandle]
  generalize hq : iE.decodeQuery (iE.channel q) (iE.request q) = q'
  obtain rfl := hq.symm.trans (iE.decodeQuery_request q)
  rw [(codec p.secParam p.corrupted).decode_enc]

/-- Truncating exported replies preserves the full joint distribution of result,
encoded machine state and imported-oracle state on a supported execution. -/
theorem runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    {n : ℕ} {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) (codec : StateCodec M)
    (p : PPTParam n) (L : ℕ)
    (prog : ProbOracleComp E α) {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (s0 : (M p.secParam p.corrupted).State) (s : State)
    (hfit : RepliesFitOn (M p.secParam p.corrupted) iI iE p.replyBound L oracle prog s0 s) :
    ProbOracleComp.runWith oracle
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (wordHandle M iI iE codec p))
          (ProbOracleComp.lowerWith iE L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) s =
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI p.replyBound
          ((M p.secParam p.corrupted).runFrom prog s0)) s).map
        (fun ((a, nextMachine), nextOracle) =>
          ((a, (codec p.secParam p.corrupted).enc nextMachine), nextOracle)) := by
  let m := M p.secParam p.corrupted
  let cod := codec p.secParam p.corrupted
  let H :=
    OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (wordHandle M iI iE codec p)
  change ProbOracleComp.runWith oracle
      ((OracleComp.interpret H (ProbOracleComp.lowerWith iE L prog)).run (cod.enc s0)) s =
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith iI p.replyBound (m.runFrom prog s0)) s).map
      (fun x => ((x.1.1, cod.enc x.1.2), x.2))
  induction hfit with
  | pure a s0 s =>
    simp [ProbOracleComp.lowerWith, Machine.runFrom, OracleComp.interpret_pure]
  | @coin k cont s0 s _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    uc_norm [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample, OracleComp.interpret_bind,
      ProbOracleComp.interpret_sample, ProbComp.unifFin, OracleComp.interpret_query, H,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure]
    exact congrArg _ (funext fun a => ih a)
  | @query eQ cont s0 s fits _ ih =>
    have hq_eq : PFunctor.FreeM.liftBind (Sum.inr eQ : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query eQ >>= cont) := rfl
    have hwh : wordHandle M iI iE codec p (iE.channel eQ, iE.request eQ) (cod.enc s0) =
        (fun res => (iE.reply eQ res.1, cod.enc res.2)) <$>
          ProbOracleComp.lowerWith iI p.replyBound ((m.handle eQ).run s0) :=
      wordHandle_canonical M iI iE codec p eQ s0
    uc_norm [hq_eq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, H]
    uc_norm [StateT.run, hwh, ProbOracleComp.lowerWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    rw [List.take_of_length_le (fits x hx), iE.decodeReply_reply]
    exact ih x hx

/-- A caller-specific cap suffices for strict-PPT linking over an arbitrary exported
`WordInterface iE`. Its unary value must be efficiently computable from the original environment
parameters, and for each imported oracle and supported initial machine state, the caller must
respect the cap along every supported continuation. -/
theorem Machine.isOraclePPTOn_lowerWith_link_of_reachable
    {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {Z : ℕ → List Bool → ProbOracleComp E Bool}
    {M : ℕ → Finset (Fin n) → Machine I E}
    (hZ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith iE e.replyBound (Z e.secParam e.aux)))
    (hM : Machine.IsPPTFamily M iI iE)
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : iI.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
      (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) iI iE e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    IsOraclePPTOn (Operation := iI.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iI e.replyBound ((M e.secParam C).link (Z e.secParam e.aux))) := by
  rcases hM with ⟨cert⟩
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  refine (Machine.isOraclePPTOn_run_wordHandle hZ cert (param := param) (envParam := envParam)
    (by realize_ppt [param]) (by realize_ppt [envParam])).congr fun e State oracle s => ?_
  uc_norm [Machine.link, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  have hstep := congrArg (PMF.map (Prod.map Prod.fst _root_.id))
    (runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit M iI iE
      cert.codec (param e) (cap e) (Z e.secParam e.aux) oracle s0 s
      (hreach e State oracle s s0 hs0))
  uc_norm [param, ProbOracleComp.lowerWith] at hstep
  exact hstep

/-- A caller-specific cap suffices for strict-PPT linking. Its unary value must be efficiently
computable from the original environment parameters. For each imported oracle and supported
initial machine state, the caller must respect the cap along every supported continuation. -/
theorem Environment.IsPPT.isOraclePPTOn_lowerWith_link_of_reachable
    {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR} {iI : WordInterface I}
    {M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M iI (WordInterface.exec party adv))
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : iI.Channel × List Bool → StateT State PMF (List Bool)) (sO : State)
      (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) iI (WordInterface.exec party adv) e.replyBound
        (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    IsOraclePPTOn (Operation := iI.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iI e.replyBound ((M e.secParam C).link (Z e.secParam e.aux))) :=
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ hM C cap hcap hreach

private theorem runWith_lowerWith_liftComp_eq
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ α State : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂}
    (D : Machine (netSpec NetQ₂ NetR₂) (netSpec NetQ₁ NetR₁)) (b L : ℕ)
    (hbd : ∀ q s (x : _ × D.State),
      x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
        (((liftAdversary D).handle q).run s)) →
      ((WordInterface.exec party net₁).reply q x.1).length ≤ L)
    (oI : (WordInterface.exec party net₂).Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (execSpec n In Out NetQ₁ NetR₁) α) (sD : D.State) (sO : State) :
    let i₁ := WordInterface.exec party net₁
    let i₂ := WordInterface.exec party net₂
    let oR : i₁.Channel × List Bool → StateT (D.State × State) PMF (List Bool) :=
      fun cw st =>
        let q := i₁.decodeQuery cw.1 cw.2
        (ProbOracleComp.runWith oI
          (ProbOracleComp.lowerWith i₂ b (((liftAdversary D).handle q).run st.1)) st.2).map
          fun x => (i₁.reply q x.1.1, (x.1.2, x.2))
    (ProbOracleComp.runWith oR (ProbOracleComp.lowerWith i₁ L prog) (sD, sO)).map
        (fun x => ((x.1, x.2.1), x.2.2)) =
      ProbOracleComp.runWith oI
        (ProbOracleComp.lowerWith i₂ b ((liftAdversary D).runFrom prog sD)) sO := by
  intro i₁ i₂ oR
  induction prog generalizing sD sO with
  | pure a =>
    change (ProbOracleComp.runWith oR (ProbOracleComp.lowerWith i₁ L (pure a)) (sD, sO)).map _ = _
    uc_norm [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      uc_norm [show PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ _) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) from rfl, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map]
      exact congrArg _ (funext fun a => ih a sD sO)
    | inr q =>
      uc_norm [show PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) cont =
        (ProbOracleComp.query q >>= cont) from rfl, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, oR]
      rw [i₁.decodeQuery_request]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      rw [List.take_of_length_le (hbd q sD x.1 (ProbOracleComp.mem_support_of_mem oI hx)),
        i₁.decodeReply_reply]
      exact ih x.1.1 x.1.2 x.2

private theorem liftAdversary_comp_handle {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    (D : Machine (netSpec NetQ₂ NetR₂) (netSpec NetQ₁ NetR₁))
    (A : Machine (netSpec NetQ₁ NetR₁) (netSpec AdvQ AdvR))
    (q : Fin n × In ⊕ AdvQ) (sA : A.State) (sD : D.State) :
    ((liftAdversary (n := n) (In := In) (Out := Out) (A.comp D)).handle q).run (sA, sD) =
      Equiv.prodAssoc _ _ _ <$>
        (liftAdversary D).runFrom (((liftAdversary A).handle q).run sA) sD := by
  cases q with
  | inl p =>
    dsimp only [liftAdversary, Machine.liftRight, Machine.comp, StateT.lift, StateT.run]
    uc_norm [bind_pure_comp, Machine.runFrom_query]
  | inr e =>
    exact (Machine.liftRightProgram_map _ _ _).trans
      (congrArg _ (Machine.runFrom_liftRight_liftRightProgram _ D ((A.handle e).run sA) sD).symm)

private theorem repliesFitOn_compSim_of_replyBounded
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR α State : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂} {control : WordPort AdvQ AdvR}
    (D : Machine (netSpec NetQ₂ NetR₂) (netSpec NetQ₁ NetR₁))
    (A : Machine (netSpec NetQ₁ NetR₁) (netSpec AdvQ AdvR))
    (b L_D L_A : ℕ)
    (hbd : ∀ q s (x : _ × D.State),
      x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
        (((liftAdversary D).handle q).run s)) →
      ((WordInterface.exec party net₁).reply q x.1).length ≤ L_D)
    (oI : (WordInterface.exec party net₂).Channel × List Bool → StateT State PMF (List Bool))
    {prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α}
    {sA : (liftAdversary (n := n) (In := In) (Out := Out) A).State} {st : D.State × State}
    (hfitA : RepliesFitOn (liftAdversary (n := n) (In := In) (Out := Out) A)
      (WordInterface.exec party net₁) (WordInterface.exec party control) L_D L_A
      (fun cw st =>
        let q := (WordInterface.exec party net₁).decodeQuery cw.1 cw.2
        (ProbOracleComp.runWith oI
          (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
            (((liftAdversary D).handle q).run st.1)) st.2).map
          fun x => ((WordInterface.exec party net₁).reply q x.1.1, (x.1.2, x.2)))
      prog sA st) :
    RepliesFitOn (liftAdversary (n := n) (In := In) (Out := Out) (A.comp D))
      (WordInterface.exec party net₂) (WordInterface.exec party control) b L_A oI
      prog (sA, st.1) st.2 := by
  induction hfitA with
  | pure a sA' st' =>
    exact RepliesFitOn.pure (m := liftAdversary (A.comp D)) a (sA', st'.1) st'.2
  | coin _ ih => exact .coin ih
  | @query q cont sA' st' fits _ ih =>
    have hstep := congrArg (PMF.map (Prod.map (Equiv.prodAssoc _ _ _) id))
      (runWith_lowerWith_liftComp_eq D b L_D hbd oI
        (((liftAdversary A).handle q).run sA') st'.1 st'.2).symm
    have hL := (congrArg (fun p => ProbOracleComp.runWith oI
      (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b p) st'.2)
      (liftAdversary_comp_handle D A q sA' st'.1)).trans
      ((congrArg (fun p => ProbOracleComp.runWith oI p st'.2)
        (ProbOracleComp.simulate_map _ _ _)).trans
        ((ProbOracleComp.runWith_map _ _ _ _).trans (hstep.trans (PMF.map_comp _ _ _))))
    refine .query (fun x hx => ?_) (fun x hx => ?_) <;>
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hL ▸ hx)
        first | exact fits y hy | exact ih y hy

namespace Computational

/-- A uniform caller-specific cap on encoded machine replies over an arbitrary exported
`WordInterface iE` for a fixed static corruption set. The same polynomial-time computable cap
covers all external stateful oracles and each supported initial machine state. -/
@[expose] def ReplyCapOn {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E)
    (C : Finset (Fin n)) (Z : ℕ → List Bool → ProbOracleComp E Bool) : Prop :=
  ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
    ∀ (e : EnvParam) (State : Type)
      (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) iI iE e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO

/-- A polynomial majorant of a machine-wide reply bound gives a computable cap for each caller over
an arbitrary exported `WordInterface iE`. -/
theorem ReplyCapOn.of_global {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E}
    (Z : ℕ → List Bool → ProbOracleComp E Bool) (C : Finset (Fin n))
    (hMR : Machine.IsReplyBounded M iI iE) :
    ReplyCapOn M iI iE C Z := by
  obtain ⟨bound, hpoly, hle⟩ := hMR
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let cap : EnvParam → ℕ := fun e => c * ((encPPTParam n (param e)).length + 1) ^ d
  refine ⟨cap, by realize_ppt [cap, param], fun e _ _ _ _ _ => ?_⟩
  apply RepliesFitOn.mono_cap _ (hcd (param e))
  apply RepliesFitOn.of_global
  exact hle (param e)

/-- A uniform caller-specific cap on encoded machine replies for a fixed static corruption set.
The same polynomial-time computable cap covers all external stateful oracles and each supported
initial machine state. It can depend on the security parameter, auxiliary word and reply bound. -/
@[expose] def ReplyCap {n : ℕ} {ι : Type} {I : ι → Type} {In Out Q R : Type}
    (M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out Q R))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort Q R)
    (C : Finset (Fin n)) (Z : Environment n In Out Q R) : Prop :=
  ReplyCapOn M iI (WordInterface.exec party adv) C Z

/-- A polynomial majorant of a machine-wide reply bound gives a computable cap for each caller. -/
theorem ReplyCap.of_global {n : ℕ} {ι : Type} {I : ι → Type} {In Out Q R : Type}
    {M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out Q R)}
    {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort Q R}
    (Z : Environment n In Out Q R) (C : Finset (Fin n))
    (hMR : Machine.IsReplyBounded M iI (WordInterface.exec party adv)) :
    ReplyCap M iI party adv C Z :=
  ReplyCapOn.of_global Z C hMR

/-- Composing any adversary `A` with a globally reply-bounded simulator `D` preserves
`ReplyCap` on `liftAdversary`: every exported reply of `liftAdversary D` fits in a polynomial-time
computable bound `L_D e`, so instantiating `A`'s `ReplyCap` at reply bound `L_D e` bounds
`liftAdversary (compSim D A)`. -/
theorem ReplyCap.compSim {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂} {control : WordPort AdvQ AdvR}
    {D : Adversary n NetQ₁ NetR₁ NetQ₂ NetR₂} {A : Adversary n AdvQ AdvR NetQ₁ NetR₁}
    (hDR : Machine.IsReplyBounded D (WordInterface.net net₂) (WordInterface.net net₁))
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hcapA : ReplyCap (fun k set => liftAdversary (A k set))
      (WordInterface.exec party net₁) party control C Z) :
    ReplyCap (fun k set => liftAdversary (UC.compSim D A k set))
      (WordInterface.exec party net₂) party control C Z := by
  obtain ⟨bD, hbD, hleD⟩ := hDR.liftRight (iL := WordInterface.net party)
  obtain ⟨cD, dD, hmajD⟩ := hbD.exists_le
  obtain ⟨capA, hcapA_poly, hfitA⟩ := hcapA
  let L_D (e : EnvParam) : ℕ :=
    cD * ((encPPTParam n ⟨e.secParam, e.replyBound, C⟩).length + 1) ^ dD
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin n))) := .const C
  have hL_D : ComputableInPolyTime L_D encEnvParam encUnary := by realize_ppt [L_D]
  refine ⟨fun e => capA ⟨e.secParam, L_D e, e.aux⟩, by realize_ppt,
    fun e State oI sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [liftAdversary, UC.compSim, Machine.liftRight, Machine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, sA', hsA', hEq⟩
  exact repliesFitOn_compSim_of_replyBounded (D e.secParam C) (A e.secParam C) e.replyBound
    (L_D e) (capA ⟨e.secParam, L_D e, e.aux⟩) (fun q s x hx =>
      (hleD ⟨e.secParam, e.replyBound, C⟩ q s x hx).trans (hmajD ⟨e.secParam, e.replyBound, C⟩))
    oI (hfitA ⟨e.secParam, L_D e, e.aux⟩ _ _ (sD0, sO) sA0 ((Prod.mk.inj hEq).1 ▸ hsA'))

end Computational

/-- Linking a uniform strict oracle-PPT program `Z` against any reply-bounded strict-PPT machine
family over an arbitrary exported `WordInterface iE` yields a uniform strict oracle-PPT program over
the machine's lowered imported interface. -/
theorem Machine.isOraclePPTOn_lowerWith_link
    {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {Z : ℕ → List Bool → ProbOracleComp E Bool}
    {M : ℕ → Finset (Fin n) → Machine I E}
    (hZ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith iE e.replyBound (Z e.secParam e.aux)))
    (hM : Machine.IsPPTFamily M iI iE)
    (hMR : Machine.IsReplyBounded M iI iE)
    (C : Finset (Fin n)) :
    IsOraclePPTOn (Operation := iI.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iI e.replyBound ((M e.secParam C).link (Z e.secParam e.aux))) := by
  obtain ⟨cap, hcap, hreach⟩ := Computational.ReplyCapOn.of_global Z C hMR
  exact Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ hM C cap hcap hreach

/-- Linking a strict-PPT environment against any reply-bounded strict-PPT machine family yields a
uniform strict oracle-PPT program over the machine's lowered imported interface. -/
theorem Environment.IsPPT.isOraclePPTOn_lowerWith_link
    {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {iI : WordInterface I}
    {M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M iI (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M iI (WordInterface.exec party adv))
    (C : Finset (Fin n)) :
    IsOraclePPTOn (Operation := iI.Channel) encEnvParam encBool
      (fun e : EnvParam =>
        ProbOracleComp.lowerWith iI e.replyBound ((M e.secParam C).link (Z e.secParam e.aux))) :=
  Machine.isOraclePPTOn_lowerWith_link hZ hM hMR C

/-- Linking a strict-PPT environment against a certified machine family with polynomially bounded
replies gives a strict-PPT environment for the machine's imported ports (not Proposition 7 of
[Canetti2020]). -/
theorem Environment.IsPPT.link
    {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (C : Finset (Fin n)) :
    Environment.IsPPT (fun κ z => (M κ C).link (Z κ z)) party' adv' :=
  hZ.isOraclePPTOn_lowerWith_link hM hMR C

/-- Linking on an execution interface preserves strict PPT under a caller-specific reply cap. -/
theorem Environment.IsPPT.link_of_reachable
    {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec party' adv').Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) (WordInterface.exec party' adv') (WordInterface.exec party adv)
        e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    Environment.IsPPT (fun κ z => (M κ C).link (Z κ z)) party' adv' :=
  hZ.isOraclePPTOn_lowerWith_link_of_reachable hM C cap hcap hreach

/-! ### Running a lowered single-port program against a constant reply -/

/-- Lowering a program over a single `WordPort` and answering every query with the full encoded
constant reply `port.reply r` agrees with answering the typed port with `pure r`. -/
private theorem run_lowerWith_net_const {Q R α : Type} (port : WordPort Q R)
    (K : ProbOracleComp (netSpec Q R) α) (r : R) :
    (ProbOracleComp.lowerWith (WordInterface.net port) (port.reply r).length K).run
        (fun _ => pure (port.reply r)) = K.run (fun _ => pure r) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  refine congrArg K.run (funext fun _ => ?_)
  unfold WordInterface.lowerQuery
  rw [ProbOracleComp.run_map, ProbOracleComp.run_map, ProbOracleComp.run_query]
  simp only [WordInterface.net, map_pure, List.take_length, port.replyDecoder.decode_enc]

/-- Running a uniform strict oracle-PPT program family over a single lowered `WordPort` against a
polynomial-time computable constant reply `reply a` is uniform strict PPT in `a`. -/
theorem WordPort.isPPTOn_run_constReply {Q R α β : Type} (port : WordPort Q R)
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {K : ℕ → List Bool → ProbOracleComp (netSpec Q R) β}
    {secParam : α → ℕ} {aux : α → List Bool} {reply : α → R}
    (hK : IsOraclePPTOn (Operation := Unit) encEnvParam encOut fun e : EnvParam =>
      ProbOracleComp.lowerWith (WordInterface.net port) e.replyBound (K e.secParam e.aux))
    (hsec : ComputableInPolyTime secParam encIn encUnary)
    (haux : ComputableInPolyTime aux encIn encBits)
    (hreply : ComputableInPolyTime reply encIn port.reply) :
    IsPPTOn encIn encOut (fun a => (K (secParam a) (aux a)).run (fun _ => pure (reply a))) := by
  let word (a : α) : List Bool := port.reply (reply a)
  let prepare (a : α) : EnvParam := ⟨secParam a, (word a).length, aux a⟩
  let O (a : α) (_ : Unit × List Bool) : StateT Unit ProbComp (List Bool) :=
    StateT.lift (pure (word a))
  have _ := hreply.encoding_comp
  have ho : IsPPTOn (encHandlerCall encIn (encFinite Unit) encUnit) (encProd encBits encUnit)
      (fun p : α × (Unit × List Bool) × Unit => O p.1 p.2.1 p.2.2) := by
    realize_ppt [O, word, encHandlerCall, StateT.lift]
  have hrun := hK.isPPTOn_runState (stateEncoding := encUnit) (prepare := prepare)
    (oracle := O) (initial := fun _ => ()) (resources := fun a _ => (word a).length)
    (by realize_ppt [prepare, word]) ho (.const ()) (fun _ _ => True) (fun _ => trivial)
    (by realize_ppt [word])
    (fun a _ s _ y hy => by
      change y ∈ (pure (word a, s) : PMF (List Bool × Unit)).support at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  refine (by realize_ppt : IsPPTOn encIn encOut fun a =>
    Prod.fst <$> (ProbOracleComp.runState
      (ProbOracleComp.lowerWith (WordInterface.net port) (prepare a).replyBound
        (K (prepare a).secParam (prepare a).aux))
      (O a)).run ()).congr fun a => ?_
  dsimp only [O, prepare]
  let prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) β :=
    ProbOracleComp.lowerWith (WordInterface.net port) (word a).length (K (secParam a) (aux a))
  have hrl := ProbOracleComp.runState_lift prog (fun _ => pure (word a)) ()
  have h1 : Prod.fst <$> (ProbOracleComp.runState prog
      (fun _ => StateT.lift (pure (word a)))).run () =
      (K (secParam a) (aux a)).run (fun _ => pure (reply a)) := by
    uc_norm [hrl, map_eq_bind_pure_comp, Function.comp_apply]
    exact run_lowerWith_net_const port (K (secParam a) (aux a)) (reply a)
  exact congrArg ProbComp.eval h1

end Cslib.Crypto.Protocols.UC
