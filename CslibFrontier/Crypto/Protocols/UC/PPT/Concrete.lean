/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control, linking, and runtime security bounds for UC PPT

Bridges the strict-PPT UC layer (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/FiniteNetwork.lean`) with finite-control multi-tape PTM
resource budgets (`ControlTime`, `RuntimeConcrete`) and machine-polymorphic concrete UC security
(`ConcreteSecurity`, `ConcreteProfile`, `ConcreteWitness`, `ConcreteEmulates`):

1. **Concrete `PPTCertificate` extraction:** encoded initial state length bounds
   (`PPTCertificate.init_length_le`) and explicit per-activation query-count, external
   request-length, reply-length, and state-growth bounds
   (`PPTCertificate.exists_handle_activation_bounds`).
2. **Query- and request-length concrete UC budgets (`PPTEnvBudget`, `WithinPPTEnv`) and PPT
   transfer:** extracts `(queries, reqLen, replyCap, auxLen)` bounds from `WithinRuntime` (via
   `exists_queryAndReqBounded_equiv_of_withinEnvControlTime` in `RuntimeConcrete`), transports
   `WithinPPTEnv` across `Machine.link`, `absorbAdversary`, and `absorbHybrid` for any reply-bounded
   `PPTCertificate` machine via reply-truncated multi-activation runs without an input-independent
   `PolyBounded` call assumption, and transfers dummy-adversary / single-child concrete witnesses
   onto `ConcreteProfile.ofRuntime` (recovering asymptotic `Witness` and `EmulatesOn`), together
   with a parameterized `< 1` concrete PPT-adversary sharpness witness.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model; no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Notice that `WithinPPTEnv` drops the
PTM halting-runtime bound, so a `ConcreteWitness` over `ConcreteProfile.ofPPTBudget` is statistical
in `(Z, draw)`, while `ConcreteWitness.of_pptBudget_runtime` and
`ConcreteWitness.toWitness_pptBudget` lift it back to `ConcreteProfile.ofRuntime` and `Witness`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.PPTEnvBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.PPTEnvBudget.IsPolynomial`: concrete query-count,
  normalized request-length, reply-cap, and auxiliary-input budget.
* `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv`: concrete `(queries, reqLen, replyCap,
  auxLen)` admissibility up to `replyCap`-bounded oracle equivalence.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofPPTBudget`: `PPTEnvBudget`-indexed
  concrete UC profile.

## Main results

* `Cslib.Crypto.Protocols.UC.PPTCertificate.init_length_le`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_handle_activation_bounds`,
  `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.replyCapOn_of_cost`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_absorbAdversary_of_inv`: concrete `PPTCertificate`
  initialization and per-activation bounds, cost-bounded `ReplyCapOn` extraction, and
  invariant-guided `absorbAdversary` request-cost transport.
* `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.mono_bounds`,
  `Cslib.Crypto.Protocols.UC.Computational.withinPPTEnv_of_withinRuntime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.link_of_bound`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.link`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.absorbAdversary_of_bound`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.absorbAdversary`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.absorbHybrid`: runtime-to-`PPTEnvBudget`
  extraction, monotonicity, and strict-PPT linking cost transformers.
* `Cslib.Crypto.Protocols.UC.Computational.exists_polyPPTEnvSchedule`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness_pptBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy_ppt_of_bound`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy_ppt`,
  `Cslib.Crypto.Protocols.UC.Computational.concreteOneChildWitness_ppt`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_pptBudget_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.of_pptBudget_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_ppt_concreteWitness_sharpness`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_ppt_concreteWitness_lt_one`: concrete PPT UC
  transfers, runtime recovery, and `< 1` sharpness witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC polynomial time,
  the dummy adversary, and UC composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security reductions and resource mapping.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete finite-control, query, and state bounds for `PPTCertificate` -/

private theorem length_encPPTParam_le {n : ℕ} (p : PPTParam n) :
    (encPPTParam n p).length ≤
      2 * p.secParam + 2 * p.replyBound + Nat.card (Finset (Fin n)) + 2 := by
  have hcor := length_encFinite_lt p.corrupted
  enc_len [encPPTParam_apply, encPPTParamFields]

private theorem length_encHandlerCall_ppt_le {n : ℕ} {ch : Type} [Finite ch]
    (p : PPTParam n) (c : ch) (req st : List Bool) :
    (encHandlerCall (encPPTParam n) (encFinite ch) encBits (p, (c, req), st)).length ≤
      4 * p.secParam + 4 * p.replyBound + 2 * Nat.card (Finset (Fin n)) +
        4 * Nat.card ch + 2 * req.length + st.length + 8 := by
  have hp := length_encPPTParam_le p
  have hc := length_encFinite_lt c
  enc_len [encHandlerCall]

private theorem exists_le_gluePoly_of_polyBounded {α : Type*} {size u : α → ℕ}
    (h : PolyBounded size u) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ a, u a ≤ gluePoly c d (size a) := by
  obtain ⟨bound, hbound, hle⟩ := h
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_le_gluePoly hbound
  exact ⟨c, d, hc, hd, fun a => (hle a).trans (hcd (size a))⟩

/-- Explicit polynomial bound on every supported initial encoded state word of a
`PPTCertificate`. -/
theorem PPTCertificate.init_length_le {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (κ : ℕ) (C : Finset (Fin n)) (s₀ : (M κ C).State),
      s₀ ∈ (M κ C).init.eval.support →
      ((cert.codec κ C).enc s₀).length ≤
        gluePoly c d (2 * κ + Nat.card (Finset (Fin n)) + 2) := by
  obtain ⟨c, d, hle⟩ := cert.init.length_le
  refine ⟨c + 1, d + 1, by omega, by omega, fun κ C s₀ hs₀ => ?_⟩
  let p : PPTParam n := ⟨κ, 0, C⟩
  have hmem : (cert.codec κ C).enc s₀ ∈
      (ProbComp.eval ((cert.codec p.secParam p.corrupted).enc <$>
        (M p.secParam p.corrupted).init)).support := by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨s₀, hs₀, rfl⟩
  have h1 := hle p ((cert.codec κ C).enc s₀) hmem
  exact (h1.trans (Nat.mul_le_mul (Nat.le_succ c)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)))).trans
    (gluePoly_mono_right (c + 1) (d + 1) (length_encPPTParam_le p))

/-- Explicit per-activation query-count, external request-length, reply-length, and output-state
length bounds extracted from `cert.handle` and `cert.growth_poly`. -/
theorem PPTCertificate.exists_handle_activation_bounds {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d cG dG : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (p : PPTParam n) (ch : iE.Channel) (req st : List Bool),
        let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
          2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
          2 * req.length + st.length + 8)
        (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B ∧
        (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
          (fun cw => cw.2.length ≤ B) ∧
        (∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
          r.1.length ≤ B ∧ r.2.length ≤ B) ∧
        cert.growth p req ≤ gluePoly cG dG (4 * p.secParam + 4 * p.replyBound +
          2 * Nat.card (Finset (Fin n)) + req.length + 6) := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp cert.handle
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly_of_polyBounded ht
  have hcomp := (hcomp.mono hle).computesOracleInTimeAndQueriesOn
  obtain ⟨cG, dG, hcG, hdG, hgle⟩ := exists_le_gluePoly_of_polyBounded cert.growth_poly
  refine ⟨c, d, cG, dG, hc, hd, hcG, hdG, fun p ch req st => ?_⟩
  let x : PPTParam n × (iE.Channel × List Bool) × List Bool := (p, (ch, req), st)
  let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
    2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 2 * req.length + st.length + 8)
  have hmono : gluePoly c d
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits x).length ≤ B :=
    gluePoly_mono_right c d (length_encHandlerCall_ppt_le p ch req st)
  have hq : (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B :=
    (hcomp.2 x).mono hmono
  have hsat : (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
      (fun cw => cw.2.length ≤ B) :=
    (hcomp.1.queriesSatisfy_length_le x).mono fun _ h => h.trans hmono
  have hlen : ∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
      r.1.length ≤ B ∧ r.2.length ≤ B := fun r hr => by
    obtain ⟨OracleState, oracle, s, _, hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hr
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
    have hle_out := (hcomp.1.length_le x oracle s _ hmem).trans hmono
    dsimp only [B, gluePoly] at hle_out ⊢
    enc_len at hle_out
  refine ⟨hq, hsat, hlen, (hgle (p, req)).trans (gluePoly_mono_right cG dG ?_)⟩
  have hp := length_encPPTParam_le p
  enc_len

/-- Any uniform strict-PPT UC machine family `M` satisfies `Computational.ReplyCapOn` against an
environment `Z` whose total `WordInterface.requestCost` is bounded by a polynomial-time computable
function of `(1^κ, z)`. -/
theorem Machine.IsPPTFamily.replyCapOn_of_cost {n : ℕ} {ιI ιE : Type} {I : ιI → Type}
    {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E}
    (hM : Machine.IsPPTFamily M iI iE) (C : Finset (Fin n))
    (Z : ℕ → List Bool → ProbOracleComp E Bool)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded iE.requestCost (Z κ z) (B (κ, z))) :
    Computational.ReplyCapOn M iI iE C Z := by
  obtain ⟨cert⟩ := hM
  obtain ⟨cI, dI, _, _, hinit⟩ := cert.init_length_le
  obtain ⟨cH, dH, cG, dG, _, _, _, _, hact⟩ := cert.exists_handle_activation_bounds
  obtain ⟨B, hB, hZ⟩ := hCost
  let S0 (e : EnvParam) := gluePoly cI dI (2 * e.secParam + Nat.card (Finset (Fin n)) + 2)
  let G (e : EnvParam) := gluePoly cG dG
    (4 * e.secParam + 4 * e.replyBound + 2 * Nat.card (Finset (Fin n)) + B (e.secParam, e.aux) + 6)
  let Smax (e : EnvParam) := S0 e + B (e.secParam, e.aux) * G e
  let cap (e : EnvParam) := gluePoly cH dH (4 * e.secParam + 4 * e.replyBound +
    2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 2 * B (e.secParam, e.aux) +
    Smax e + 8)
  refine ⟨cap, by realize_ppt [cap, Smax, G, S0, gluePoly], fun e State oracle sO s0 hs0 => ?_⟩
  have hrec : ∀ {α : Type} (prog : ProbOracleComp E α) (k : ℕ) (s : (M e.secParam C).State)
      (sO : State), k ≤ B (e.secParam, e.aux) → OracleComp.IsCostBounded iE.requestCost prog k →
      ((cert.codec e.secParam C).enc s).length + k * G e ≤ Smax e →
      RepliesFitOn (M e.secParam C) iI iE e.replyBound (cap e) oracle prog s sO := by
    intro α prog
    induction prog with
    | pure a => exact fun _ _ _ _ _ _ => .pure a _ _
    | liftBind op cont ih =>
      intro k s sO hkB hbk hsz
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hbk
      cases op with
      | inl _ =>
        exact .coin fun a => ih a k s sO hkB
          (by simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.sub_zero] using hcont a) hsz
      | inr q =>
        have hqB : (iE.request q).length + 1 ≤ k := hle
        have hmemW : ∀ x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI
            e.replyBound (((M e.secParam C).handle q).run s)) sO).support,
            (iE.reply q x.1.1, (cert.codec e.secParam C).enc x.1.2) ∈ OracleComp.support
              (wordHandle M iI iE cert.codec ⟨e.secParam, e.replyBound, C⟩
                (iE.channel q, iE.request q) ((cert.codec e.secParam C).enc s)) := fun x hx => by
          rw [wordHandle_canonical]
          exact OracleComp.mem_supportWith_map_iff.mpr
            ⟨x.1, ProbOracleComp.mem_support_of_mem oracle hx, rfl⟩
        have hbd := hact ⟨e.secParam, e.replyBound, C⟩ (iE.channel q) (iE.request q)
          ((cert.codec e.secParam C).enc s)
        dsimp only at hbd
        refine .query (fun x hx => (hbd.2.2.1 _ (hmemW x hx)).1.trans
          (gluePoly_mono_right cH dH (by omega))) fun x hx => ?_
        have hG : cert.growth ⟨e.secParam, e.replyBound, C⟩ (iE.request q) ≤ G e :=
          hbd.2.2.2.trans (gluePoly_mono_right cG dG (by omega))
        have hgr := (cert.preserve ⟨e.secParam, e.replyBound, C⟩ (iE.channel q, iE.request q) s _
          (hmemW x hx)).trans (Nat.add_le_add_left hG _)
        dsimp only at hgr
        have hmul : (k - ((iE.request q).length + 1)) * G e + G e ≤ k * G e := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right (G e) (by omega)
        refine ih x.1.1 (k - ((iE.request q).length + 1)) x.1.2 x.2
          ((Nat.sub_le _ _).trans hkB) (hcont x.1.1) (by omega)
  exact hrec (Z e.secParam e.aux) (B (e.secParam, e.aux)) s0 sO le_rfl (hZ e.secParam e.aux)
    (Nat.add_le_add_right (hinit e.secParam C s0 hs0) _)

/-- Transport an environment's `WordInterface.requestCost` bound `B` through `absorbAdversary C A`
using a state invariant `inv` on `A` and a per-activation request-cost bound `MStep`. -/
theorem isCostBounded_absorbAdversary_of_inv {n : ℕ} {In Out NQ NR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR) (control : WordPort Q R)
    (A : Adversary n Q R NQ NR) (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (κ : ℕ) (z : List Bool) (B MStep : ℕ) (inv : (A κ C).State → Prop)
    (hinit : ∀ s ∈ (A κ C).init.eval.support, inv s)
    (hstep : ∀ q s, inv s → (control.query q).length + 1 ≤ B →
      OracleComp.IsCostBounded (WordInterface.net net).requestCost
        (((A κ C).handle q).run s) MStep ∧
        ∀ y ∈ OracleComp.support (((A κ C).handle q).run s), inv y.2)
    (hZ : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost (Z κ z) B) :
    OracleComp.IsCostBounded (WordInterface.exec party net).requestCost
      (absorbAdversary C A Z κ z) (B * max 1 MStep) := by
  let iI := WordInterface.exec party net
  let iE := WordInterface.exec party control
  let M := max 1 MStep
  have hrun : ∀ {α : Type} (prog : ProbOracleComp (execSpec n In Out Q R) α) (k : ℕ),
      k ≤ B → OracleComp.IsCostBounded iE.requestCost prog k →
      ∀ s, inv s → OracleComp.IsCostBounded iI.requestCost
        ((liftAdversary (Out := Out) (A κ C)).runFrom prog s) (k * M) := by
    intro α prog
    induction prog with
    | pure a => exact fun _ _ _ _ _ => OracleComp.IsCostBounded.pure _ _
    | liftBind op cont ih =>
      intro k hkB hbk s hs
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hbk
      cases op with
      | inl m' =>
        uc_norm [show PFunctor.FreeM.liftBind (Sum.inl m' : ℕ ⊕ _) cont =
          ProbOracleComp.sample (.unifFin m') >>= cont from rfl, bind_map_left]
        exact ((ProbOracleComp.isCostBounded_sample (spec := protocolSpec n In Out NQ NR)
            (fun q => (iI.request q).length + 1) _).bind fun u => ih u k hkB
          (by simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.sub_zero] using hcont u)
          s hs).mono (Nat.zero_add _).le
      | inr q =>
        uc_norm [show PFunctor.FreeM.liftBind (.inr q : ℕ ⊕ _) cont =
          ProbOracleComp.query q >>= cont from rfl]
        rcases q with pq | qc
        · have hcost : (party.query pq).length + 1 ≤ k := hle
          have h1 : OracleComp.IsCostBounded iI.requestCost
              (((liftAdversary (Out := Out) (A κ C)).handle (.inl pq)).run s)
              ((party.query pq).length + 1) :=
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl pq)) |>.bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero _).le
          refine (h1.bind_on_support fun y hy => ih y.1 (k - ((party.query pq).length + 1))
            ((Nat.sub_le _ _).trans hkB) (hcont y.1) y.2 ?_).mono ?_
          · supp_cases hy [liftAdversary, Machine.liftRight, StateT.run, StateT.lift]
            exact hs
          · exact (Nat.add_le_add_right
              (Nat.le_mul_of_pos_right _ (Nat.succ_le_iff.mp (le_max_left 1 MStep))) _).trans_eq
              (by rw [← Nat.add_mul, Nat.add_sub_of_le hcost])
        · have hcost : (control.query qc).length + 1 ≤ k := hle
          obtain ⟨hb, hi⟩ := hstep qc s hs (hcost.trans hkB)
          have h1 := (isCostBounded_liftRightProgram (WordInterface.net party)
            (WordInterface.net net) hb).mono (le_max_right 1 MStep)
          refine (h1.bind_on_support fun y hy => ih y.1 (k - ((control.query qc).length + 1))
            ((Nat.sub_le _ _).trans hkB) (hcont y.1) y.2 (hi y ?_)).mono ?_
          · simp only [Machine.liftRightProgram, OracleComp.support,
              OracleComp.supportWith_interpret] at hy
            exact OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy
          · rw [Nat.add_comm, ← Nat.succ_mul]
            exact Nat.mul_le_mul_right M (by omega)
  exact ((ProbOracleComp.isCostBounded_sample (spec := protocolSpec n In Out NQ NR)
      (fun q => (iI.request q).length + 1) _).bind_on_support fun s hs =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hrun (Z κ z) B le_rfl hZ s (hinit s (ProbOracleComp.support_sample _ ▸ hs)))).mono
    (Nat.zero_add _).le

/-! ### 2. Multi-activation truncated runs and concrete state/query bounds (`PPTCertificate`) -/

private noncomputable def truncateTyped {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc : ℕ) (prog : ProbOracleComp E α) : ProbOracleComp E α :=
  i.toOracleCodec.adapt (prog.lowerWith i rc)

private noncomputable def truncateRunFrom {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (prog : ProbOracleComp E α) (s : M.State) : ProbOracleComp I (α × M.State) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun q => StateT.mk fun st => truncateTyped iI rc ((M.handle q).run st)))
    prog).run s

private noncomputable def truncateLink {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (prog : ProbOracleComp E α) : ProbOracleComp I α := do
  let s₀ ← ProbOracleComp.sample M.init
  Prod.fst <$> truncateRunFrom M iI rc prog s₀

private theorem runWith_truncateTyped_of_inv {ι α σ : Type} {E : ι → Type}
    (i : WordInterface E) {rc : ℕ} (oracle : (q : ι) → StateT σ PMF (E q))
    (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (i.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateTyped i rc prog) s =
      ProbOracleComp.runWith oracle prog s := by
  rw [truncateTyped, i.toOracleCodec.runWith_adapt,
    ← i.runWith_encodeOracle_eq_functionOracle_of_queriesSatisfy oracle
      (i.queriesSatisfy_lowerWith rc prog) s]
  exact ProbOracleComp.runWith_lowerWith_of_inv i oracle inv hstep prog s hs

private theorem mem_support_lowerWith_of_truncateTyped {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc : ℕ) (prog : ProbOracleComp E α) {a : α}
    (ha : a ∈ OracleComp.support (truncateTyped i rc prog)) :
    a ∈ OracleComp.support (ProbOracleComp.lowerWith i rc prog) := by
  rw [truncateTyped, OracleCodec.adapt, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute] at ha
  exact OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _)
    (ProbOracleComp.lowerWith i rc prog) ha

private theorem queriesSatisfy_truncateTyped_of_lowerWith {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc B : ℕ) (prog : ProbOracleComp E α)
    (h : (ProbOracleComp.lowerWith i rc prog).QueriesSatisfy (fun cw => cw.2.length ≤ B)) :
    (truncateTyped i rc prog).QueriesSatisfy (fun q => (i.request q).length ≤ B) := by
  refine (i.toOracleCodec.isCostBounded_adapt (coinCost := fun _ => 0)
    (wordCost := fun cw => if cw.2.length ≤ B then 0 else 1)
    (cost := fun q => if (i.request q).length ≤ B then 0 else 1)
    (fun q => by by_cases hq : (i.request q).length ≤ B <;> simp [WordInterface.toOracleCodec, hq])
    (h.of_le fun
      | .inl _ => by simp
      | .inr cw => by by_cases hcw : cw.2.length ≤ B <;> simp [hcw])).of_le fun
    | .inl _ => by simp
    | .inr q => by by_cases hq : (i.request q).length ≤ B <;> simp [hq]

private theorem truncateRunFrom_sample_bind {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E α) (s : M.State) :
    truncateRunFrom M iI rc (OracleComp.query (Sum.inl k) >>= cont) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u =>
        truncateRunFrom M iI rc (cont u) s := by
  change truncateRunFrom M iI rc (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s = _
  rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind,
    ProbOracleComp.run_interpret_lift_sample, bind_map_left]
  rfl

private theorem truncateRunFrom_query_bind {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ) (q : ιE)
    (cont : E q → ProbOracleComp E α) (s : M.State) :
    truncateRunFrom M iI rc (OracleComp.query (Sum.inr q) >>= cont) s =
      truncateTyped iI rc ((M.handle q).run s) >>= fun y =>
        truncateRunFrom M iI rc (cont y.1) y.2 := by
  change truncateRunFrom M iI rc (ProbOracleComp.query q >>= cont) s = _
  rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_query]
  rfl

private theorem runWith_truncateRunFrom_of_inv {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) {rc : ℕ}
    (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iI.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (st : M.State) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateRunFrom M iI rc prog st) s =
      ProbOracleComp.runWith oracle (M.runFrom prog st) s := by
  induction prog generalizing st s with
  | pure a =>
    change ProbOracleComp.runWith oracle (truncateRunFrom M iI rc (pure a) st) s =
      ProbOracleComp.runWith oracle (M.runFrom (pure a) st) s
    simp [truncateRunFrom, Machine.runFrom, OracleComp.interpret_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change ProbOracleComp.runWith oracle
        (truncateRunFrom M iI rc (OracleComp.query (Sum.inl k) >>= cont) st) s =
        ProbOracleComp.runWith oracle
          (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st) s
      rw [truncateRunFrom_sample_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun u _ => ih u st s hs
    | inr q =>
      change ProbOracleComp.runWith oracle
        (truncateRunFrom M iI rc (OracleComp.query (Sum.inr q) >>= cont) st) s =
        ProbOracleComp.runWith oracle (M.runFrom (ProbOracleComp.query q >>= cont) st) s
      rw [truncateRunFrom_query_bind, ProbOracleComp.runWith_bind,
        runWith_truncateTyped_of_inv iI oracle inv hstep ((M.handle q).run st) s hs,
        Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.runWith_bind]
      refine PMF.bind_congr_on_support _ _ _ fun x hmem =>
        ih x.1.1 x.1.2 x.2 (ProbOracleComp.runWith_invariant oracle inv
          (fun q s hs a s' hy => (hstep q s hs (a, s') hy).2)
          ((M.handle q).run st) s hs x.1 x.2 hmem)

private theorem runWith_truncateLink_eq_link {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) {rc : ℕ}
    (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iI.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateLink M iI rc prog) s =
      ProbOracleComp.runWith oracle (M.link prog) s := by
  simp only [truncateLink, Machine.link, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map]
  refine PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
  obtain ⟨st₀, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₀
  rw [runWith_truncateRunFrom_of_inv M iI oracle inv hstep prog st₀ s hs]

private theorem gluePoly_le_mul_pow {c d k a p u : ℕ}
    (ha : a + 1 ≤ k * (u + 1) ^ p) :
    gluePoly c d a ≤ gluePoly (c * k ^ d) (d * p) u := by
  have hpow := Nat.mul_le_mul_left c (Nat.pow_le_pow_left ha d)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm p d] at hpow
  exact hpow

private theorem gluePoly_le_of_linear {c d k a u : ℕ} (ha : a + 1 ≤ k * (u + 1)) :
    gluePoly c d a ≤ gluePoly (c * k ^ d) d u := by
  simpa only [mul_one] using gluePoly_le_mul_pow (p := 1) (by simpa only [pow_one] using ha)

private theorem gluePoly_le_gluePoly {c₁ d₁ c₂ d₂ u : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    gluePoly c₁ d₁ u ≤ gluePoly c₂ d₂ u :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos u) hd)

private theorem mul_gluePoly_le {c d q u : ℕ} (hq : q ≤ u + 1) :
    q * gluePoly c d u ≤ gluePoly c (d + 1) u := by
  calc q * (c * (u + 1) ^ d) ≤ (u + 1) * (c * (u + 1) ^ d) := Nat.mul_le_mul_right _ hq
    _ = c * (u + 1) ^ (d + 1) := by ring

private def HandleBounded {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d cG dG : ℕ) : Prop :=
  ∀ (p : PPTParam n) (ch : iE.Channel) (req st : List Bool),
    let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
      2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 2 * req.length + st.length + 8)
    (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B ∧
    (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy (fun cw => cw.2.length ≤ B) ∧
    cert.growth p req ≤ gluePoly cG dG (4 * p.secParam + 4 * p.replyBound +
      2 * Nat.card (Finset (Fin n)) + req.length + 6)

private theorem truncateRunFrom_step_concrete {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d cG dG κ rc : ℕ) (C : Finset (Fin n)) (R maxS cur : ℕ)
    (hstep : HandleBounded cert c d cG dG) (q : ιE) (hq : (iE.request q).length ≤ R)
    (s : (M κ C).State) (hs : ((cert.codec κ C).enc s).length ≤ cur) (hmax : cur ≤ maxS) :
    let G := gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6)
    let B := gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * R + maxS + 8)
    (truncateTyped iI rc (((M κ C).handle q).run s)).IsQueryBounded B ∧
    (truncateTyped iI rc (((M κ C).handle q).run s)).QueriesSatisfy
      (fun qI => (iI.request qI).length ≤ B) ∧
    ∀ res ∈ OracleComp.support (truncateTyped iI rc (((M κ C).handle q).run s)),
      ((cert.codec κ C).enc res.2).length ≤ cur + G := by
  obtain ⟨hqB, hsB, hgB⟩ := hstep ⟨κ, rc, C⟩ (iE.channel q) (iE.request q) ((cert.codec κ C).enc s)
  dsimp only at hqB hsB hgB
  have hwh := wordHandle_canonical _ iI iE cert.codec ⟨κ, rc, C⟩ q s
  rw [hwh] at hqB hsB
  refine ⟨iI.toOracleCodec.isQueryBounded_adapt (((OracleComp.isCostBounded_map_iff _ _ _).mp
      hqB).mono (gluePoly_mono_right c d (by omega))),
    (queriesSatisfy_truncateTyped_of_lowerWith iI rc _ _
      ((OracleComp.queriesSatisfy_map_iff _ _).mp hsB)).mono fun _ h =>
      h.trans (gluePoly_mono_right c d (by omega)),
    fun res hres => (cert.preserve ⟨κ, rc, C⟩ (iE.channel q, iE.request q) s _
      (hwh ▸ OracleComp.mem_supportWith_map_iff.mpr
        ⟨res, mem_support_lowerWith_of_truncateTyped iI rc _ hres, rfl⟩)).trans
      (Nat.add_le_add hs (hgB.trans (gluePoly_mono_right cG dG (by omega))))⟩

private theorem truncateRunFrom_concrete_aux {n : ℕ} {ιI ιE α : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d cG dG κ rc : ℕ) (C : Finset (Fin n)) (R maxS : ℕ)
    (hstep : HandleBounded cert c d cG dG) {prog : ProbOracleComp E α} {k : ℕ} (cur : ℕ)
    (hQ : prog.IsQueryBounded k)
    (hR : prog.QueriesSatisfy fun q => (iE.request q).length ≤ R)
    (s : (M κ C).State) (hs : ((cert.codec κ C).enc s).length ≤ cur)
    (hbudget : cur + k * gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6) ≤
      maxS) :
    let B := gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * R + maxS + 8)
    (truncateRunFrom (M κ C) iI rc prog s).IsQueryBounded (k * B) ∧
    (truncateRunFrom (M κ C) iI rc prog s).QueriesSatisfy
      (fun qI => (iI.request qI).length ≤ B) := by
  induction hQ generalizing cur s with
  | pure _ _ => exact ⟨.pure _ _, .pure _⟩
  | liftBind op cont k _ ih =>
    have hRc (a) : ProbOracleComp.QueriesSatisfy (fun q => (iE.request q).length ≤ R) (cont a) :=
      (OracleComp.QueriesSatisfy.liftBind_iff.mp hR).2 a
    cases op with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero] at hbudget ⊢
      rw [truncateRunFrom_sample_bind]
      exact ⟨(OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.sample _)
          fun u _ => (ih u cur (hRc u) s hs hbudget).1).mono (Nat.zero_add _).le,
        (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.QueriesSatisfy.sample _)
          fun u _ => (ih u cur (hRc u) s hs hbudget).2).mono (Nat.zero_add _).le⟩
    | inr q =>
      simp only [Sum.elim_inr] at hbudget ⊢
      have hst := truncateRunFrom_step_concrete cert c d cG dG κ rc C R maxS cur hstep q
        (OracleComp.QueriesSatisfy.liftBind_iff.mp hR).1 s hs (by omega)
      rw [truncateRunFrom_query_bind]
      have hih (y) (hy) := ih y.1 _ (hRc y.1) y.2 (hst.2.2 y hy)
        (by rw [Nat.succ_mul k] at hbudget; omega)
      exact ⟨(OracleComp.IsCostBounded.bind_on_support hst.1 fun y hy =>
          (hih y hy).1).mono (by rw [Nat.succ_mul k, Nat.add_comm]),
        (OracleComp.IsCostBounded.bind_on_support hst.2.1 fun y hy =>
          (hih y hy).2).mono (Nat.zero_add _).le⟩

private theorem truncateLink_concrete_bounds {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α : Type} (κ rc Q R : ℕ) (C : Finset (Fin n))
      (prog : ProbOracleComp E α),
      prog.IsQueryBounded Q →
      prog.QueriesSatisfy (fun q => (iE.request q).length ≤ R) →
      let B := gluePoly c d (κ + Q + R + rc)
      (truncateLink (M κ C) iI rc prog).IsQueryBounded B ∧
      (truncateLink (M κ C) iI rc prog).QueriesSatisfy (fun qI => (iI.request qI).length ≤ B) := by
  obtain ⟨cI, dI, hcI, hdI, hinit⟩ := cert.init_length_le
  obtain ⟨cH, dH, cG, dG, hcH, hdH, hcG, hdG, hstep⟩ := cert.exists_handle_activation_bounds
  let k := 4 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 10
  let pS := max dI (dG + 1)
  refine ⟨cH * (k + cI * k ^ dI + cG * k ^ dG) ^ dH, dH * pS + 1,
    Nat.mul_pos hcH (pow_pos (by omega) _), by omega, fun κ rc Q R Cset prog hQ hR => ?_⟩
  let u := κ + Q + R + rc
  let cur := gluePoly cI dI (2 * κ + Nat.card (Finset (Fin n)) + 2)
  let G := gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6)
  have hcur : cur ≤ gluePoly (cI * k ^ dI) pS u :=
    (gluePoly_le_of_linear (k := k) (by dsimp only [k, u]; nlinarith)).trans
      (gluePoly_le_gluePoly le_rfl (le_max_left _ _))
  have hQG : Q * G ≤ gluePoly (cG * k ^ dG) pS u :=
    ((Nat.mul_le_mul_left Q (gluePoly_le_of_linear (by dsimp only [k, u]; nlinarith))).trans
      (mul_gluePoly_le (by omega))).trans (gluePoly_le_gluePoly le_rfl (le_max_right _ _))
  have hB : gluePoly cH dH (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * R + (cur + Q * G) + 8) ≤
      gluePoly (cH * (k + cI * k ^ dI + cG * k ^ dG) ^ dH) (dH * pS) u := gluePoly_le_mul_pow (by
    have hk1 := (show 4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
        2 * R + 9 ≤ k * (u + 1) by dsimp only [k, u]; nlinarith).trans
      (Nat.mul_le_mul_left k (Nat.le_self_pow (n := pS) (by dsimp only [pS]; omega) (u + 1)))
    dsimp only [gluePoly] at hcur hQG
    nlinarith)
  have hrun s₀ (hs₀ : s₀ ∈ (M κ Cset).init.eval.support) :=
    truncateRunFrom_concrete_aux cert cH dH cG dG κ rc Cset R (cur + Q * G)
      (fun p ch req st => let h := hstep p ch req st; ⟨h.1, h.2.1, h.2.2.2⟩)
      cur hQ hR s₀ (hinit κ Cset s₀ hs₀) le_rfl
  exact ⟨(OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.sample _)
      fun s₀ hs₀ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((hrun s₀ (ProbOracleComp.support_sample _ ▸ hs₀)).1.mono
        ((Nat.mul_le_mul_left Q hB).trans (mul_gluePoly_le (by omega))))).mono (Nat.zero_add _).le,
    (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.QueriesSatisfy.sample _)
      fun s₀ hs₀ => (OracleComp.queriesSatisfy_map_iff _ _).mpr
        ((hrun s₀ (ProbOracleComp.support_sample _ ▸ hs₀)).2.mono fun _ h =>
          h.trans (hB.trans (gluePoly_le_gluePoly le_rfl (Nat.le_succ _))))).mono
      (Nat.zero_add _).le⟩

end Cslib.Crypto.Protocols.UC

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols.UC _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 3. Concrete query-and-request UC budgets (`PPTEnvBudget`, `WithinPPTEnv`) and PPT linking -/

/-- Concrete query-count, normalized request-length, reply-truncation, and auxiliary-input budget
for a UC environment–sampler pair `(Z, draw)` at one security parameter. -/
structure PPTEnvBudget where
  /-- Maximum number of external oracle queries issued by the equivalent bounded environment. -/
  queries : ℕ
  /-- Maximum encoded `WordInterface.request` payload length of any external query. -/
  reqLen : ℕ
  /-- Reply-prefix truncation cap covered by the execution. -/
  replyCap : ℕ
  /-- Upper bound on auxiliary-input word lengths emitted by `draw κ`. -/
  auxLen : ℕ
  deriving DecidableEq

/-- A schedule `budget : ℕ → PPTEnvBudget` is polynomial when each of its four coordinates is
`PolynomiallyBounded` in `κ`. -/
structure PPTEnvBudget.IsPolynomial (budget : ℕ → PPTEnvBudget) : Prop where
  /-- Query count bound is polynomially bounded. -/
  queries_poly : PolynomiallyBounded fun κ => (budget κ).queries
  /-- Request payload length bound is polynomially bounded. -/
  reqLen_poly : PolynomiallyBounded fun κ => (budget κ).reqLen
  /-- Reply-prefix cap is polynomially bounded. -/
  replyCap_poly : PolynomiallyBounded fun κ => (budget κ).replyCap
  /-- Auxiliary-input length bound is polynomially bounded. -/
  auxLen_poly : PolynomiallyBounded fun κ => (budget κ).auxLen

/-- Concrete `(queries, reqLen, replyCap, auxLen)` UC environment–sampler admissibility at `κ`:
`draw` emits words of length at most `b.auxLen`, and `Z κ z` agrees on every
`b.replyCap`-reply-bounded stateful oracle (for all `z.length ≤ b.auxLen`) with an environment
`Z'` making at most `b.queries` external queries whose encoded `WordInterface.request` lengths
are at most `b.reqLen`.

Because `WithinPPTEnv` drops the finite-control PTM halting-runtime bound, a `ConcreteWitness`
over `ConcreteProfile.ofPPTBudget` is statistical in `(Z, draw)`, while
`ConcreteWitness.of_pptBudget_runtime` and `ConcreteWitness.toWitness_pptBudget` lift it back to
`ConcreteProfile.ofRuntime` and `Witness`. -/
@[expose] def WithinPPTEnv {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (b : PPTEnvBudget) (Z : Environment n I O Q R) (draw : Sampler) : Prop :=
  WithinAuxLen κ b.auxLen draw ∧
  ∃ Z' : Environment n I O Q R,
    (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.queries) ∧
    (∀ κ' z', (Z' κ' z').QueriesSatisfy fun q =>
      ((WordInterface.exec party control).request q).length ≤ b.reqLen) ∧
    ∀ z, z.length ≤ b.auxLen →
      ∀ {σ : Type}
        (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
        (inv : σ → Prop),
        (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
          ((WordInterface.exec party control).reply q x.1).length ≤ b.replyCap ∧ inv x.2) →
        ∀ s, inv s →
          (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
            (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst

/-- Monotonicity of `WithinPPTEnv`: monotone in `(queries, reqLen)`, antitone in `replyCap`, and
invariant in `auxLen`. -/
theorem WithinPPTEnv.mono_bounds {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ : ℕ} {b₁ b₂ : PPTEnvBudget} {Z : Environment n I O Q R} {draw : Sampler}
    (h : WithinPPTEnv party control κ b₁ Z draw)
    (hq : b₁.queries ≤ b₂.queries) (hr : b₁.reqLen ≤ b₂.reqLen)
    (hc : b₂.replyCap ≤ b₁.replyCap) (ha : b₁.auxLen = b₂.auxLen) :
    WithinPPTEnv party control κ b₂ Z draw := by
  rcases h with ⟨haux, Z', hZ'q, hZ'r, hEq⟩
  refine ⟨ha ▸ haux, Z', fun κ' z' => (hZ'q κ' z').mono hq,
    fun κ' z' => (hZ'r κ' z').mono fun _ h => h.trans hr, ?_⟩
  intro z hz σ oracle inv hstep s hs
  exact hEq z (ha ▸ hz) oracle inv (fun q st hst x hx =>
    ⟨(hstep q st hst x hx).1.trans hc, (hstep q st hst x hx).2⟩) s hs

/-- Extract `WithinPPTEnv` from `WithinRuntime` with explicit polynomial request-length bound
in `b.env.steps`. -/
theorem withinPPTEnv_of_withinRuntime {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R} :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ {κ : ℕ} {b : RuntimeBudget} {Z : Environment n I O Q R} {draw : Sampler},
        WithinRuntime party control κ b Z draw →
        WithinPPTEnv party control κ
          ⟨b.env.steps, gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            b.env.steps + 2), b.replyCap, b.auxLen⟩ Z draw := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ := exists_queryAndReqBounded_equiv_of_withinEnvControlTime
    (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, fun h => ?_⟩
  obtain ⟨hEnv, -, hAux⟩ := h
  obtain ⟨Z', -, hZ'q, hZ'r, hEq⟩ := hex hEnv le_rfl
  exact ⟨hAux, Z', hZ'q, hZ'r, hEq⟩

private theorem runWith_fst_truncateRunFrom {ιI ιE α External : Type}
    {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (oracle : (q : ιI) → StateT External PMF (I q))
    (prog : ProbOracleComp E α) (h : M.State) (ext : External) :
    let oracleM : (q : ιE) → StateT (M.State × External) PMF (E q) := fun q st =>
      (ProbOracleComp.runWith oracle (truncateTyped iI rc ((M.handle q).run st.1)) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    (ProbOracleComp.runWith oracle (Prod.fst <$> truncateRunFrom M iI rc prog h) ext).map
        Prod.fst =
      (ProbOracleComp.runWith oracleM prog (h, ext)).map Prod.fst := by
  intro oracleM
  rw [ProbOracleComp.runWith_map, truncateRunFrom, ProbOracleComp.runWith_run_interpret]
  simp only [PMF.map_comp, Function.comp_def, oracleM]
  rfl

/-- **Explicit-bound PPT linking transformer on `WithinPPTEnv`:** given any `PPTCertificate` machine
`M` and explicit reply bound `boundM : ℕ → ℕ → ℕ` covering `M`'s exported replies along
`lowerWith`, linking `M κ C` preserves `WithinPPTEnv` with explicit `gluePoly` cost transformer in
`(κ, b.queries, b.reqLen, rcOut)`. -/
theorem WithinPPTEnv.link_of_bound {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (cert : PPTCertificate M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (boundM : ℕ → ℕ → ℕ)
    (hMR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (M κ C).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party' adv') rcOut
          (((M κ C).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundM κ rcOut) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
      boundM κ rcOut ≤ b.replyCap →
      WithinPPTEnv party adv κ b Z draw →
      WithinPPTEnv party' adv' κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (fun κ' z => (M κ' C).link (Z κ' z)) draw := by
  let iI := WordInterface.exec party' adv'
  obtain ⟨c, d, hc, hd, hlink⟩ := truncateLink_concrete_bounds cert
  refine ⟨c, d, hc, hd, fun {κ rcOut} C {b Z draw} hcap ⟨haux, Z', hZq, hZr, hEqZ⟩ => ?_⟩
  refine ⟨haux, fun κ' z' => truncateLink (M κ C) iI rcOut (Z' κ' z'),
    fun κ' z' => (hlink (α := Bool) κ rcOut b.queries b.reqLen C _ (hZq κ' z') (hZr κ' z')).1,
    fun κ' z' => (hlink (α := Bool) κ rcOut b.queries b.reqLen C _ (hZq κ' z') (hZr κ' z')).2,
    fun z hz σ oracle inv hstepO s hs => ?_⟩
  rw [← congrArg (PMF.map Prod.fst)
    (runWith_truncateLink_eq_link (M κ C) iI oracle inv hstepO (Z κ z) s hs)]
  let oracleM : (q : (Fin n × In) ⊕ AdvQ) → StateT ((M κ C).State × σ) PMF _ := fun q st =>
    (ProbOracleComp.runWith oracle (truncateTyped iI rcOut (((M κ C).handle q).run st.1)) st.2).map
      fun ⟨⟨a, b'⟩, c'⟩ => (a, b', c')
  have hstepM : ∀ q st, inv st.2 → ∀ x ∈ (oracleM q st).support,
      ((WordInterface.exec party adv).reply q x.1).length ≤ b.replyCap ∧ inv x.2.2 := by
    rintro q ⟨sM, t⟩ ht ⟨r, sM', t'⟩ hx
    obtain ⟨⟨⟨r', sM''⟩, t''⟩, hmem, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact ⟨(hMR κ rcOut C q sM _ (mem_support_lowerWith_of_truncateTyped iI rcOut _
        (ProbOracleComp.mem_support_of_mem oracle hmem))).trans hcap,
      ProbOracleComp.runWith_invariant oracle inv
        (fun q' st' hst' a s'' hy => (hstepO q' st' hst' (a, s'') hy).2) _ t ht _ _ hmem⟩
  simp only [truncateLink, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map, Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
  rw [runWith_fst_truncateRunFrom (M κ C) iI rcOut oracle (Z κ z) st₀ s,
    runWith_fst_truncateRunFrom (M κ C) iI rcOut oracle (Z' κ z) st₀ s]
  exact hEqZ z hz oracleM (fun st => inv st.2) hstepM (st₀, s) hs

/-- **General PPT linking transformer on `WithinPPTEnv`:** upgrades `WithinPPTEnv.link_of_bound`
using any `Machine.IsReplyBounded M`, extracting the polynomial reply-cap floor `gluePoly cR dR`
alongside the `gluePoly c d` query-and-request transformer. -/
theorem WithinPPTEnv.link {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (cert : PPTCertificate M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M
      (WordInterface.exec party' adv') (WordInterface.exec party adv)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party adv κ b Z draw →
        WithinPPTEnv party' adv' κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (fun κ' z => (M κ' C).link (Z κ' z)) draw := by
  obtain ⟨bound, hpoly, hle⟩ := hMR
  obtain ⟨cR, dR, hcR, hdR, hcd⟩ := exists_le_gluePoly_of_polyBounded hpoly
  let boundM : ℕ → ℕ → ℕ := fun κ rc =>
    gluePoly cR dR (2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2)
  have hMR' : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (M κ C).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party' adv') rcOut
          (((M κ C).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundM κ rcOut :=
    fun κ rcOut C q s x hx =>
    (hle ⟨κ, rcOut, C⟩ q s x hx).trans
      ((hcd ⟨κ, rcOut, C⟩).trans
        (gluePoly_mono_right cR dR (length_encPPTParam_le ⟨κ, rcOut, C⟩)))
  obtain ⟨c, d, hc, hd, hlink⟩ := WithinPPTEnv.link_of_bound cert boundM hMR'
  refine ⟨c, d, cR, dR, hc, hd, hcR, hdR, fun {κ rcOut} C {b Z draw} hcap h => ?_⟩
  exact hlink C hcap h

/-- Concrete adversary absorption (`absorbAdversary C A Z`) on `WithinPPTEnv` under an explicit
reply-cap bound for `liftAdversary A`. -/
theorem WithinPPTEnv.absorbAdversary_of_bound {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hA : A.IsPPT net adv) (boundA : ℕ → ℕ → ℕ)
    (hAR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (liftAdversary (A κ C)).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party net) rcOut
          (((liftAdversary (A κ C)).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundA κ rcOut) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
      boundA κ rcOut ≤ b.replyCap →
      WithinPPTEnv party adv κ b Z draw →
      WithinPPTEnv party net κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (absorbAdversary C A Z) draw := by
  obtain ⟨cert⟩ := hA.liftAdversary (party := party)
  exact WithinPPTEnv.link_of_bound cert boundA hAR

/-- General concrete adversary absorption (`absorbAdversary C A Z`) on `WithinPPTEnv` for any
reply-bounded strict-PPT adversary `A` (`A.IsPPT` + `Machine.IsReplyBounded`). -/
theorem WithinPPTEnv.absorbAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party adv κ b Z draw →
        WithinPPTEnv party net κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (absorbAdversary C A Z) draw := by
  obtain ⟨cert⟩ := hA.liftAdversary (party := party)
  exact WithinPPTEnv.link cert (hAR.liftRight (iL := WordInterface.net party))

/-- General concrete hybrid protocol absorption (`absorbHybrid C ρ Z`) on `WithinPPTEnv` for any
reply-bounded strict-PPT hybrid protocol `ρ` (`ρ.IsPPT` + `Machine.IsReplyBounded`). -/
theorem WithinPPTEnv.absorbHybrid {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net subParty)
      (WordInterface.protocol party net)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq)))
          κ b Z draw →
        WithinPPTEnv subParty (WordPort.sum subParty nq) κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (absorbHybrid C ρ Z) draw := by
  obtain ⟨cert⟩ := (hρ.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt hparty
  exact WithinPPTEnv.link cert (hρR.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt

/-! ### 4. `ConcreteProfile.ofPPTBudget`, PPT witness transfers, runtime bridge, and sharpness -/

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`PPTEnvBudget`-indexed `ConcreteProfile`. Because `WithinPPTEnv` drops the PTM runtime bound, a
`ConcreteWitness` here is statistical in `(Z, draw)`, while `ConcreteWitness.of_pptBudget_runtime`
and `ConcreteWitness.toWitness_pptBudget` lift to `ConcreteProfile.ofRuntime` and `Witness`. -/
@[expose] def ConcreteProfile.ofPPTBudget {n : ℕ} {I O NQ NR Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R PPTEnvBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧ WithinPPTEnv party control κ b Z draw

/-- Extract a `PPTEnvBudget.IsPolynomial` schedule for any strict-PPT `(Z, draw)` and polynomial
reply-cap schedule `cap`. -/
theorem exists_polyPPTEnvSchedule {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {Z : Environment n I O Q R} {draw : Sampler}
    (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → PPTEnvBudget,
      PPTEnvBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinPPTEnv party control κ (budget κ) Z draw) := by
  obtain ⟨cN, dN, -, -, hex⟩ := withinPPTEnv_of_withinRuntime (party := party) (control := control)
  obtain ⟨rb, hrbPoly, hcapR, hrun⟩ := exists_polyRuntimeSchedule hZ hdraw cap hcap
  let budget : ℕ → PPTEnvBudget := fun κ =>
    ⟨(rb κ).env.steps,
      gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
        (rb κ).env.steps + 2),
      (rb κ).replyCap, (rb κ).auxLen⟩
  have hreqPoly : PolynomiallyBounded fun κ => (budget κ).reqLen := by
    change PolynomiallyBounded fun κ => cN * (2 * Nat.card _ + (rb κ).env.steps + 2 + 1) ^ dN
    exact (PolynomiallyBounded.const cN).mul
      ((((PolynomiallyBounded.const (2 * Nat.card _)).add hrbPoly.env_poly.steps_poly).add
        (.const 3)).pow dN)
  exact ⟨budget, ⟨hrbPoly.env_poly.steps_poly, hreqPoly, hrbPoly.replyCap_poly,
    hrbPoly.auxLen_poly⟩, hcapR, fun κ => hex (hrun κ)⟩

/-- Concrete-to-asymptotic recovery from `ConcreteProfile.ofPPTBudget` to
`UC.Computational.Witness`. -/
theorem ConcreteWitness.toWitness_pptBudget {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (w : ConcreteWitness (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → PPTEnvBudget, PPTEnvBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    Witness party control p t X F A S :=
  w.toWitness PPTEnvBudget.IsPolynomial id
    (fun _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_polyPPTEnvSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- **Concrete black-box dummy-adversary lift (explicit reply bound):** lifts any dummy-adversary
`ConcreteWitness` on `ConcreteProfile.ofPPTBudget` to any `Adversary.IsPPT` satisfying an
explicit reply bound `boundA` (`boundA κ (targetCap κ) ≤ minCap κ`), with concrete `gluePoly`
adversary-absorption cost transformer and no `A.PolyBounded` call assumption. -/
theorem ConcreteWitness.of_dummy_ppt_of_bound {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {ResDum₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {adv : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {minCapDum : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → PPTEnvBudget → ResDum₂} {ε_D : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness (ConcreteProfile.ofPPTBudget party net pDum minCapDum) tDum
      X F (dummyAdversary n _ _) D Φ_D ε_D)
    (hA : A.IsPPT net adv)
    (boundA : ℕ → ℕ → ℕ)
    (hAR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × I) ⊕ Q)
      (s : (liftAdversary (A κ C)).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party net) rcOut
          (((liftAdversary (A κ C)).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundA κ rcOut)
    (hsim : t.Eligible adv (compSim D A))
    (hpDum_asym : ∀ C Z, p.tester A C Z → pDum.tester (dummyAdversary n _ _) C
      (absorbAdversary C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim D A) C Z) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (minCap minCap' targetCap : ℕ → ℕ),
        (∀ κ, minCapDum κ ≤ targetCap κ) →
        (∀ κ, boundA κ (targetCap κ) ≤ minCap κ) →
        (∀ κ, minCap' κ ≤ minCap κ) →
        ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
          (ConcreteProfile.ofPPTBudget party adv t minCap') X F A (compSim D A)
          (fun _ r => r)
          (fun κ r => ε_D κ ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
            gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩) := by
  obtain ⟨c, d, hc, hd, habs⟩ := WithinPPTEnv.absorbAdversary_of_bound hA boundA hAR
  refine ⟨c, d, hc, hd, fun minCap minCap' targetCap htarg hcapA hmin => ?_⟩
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
      gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩
  exact ConcreteWitness.of_dummy child Φ_absorb (fun _ r => r) hsim
    (fun κ r C Z draw hp => ⟨hpDum_asym C Z hp.1, htarg κ,
      habs C ((hcapA κ).trans hp.2.1) hp.2.2⟩)
    (fun κ r C Z draw hp _ => ⟨ht_asym C Z hp.1, (hmin κ).trans hp.2.1, hp.2.2⟩)

/-- **General concrete black-box dummy-adversary lift:** lifts any dummy-adversary
`ConcreteWitness` on `ConcreteProfile.ofPPTBudget` to any reply-bounded `A.IsPPT` (without
`A.PolyBounded`), deriving `gluePoly cR dR` and `gluePoly c d` directly from
`Machine.IsReplyBounded`. -/
theorem ConcreteWitness.of_dummy_ppt {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type} {ResDum₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {adv : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {minCapDum : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → PPTEnvBudget → ResDum₂} {ε_D : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness (ConcreteProfile.ofPPTBudget party net pDum minCapDum) tDum
      X F (dummyAdversary n _ _) D Φ_D ε_D)
    (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv))
    (hsim : t.Eligible adv (compSim D A))
    (hpDum_asym : ∀ C Z, p.tester A C Z → pDum.tester (dummyAdversary n _ _) C
      (absorbAdversary C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim D A) C Z) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ (minCap minCap' : ℕ → ℕ),
        (∀ κ, minCap' κ ≤ minCap κ) →
        (∀ κ, gluePoly cR dR
          (2 * κ + 2 * minCapDum κ + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) →
        ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
          (ConcreteProfile.ofPPTBudget party adv t minCap') X F A (compSim D A)
          (fun _ r => r)
          (fun κ r => ε_D κ ⟨gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ),
            gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ), minCapDum κ, r.auxLen⟩) := by
  obtain ⟨bound, hpoly, hle⟩ := hAR.liftRight (iL := WordInterface.net party)
  obtain ⟨cR, dR, hcR, hdR, hcd⟩ := exists_le_gluePoly_of_polyBounded hpoly
  let boundM : ℕ → ℕ → ℕ := fun κ rc =>
    gluePoly cR dR (2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2)
  obtain ⟨c, d, hc, hd, hlift⟩ := ConcreteWitness.of_dummy_ppt_of_bound child hA boundM
    (fun κ rcOut C q s x hx => (hle ⟨κ, rcOut, C⟩ q s x hx).trans ((hcd ⟨κ, rcOut, C⟩).trans
      (gluePoly_mono_right cR dR (length_encPPTParam_le ⟨κ, rcOut, C⟩))))
    hsim hpDum_asym ht_asym
  exact ⟨c, d, cR, dR, hc, hd, hcR, hdR, fun minCap minCap' hmin hcap =>
    hlift minCap minCap' minCapDum (fun _ => le_rfl) hcap hmin⟩

/-- **Concrete single-child UC composition for strict-PPT hybrid protocols:** lifts any
dummy-adversary child `ConcreteWitness` through a reply-bounded strict-PPT hybrid protocol `P`
(`P.IsPPT` + `Machine.IsReplyBounded`) on `ConcreteProfile.ofPPTBudget` with an explicit
`gluePoly` hybrid absorption transformer. -/
theorem concreteOneChildWitness_ppt {n : ℕ}
    {I O N B J K XQ XR FQ FR Q R : Type} {ResChild₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
    {sub : WordPort (Fin n × J) (Option K)} {subNetX : WordPort XQ XR}
    {adv : WordPort Q R}
    (P : HybridProtocol n I O N B J K)
    (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    {p : Profile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R}
    {t : Profile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R}
    {px : Profile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR)}
    {pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₂}
    {minCapChild : ℕ → ℕ}
    {Φ_child : ℕ → PPTEnvBudget → ResChild₂} {ε_child : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness
      (ConcreteProfile.ofPPTBudget sub (WordPort.sum sub subNetX) px minCapChild)
      pf X F (dummyAdversary n _ _) D Φ_child ε_child)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party raw sub)
    (hPR : Machine.IsReplyBounded P (WordInterface.net sub) (WordInterface.protocol party raw))
    (hA : A.IsPPT (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNetX))) adv)
    (hAR : Machine.IsReplyBounded A
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNetX))))
      (WordInterface.net adv))
    (hsim : t.Eligible adv (compSim (hybridSim D) A))
    (hpx_asym : ∀ C Z, p.tester A C Z →
      px.tester (dummyAdversary n _ _) C (innerTester P C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim (hybridSim D) A) C Z) :
    ∃ cA dA cRA dRA cP dP cRP dRP : ℕ,
      1 ≤ cA ∧ 1 ≤ dA ∧ 1 ≤ cRA ∧ 1 ≤ dRA ∧ 1 ≤ cP ∧ 1 ≤ dP ∧ 1 ≤ cRP ∧ 1 ≤ dRP ∧
      ∀ (minCap minCap' rcMid : ℕ → ℕ),
        (∀ κ, minCap' κ ≤ minCap κ) →
        (∀ κ, gluePoly cRA dRA
          (2 * κ + 2 * rcMid κ + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) →
        (∀ κ, gluePoly cRP dRP
          (2 * κ + 2 * minCapChild κ + Nat.card (Finset (Fin n)) + 2) ≤ rcMid κ) →
        ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
          (ConcreteProfile.ofPPTBudget party adv t minCap')
          (compose P X) (compose P F) A (compSim (hybridSim D) A)
          (fun _ r => r)
          (fun κ r =>
            let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
            ε_child κ ⟨gluePoly cP dP (κ + mid + mid + minCapChild κ),
              gluePoly cP dP (κ + mid + mid + minCapChild κ), minCapChild κ, r.auxLen⟩) := by
  obtain ⟨cA, dA, cRA, dRA, hcA, hdA, hcRA, hdRA, habsA⟩ :=
    WithinPPTEnv.absorbAdversary hA hAR
  obtain ⟨cP, dP, cRP, dRP, hcP, hdP, hcRP, hdRP, habsP⟩ :=
    WithinPPTEnv.absorbHybrid (nq := subNetX) hparty hP hPR
  refine ⟨cA, dA, cRA, dRA, cP, dP, cRP, dRP,
    hcA, hdA, hcRA, hdRA, hcP, hdP, hcRP, hdRP, fun minCap minCap' rcMid hmin hcapA hcapP => ?_⟩
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
    ⟨gluePoly cP dP (κ + mid + mid + minCapChild κ),
      gluePoly cP dP (κ + mid + mid + minCapChild κ), minCapChild κ, r.auxLen⟩
  refine concreteOneChildWitness P X F D child A Φ_absorb (fun _ r => r) hsim ?_ ?_
  · intro κ r C Z draw hp
    refine ⟨hpx_asym C Z hp.1, le_rfl, ?_⟩
    have hZ' := habsA C ((hcapA κ).trans hp.2.1) hp.2.2
    exact habsP C (hcapP κ) hZ'
  · intro κ r C Z draw hp _
    exact ⟨ht_asym C Z hp.1, (hmin κ).trans hp.2.1, hp.2.2⟩

/-- Lift any `ConcreteWitness` over `ConcreteProfile.ofPPTBudget` to `ConcreteProfile.ofRuntime`,
mapping `RuntimeBudget` steps through `withinPPTEnv_of_withinRuntime`. -/
theorem ConcreteWitness.of_pptBudget_runtime {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (w : ConcreteWitness (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F A S Φ ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂) X F A S
        (fun _ r => r)
        (fun κ r => ε κ ⟨r.env.steps,
          gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            r.env.steps + 2),
          r.replyCap, r.auxLen⟩) := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, w.eligible, fun κ r C Z draw h => ?_, fun κ r C Z draw h => ?_⟩
  · exact ⟨(w.carry κ _ C Z draw ⟨h.1, h.2.1, hex h.2.2⟩).1, (hmin κ).trans h.2.1, h.2.2⟩
  · exact w.bound κ _ C Z draw ⟨h.1, h.2.1, hex h.2.2⟩

/-- Lift any `ConcreteEmulates` over `ConcreteProfile.ofPPTBudget` to
`ConcreteProfile.ofRuntime`. Because both `ofPPTBudget` and `ofRuntime` bound only `(Z, draw)` and
not the adversary `A`, this applies to fixed/uniformly-bounded-adversary profiles or
`A`-independent statistical bounds (not computational or query-bounded protocols on `Profile.all`,
which require adversary-budgeted `ConcreteProfile.ofFullRuntime` in `RuntimeConcrete.lean` with
`minCap κ` uniformly (independently of `A`) bounding encoded `execMachine` replies at
`WordInterface.exec party control` in both real and ideal executions, covering control replies
alongside party and routed-network replies across all `p`-admitted tests (e.g., control ports
whose encoded replies fit in `minCap κ`, or profiles `p` enforcing a uniform `≤ minCap κ` bound
such as `ExecReplyBoundedOn ... (minCap κ)`; existential per-`(A, C, Z)` `ReplyCap` profiles such
as `Profile.withAdversaryCap` and `Profile.execCut` do not suffice over unbounded-reply control
ports). -/
theorem ConcreteEmulates.of_pptBudget_runtime {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (h : ConcreteEmulates (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F Φ ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ConcreteEmulates (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂) X F
        (fun _ r => r)
        (fun κ r => ε κ ⟨r.env.steps,
          gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            r.env.steps + 2),
          r.replyCap, r.auxLen⟩) := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, fun A hA => ?_⟩
  obtain ⟨S, w⟩ := h A hA
  refine ⟨S, w.eligible, fun κ r C Z draw hr => ?_, fun κ r C Z draw hr => ?_⟩
  · exact ⟨(w.carry κ _ C Z draw ⟨hr.1, hr.2.1, hex hr.2.2⟩).1, (hmin κ).trans hr.2.1, hr.2.2⟩
  · exact w.bound κ _ C Z draw ⟨hr.1, hr.2.1, hex hr.2.2⟩

/-! ### 5. Concrete strict-PPT adversary instantiation and `< 1` sharpness witness -/

section PPTSharpness

open UCSharpnessInternal

private def bitNetStep (_ : Finset (Fin 1)) (q : RoutedNetQ 1 Bool Unit) (_ : Bool) :
    ProbOracleComp (netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (RoutedNetR Bool Unit × Bool) :=
  (fun r => (r, true)) <$> queryNet q

private def twoStateRelayAdv :
    Adversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ C => { State := Bool, init := pure false, handle := bitNetStep C }

private theorem twoStateRelayAdv_isPPT :
    twoStateRelayAdv.IsPPT bitNetPort bitNetPort := by
  let dec : Decoder encBool := Decoder.bool
  refine ⟨PPTCertificate.ofFiniteNetwork false bitNetStep bitNetPort bitNetPort encBool dec 1
    (fun s => by cases s <;> simp [encBool_apply]) fun C q s => ?_⟩
  have hquery := (WordInterface.net bitNetPort).isOraclePPTOn_lowerWith_query
    (input := encUnary) (query := fun _ : ℕ => q) (limit := id)
    (ComputableInPolyTime.const ())
    (ComputableInPolyTime.const ((WordInterface.net bitNetPort).request q))
    ComputableInPolyTime.id'
  have hmap : ComputableInPolyTime
      (fun w : List Bool => (bitNetPort.replyDecoder.decode w, true))
      encBits (encProd bitNetPort.reply encBool) := by
    have _ := bitNetPort.replyDecoder.computableInPolyTime
    polytime
  refine (hquery.map hmap).congr fun limit _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  rw [bitNetStep, queryNet]
  simp only [id_eq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  rw [Functor.map_map, Functor.map_map]
  have hrep : (WordInterface.net bitNetPort).reply q = bitNetPort.reply := rfl
  have hdec : (WordInterface.net bitNetPort).decodeReply q = bitNetPort.replyDecoder.decode := rfl
  simp only [hrep, hdec, bitNetPort.replyDecoder.decode_enc]
  rw [Functor.map_map]
  rfl

private theorem twoStateRelayAdv_ne_dummy :
    twoStateRelayAdv ≠ dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) := by
  intro h
  have hcard : Nat.card (twoStateRelayAdv 0 ∅).State =
      Nat.card ((dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) 0 ∅).State :=
    congrArg (fun f => Nat.card (f 0 ∅).State) h
  simp [twoStateRelayAdv, dummyAdversary, Machine.id] at hcard

private theorem concreteWitness_pptSharpness_dummy (b num : ℕ) (hlt : num < 2 ^ b) :
    let p := ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort
      (Profile.all bitNetPort) (fun _ => 3)
    ConcreteWitness p p silentCoinProto (dyadicCoinProto b num)
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (fun _ r => r)
      (fun _ r => (r.queries : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩, fun _ _ _ _ _ h => h,
    fun κ r C Z draw ⟨_, hcap, haux, Z', hZq, _, hEqZ⟩ => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  exact advantage_exec_silent_dyadic_le b num κ r.queries hlt C z r.replyCap hcap (hZq κ z)
    (hEqZ z (haux z hz))

private theorem twoStateRelayAdv_compSim_isPPT :
    (compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      twoStateRelayAdv).IsPPT bitNetPort bitNetPort :=
  twoStateRelayAdv_isPPT.comp_of_replyBounded_subsingleton
    (Adversary.isPPT_dummyAdversary 1 bitNetPort)
    ⟨fun _ => 3, PolyBounded.const 3, fun _ q _ x _ => length_bitExecReply_le (.inr q) x.1⟩
    fun _ _ => inferInstanceAs (Subsingleton PUnit)

private theorem exists_twoStateRelayAdv_lift_constants :
    ∃ c d cN dN : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ b num : ℕ, num < 2 ^ b →
        let pPPT := ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort
          (Profile.all bitNetPort) (fun _ => 3)
        let pRun := ConcreteProfile.ofRuntime bitPartyPort bitNetPort
          (Profile.all bitNetPort) (fun _ => 3)
        let S := compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
          twoStateRelayAdv
        ConcreteWitness pPPT pPPT silentCoinProto (dyadicCoinProto b num) twoStateRelayAdv S
          (fun _ r => r)
          (fun κ r => (gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
            ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
        ConcreteWitness pRun pRun silentCoinProto (dyadicCoinProto b num) twoStateRelayAdv S
          (fun _ r => r)
          (fun κ r =>
            (gluePoly c d (κ + r.env.steps +
              gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
                r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  obtain ⟨c, d, hc, hd, habs⟩ := WithinPPTEnv.absorbAdversary_of_bound (party := bitPartyPort)
    twoStateRelayAdv_isPPT (fun _ _ => 3) fun _ _ _ q _ x _ => length_bitExecReply_le q x.1
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := bitPartyPort) (control := bitNetPort)
  refine ⟨c, d, cN, dN, hc, hd, hcN, hdN, fun b num hlt => ?_⟩
  intro pPPT pRun S
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    ⟨gluePoly c d (κ + r.queries + r.reqLen + 3),
      gluePoly c d (κ + r.queries + r.reqLen + 3), 3, r.auxLen⟩
  have hW_ppt : ConcreteWitness pPPT pPPT silentCoinProto (dyadicCoinProto b num)
      twoStateRelayAdv S (fun _ r => r)
      (fun κ r => ((Φ_absorb κ r).queries : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) :=
    ConcreteWitness.of_dummy (concreteWitness_pptSharpness_dummy b num hlt)
      Φ_absorb (fun _ r => r) ⟨twoStateRelayAdv_compSim_isPPT, trivial⟩
      (fun _ _ _ _ _ hp => ⟨trivial, le_rfl, habs (rcOut := 3) _ hp.2.1 hp.2.2⟩)
      (fun _ _ _ _ _ hp _ => hp)
  have hW_run : ConcreteWitness pRun pRun silentCoinProto (dyadicCoinProto b num)
      twoStateRelayAdv S (fun _ r => r)
      (fun κ r =>
        (gluePoly c d (κ + r.env.steps +
          gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
            r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) :=
    ⟨⟨twoStateRelayAdv_compSim_isPPT, trivial⟩, fun _ _ _ _ _ h => h, fun κ r C Z draw h =>
      hW_ppt.bound κ ⟨r.env.steps, gluePoly cN dN
        (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel + r.env.steps + 2),
        r.replyCap, r.auxLen⟩ C Z draw ⟨trivial, h.2.1, hex h.2.2⟩⟩
  exact ⟨hW_ppt, hW_run⟩

private theorem isPPTOn_headMaskSampler :
    IsPPTOn encUnary encBits (fun κ => pure (true :: List.replicate κ true)) :=
  ((show ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary by
    realize_ppt).of_enc_eq fun κ => by
      simp only [encUnary_apply, encBits_apply, List.replicate_succ]).isPPTOn

/-- **Parameterized `< 1` concrete PPT-adversary sharpness and non-vacuity witness:**
constructs a concrete non-dummy two-state strict-PPT adversary `A` (`A.IsPPT net net`,
`A ≠ dummyAdversary`), explicit `ConcreteWitness`es on both `ConcreteProfile.ofPPTBudget` and
`ConcreteProfile.ofRuntime`, polynomial schedules with input-reading `(Z, draw)` witnessing exact
distinguishing advantage `(num / 2 ^ b : ℝ≥0) < 1`, refutations of `ConcreteWitness` /
`ConcreteEmulates` below `num / 2 ^ b` on both profiles, and asymptotic
`¬ Witness` / `¬ EmulatesOn`. -/
theorem exists_ppt_concreteWitness_sharpness (b num : ℕ) (hnum : 0 < num) (hlt : num < 2 ^ b) :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (A S : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (c d cN dN : ℕ),
      1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cN ∧ 1 ≤ dN ∧
      A.IsPPT net net ∧
      A ≠ dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) ∧
      let pPPT := ConcreteProfile.ofPPTBudget party net (Profile.all net) (fun _ => 3)
      let pRun := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      ConcreteWitness pPPT pPPT X Y A S (fun _ r => r)
        (fun κ r => (gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
          ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
      ConcreteWitness pRun pRun X Y A S (fun _ r => r)
        (fun κ r =>
          (gluePoly c d (κ + r.env.steps +
            gluePoly cN dN (2 * Nat.card (WordInterface.exec party net).Channel +
              r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
      ∃ (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        (draw : Sampler) (budgetPPT : ℕ → PPTEnvBudget) (budgetRun : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        IsPPTOn encUnary encBits draw ∧
        PPTEnvBudget.IsPolynomial budgetPPT ∧
        (∀ κ, 3 ≤ (budgetPPT κ).replyCap) ∧
        (∀ κ, WithinPPTEnv party net κ (budgetPPT κ) Z draw) ∧
        RuntimeBudget.IsPolynomial budgetRun ∧
        (∀ κ, 3 ≤ (budgetRun κ).replyCap) ∧
        (∀ κ, WithinRuntime party net κ (budgetRun κ) Z draw) ∧
        (∀ S' κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y S' ∅ Z) draw κ) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ S' Φ ε, (∃ κ, ε κ (budgetPPT κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness pPPT pPPT X Y A S' Φ ε) ∧
        (∀ Φ ε, (∃ κ, ε κ (budgetPPT κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteEmulates pPPT pPPT X Y Φ ε) ∧
        (∀ S' Φ ε, (∃ κ, ε κ (budgetRun κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness pRun pRun X Y A S' Φ ε) ∧
        (∀ Φ ε, (∃ κ, ε κ (budgetRun κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteEmulates pRun pRun X Y Φ ε) ∧
        (∀ S', ¬ Witness party net (Profile.all net) (Profile.all net) X Y A S') ∧
        ¬ EmulatesOn party net (Profile.all net) (Profile.all net) X Y := by
  obtain ⟨c, d, cN, dN, hc, hd, hcN, hdN, hLift⟩ := exists_twoStateRelayAdv_lift_constants
  obtain ⟨hW_ppt, hW_run⟩ := hLift b num hlt
  let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
  have hdraw := isPPTOn_headMaskSampler
  obtain ⟨budgetPPT, hpolyPPT, hcapPPT, hwithinPPT⟩ :=
    exists_polyPPTEnvSchedule isPPT_headTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  obtain ⟨budgetRun, hpolyRun, hcapRun, hwithinRun⟩ :=
    exists_polyRuntimeSchedule isPPT_headTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  have hadv : ∀ S' κ, Game.advantage (sampled (exec silentCoinProto twoStateRelayAdv ∅
      headTriggerEnv) draw κ) (sampled (exec (dyadicCoinProto b num) S' ∅ headTriggerEnv)
      draw κ) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun S' κ => by
    simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
      eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt]
  have hlt_one : ((num : ℝ≥0) / (2 : ℝ≥0) ^ b) < 1 :=
    (div_lt_one (pow_pos two_pos b)).mpr (by exact_mod_cast hlt)
  have hpos_adv : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
    div_pos (Nat.cast_pos.mpr hnum) (pow_pos two_pos b)
  have not_cw : ∀ {Res : Type}
      (p : ConcreteProfile 1 Bool Bool Unit Unit
        (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) Res) (r : ℕ → Res),
      (∀ κ, p.tester κ (r κ) twoStateRelayAdv ∅ headTriggerEnv draw) →
      ∀ S' Φ ε, (∃ κ, ε κ (r κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
        ¬ ConcreteWitness p p silentCoinProto (dyadicCoinProto b num) twoStateRelayAdv S' Φ ε :=
    fun _ r hr S' Φ ε ⟨κ, hltε⟩ hw => by
      have hb := hw.bound κ (r κ) ∅ headTriggerEnv draw (hr κ)
      rw [hadv S' κ] at hb
      exact absurd (hb.trans_lt hltε) (lt_irrefl _)
  have hP : ∀ κ, (ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort (Profile.all bitNetPort)
      (fun _ => 3)).tester κ (budgetPPT κ) twoStateRelayAdv ∅ headTriggerEnv draw :=
    fun κ => ⟨trivial, hcapPPT κ, hwithinPPT κ⟩
  have hR : ∀ κ, (ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort)
      (fun _ => 3)).tester κ (budgetRun κ) twoStateRelayAdv ∅ headTriggerEnv draw :=
    fun κ => ⟨trivial, hcapRun κ, hwithinRun κ⟩
  have not_w : ∀ S', ¬ Witness bitPartyPort bitNetPort (Profile.all bitNetPort)
      (Profile.all bitNetPort) silentCoinProto (dyadicCoinProto b num) twoStateRelayAdv S' :=
    fun S' hw => by
      have hneg := hw.close ∅ headTriggerEnv ⟨isPPT_headTriggerEnv, trivial⟩ draw hdraw
      have hEq : (fun κ => Game.advantage
          (sampled (exec silentCoinProto twoStateRelayAdv ∅ headTriggerEnv) draw κ)
          (sampled (exec (dyadicCoinProto b num) S' ∅ headTriggerEnv) draw κ)) =
          fun _ => (num : ℝ≥0) / (2 : ℝ≥0) ^ b := funext (hadv S')
      have hlim := hneg 0
      simp only [hEq, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
      exact hpos_adv.ne' hlim
  exact ⟨silentCoinProto, dyadicCoinProto b num, bitPartyPort, bitNetPort, twoStateRelayAdv,
    compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) twoStateRelayAdv,
    c, d, cN, dN, hc, hd, hcN, hdN, twoStateRelayAdv_isPPT, twoStateRelayAdv_ne_dummy,
    hW_ppt, hW_run, headTriggerEnv, draw, budgetPPT, budgetRun, isPPT_headTriggerEnv, hdraw,
    hpolyPPT, hcapPPT, hwithinPPT, hpolyRun, hcapRun, hwithinRun, hadv, hlt_one,
    not_cw _ budgetPPT hP,
    fun Φ ε hltε hCE => let ⟨S', hw⟩ := hCE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩
      not_cw _ budgetPPT hP S' Φ ε hltε hw,
    not_cw _ budgetRun hR,
    fun Φ ε hltε hCE => let ⟨S', hw⟩ := hCE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩
      not_cw _ budgetRun hR S' Φ ε hltε hw,
    not_w,
    fun hE => let ⟨S', hw⟩ := hE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩; not_w S' hw⟩

/-- Non-trivial `< 1` regime instantiation of `exists_ppt_concreteWitness_sharpness`: exhibits
concrete protocols, a strict-PPT non-dummy adversary `A`, an input-reading `(Z, draw)` pair, and
explicit `PPTEnvBudget` / `RuntimeBudget` witnesses whose concrete `ConcreteWitness` error bounds
on both `ConcreteProfile.ofPPTBudget` and `ConcreteProfile.ofRuntime` are strictly below `1` while
the distinguishing advantage is strictly positive. -/
theorem exists_ppt_concreteWitness_lt_one :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (A S : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (εPPT : ℕ → PPTEnvBudget → ℝ≥0) (εRun : ℕ → RuntimeBudget → ℝ≥0)
      (rPPT : PPTEnvBudget) (rRun : RuntimeBudget)
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (draw : Sampler),
      let pPPT := ConcreteProfile.ofPPTBudget party net (Profile.all net) (fun _ => 3)
      let pRun := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      A.IsPPT net net ∧
      A ≠ dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) ∧
      ConcreteWitness pPPT pPPT X Y A S (fun _ r => r) εPPT ∧
      ConcreteWitness pRun pRun X Y A S (fun _ r => r) εRun ∧
      WithinPPTEnv party net 0 rPPT Z draw ∧ 3 ≤ rPPT.replyCap ∧
      WithinRuntime party net 0 rRun Z draw ∧ 3 ≤ rRun.replyCap ∧
      εPPT 0 rPPT < 1 ∧
      εRun 0 rRun < 1 ∧
      0 < Game.advantage (sampled (exec X A ∅ Z) draw 0)
        (sampled (exec Y S ∅ Z) draw 0) := by
  obtain ⟨c, d, cN, dN, -, -, -, -, hLift⟩ := exists_twoStateRelayAdv_lift_constants
  let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
  have hdraw := isPPTOn_headMaskSampler
  obtain ⟨budgetPPT, -, hcapPPT, hwithinPPT⟩ :=
    exists_polyPPTEnvSchedule isPPT_headTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  obtain ⟨budgetRun, -, hcapRun, hwithinRun⟩ :=
    exists_polyRuntimeSchedule isPPT_headTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  let rP := budgetPPT 0
  let rR := budgetRun 0
  let kPPT := gluePoly c d (0 + rP.queries + rP.reqLen + 3)
  let kRun := gluePoly c d (0 + rR.env.steps +
    gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
      rR.env.steps + 2) + 3)
  let b := max kPPT kRun + 1
  have hlt : 1 < 2 ^ b := by
    have : b ≥ 1 := by omega
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) this
  obtain ⟨hW_ppt, hW_run⟩ := hLift b 1 hlt
  have hkPPT_lt : kPPT < 2 ^ b :=
    (Nat.le_max_left kPPT kRun).trans_lt ((Nat.lt_succ_self _).trans
      (Nat.lt_pow_self (a := 2) (n := b) (by decide)))
  have hkRun_lt : kRun < 2 ^ b :=
    (Nat.le_max_right kPPT kRun).trans_lt ((Nat.lt_succ_self _).trans
      (Nat.lt_pow_self (a := 2) (n := b) (by decide)))
  refine ⟨silentCoinProto, dyadicCoinProto b 1, bitPartyPort, bitNetPort, twoStateRelayAdv,
    compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) twoStateRelayAdv,
    _, _, rP, rR, headTriggerEnv, draw, twoStateRelayAdv_isPPT, twoStateRelayAdv_ne_dummy,
    hW_ppt, hW_run, hwithinPPT 0, hcapPPT 0, hwithinRun 0, hcapRun 0, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos b
    simp only [Nat.cast_one, mul_one_div, div_lt_one hpos]
    exact_mod_cast hkPPT_lt
  · have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos b
    simp only [Nat.cast_one, mul_one_div, div_lt_one hpos]
    exact_mod_cast hkRun_lt
  · simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
      eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt, Nat.cast_one]
    exact div_pos (one_pos : (0 : ℝ≥0) < 1) (pow_pos (two_pos : (0 : ℝ≥0) < 2) b)

end PPTSharpness

end Cslib.Crypto.Protocols.UC.Computational
