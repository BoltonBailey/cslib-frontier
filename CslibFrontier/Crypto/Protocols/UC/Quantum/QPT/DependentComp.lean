/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CompLink
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompGrowth
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Strict QPT composition for families with dependent ports

`QMachine.IsDepReplyBounded.of_length` supplies the supported reply bound when
the export interface has polynomial reply width at each security parameter.

`DepQPTCertificate.compOfImportedBound` certifies actual composition when
the callee has a polynomial bound on its supported reply lengths and additive growth
per request, and the caller has a polynomial imported-call budget per activation.
`DepQPTCertificate.compOfBoundedState` instead uses `DepQPTCertificate.StateThreshold`
with a polynomial bound on the size above which supported transitions cannot increase
the encoded state length.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

/-- The per-call growth allowance has a common polynomial bound across all typed requests. -/
abbrev DepQPTCertificate.BoundedGrowth (b : DepQPTCertificate B iI iJ li lj) : Prop :=
  ∃ g : PPTParam n → ℕ,
    PolyBounded (fun p => (encPPTParam n p).length) g ∧
    ∀ p j, b.growth p (iJ.request p.secParam j) ≤ g p

namespace AsymComp

/-- Linking two machines preserves the elementary gate restriction. -/
theorem comp_elementary (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (κ : ℕ) (C : Finset (Fin n)) (q : ιE κ) (s : ((A κ C).comp (B κ C)).State) :
    OracleComp.QueriesSatisfy IsElementaryReq ((((A κ C).comp (B κ C)).handle q).run s) := by
  rw [QMachine.comp_handle_run]
  apply queriesSatisfy_simulate_wireMap
  rw [OracleComp.queriesSatisfy_map_iff]
  exact queriesSatisfy_host_runFrom _ _ _ (queriesSatisfy_simulate_wireMap _ _
    (a.elementary κ C q s.1)) (b.elementary κ C) s.2

/-- On one activation, every supported result of the linked interpreter comes from
a supported caller result at the middle reply cap. The callee state grows by at most
`growth` bits. The bound is local to the initial states and the request. -/
abbrev CalleeGrowth (b : DepQPTCertificate B iI iJ li lj)
    (p : PPTParam n) (q : ιE p.secParam) (sA : (A p.secParam p.corrupted).State)
    (sB : (B p.secParam p.corrupted).State)
    (cap growth : ℕ) : Prop :=
  ∀ (pos : WirePos (OA p.secParam ⊕ LE p.secParam q))
    (pos' : WirePos ((OA p.secParam ⊕ LE p.secParam q) ⊕ OB p.secParam))
    (out : (E p.secParam q × (A p.secParam p.corrupted).State) ×
      (B p.secParam p.corrupted).State),
    out ∈ OracleComp.support (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((B p.secParam p.corrupted).host (OA p.secParam ⊕ LE p.secParam q)).runFrom
        (((A p.secParam p.corrupted).handle q).run sA) sB)) →
      out.1 ∈ OracleComp.support (qLowerWith (iJ.atParam p.secParam) (lj p.secParam) pos
        cap (((A p.secParam p.corrupted).handle q).run sA)) ∧
      ((b.codec p.secParam p.corrupted).enc out.2).length ≤
        ((b.codec p.secParam p.corrupted).enc sB).length + growth

/-- One activation of a composed machine respects separate state growth bounds for
the two components. The callee growth may depend on the incoming caller state.
The joint state codec is arbitrary, so the same support argument applies to a pair
of state words and to a packed representation. -/
theorem comp_state_lengths (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (codec : DepQStateCodec (fun κ C => (A κ C).comp (B κ C)))
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (s : ((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).State)
    (cap growth : ℕ)
    (linked : CalleeGrowth (A := A) b p (iE.decodeQuery p.secParam req.1 req.2)
      s.1 s.2 cap growth)
    (out : List Bool × List Bool)
    (ho : out ∈ OracleComp.support (qWordHandleDep (fun κ C => (A κ C).comp (B κ C))
      iI iE li le (fun κ => WirePos.interleave (a.own κ) (b.own κ)) codec p req
        ((codec p.secParam p.corrupted).enc s))) :
    ∃ sa sb, out.2 = (codec p.secParam p.corrupted).enc (sa, sb) ∧
      ((a.codec p.secParam p.corrupted).enc sa).length ≤
        ((a.codec p.secParam p.corrupted).enc s.1).length +
          a.growth (p.withCap cap) req.2 ∧
      ((b.codec p.secParam p.corrupted).enc sb).length ≤
        ((b.codec p.secParam p.corrupted).enc s.2).length + growth := by
  rw [qWordHandleDep, qWordHandle, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  let q := iE.decodeQuery p.secParam req.1 req.2
  let pa := WirePos.frame (a.own p.secParam) (ce p.secParam q) (le p.secParam q)
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap] at hv
  simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, qpt_simps,
    OracleComp.mem_supportWith_map_iff] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  have hc := linked pa _ y hy
  have ha := a.preserve (p.withCap cap) req s.1
    (iE.reply p.secParam q y.1.1, (a.codec p.secParam p.corrupted).enc y.1.2)
    (by
      rw [qWordHandleDep, qWordHandle, WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨y.1, hc.1, rfl⟩)
  exact ⟨y.1.2, y.2, rfl, ha, hc.2⟩

private theorem polyBounded_eval (budget : Polynomial ℕ) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => budget.eval p.secParam) :=
  PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval budget)
    (by growth_poly)

/-- A uniform polynomial bounds the callee growth for every middle request within the width. -/
theorem bounded_request_growth (b : DepQPTCertificate B iI iJ li lj)
    (width : Polynomial ℕ) (fits : ∀ κ j, (iJ.request κ j).length ≤ width.eval κ) :
    b.BoundedGrowth := by
  obtain ⟨K, d, h⟩ := b.growth_poly.exists_le
  have hwidth := polyBounded_eval (n := n) width
  refine ⟨fun p => K * (2 * (encPPTParam n p).length + width.eval p.secParam + 2) ^ d,
    by growth_poly [hwidth], fun p j => (h (p, iJ.request p.secParam j)).trans ?_⟩
  have hw := fits p.secParam j
  exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by enc_len) d)

private def compWithGrowth (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li)
    (g : PPTParam n → ℕ) (hg : PolyBounded (fun p => (encPPTParam n p).length) g)
    (linked : ∀ (p : PPTParam n) q sA sB cap,
      QMachine.SupportedRepliesFit B iI iJ li p cap →
      CalleeGrowth (A := A) b p q sA sB cap (g p)) :
    DepQPTCertificate (fun κ C => (A κ C).comp (B κ C)) iI iE li le :=
  let cap := hreply.exists_computable_cap.choose
  { codec := DepQStateCodec.comp a.codec b.codec
    own := fun κ => WirePos.interleave (a.own κ) (b.own κ)
    init := WordCodec.init_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
      (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.init b.init
    handle := a.handle_comp b hreply
    normalize := WordCodec.normalize_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
      (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.normalize b.normalize
    lendCard := a.lendCard
    growth p w := 2 * a.growth (p.withCap (cap p)) w + g p
    growth_poly := by
      have hcap := hreply.exists_computable_cap.choose_spec.1
      have hprepare : ComputableInPolyTime
          (fun x : PPTParam n × List Bool => (x.1.withCap (cap x.1), x.2))
          (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
        realize_ppt [PPTParam.withCap]
      growth_poly [a.growth_poly.comp hprepare.polyBounded_length,
        hg.comp (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length]
    preserve p req s out ho := by
      obtain ⟨sa, sb, heq, ha, hb⟩ := comp_state_lengths a b
        (DepQStateCodec.comp a.codec b.codec) p req s (cap p) (g p)
        (linked p _ _ _ _ (hreply.exists_computable_cap.choose_spec.2 p)) out ho
      rw [heq]
      change (encProd (a.codec p.secParam p.corrupted).enc (b.codec p.secParam p.corrupted).enc
        (sa, sb)).length ≤
        (encProd (a.codec p.secParam p.corrupted).enc
          (b.codec p.secParam p.corrupted).enc s).length + _
      enc_len
    elementary := comp_elementary a b }

end AsymComp

open AsymComp

/-- A polynomial bound on every typed reply suffices for every machine on that
interface, independently of the imported replies, request, state and wire placement. -/
theorem QMachine.IsDepReplyBounded.of_length (width : Polynomial ℕ)
    (fits : ∀ k j r, (iJ.reply k j r).length ≤ width.eval k) :
    QMachine.IsDepReplyBounded B iI iJ li :=
  ⟨fun p => width.eval p.secParam, polyBounded_eval width,
    fun p j _ _ out _ => fits p.secParam j out.1⟩

/-- One strict-QPT certificate for actual composition at every security parameter.
The middle reply bound is used to run the caller with a public prefix limit.
The call budget and the callee's per-request growth bound control additive state growth. -/
def DepQPTCertificate.compOfImportedBound
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li) (growth : b.BoundedGrowth)
    (budget : Polynomial ℕ)
    (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    DepQPTCertificate (fun κ C => (A κ C).comp (B κ C)) iI iE li le :=
  compWithGrowth a b hreply (fun p => budget.eval p.secParam * growth.choose p)
    (by growth_poly [growth.choose_spec.1, polyBounded_eval (n := n) budget])
    (fun p q sa sb cap fits pos pos' out h =>
      runFrom_growth b p cap (growth.choose p) fits (growth.choose_spec.2 p) pos pos'
        (Extraction.isCostBounded_liftReply (normalizeImportedReply (iJ.atParam p.secParam) cap)
          (fun _ => 1) (hA _ _ q sa)) sb out h)

/-- The composition certificate keeps the product codec independently of the
chosen cost and growth witnesses. -/
theorem DepQPTCertificate.compOfImportedBound_codec
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li) (growth : b.BoundedGrowth)
    (budget : Polynomial ℕ)
    (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    (a.compOfImportedBound b hreply growth budget hA).codec =
      DepQStateCodec.comp a.codec b.codec := by
  rfl

/-- A request-independent bound on the caller's growth propagates through composition. -/
theorem DepQPTCertificate.BoundedGrowth.compOfImportedBound
    {a : DepQPTCertificate A iJ iE lj le} {b : DepQPTCertificate B iI iJ li lj}
    (ha : a.BoundedGrowth) (hreply : QMachine.IsDepReplyBounded B iI iJ li)
    (growth : b.BoundedGrowth) (budget : Polynomial ℕ)
    (hA : ∀ κ C, ImportedBound (A κ C) (budget.eval κ)) :
    (a.compOfImportedBound b hreply growth budget hA).BoundedGrowth := by
  obtain ⟨g, hg, hfit⟩ := ha
  let cap := hreply.exists_computable_cap.choose
  let rebase := fun p : PPTParam n => p.withCap (cap p)
  have hcap := hreply.exists_computable_cap.choose_spec.1
  have hp : ComputableInPolyTime rebase (encPPTParam n) (encPPTParam n) := by
    realize_ppt [rebase, PPTParam.withCap]
  refine ⟨fun p => 2 * g (rebase p) + budget.eval p.secParam * growth.choose p,
    by growth_poly [hg.comp hp.polyBounded_length, polyBounded_eval (n := n) budget,
      growth.choose_spec.1],
    fun p j => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hfit (rebase p) j)) _⟩

/-- On every supported activation the next state's encoded length is bounded by
the larger of the previous length and `size`. This permits arbitrarily long starting
states. Polynomial boundedness of `size` is a separate hypothesis. -/
abbrev DepQPTCertificate.StateThreshold (b : DepQPTCertificate B iI iJ li lj)
    (size : PPTParam n → ℕ) : Prop :=
  ∀ (p : PPTParam n) j (pos : WirePos (OB p.secParam ⊕ LJ p.secParam j)) s
    (out : J p.secParam j × (B p.secParam p.corrupted).State),
    out ∈ OracleComp.support
      (qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound
        (((B p.secParam p.corrupted).handle j).run s)) →
    ((b.codec p.secParam p.corrupted).enc out.2).length ≤
      max (size p) ((b.codec p.secParam p.corrupted).enc s).length

/-- If each supported transition preserves a polynomial size threshold, there is no need
for a separate bound on imported calls. Even a large initial state is allowed, as long as
a transition cannot exceed both its input size and the threshold. -/
def DepQPTCertificate.compOfBoundedState (a : DepQPTCertificate A iJ iE lj le)
    (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li)
    (size : PPTParam n → ℕ) (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bounded : b.StateThreshold size) :
    DepQPTCertificate (fun κ C => (A κ C).comp (B κ C)) iI iE li le :=
  compWithGrowth a b hreply size hsize (fun p q sa sb cap fits pos pos' out h => by
    obtain ⟨hs, hsize'⟩ := runFrom_nonincreasing (B := B) (li := li) (lj := lj)
      (iI := iI) (iJ := iJ) p cap fits
      (fun s => max (size p) ((b.codec p.secParam p.corrupted).enc s).length)
      (fun j place s y hy => max_le (le_max_left _ _) (bounded p j place s y hy))
      pos pos' (((A p.secParam p.corrupted).handle q).run sa) sb out h
    exact ⟨hs, (le_max_right _ _).trans (hsize'.trans
      (max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)))⟩)

end
end Cslib.Crypto.Protocols.UC.Quantum
