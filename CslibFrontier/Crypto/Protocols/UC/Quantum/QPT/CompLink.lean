/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentWord
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering a composed activation with dependent ports

The joint execution law for a linked interpreter transfers its strict time
bound to the native composed activation. The caller runs with a cap on middle
replies. The callee retains the external cap. A final remapping places the
lent wires before the two private registers.

## Main definitions

* `DepQStateCodec.comp` encodes the states of both machines in a single word.

## Main results

* `DepQPTCertificate.handle_comp` certifies the lowered composed activation. The bound
  concerns replies in the support of the lowered callee, which may use an infinite reply type.

A full certificate also needs initialization, normalization, lending lengths, elementary
gates and an additive bound on persistent state growth. See `Quantum.QPT.DependentComp`.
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

open WordCodec
open PPTParam (withCap)

/-- Delimit the caller's state word and append the callee's state word. -/
abbrev DepQStateCodec.comp (ca : DepQStateCodec A) (cb : DepQStateCodec B) :
    DepQStateCodec (fun κ C => (A κ C).comp (B κ C)) :=
  fun κ C => (ca κ C).prod (cb κ C)

/-- Decode and normalize the inner component before running the outer handler. -/
private def start (cb : DepQStateCodec B) (x : Call n iE.Channel) : List Bool :=
  let p := x.param
  let codec := cb p.secParam p.corrupted
  codec.enc (codec.decode (dropDelimited x.stateWord))

private theorem start_ppt (b : DepQPTCertificate B iI iJ li lj) :
    ComputableInPolyTime (start (iE := iE) b.codec) (callEnc (ch := iE.Channel) n) encBits := by
  have _ := b.normalize
  realize_ppt [start]

/-- Interpret the outer word handler with the inner word handler. -/
private def stage (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : PPTParam n → ℕ) (x : Call n iE.Channel) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) ((List Bool × List Bool) × List Bool) :=
  let p := x.param
  (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p))
    (qWordHandleDep A iJ iE lj le a.own a.codec (withCap p (cap p))
      (x.request.channel, x.request.payload)
      (undelimit x.stateWord))).run (start (iE := iE) b.codec x)

/-- The word interpreter for the composed activation is strict oracle PPT. -/
private theorem stage_ppt
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : PPTParam n → ℕ) (hcap : ComputableInPolyTime cap (encPPTParam n) encUnary) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd (encProd encBits encBits) encBits)
      (stage a b cap) := by
  let enc := callEnc (ch := iE.Channel) n
  have hd := callDecoder.computableInPolyTime
  have hg : ComputableInPolyTime
      (fun x : Call n iE.Channel × List Bool => (x.1.param, (callDecoder.decode x.2).1))
      (encProd enc encBits) (encProd (encPPTParam n) encBits) := by realize_ppt [enc]
  unfold stage
  exact IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (program := fun (p, req, sw) => qWordHandleDep A iJ iE lj le a.own a.codec p req sw)
    (prepare := fun x : Call n iE.Channel =>
      (withCap x.param (cap x.param), (x.request.channel, x.request.payload),
        undelimit x.stateWord))
    (initial := start (iE := iE) b.codec)
    (operationEncoding := encFinite (DeviceOperation ⊕ iJ.Channel))
    (stateEncoding := encBits) a.handle (by realize_ppt [withCap, enc, encHandlerCall])
    (handler := fun x : Call n iE.Channel =>
      qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec x.param)
    (isOraclePPTOn_qLinkHandleDep_take_one b (input := enc) (param := Call.param)
      (by realize_ppt [enc]))
    (start_ppt (iE := iE) b)
    (fun x state => state ∈ Set.range (b.codec x.param.secParam x.param.corrupted).enc)
    (fun _ => ⟨_, rfl⟩)
    (growth := fun x w => b.growth x.param (callDecoder.decode w).1)
    (b.growth_poly.comp hg.polyBounded_length)
    (fun x => b.preserve_qLinkHandle x.param)

/-- Move an interleaving of the whole caller frame and the callee register
to the export frame of the composition, whose lent wires are first. -/
@[local grind =]
private def shift (L p : ℕ) : ℕ :=
  if p % 2 = 0 then outerShift L (p / 2) else L + p

private def moveWires (a b l : Type) : (a ⊕ l) ⊕ b ↪ (a ⊕ b) ⊕ l :=
  (Function.Embedding.sumMap (resolve (Function.Embedding.refl l))
    (Function.Embedding.refl b)).trans
    (((Equiv.sumAssoc l a b).trans (Equiv.sumComm _ _)).toEmbedding)

private theorem shift_frame {a b l : Type} (aPos : WirePos a) (bPos : WirePos b)
    {L : ℕ} (lend : l ≃ Fin L) (v : (a ⊕ l) ⊕ b) :
    WirePos.frame (WirePos.interleave aPos bPos) L lend (moveWires a b l v) =
      shift L (WirePos.interleave (WirePos.frame aPos L lend) bPos v) := by
  rcases v with x | y
  · have hm : moveWires a b l (.inl x) = compWires x := by
      rcases x with x | x <;> rfl
    grind
  · have hm : moveWires a b l (.inr y) = .inl (.inr y) := rfl
    grind

/-- The named activation inputs expose both the request and its lent-wire count. -/
private theorem handle_comp_call
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd encBits encBits)
      (fun x : Call n iE.Channel =>
        qWordHandleDep (fun κ C => (A κ C).comp (B κ C)) iI iE li le
          (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (DepQStateCodec.comp a.codec b.codec)
          x.param (x.request.channel, x.request.payload) x.stateWord) := by
  obtain ⟨cap, hcap, fits⟩ := hreply.exists_computable_cap
  let φ (x : Call n iE.Channel) :=
    shift (ce x.param.secParam
      (iE.decodeQuery x.param.secParam x.request.channel x.request.payload))
  have hφ : ComputableInPolyTime (fun x : Call n iE.Channel × ℕ => φ x.1 x.2)
      (encProd (callEnc (ch := iE.Channel) n) encUnary) encUnary := by
    have _ := a.lendCard
    realize_ppt [φ, shift, outerShift]
  refine (IsOraclePPTOn.simulate_remapQuery ((stage_ppt a b cap hcap).map finish_poly) hφ).congr
    fun x State oracle s => ?_
  let p := x.param
  let q := iE.decodeQuery p.secParam x.request.channel x.request.payload
  let sA := (a.codec p.secParam p.corrupted).decode (undelimit x.stateWord)
  let sB := (b.codec p.secParam p.corrupted).decode (dropDelimited x.stateWord)
  let posA := WirePos.frame (a.own p.secParam) (ce p.secParam q) (le p.secParam q)
  let posB := b.own p.secParam
  let pos := WirePos.interleave posA posB
  let pos' := WirePos.frame (WirePos.interleave (a.own p.secParam) posB)
    (ce p.secParam q) (le p.secParam q)
  let prog := ((A p.secParam p.corrupted).handle q).run sA
  let linked := ((B p.secParam p.corrupted).host (OA p.secParam ⊕ LE p.secParam q)).runFrom prog sB
  let target := fun r => ProbOracleComp.runWith oracle (remapQuery (φ x) r)
  have hstage : ProbOracleComp.runWith target (stage a b cap x) s =
      ProbOracleComp.runWith target
        ((fun ((r, sa), sb) => ((iE.reply p.secParam q r, (a.codec p.secParam p.corrupted).enc sa),
          (b.codec p.secParam p.corrupted).enc sb)) <$>
          qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound linked) s := by
    unfold stage
    simp only [qWordHandleDep, qWordHandle, OracleComp.run_interpret_map,
      ProbOracleComp.runWith_map]
    have h := runWith_qLinkHandleWith_of_repliesFit (List.take 1) (by simp) (fun _ => B p.secParam)
      (iI.atParam p.secParam) (iJ.atParam p.secParam)
      (fun _ => li p.secParam) (fun _ => lj p.secParam) (fun _ => b.own p.secParam)
      (fun _ => b.codec p.secParam) p (cap p) posA prog target sB s
      (QRepliesFitOn.of_global (B p.secParam p.corrupted) (iI.atParam p.secParam)
        (iJ.atParam p.secParam) (li p.secParam) pos p.replyBound (cap p) target
        (fun j _ st z hz => fits p j _ st z hz) prog sB s)
    exact (congrArg (PMF.map (Prod.map (Prod.map (fun y =>
      (iE.reply p.secParam q y.1, (a.codec p.secParam p.corrupted).enc y.2)) id) id))
        h).trans (PMF.map_comp ..)
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map, hstage,
    ← ProbOracleComp.runWith_map, ← ProbOracleComp.runWith_simulate, Functor.map_map,
    ProbOracleComp.simulate_map, simulate_remapQuery_qLowerWith (iI.atParam p.secParam)
      (li p.secParam) pos ((moveWires (OA p.secParam) (OB p.secParam)
        (LE p.secParam q)).trans pos') (φ x) (shift_frame _ _ _)]
  unfold qWordHandleDep qWordHandle
  change _ = ProbOracleComp.runWith oracle ((fun y => (iE.reply p.secParam q y.1,
      (DepQStateCodec.comp a.codec b.codec p.secParam p.corrupted).enc y.2)) <$>
    qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).handle q |>.run (sA, sB))) s
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap, ProbOracleComp.simulate_map,
    simulate_wireMap_wireMap, qLowerWith_map, qLowerWith_simulate_wireMap, Functor.map_map]
  rfl

/-- The lowered composed activation is strict oracle PPT if the callee's supported replies
have polynomial length in the encoded parameters. The callee keeps the external reply limit
while the caller uses a computable upper bound on those replies. -/
theorem DepQPTCertificate.handle_comp
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (hreply : QMachine.IsDepReplyBounded B iI iJ li) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun κ C => (A κ C).comp (B κ C)) iI iE li le
        (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (DepQStateCodec.comp a.codec b.codec)
        x.1 x.2.1 x.2.2) :=
  (handle_comp_call a b hreply).preprocess (callEnc_of_handler n)

end
end Cslib.Crypto.Protocols.UC.Quantum
