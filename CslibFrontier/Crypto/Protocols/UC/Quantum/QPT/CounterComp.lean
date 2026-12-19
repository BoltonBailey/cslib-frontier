/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.CounterCodec
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.PPT.StateScale
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedClock
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentCompGrowth
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# QPT composition with a counter-based callee

The caller's activation may make polynomially many imports in the length of its
private state. Use its own clock to set the degree of the scale. The certificates
for the existing handlers still account for the entire simulation, including
unpacking and repacking the state. No bound on the number of prior activations
is required.

## Main results

* `DepQPTCertificate.compOfCounters` derives a strict QPT certificate for the composition
  from a counter encoding, supported reply bounds and bounded state growth of the callee.
-/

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

open AsymComp CounterCodec
namespace CounterComp

variable (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
  {d : ℕ} (r : Packing n d) (valid : ∀ k C s, r.Valid k C ((b.codec k C).enc s))

private def packed : DepQStateCodec (fun k C => (A k C).comp (B k C)) :=
  fun k C =>
    let c := DepQStateCodec.comp a.codec b.codec k C
    let f := fun s => r.pack k C (c.enc s)
    let g := fun w => c.decode (r.unpack C w)
    have h : Function.LeftInverse g f := fun s =>
      (congrArg c.decode (r.unpack_pack _ _ (valid k C s.2))).trans (c.decode_enc s)
    ⟨⟨f, h.injective⟩, g, h⟩

-- Separate the map law from the concrete dependent product state.
private theorem repack_init {P : Type} {e : P ↪ List Bool} {S : P → Type}
    (c c' : ∀ p, WordCodec (S p)) (start : ∀ p, ProbComp (S p))
    (put : P → List Bool → List Bool)
    (h : IsPPTOn e encBits (fun p => (c p).enc <$> start p))
    (hp : ComputableInPolyTime (fun x : P × List Bool => put x.1 x.2) (encProd e encBits) encBits)
    (he : ∀ p s, (c' p).enc s = put p ((c p).enc s)) :
    IsPPTOn e encBits (fun p => (c' p).enc <$> start p) := by
  refine (h.map_with (right := encBits) (f := put) hp).congr fun p => ?_
  rw [Functor.map_map]
  exact congrArg (fun f => (f <$> start p).eval) (funext fun s => (he p s).symm)

private theorem init :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (packed a b r valid p.secParam p.corrupted).enc <$>
        ((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).init) :=
  repack_init (P := PPTParam n)
    (fun p => DepQStateCodec.comp a.codec b.codec p.secParam p.corrupted)
    (fun p => packed a b r valid p.secParam p.corrupted)
    (fun p => ((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).init)
    (fun p => r.pack p.secParam p.corrupted)
    (WordCodec.init_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
      (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.init b.init)
    r.pack_ppt (fun _ _ => rfl)

private theorem normalize :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      let c := packed a b r valid x.1.secParam x.1.corrupted
      c.enc (c.decode x.2)) (encProd (encPPTParam n) encBits) encBits := by
  have hm := (WordCodec.normalize_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
    (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.normalize b.normalize).comp
    ((ComputableInPolyTime.fst _ _).prod r.unpack_ppt)
  have hp := r.pack_ppt
  dsimp only [Function.comp_def] at hm
  polytime [packed, DepQStateCodec.comp]

private theorem handle (hr : QMachine.IsDepReplyBounded B iI iJ li) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun k C => (A k C).comp (B k C)) iI iE li le
        (fun k => WirePos.interleave (a.own k) (b.own k)) (packed a b r valid)
          x.1 x.2.1 x.2.2) := by
  let input := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hu := r.unpack_ppt
  have hp := r.pack_ppt
  refine (((a.handle_comp b hr).preprocess (input := input)
      (prepare := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (x.1, x.2.1, r.unpack x.1.corrupted x.2.2))
      (by polytime [input, encHandlerCall])).map_with
      (f := fun (x : PPTParam n × (iE.Channel × List Bool) × List Bool)
        (y : List Bool × List Bool) => (y.1, r.pack x.1.secParam x.1.corrupted y.2))
      (by polytime [input, encHandlerCall])).of_eq fun x => by
    simp only [qWordHandleDep, qWordHandle, Functor.map_map]
    rfl

private theorem preserve
    (cap : PPTParam n → ℕ)
    (fits : ∀ p, QMachine.SupportedRepliesFit B iI iJ li p (cap p))
    (g : PPTParam n → ℕ) (hg : ∀ p j, b.growth p (iJ.request p.secParam j) ≤ g p)
    (f : PPTParam n → List Bool → ℕ)
    (calls : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
        (s : (A p.secParam p.corrupted).State),
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (normalizeImports (iJ.atParam p.secParam) (cap p)
            (((A p.secParam p.corrupted).handle (iE.decodeQuery p.secParam req.1 req.2)).run s))
          ((((a.codec p.secParam p.corrupted).enc s).length + 1) ^ d * f p req.2))
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (s : ((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).State)
    (out : List Bool × List Bool)
    (ho : out ∈ OracleComp.support (qWordHandleDep (fun k C => (A k C).comp (B k C)) iI iE li le
      (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (packed a b r valid) p req
        ((packed a b r valid p.secParam p.corrupted).enc s))) :
    out.2.length ≤ ((packed a b r valid p.secParam p.corrupted).enc s).length +
      (8 + 2 * r.width.eval p.secParam) *
        (1 + a.growth (PPTParam.withCap p (cap p)) req.2 + f p req.2 * g p) := by
  obtain ⟨sa, sb, heq, ha, hgrowth⟩ := comp_state_lengths a b (packed a b r valid)
    p req s (cap p)
    (((((a.codec p.secParam p.corrupted).enc s.1).length + 1) ^ d * f p req.2) * g p)
    (fun pos pos' y hy => runFrom_growth b p (cap p) (g p) (fits p) (hg p)
      pos pos' (calls p req s.1) s.2 y hy) out ho
  rw [heq]
  let ca := a.codec p.secParam p.corrupted
  let cb := b.codec p.secParam p.corrupted
  change (r.pack p.secParam p.corrupted (encProd encBits encBits (ca.enc sa, cb.enc sb))).length ≤
    (r.pack p.secParam p.corrupted (encProd encBits encBits (ca.enc s.1, cb.enc s.2))).length + _
  rw [r.length_pack _ _ (valid _ _ sb), r.length_pack _ _ (valid _ _ s.2), ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hb : (cb.enc sb).length ≤ (cb.enc s.2).length +
      (scale d (ca.enc s.1).length (cb.enc s.2).length + 1) ^ d * (f p req.2 * g p) := by
    apply hgrowth.trans
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (left_le_scale ..) 1) d)) _
  rw [Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right (scale_le ha hb) 1

end CounterComp

/-- Compose strict QPT machines when the callee has a counter encoding, a polynomial
reply bound and polynomial state growth per call, uniform over requests. Only supported
replies must fit the cap. The caller's import count may depend on its incoming state. -/
public theorem DepQPTCertificate.compOfCounters
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (hr : QMachine.IsDepReplyBounded B iI iJ li)
    (hstep : b.BoundedGrowth)
    (hc : ∀ C, Fits (fun k => b.codec k C)) :
    QMachine.IsDepQPTFamily (fun k C => (A k C).comp (B k C)) iI iE li le := by
  obtain ⟨d, f, hf, calls⟩ := a.importClock
  obtain ⟨g, hg, step⟩ := hstep
  obtain ⟨r, valid⟩ := Packing.of_fits (c := b.codec) hc d
  obtain ⟨cap, hcap, fits⟩ := hr.exists_computable_cap
  have hprepare : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (PPTParam.withCap x.1 (cap x.1), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
    realize_ppt [PPTParam.withCap]
  have hsize := ((ComputableInPolyTime.unary_eval r.width).comp
    (encIn := encProd (encPPTParam n) encBits)
    (g := fun p : PPTParam n × List Bool => p.1.secParam) (by fun_prop)).polyBounded
  refine ⟨{
    codec := CounterComp.packed a b r valid
    own := fun k => WirePos.interleave (a.own k) (b.own k)
    init := CounterComp.init a b r valid
    handle := CounterComp.handle a b r valid hr
    normalize := CounterComp.normalize a b r valid
    lendCard := a.lendCard
    growth := fun p w => (8 + 2 * r.width.eval p.secParam) *
        (1 + a.growth (PPTParam.withCap p (cap p)) w +
          f (PPTParam.withCap p (cap p)) w * g p)
    growth_poly := by
      growth_poly [hsize, a.growth_poly.comp hprepare.polyBounded_length,
        hf.comp hprepare.polyBounded_length,
        hg.comp (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length]
    preserve := CounterComp.preserve a b r valid cap fits g step
      (fun p => f (PPTParam.withCap p (cap p))) (fun p => calls (PPTParam.withCap p (cap p)))
    elementary := comp_elementary a b }⟩

end
end Cslib.Crypto.Protocols.UC.Quantum
