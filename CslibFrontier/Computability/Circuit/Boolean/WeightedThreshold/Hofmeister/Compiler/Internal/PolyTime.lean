/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.Defs
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Native `MultiTapeTM` polynomial-time certificate for `compileIntThrCode`

Proves `computableInPolyTime_compileIntThrCode`, certifying that `compileIntThrCode d` runs in
native `Turing.MultiTapeTM` polynomial time on binary-encoded `IntThreshold` circuit codes.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Private encoding contexts for compiler stages -/

private enc_structure encHofLayerState : HofLayerState where
  accGates : (encList (Circuit.encGate encThresholdOp)),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary))

private structure HofEmitGateCtx where
  ℓ : ℕ
  tPrev : ℕ
  errMargin : ℕ
  depthTab : List ℕ
  exactTab : List (ℕ × ℕ)
  bundleTab : List (ℕ × ℕ)
  ws : List ℕ
  weights : List ℤ
  θ : ℤ

private enc_structure encHofEmitGateCtx : HofEmitGateCtx where
  ℓ : encUnary, tPrev : encUnary, errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  ws : (encList encNat), weights : (encList encIntUnary), θ : encIntBin

private structure HofBundleCtx where
  ℓ : ℕ
  B : ℕ
  tCur : ℕ
  tPrev : ℕ
  errMargin : ℕ
  depthTab : List ℕ
  exactTab : List (ℕ × ℕ)
  bundleTab : List (ℕ × ℕ)
  gate : IntThreshold.Op × List ℕ

private enc_structure encHofBundleCtx : HofBundleCtx where
  ℓ : encUnary, B : encUnary, tCur : encUnary, tPrev : encUnary, errMargin : encUnary,
  depthTab : (encList encUnary),
  exactTab : (encList (encProd encNat encNat)),
  bundleTab : (encList (encProd encNat encUnary)),
  gate : (Circuit.encGate encIntThresholdOp)

private structure HofLayerCtx where
  n : ℕ
  B : ℕ
  E : ℕ
  ℓ : ℕ
  tCur : ℕ
  tPrev : ℕ
  errMargin : ℕ
  gates : List (IntThreshold.Op × List ℕ)
  depthTab : List ℕ
  state : HofLayerState

private enc_structure encHofLayerCtx : HofLayerCtx where
  n : encUnary, B : encUnary, E : encUnary, ℓ : encUnary,
  tCur : encUnary, tPrev : encUnary, errMargin : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary), state : encHofLayerState

private structure HofLayersIn where
  n : ℕ
  K : ℕ
  B : ℕ
  E : ℕ
  gates : List (IntThreshold.Op × List ℕ)
  depthTab : List ℕ

private enc_structure encHofLayersIn : HofLayersIn where
  n : encUnary, K : encUnary, B : encUnary, E : encUnary,
  gates : (encList (Circuit.encGate encIntThresholdOp)),
  depthTab : (encList encUnary)

/-! ### 2. Primitive parameter, prefix-sum, and lane certificates -/

section PolyHelpers

variable {α : Type} {enc : α ↪ List Bool}

private theorem cpt_intThresholdOp_weightsBias :
    ComputableInPolyTime (fun op : IntThreshold.Op => (List.ofFn op.weight, op.bias))
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
  (id' (encIn := encIntThresholdOp)).of_enc_eq fun op => (encIntThresholdOp_apply op).symm

@[local fun_prop]
private theorem cpt_intThresholdOp_arity :
    ComputableInPolyTime IntThreshold.Op.arity encIntThresholdOp encUnary :=
  ((length (enc := encIntBin)).comp cpt_intThresholdOp_weightsBias.fst').of_enc_eq fun op => by
    simp only [Function.comp_apply, List.length_ofFn]

@[local fun_prop]
private theorem cpt_mkThresholdOp {m j : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => Threshold.Op.threshold (m a) (j a)) enc encThresholdOp :=
  ((optionSome (encProd encUnary encNat)).comp (hm.prod hj)).of_enc_eq fun a =>
    encThresholdOp_threshold (m a) (j a)

@[local fun_prop]
private theorem cpt_mkThresholdOp_unary {m j : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => Threshold.Op.threshold (m a) (j a)) enc encThresholdOp :=
  cpt_mkThresholdOp hm (unary_to_binary.comp hj)

@[local fun_prop]
private theorem cpt_unary_sq {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => (f a) ^ 2) enc encUnary :=
  (unary_mul' hf hf).of_enc_eq fun a => congrArg encUnary (sq (f a))

@[local fun_prop]
private theorem cpt_unary_foldl_max_zero :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encUnary) encUnary :=
  unary_foldl_max 0

private theorem cpt_foldl_max_map {β : Type} {encB : β ↪ List Bool}
    {gs : α → List β} {f : α → β → ℕ}
    (hgs : ComputableInPolyTime gs enc (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2) (encProd enc encB) encUnary) :
    ComputableInPolyTime (fun a => (gs a).foldl (fun acc g => max acc (f a g)) 0) enc encUnary :=
  (show ComputableInPolyTime (fun a => ((gs a).map (f a)).foldl max 0) enc encUnary by
      polytime).of_enc_eq fun a => congrArg encUnary (List.foldl_map ..).symm

@[local fun_prop]
private theorem cpt_intThresholdBitWidth :
    ComputableInPolyTime intThresholdBitWidth encIntThresholdOp encUnary := by
  have h : ComputableInPolyTime (fun p : List ℤ × ℤ =>
      max p.2.natAbs.size ((p.1.map fun w => w.natAbs.size).foldl max 0))
      (encProd (encList encIntBin) encIntBin) encUnary := by polytime
  exact (h.comp cpt_intThresholdOp_weightsBias).of_enc_eq fun op => congrArg encUnary (by
    unfold intThresholdBitWidth
    simp only [Function.comp_apply, List.map_ofFn]
    rfl)

@[local fun_prop]
private theorem cpt_hofRawMaxBitWidth :
    ComputableInPolyTime hofRawMaxBitWidth (encList (Circuit.encGate encIntThresholdOp)) encUnary :=
  cpt_foldl_max_map id' (by polytime)

@[local fun_prop]
private theorem cpt_hofRawMaxFanIn :
    ComputableInPolyTime hofRawMaxFanIn (encList (Circuit.encGate encIntThresholdOp)) encUnary :=
  cpt_foldl_max_map id' (by polytime)

@[local fun_prop]
private theorem cpt_hofShiftCount {k B : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun a => hofShiftCount (k a) (B a)) enc encUnary := by
  polytime [hofShiftCount]

@[local fun_prop]
private theorem cpt_hofPrimeFloor : ComputableInPolyTime hofPrimeFloor encUnary encUnary := by
  unfold hofPrimeFloor
  polytime

@[local fun_prop]
private theorem cpt_hofChebyshevBound :
    ComputableInPolyTime Nat.chebyshevPrimeBound encUnary encUnary := by
  unfold Nat.chebyshevPrimeBound
  polytime

@[local fun_prop]
private theorem cpt_hofRawMaxCollision {B : α → ℕ} {gs : α → List (IntThreshold.Op × List ℕ)}
    (hB : ComputableInPolyTime B enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList (Circuit.encGate encIntThresholdOp))) :
    ComputableInPolyTime (fun a => hofRawMaxCollision (B a) (gs a)) enc encUnary :=
  cpt_foldl_max_map hgs (by polytime [hofCollisionBound, hofLogBound])

@[local fun_prop]
private theorem cpt_hofPrimePool {k t : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => hofPrimePool (k a) (t a)) enc (encList encUnary) :=
  listTakeWithInput
    (filterWithInput (test := fun a p => decide (hofPrimeFloor (k a) < p) && decide p.Prime)
      (by polytime)
      (bool_and' (unary_lt' (by polytime) (by polytime)) (unary_decide_prime.comp (.snd _ _)))) ht

@[local fun_prop]
private theorem cpt_hofLayerPrecision (r : ℕ) {K E : α → ℕ}
    (hK : ComputableInPolyTime K enc encUnary) (hE : ComputableInPolyTime E enc encUnary) :
    ComputableInPolyTime (fun a => hofLayerPrecision (K a) (E a) r) enc encUnary := by
  induction r with
  | zero => polytime [hofLayerPrecision]
  | succ r ih => polytime [hofLayerPrecision]

@[local fun_prop]
private theorem cpt_hofPrefixSums {start : α → ℕ} {ls : α → List ℕ}
    (hs : ComputableInPolyTime start enc encUnary)
    (hls : ComputableInPolyTime ls enc (encList encUnary)) :
    ComputableInPolyTime (fun a => hofPrefixSums (start a) (ls a)) enc (encList encUnary) :=
  (show ComputableInPolyTime
      (fun a => (List.range (ls a).length).map fun i => start a + ((ls a).take i).sum)
      enc (encList encUnary) by polytime).of_enc_eq fun a =>
    congrArg (encList encUnary) (hofPrefixSums_eq_map_range (start a) (ls a))

@[local fun_prop]
private theorem cpt_hofTrunc2 {z : α → ℤ} {j : α → ℕ}
    (hz : ComputableInPolyTime z enc encIntBin) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => hofTrunc2 (z a) (j a)) enc encIntBin :=
  (intBin_signMagnitude'
    (by polytime : ComputableInPolyTime (fun a => decide (z a < 0)) enc encBool)
    (binary_shiftRight' (intBin_natAbs.comp hz) (unary_to_binary.comp hj))).of_enc_eq fun a =>
    congrArg encIntBin (by
      unfold hofTrunc2
      simp only [Nat.shiftRight_eq_div_pow]
      by_cases h : 0 ≤ z a <;> simp [h, show z a < 0 ↔ ¬ 0 ≤ z a by omega])

@[local fun_prop]
private theorem cpt_hofPosLane {b : α → ℕ × ℕ}
    (hb : ComputableInPolyTime b enc (encProd encNat encUnary)) :
    ComputableInPolyTime (fun a => hofPosLane (b a).1 (b a).2) enc (encList encNat) :=
  (mapWithInput (f := fun (p : ℕ × ℕ) (idx : ℕ) => p.1 + 2 * idx)
    (show ComputableInPolyTime (fun p : ℕ × ℕ => List.range (2 * p.2))
      (encProd encNat encUnary) (encList encUnary) by polytime)
    (binary_add' (fst _ _ |>.fst')
      (unary_to_binary.comp (show ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2)
        (encProd (encProd encNat encUnary) encUnary) encUnary by polytime)))).comp hb

@[local fun_prop]
private theorem cpt_hofNegLane {b : α → ℕ × ℕ}
    (hb : ComputableInPolyTime b enc (encProd encNat encUnary)) :
    ComputableInPolyTime (fun a => hofNegLane (b a).1 (b a).2) enc (encList encNat) :=
  ((map (binary_add' id' (const 1))).comp (cpt_hofPosLane hb)).of_enc_eq fun a =>
    congrArg (encList encNat) (by simp [hofNegLane, hofPosLane, List.map_map, Function.comp_def])

/-! ### 3. Signed-gate, bundle, and layer emitter certificates -/

private abbrev HofChunkQ := HofEmitGateCtx × (ℕ × ℤ)

private theorem cpt_hofSignedChunkAndAdj :
    let encQ := encProd encHofEmitGateCtx (encProd encNat encIntUnary)
    ComputableInPolyTime
      (fun q : HofChunkQ =>
        hofSignedWireChunk q.1.ℓ q.1.tPrev q.1.depthTab q.1.exactTab q.1.bundleTab q.2)
      encQ (encList encNat) ∧
    ComputableInPolyTime
      (fun q : HofChunkQ => hofSignedAdj q.1.ℓ q.1.tPrev q.1.depthTab q.1.bundleTab q.2)
      encQ encIntBin := by
  let encQ : HofChunkQ ↪ List Bool := encProd encHofEmitGateCtx (encProd encNat encIntUnary)
  have hu : ComputableInPolyTime (fun q : HofChunkQ => q.2.1) encQ encNat := by polytime
  have hdu := listGetD_binary (encA := encUnary) 0
    (by polytime : ComputableInPolyTime (fun q : HofChunkQ => q.1.depthTab) encQ (encList encUnary))
    hu
  have hbu := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofChunkQ => q.1.bundleTab)
      encQ (encList (encProd encNat encUnary))) hu
  have hexu := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofChunkQ => q.1.exactTab)
      encQ (encList (encProd encNat encNat))) hu
  have hcond : ComputableInPolyTime
      (fun q : HofChunkQ => decide (2 ≤ q.1.ℓ ∧ q.1.depthTab.getD q.2.1 0 = q.1.ℓ - 1))
      encQ encBool := by polytime
  have hα_nn : ComputableInPolyTime (fun q : HofChunkQ => decide (0 ≤ q.2.2)) encQ encBool :=
    (bool_not.comp (int_neg.comp (by polytime :
      ComputableInPolyTime (fun q : HofChunkQ => q.2.2) encQ encIntUnary))).of_enc_eq fun q =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        rw [← _root_.decide_not]
        exact decide_eq_decide.mpr (by omega))
  have hw_nn : ComputableInPolyTime (fun q : HofChunkQ => decide (0 ≤ (q.1.tPrev : ℤ) * q.2.2))
      encQ encBool :=
    (bool_or' (by polytime : ComputableInPolyTime
        (fun q : HofChunkQ => decide (q.1.tPrev = 0)) encQ encBool) hα_nn).of_enc_eq fun q =>
      congrArg encBool (by
        rw [← Bool.decide_or]
        refine decide_eq_decide.mpr ⟨fun h => ?_, ?_⟩
        · by_cases ht : q.1.tPrev = 0
          · exact Or.inl ht
          · exact Or.inr (nonneg_of_mul_nonneg_right h (by omega))
        · rintro (ht | hα)
          · simp [ht]
          · exact mul_nonneg (Nat.cast_nonneg _) hα)
  have hw_abs : ComputableInPolyTime (fun q : HofChunkQ => ((q.1.tPrev : ℤ) * q.2.2).natAbs)
      encQ encUnary :=
    (show ComputableInPolyTime (fun q : HofChunkQ => q.1.tPrev * q.2.2.natAbs)
        encQ encUnary by polytime).of_enc_eq fun _ => congrArg encUnary (by simp [Int.natAbs_mul])
  have hlane := hα_nn.ite' (cpt_hofPosLane hbu) (cpt_hofNegLane hbu)
  refine ⟨?_, ?_⟩
  · exact (hcond.ite'
      ((show ComputableInPolyTime (fun p : ℕ × List ℕ => (List.replicate p.1 p.2).flatten)
          (encProd encUnary (encList encNat)) (encList encNat) by polytime).comp
        ((show ComputableInPolyTime (fun q : HofChunkQ => q.2.2.natAbs)
          encQ encUnary by polytime).prod hlane))
      (hw_nn.ite' (replicate hw_abs hexu.fst') (replicate hw_abs hexu.snd'))).of_enc_eq fun q =>
      congrArg (encList encNat) (by unfold hofSignedWireChunk; simp [decide_eq_true_eq])
  · exact (hcond.ite'
      (intBin_natCast_unary.comp (by polytime : ComputableInPolyTime
        (fun q : HofChunkQ => q.2.2.natAbs * (q.1.bundleTab.getD q.2.1 (0, 0)).2) encQ encUnary))
      (hw_nn.ite' (const (0 : ℤ)) (intBin_natCast_unary.comp hw_abs))).of_enc_eq fun q =>
      congrArg encIntBin (by unfold hofSignedAdj; simp [decide_eq_true_eq])

private theorem cpt_hofEmitSignedGate :
    ComputableInPolyTime
      (fun ctx : HofEmitGateCtx =>
        hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.ws ctx.weights ctx.θ)
      encHofEmitGateCtx (Circuit.encGate encThresholdOp) := by
  have ⟨hchunk, hadj⟩ := cpt_hofSignedChunkAndAdj
  polytime [hofEmitSignedGate]

@[local fun_prop]
private theorem cpt_hofEmitSignedGate_app
    {fℓ fT fE : α → ℕ} {fDT : α → List ℕ} {fEx fBun : α → List (ℕ × ℕ)}
    {fWs : α → List ℕ} {fW : α → List ℤ} {fθ : α → ℤ}
    (hℓ : ComputableInPolyTime fℓ enc encUnary) (hT : ComputableInPolyTime fT enc encUnary)
    (hE : ComputableInPolyTime fE enc encUnary)
    (hDT : ComputableInPolyTime fDT enc (encList encUnary))
    (hEx : ComputableInPolyTime fEx enc (encList (encProd encNat encNat)))
    (hBun : ComputableInPolyTime fBun enc (encList (encProd encNat encUnary)))
    (hWs : ComputableInPolyTime fWs enc (encList encNat))
    (hW : ComputableInPolyTime fW enc (encList encIntUnary))
    (hθ : ComputableInPolyTime fθ enc encIntBin) :
    ComputableInPolyTime
      (fun a => hofEmitSignedGate (fℓ a) (fT a) (fE a) (fDT a) (fEx a) (fBun a)
        (fWs a) (fW a) (fθ a))
      enc (Circuit.encGate encThresholdOp) :=
  cpt_hofEmitSignedGate.comp (show ComputableInPolyTime
    (fun a => HofEmitGateCtx.mk (fℓ a) (fT a) (fE a) (fDT a) (fEx a) (fBun a)
      (fWs a) (fW a) (fθ a)) enc encHofEmitGateCtx by polytime)

private def hofPosWCap (k p j : ℕ) (c : ℤ) : ℤ :=
  ((min p (hofMixedCoeff k c j % (p : ℤ)).toNat : ℕ) : ℤ)

private def hofR0 (k p j : ℕ) (c0 : ℤ) : ℤ :=
  ((hofMixedCoeff k c0 j % (p : ℤ)).toNat : ℤ)

@[local fun_prop]
private theorem cpt_hofPosWCap {k p j : α → ℕ} {c : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hc : ComputableInPolyTime c enc encIntBin) :
    ComputableInPolyTime (fun a => hofPosWCap (k a) (p a) (j a) (c a)) enc encIntUnary :=
  int_natCast.comp (binary_min_unary.comp
    (hp.prod (intBin_emodNat' (by polytime [hofMixedCoeff]) (unary_to_binary.comp hp))))

@[local fun_prop]
private theorem cpt_hofR0 {k p j : α → ℕ} {c0 : α → ℤ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hc : ComputableInPolyTime c0 enc encIntBin) :
    ComputableInPolyTime (fun a => hofR0 (k a) (p a) (j a) (c0 a)) enc encIntBin :=
  intBin_natCast.comp (intBin_emodNat' (by polytime [hofMixedCoeff]) (unary_to_binary.comp hp))

private def hofBundleQuadFn (s : HofBundleCtx × (ℕ × (List ℤ × (List ℤ × ℤ)))) :
    List (Threshold.Op × List ℕ) :=
  let ctx := s.1
  let p := s.2.1
  let posW := s.2.2.1
  let negW := s.2.2.2.1
  let r0 := s.2.2.2.2
  let k := ctx.gate.1.arity
  (List.range (k + 1)).flatMap fun idx =>
    (List.range (k + 1)).flatMap fun q =>
      let θPos : ℤ := ((q * p + hofIntervalLo k (idx + 1) : ℕ) : ℤ) - r0
      let θNeg : ℤ := r0 - ((q * p + hofIntervalHi k (idx + 1) : ℕ) : ℤ)
      [hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
          ctx.bundleTab ctx.gate.2 posW θPos,
       hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
          ctx.bundleTab ctx.gate.2 negW (1 - θPos),
       hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
          ctx.bundleTab ctx.gate.2 negW θNeg,
       hofEmitSignedGate ctx.ℓ ctx.tPrev ctx.errMargin ctx.depthTab ctx.exactTab
          ctx.bundleTab ctx.gate.2 posW (1 - θNeg)]

private theorem hofEmitGateBundle_eq_capped (ctx : HofBundleCtx) :
    (hofPrimePool ctx.gate.1.arity ctx.tCur).flatMap (fun p =>
      (List.range (hofShiftCount ctx.gate.1.arity ctx.B)).flatMap fun j =>
        let posW := ((List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity)).map
          (hofPosWCap ctx.gate.1.arity p j)
        hofBundleQuadFn (ctx, (p, (posW, (posW.map (-·),
          hofR0 ctx.gate.1.arity p j (hofCoeff0 ctx.gate.1.arity ctx.gate.1.bias)))))) =
      hofEmitGateBundle ctx.ℓ ctx.B ctx.tCur ctx.tPrev ctx.errMargin
        ctx.depthTab ctx.exactTab ctx.bundleTab ctx.gate.1 ctx.gate.2 := by
  unfold hofEmitGateBundle hofAtomicBundle hofBlockGates hofEmitDualGate hofBundleQuadFn
  simp only [List.flatMap_assoc]
  refine List.flatMap_congr fun p hp => List.flatMap_congr fun j _ => ?_
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (mem_hofPrimePool_spec hp).1.pos
  let f : Fin ctx.gate.1.arity → ℤ := fun i =>
    ((hofMixedCoeff ctx.gate.1.arity
      (hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)) j % (p : ℤ)).toNat : ℤ)
  have hposEq : (((List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity)).map
      (hofPosWCap ctx.gate.1.arity p j)) = List.ofFn f := by
    rw [List.map_ofFn, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    have := Int.emod_lt_of_pos
      (hofMixedCoeff ctx.gate.1.arity (hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)) j) hpZ_pos
    have := Int.emod_nonneg
      (hofMixedCoeff ctx.gate.1.arity (hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)) j)
      hpZ_pos.ne'
    have hle : (hofMixedCoeff ctx.gate.1.arity
        (hofCoeffW ctx.gate.1.arity (ctx.gate.1.weight i)) j % (p : ℤ)).toNat ≤ p := by omega
    simp only [Function.comp_apply, hofPosWCap, f, Nat.min_eq_right hle]
  refine List.flatMap_congr fun _ _ => List.flatMap_congr fun _ _ => ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    hposEq, hofR0, Int.ofNat_eq_natCast]
  simp only [f, List.map_ofFn, Function.comp_def, neg_neg]

private theorem cpt_hofEmitGateBundle :
    ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        hofEmitGateBundle ctx.ℓ ctx.B ctx.tCur ctx.tPrev ctx.errMargin
          ctx.depthTab ctx.exactTab ctx.bundleTab ctx.gate.1 ctx.gate.2)
      encHofBundleCtx (encList (Circuit.encGate encThresholdOp)) := by
  have hneg : ComputableInPolyTime (fun z : ℤ => -z) encIntUnary encIntUnary :=
    (int_sub.comp ((const (0 : ℤ)).prod id')).of_enc_eq fun z =>
      congrArg encIntUnary (Int.zero_sub z).symm
  let encQ := encProd encHofBundleCtx
    (encProd encUnary (encProd (encList encIntUnary) (encProd (encList encIntUnary) encIntBin)))
  have hquad : ComputableInPolyTime hofBundleQuadFn encQ
      (encList (Circuit.encGate encThresholdOp)) := by
    polytime [hofBundleQuadFn, hofIntervalLo, hofIntervalHi]
  have hwb := cpt_intThresholdOp_weightsBias.comp
    (show ComputableInPolyTime (fun ctx : HofBundleCtx => ctx.gate.1)
      encHofBundleCtx encIntThresholdOp by polytime)
  have hprep : ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        (ctx, (hofCoeff0 ctx.gate.1.arity ctx.gate.1.bias,
          (List.ofFn ctx.gate.1.weight).map (hofCoeffW ctx.gate.1.arity))))
      encHofBundleCtx (encProd encHofBundleCtx (encProd encIntBin (encList encIntBin))) := by
    have _ := hwb.fst'
    have _ := hwb.snd'
    polytime [hofCoeff0, hofCoeffW]
  have houter : ComputableInPolyTime
      (fun x : HofBundleCtx × (ℤ × List ℤ) =>
        (hofPrimePool x.1.gate.1.arity x.1.tCur).flatMap fun p =>
          (List.range (hofShiftCount x.1.gate.1.arity x.1.B)).flatMap fun j =>
            let posW := x.2.2.map (hofPosWCap x.1.gate.1.arity p j)
            hofBundleQuadFn (x.1, (p, (posW, (posW.map (-·), hofR0 x.1.gate.1.arity p j x.2.1)))))
      (encProd encHofBundleCtx (encProd encIntBin (encList encIntBin)))
      (encList (Circuit.encGate encThresholdOp)) := by
    have _ := hneg
    have _ := hquad
    polytime
  exact (houter.comp hprep).of_enc_eq fun ctx => by
    dsimp only [Function.comp_apply]
    rw [hofEmitGateBundle_eq_capped]

@[local fun_prop]
private theorem cpt_hofEmitGateBundle_app
    {fℓ fB fTC fTP fE : α → ℕ} {fDT : α → List ℕ} {fEx fBun : α → List (ℕ × ℕ)}
    {fG : α → IntThreshold.Op × List ℕ}
    (hℓ : ComputableInPolyTime fℓ enc encUnary) (hB : ComputableInPolyTime fB enc encUnary)
    (hTC : ComputableInPolyTime fTC enc encUnary) (hTP : ComputableInPolyTime fTP enc encUnary)
    (hE : ComputableInPolyTime fE enc encUnary)
    (hDT : ComputableInPolyTime fDT enc (encList encUnary))
    (hEx : ComputableInPolyTime fEx enc (encList (encProd encNat encNat)))
    (hBun : ComputableInPolyTime fBun enc (encList (encProd encNat encUnary)))
    (hG : ComputableInPolyTime fG enc (Circuit.encGate encIntThresholdOp)) :
    ComputableInPolyTime
      (fun a => hofEmitGateBundle (fℓ a) (fB a) (fTC a) (fTP a) (fE a) (fDT a) (fEx a) (fBun a)
        (fG a).1 (fG a).2)
      enc (encList (Circuit.encGate encThresholdOp)) :=
  cpt_hofEmitGateBundle.comp (show ComputableInPolyTime
    (fun a => HofBundleCtx.mk (fℓ a) (fB a) (fTC a) (fTP a) (fE a) (fDT a) (fEx a) (fBun a) (fG a))
    enc encHofBundleCtx by polytime)

private abbrev HofLayerBlks := List (List (Threshold.Op × List ℕ))

private theorem cpt_hofEmitLayer :
    ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofEmitLayer ctx.n ctx.B ctx.E ctx.ℓ ctx.tCur ctx.tPrev ctx.errMargin
          ctx.gates ctx.depthTab ctx.state)
      encHofLayerCtx encHofLayerState := by
  let encBlks : HofLayerBlks ↪ List Bool := encList (encList (Circuit.encGate encThresholdOp))
  have hcolBlocks : ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofCollapseBlocks ctx.n ctx.E ctx.ℓ ctx.gates.length ctx.depthTab ctx.state.bundleTab)
      encHofLayerCtx encBlks := by polytime [hofCollapseBlocks, encBlks, Circuit.encGate]
  have hbunBlocks : ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofBundleBlocks ctx.n ctx.B ctx.ℓ ctx.tCur ctx.tPrev ctx.errMargin
          ctx.gates ctx.depthTab ctx.state.exactTab ctx.state.bundleTab)
      encHofLayerCtx encBlks := by polytime [hofBundleBlocks]
  have hboth := id'.prod (hcolBlocks.prod hbunBlocks)
  have hcolBases := (map unary_to_binary).comp
    ((show ComputableInPolyTime (fun p : HofLayerCtx × HofLayerBlks =>
        hofPrefixSums (p.1.n + p.1.state.accGates.length) (p.2.map List.length))
      (encProd encHofLayerCtx encBlks) (encList encUnary) by polytime).comp (id'.prod hcolBlocks))
  have hbunBases := (map unary_to_binary).comp
    ((show ComputableInPolyTime (fun p : HofLayerCtx × (HofLayerBlks × HofLayerBlks) =>
        hofPrefixSums (p.1.n + p.1.state.accGates.length + p.2.1.flatten.length)
          (p.2.2.map List.length))
      (encProd encHofLayerCtx (encProd encBlks encBlks)) (encList encUnary) by polytime).comp hboth)
  have hacc' :=
    (show ComputableInPolyTime (fun p : HofLayerCtx × (HofLayerBlks × HofLayerBlks) =>
        p.1.state.accGates ++ p.2.1.flatten ++ p.2.2.flatten)
      (encProd encHofLayerCtx (encProd encBlks encBlks))
      (encList (Circuit.encGate encThresholdOp)) by polytime).comp hboth
  have hexact' :=
    (show ComputableInPolyTime
        (fun p : HofLayerCtx × List ℕ =>
          p.1.state.exactTab.take p.1.n ++
            (List.range p.1.gates.length).map fun g =>
              if 2 ≤ p.1.ℓ ∧ p.1.depthTab.getD (p.1.n + g) 0 = p.1.ℓ - 1 then
                let b := p.2.getD g 0
                (b, b + 1)
              else p.1.state.exactTab.getD (p.1.n + g) (0, 0))
        (encProd encHofLayerCtx (encList encNat)) (encList (encProd encNat encNat)) by
      polytime).comp (id'.prod hcolBases)
  have hbundle' :=
    (show ComputableInPolyTime
        (fun p : HofLayerCtx × List ℕ =>
          List.replicate p.1.n (0, 0) ++
            p.1.gates.zipIdx.map fun ((op, _), g) =>
              if p.1.depthTab.getD (p.1.n + g) 0 = p.1.ℓ then
                (p.2.getD g 0, hofBundleOff p.1.tCur op.arity p.1.B)
              else (0, 0))
        (encProd encHofLayerCtx (encList encNat)) (encList (encProd encNat encUnary)) by
      polytime [hofBundleOff]).comp (id'.prod hbunBases)
  exact (hacc'.prod (hexact'.prod hbundle')).of_enc_eq fun _ => by
    simp only [Function.comp_apply, List.map_id']
    rfl

private theorem cpt_hofEmitLayers (d : ℕ) : ∀ m : ℕ,
    ComputableInPolyTime
      (fun inp : HofLayersIn => hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m)
      encHofLayersIn encHofLayerState := by
  intro m
  induction m with
  | zero => polytime [hofEmitLayers]
  | succ m ih =>
    have hlayer : ComputableInPolyTime
        (fun inp : HofLayersIn =>
          HofLayerCtx.mk inp.n inp.B inp.E (m + 1)
            (hofLayerPrecision inp.K inp.E (d - (m + 1)))
            (if m + 1 = 1 then 1 else hofLayerPrecision inp.K inp.E (d - m))
            (if m + 1 = 1 then 0 else hofLayerWeightCap inp.K inp.E (d - (m + 1)) * inp.E)
            inp.gates inp.depthTab
            (hofEmitLayers d inp.n inp.K inp.B inp.E inp.gates inp.depthTab m))
        encHofLayersIn encHofLayerCtx := by
      by_cases h1 : m + 1 = 1
      · simp only [h1, ↓reduceIte]
        polytime
      · simp only [h1, ↓reduceIte]
        polytime [hofLayerWeightCap]
    exact cpt_hofEmitLayer.comp hlayer

/-! ### 4. Raw circuit-code polynomial-time certificate -/

private abbrev HofRawC := ℕ × (List (IntThreshold.Op × List ℕ) × List ℕ)
private abbrev HofRawQ := HofRawC × (List ℕ × HofLayerState)

private theorem cpt_compileIntThrOutput (d : ℕ) :
    let encC : HofRawC ↪ List Bool := encProd encUnary (Circuit.encCode encIntThresholdOp)
    let encQ : HofRawQ ↪ List Bool := encProd encC (encProd (encList encUnary) encHofLayerState)
    ComputableInPolyTime
      (fun q : HofRawQ =>
        compileIntThrOutput d q.1.1 (hofRawMaxCollision (hofRawMaxBitWidth q.1.2.1) q.1.2.1)
          q.2.1 q.2.2 q.1.2.2)
      encQ (Circuit.encCode encThresholdOp) := by
  let encC : HofRawC ↪ List Bool := encProd encUnary (Circuit.encCode encIntThresholdOp)
  let encQ : HofRawQ ↪ List Bool := encProd encC (encProd (encList encUnary) encHofLayerState)
  have houtW : ComputableInPolyTime (fun q : HofRawQ => q.1.2.2.getD 0 0) encQ encNat :=
    listGetD_binary (encA := encNat) 0 (by polytime) (const 0)
  have hdepW := listGetD_binary (encA := encUnary) 0
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.1) encQ (encList encUnary)) houtW
  have hbunW := listGetD_binary (encA := encProd encNat encUnary) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.2.bundleTab)
      encQ (encList (encProd encNat encUnary))) houtW
  have hexW := listGetD_binary (encA := encProd encNat encNat) (0, 0)
    (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.2.2.exactTab)
      encQ (encList (encProd encNat encNat))) houtW
  have hnBin : ComputableInPolyTime (fun q : HofRawQ => q.1.1) encQ encNat :=
    unary_to_binary.comp (by polytime)
  have htotBin : ComputableInPolyTime (fun q : HofRawQ => q.1.1 + q.2.2.accGates.length)
      encQ encNat :=
    unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun q : HofRawQ => q.1.1 + q.2.2.accGates.length)
        encQ encUnary)
  have hfb : ComputableInPolyTime (fun q : HofRawQ => ([(.threshold 0 1, [])], [q.1.1]))
      encQ (Circuit.encCode encThresholdOp) := by polytime [Circuit.encCode, Circuit.encGate]
  have hleaf : ComputableInPolyTime (fun q : HofRawQ => ([], [q.1.2.2.getD 0 0]))
      encQ (Circuit.encCode encThresholdOp) := by polytime [Circuit.encCode, Circuit.encGate]
  have hdBranch : ComputableInPolyTime
      (fun q : HofRawQ =>
        let b := q.2.2.bundleTab.getD (q.1.2.2.getD 0 0) (0, 0)
        let E := hofRawMaxCollision (hofRawMaxBitWidth q.1.2.1) q.1.2.1
        (q.2.2.accGates ++ [(.threshold (2 * b.2) (b.2 + E + 1), hofPosLane b.1 b.2)],
          [q.1.1 + q.2.2.accGates.length])) encQ (Circuit.encCode encThresholdOp) := by
    have _ := hbunW.snd'
    have _ := cpt_hofPosLane hbunW
    have _ := cpt_mkThresholdOp_unary (unary_mul' (const 2) hbunW.snd')
      (by polytime : ComputableInPolyTime (fun q : HofRawQ =>
        (q.2.2.bundleTab.getD (q.1.2.2.getD 0 0) (0, 0)).2 +
          hofRawMaxCollision (hofRawMaxBitWidth q.1.2.1) q.1.2.1 + 1) encQ encUnary)
    polytime [Circuit.encCode, Circuit.encGate]
  have hlowBranch : ComputableInPolyTime
      (fun q : HofRawQ => (q.2.2.accGates, [(q.2.2.exactTab.getD (q.1.2.2.getD 0 0) (0, 0)).1]))
      encQ (Circuit.encCode encThresholdOp) := by polytime [Circuit.encCode, Circuit.encGate]
  exact ((unary_lt' (const d) hdepW).ite' hfb
    ((by polytime : ComputableInPolyTime
        (fun q : HofRawQ => decide (q.2.1.getD (q.1.2.2.getD 0 0) 0 = 0)) encQ encBool).ite'
      ((binary_lt' houtW hnBin).ite' hleaf hfb)
      ((by polytime : ComputableInPolyTime
        (fun q : HofRawQ => decide (q.2.1.getD (q.1.2.2.getD 0 0) 0 = d)) encQ encBool).ite'
          hdBranch hlowBranch))).of_enc_eq fun q =>
    congrArg (Circuit.encCode encThresholdOp) (by simp [compileIntThrOutput, decide_eq_true_eq])

/-- Native `MultiTapeTM` polynomial-time computability of the raw circuit code transformation
`compileIntThrCode d`. -/
theorem computableInPolyTime_compileIntThrCode (d : ℕ) :
    ComputableInPolyTime
      (fun c : ℕ × (List (IntThreshold.Op × List ℕ) × List ℕ) =>
        (c.1, compileIntThrCode d c.1 c.2.1 c.2.2))
      (encProd encUnary (Circuit.encCode encIntThresholdOp))
      (encProd encUnary (Circuit.encCode encThresholdOp)) := by
  let encC : HofRawC ↪ List Bool := encProd encUnary (Circuit.encCode encIntThresholdOp)
  let encQ : HofRawQ ↪ List Bool := encProd encC (encProd (encList encUnary) encHofLayerState)
  have hdt : ComputableInPolyTime
      (fun c : HofRawC => Circuit.rawDepthTable (σ := IntThreshold.signature) c.1 c.2.1)
      encC (encList encUnary) :=
    (Circuit.computableInPolyTime_rawDepthTable (σ := IntThreshold.signature)
      encIntThresholdOp).comp (by polytime : ComputableInPolyTime (fun c : HofRawC => (c.1, c.2.1))
        encC (encProd encUnary (encList (Circuit.encGate encIntThresholdOp))))
  have hst : ComputableInPolyTime
      (fun p : HofRawC × List ℕ =>
        hofEmitLayers d p.1.1 (hofRawMaxFanIn p.1.2.1) (hofRawMaxBitWidth p.1.2.1)
          (hofRawMaxCollision (hofRawMaxBitWidth p.1.2.1) p.1.2.1) p.1.2.1 p.2 d)
      (encProd encC (encList encUnary)) encHofLayerState :=
    (cpt_hofEmitLayers d d).comp (by polytime : ComputableInPolyTime (fun p : HofRawC × List ℕ =>
        HofLayersIn.mk p.1.1 (hofRawMaxFanIn p.1.2.1) (hofRawMaxBitWidth p.1.2.1)
          (hofRawMaxCollision (hofRawMaxBitWidth p.1.2.1) p.1.2.1) p.1.2.1 p.2)
      (encProd encC (encList encUnary)) encHofLayersIn)
  have hnU : ComputableInPolyTime (fun q : HofRawQ => q.1.1) encQ encUnary := by polytime
  exact ((hnU.prod (cpt_compileIntThrOutput d)).comp
    (id'.prod (hdt.prod (hst.comp (id'.prod hdt))))).of_enc_eq fun c =>
    congrArg (encProd encUnary (Circuit.encCode encThresholdOp)) (by simp [compileIntThrCode])

end PolyHelpers

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
