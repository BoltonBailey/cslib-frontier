/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Level `0 ↔ 1` Coordinate Steps on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`).
Specializes `RouterEvalProg` and `TrinomialEvalProg` (`RouterLevelLayout`, `IdLevelLayout`,
`routerThenId_framedTriple`, `idThenRouter_framedTriple`) to the level `0 ↔ 1` coordinate
pipeline in `TreeRouting.lean` over `LevelCoordWord` (`node`, `id`, `quot`):

* **Level `0 ↔ 1` conversion (`primZeroToCoordOneGenProg`, `coordOneToPrimZeroGenProg`)**:
  realizes `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse without forming
  multi-word `xL + 2 ^ s₀ * xR`, certified with concrete `Memory.FramedTriple` specs,
  parameter-free `Realizes .exact` certificates, `TreeRouting` refinements
  (`primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`), and round-trip
  correctness (`primZeroOne_roundtrip_framedTriple`).

## Main definitions

* `LevelCoordWord`: 3-word `(node, id, quot)` coordinate matching `TreeSchedule.LevelCoord`.
* `PrimZeroOneParams`, `primZeroToCoordOneGenProg`, `PrimZeroToCoordOnePre`,
  `coordOneToPrimZeroGenProg`, `CoordOneToPrimZeroPre`: level `0 ↔ 1` parameters, forward/inverse
  programs, and safety domains.

## Main results

* `primZeroToCoordOneGenProg_framedTriple`, `realizes_primZeroToCoordOneGen`,
  `coordOneToPrimZeroGenProg_framedTriple`, `realizes_coordOneToPrimZeroGen`,
  `primZeroOne_roundtrip_framedTriple`: concrete framed specs, `Realizes .exact` certificates, and
  round-trip correctness for `0 ↔ 1`.
* `primZeroToCoordOneGenProg_refines`, `coordOneToPrimZeroGenProg_refines`: exact refinement of
  `primZeroToOneEquiv.trans primOneToCoordOneEquiv` and its inverse via `extractRouterSeed`,
  `extractIdSeed`, `RouterLevelLayout`, and `IdLevelLayout`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Level `0 ↔ 1` conversion -/

/-- 3-word register representation of a level-`ℓ` coordinate matching `TreeSchedule.LevelCoord`. -/
structure LevelCoordWord where
  /-- Node index at level `ℓ`. -/
  node : ℕ
  /-- Compressed ID at level `ℓ`. -/
  id : ℕ
  /-- Quotient at level `ℓ`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `LevelCoordWord`. -/
word_enc_structure encLevelCoordWord : LevelCoordWord where
  node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding LevelCoordWord := ⟨3, encLevelCoordWord⟩

/-- Minimal 4-field runtime parameter record for level `0 ↔ 1` conversion. -/
structure PrimZeroOneParams where
  /-- Top-level (`ℓ = 0`) router parameters. -/
  topRouter : RouterEvalParams
  /-- Starting bit offset of level-1 node seeds in `streamBase`. -/
  lvl1BaseBitOff : ℕ
  /-- Stride in bits between level-1 ID seed slots (`P.nodeHashSeedBits 1` in a full-node layout;
  ID seed width in an ID-only array). -/
  lvl1NodeSeedBits : ℕ
  /-- Level-1 ID-compressor `TrinomialEvalParams` template (`seedBitOff` overridden at runtime;
  `sOut = P.idBits 1`). -/
  idTriTemplate : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 30-word register encoding of `PrimZeroOneParams`. -/
word_enc_structure encPrimZeroOneParams : PrimZeroOneParams where
  topRouter : encRouterEvalParams, lvl1BaseBitOff : wordWords,
  lvl1NodeSeedBits : wordWords, idTriTemplate : encTrinomialEvalParams

instance : WordEncoding PrimZeroOneParams := ⟨30, encPrimZeroOneParams⟩

private theorem routerRound_clientResult_fits {w : ℕ} {rp : RouterEvalParams} {zVal : ℕ}
    {s : Memory.State} (hr_pre : RouterRoundPre w (rp, zVal) s) (hwf : Memory.WellFormed w s) :
    Fits w ((Memory.spec 0).clientResult s (routerRoundGenProg (rp, zVal))) := by
  dsimp only [RouterRoundPre] at hr_pre
  rw [← clientResult_width w]
  split_ifs at hr_pre with h1
  · obtain ⟨tb, hw_eq, _, hM_le, _, _, hbd, hfr⟩ := hr_pre
    have hft := routerRoundGenProg_framedTriple (totalBits := tb) (t_step := 0)
      ⟨fun _ => hw_eq, fun _ => hbd, fun _ => hfr, absurd h1, absurd h1, absurd h1⟩
      (absurd h1) (absurd h1) hwf (z := ⟨zVal, Nat.lt_succ_self _⟩)
    simp only [hft.post.1, routerRoundEval, dite_eq_left h1]
    exact (doubleTabHash _ _ _ _ _ _ _ _).isLt.trans_le (Nat.pow_le_pow_right two_pos hM_le)
  · obtain ⟨tb, ts, hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := hr_pre
    have hft := routerRoundGenProg_framedTriple (totalBits := tb) (t_step := ts)
      ⟨by grind, by grind, by grind, fun _ => hvp, fun _ => htab, fun _ => hfit_deg⟩
      (fun _ => hz_fit) (fun _ => hz_deg) hwf (z := ⟨zVal, Nat.lt_succ_self _⟩)
    simp only [hft.post.1, routerRoundEval, dite_eq_right h1]
    exact (trinomialPolyHash _ _ _ _ _ _).isLt.trans
      (Nat.pow_lt_pow_right Nat.one_lt_two hvp.sOut_lt_w)

/-- Forward `0 → 1` routing step `(xL, xR) ↦ ⟨u₁, id₁, q₁⟩`. -/
def primZeroToCoordOneGenProg :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.Prog LevelCoordWord
  | (p, (xL, xR)) => do
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    let u1 := xL ^^^ f0
    let maskId1 := (1 <<< p.idTriTemplate.sOut) - 1
    let primL := xR &&& maskId1
    let primR := xR >>> p.idTriTemplate.sOut
    let childOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (id1, q1) ← idCompressorGenProg (tp1, (primL, primR))
    pure ⟨u1, id1, q1⟩

/-- Safety domain for `primZeroToCoordOneGenProg`. -/
@[expose] def PrimZeroToCoordOnePre (w : ℕ) :
    PrimZeroOneParams × (ℕ × ℕ) → Memory.State → Prop
  | (p, (xL, xR)), s =>
    RouterRoundPre w (p.topRouter, xR) s ∧
    ∀ u1, u1 = xL ^^^ (Memory.spec 0).clientResult s (routerRoundGenProg (p.topRouter, xR)) →
      IdCompressorPre w
        ({ p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits },
          (xR &&& (2 ^ p.idTriTemplate.sOut - 1), xR >>> p.idTriTemplate.sOut))
        ((Memory.spec 0).clientState s (routerRoundGenProg (p.topRouter, xR)))

/-- Concrete `Memory.FramedTriple` specification of `primZeroToCoordOneGenProg`. -/
theorem primZeroToCoordOneGenProg_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idTriTemplate.sOut < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idTriTemplate.sOut))
    (hprimR_deg : xR.val >>> p.idTriTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xR.val &&& (2 ^ p.idTriTemplate.sOut - 1)
    let primR : Fin U_I := ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩
    let id1 := primL ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id primR).val
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨u1, id1, primR.val⟩ ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hf0
  simpa only [primZeroToCoordOneGenProg, Nat.one_shiftLeft] using
    routerThenId_framedTriple (zR := xR) (zI := ⟨xR.val >>> p.idTriTemplate.sOut, hprimR_lt⟩)
      (xL' := xR.val &&& (2 ^ p.idTriTemplate.sOut - 1)) _ hr hxR_fit hxR_deg hvpI htabI
      hprimR_fit hprimR_deg hfit_degI hwf₀ hdisj_stream hdisj_clmul _ (fun _ hf => hf ▸ rfl)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`primZeroToCoordOneGenProg`. -/
theorem realizes_primZeroToCoordOneGen :
    Realizes .exact primZeroToCoordOneGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := LevelCoordWord))
      PrimZeroToCoordOnePre (fun _ _ => 0) := by
  realize [realizes_routerRoundGen, realizes_idCompressorGen] cases ⟨p, xL, xR⟩
  all_goals obtain ⟨_, _, hvpI, _⟩ := h.2 _ rfl
  all_goals first
    | exact Nat.xor_lt_two_pow
        (by simpa [Fits, WordEncoding.encode, WordEncoding.width, appendWords, Fin.appendEquiv,
          Fin.append, Fin.addCases] using hwords ⟨30, by decide⟩)
        (routerRound_clientResult_fits h.1 hmem)
    | simpa only [Fits, Nat.one_shiftLeft] using Nat.pow_lt_pow_right Nat.one_lt_two hvpI.sOut_lt_w
    | simpa only [Nat.one_shiftLeft] using Nat.one_le_two_pow
    | exact hvpI.fits_totalBits.of_le ((Nat.le_add_right _ _).trans hvpI.seed_end_le)
    | simpa only [Nat.one_shiftLeft] using h.2 _ rfl

/-- Inverse `1 → 0` routing step `⟨u₁, id₁, q₁⟩ ↦ (xL, xR)` without forming `xL + 2 ^ s₀ * xR`. -/
def coordOneToPrimZeroGenProg :
    PrimZeroOneParams × LevelCoordWord → Memory.Prog (ℕ × ℕ)
  | (p, c) => do
    let childOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits
    let tp1 : TrinomialEvalParams := { p.idTriTemplate with seedBitOff := childOff }
    let (primL, _) ← idCompressorGenProg (tp1, (c.id, c.quot))
    let xR := primL + (c.quot <<< p.idTriTemplate.sOut)
    let f0 ← routerRoundGenProg (p.topRouter, xR)
    pure (c.node ^^^ f0, xR)

/-- Safety domain for `coordOneToPrimZeroGenProg`. -/
@[expose] def CoordOneToPrimZeroPre (w : ℕ) :
    PrimZeroOneParams × LevelCoordWord → Memory.State → Prop
  | (p, c), s =>
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    IdCompressorPre w (tp1, (c.id, c.quot)) s ∧
    ∀ primL,
      primL = ((Memory.spec 0).clientResult s (idCompressorGenProg (tp1, (c.id, c.quot)))).1 →
      Fits w (primL + (c.quot <<< p.idTriTemplate.sOut)) ∧
      RouterRoundPre w (p.topRouter, primL + (c.quot <<< p.idTriTemplate.sOut))
        ((Memory.spec 0).clientState s (idCompressorGenProg (tp1, (c.id, c.quot))))

/-- Concrete `Memory.FramedTriple` specification of `coordOneToPrimZeroGenProg`. -/
theorem coordOneToPrimZeroGenProg_framedTriple
    {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {p : PrimZeroOneParams} {c : LevelCoordWord} {hq : c.quot < U_I} {s₀ : Memory.State}
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hq_fit : Fits w c.quot) (hq_deg : c.quot < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI))
    (primL : ℕ)
    (hprimL : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
      let θ_id := extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
        t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = c.id ^^^ (trinomialPolyHash t_stepI tp1.kDeg U_I tp1.sOut θ_id ⟨c.quot, hq⟩).val)
    (hxR_lt : primL + (c.quot <<< p.idTriTemplate.sOut) < U_R)
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w (primL + (c.quot <<< p.idTriTemplate.sOut)))
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 →
      primL + (c.quot <<< p.idTriTemplate.sOut) < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
    (hwf₀ : Memory.WellFormed w s₀) :
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node * p.lvl1NodeSeedBits }
    let xR : Fin U_R := ⟨primL + (c.quot <<< p.idTriTemplate.sOut), hxR_lt⟩
    let f0 := routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR
    Memory.FramedTriple w s₀ (coordOneToPrimZeroGenProg (p, c))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t =>
        r = (c.node ^^^ f0, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  subst hprimL
  exact idThenRouter_framedTriple (xL' := c.id) (zI := ⟨c.quot, hq⟩) (zR := ⟨_, hxR_lt⟩)
    (fun pL f0 => (c.node ^^^ f0, pL + (c.quot <<< p.idTriTemplate.sOut)))
    hvpI htabI hq_fit hq_deg hfit_degI hwf₀ hr hxR_fit hxR_deg hdisj_stream hdisj_clmul
    (fun r => routerRoundGenProg (p.topRouter, r.1 + (c.quot <<< p.idTriTemplate.sOut)))
    (fun _ hpL => hpL ▸ rfl)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`coordOneToPrimZeroGenProg`. -/
theorem realizes_coordOneToPrimZeroGen :
    Realizes .exact coordOneToPrimZeroGenProg
      (WordEncoding.encode (α := PrimZeroOneParams × LevelCoordWord))
      (WordEncoding.encode (α := ℕ × ℕ))
      CoordOneToPrimZeroPre (fun _ _ => 0) := by
  realize [realizes_idCompressorGen, realizes_routerRoundGen] cases ⟨p, c⟩
  · obtain ⟨_, _, hvpI, _⟩ := h.1
    exact hvpI.fits_totalBits.of_le ((Nat.le_add_right _ _).trans hvpI.seed_end_le)
  · exact (h.2 _ rfl).1
  · exact (h.2 _ rfl).2
  · obtain ⟨_, _, hvpI, htabI, hq_fit, hq_deg, hfit_degI⟩ := h.1
    have hwf₁ := (idCompressorGenProg_framedTriple hvpI hmem htabI hq_fit hq_deg hfit_degI
      (xL := c.id) (z := ⟨c.quot, Nat.lt_succ_self _⟩)).post.2.2
    exact Nat.xor_lt_two_pow
      (by simpa [Fits, WordEncoding.encode, WordEncoding.width, appendWords, Fin.appendEquiv,
        Fin.append, Fin.addCases] using hwords ⟨30, by decide⟩)
      (routerRound_clientResult_fits (h.2 _ rfl).2 (clientState_width w _ _ ▸ hwf₁))

/-! ## Section 2: Forward-then-inverse round-trip correctness -/

/-- Forward-then-inverse level `0 → 1 → 0` round-trip correctness when each call's seed stream and
lookup table are disjoint from the other call's scratch region (the router and ID-compressor scratch
sets themselves may overlap or coincide), with XOR cancellation in each direction from repeating the
same round value. -/
theorem primZeroOne_roundtrip_framedTriple
    {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {xL : ℕ} {xR : Fin U_R} {p : PrimZeroOneParams} {s₀ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR p.topRouter s₀)
    (hxR_fit : p.topRouter.usesDoubleTab ≠ 1 → Fits w xR.val)
    (hxR_deg : p.topRouter.usesDoubleTab ≠ 1 → xR.val < 2 ^ (2 * 3 ^ t_stepR))
    (f0 : ℕ)
    (hf0 : f0 = routerRoundEval w t_stepR U_R p.topRouter s₀.mem hr.deg_eq xR)
    (hvpI : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + (xL ^^^ f0) * p.lvl1NodeSeedBits }
      TrinomialParamsValid w totalBitsI t_stepI tp1 s₀)
    (htabI : ClmulTabRep p.idTriTemplate.clmulBase p.idTriTemplate.bTri w s₀.mem)
    (hprimR_lt : xR.val >>> p.idTriTemplate.sOut < U_I)
    (hprimR_fit : Fits w (xR.val >>> p.idTriTemplate.sOut))
    (hprimR_deg : xR.val >>> p.idTriTemplate.sOut < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate))
    (hdisj_rstream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_rclmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter)) :
    let u1 := xL ^^^ f0
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + u1 * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (do
        let c ← primZeroToCoordOneGenProg (p, (xL, xR.val))
        coordOneToPrimZeroGenProg (p, c))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg +
        (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter))
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = (xL, xR.val) ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro u1 tp1
  refine (primZeroToCoordOneGenProg_framedTriple (xL := xL) (xR := xR) (p := p)
    hr hxR_fit hxR_deg f0 hf0 hvpI htabI hprimR_lt hprimR_fit hprimR_deg hfit_degI hwf₀
    hdisj_stream hdisj_clmul).call subset_rfl fun _ t₁ ⟨hc₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  subst hc₁
  obtain ⟨hθI, htab₁, hr₁', hdisj_sR⟩ := routerId_roundtrip_transport hr hvpI htabI hmod₁
    hdisj_stream hdisj_clmul hdisj_rstream hdisj_rclmul
  have hxR_rec := Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft xR.val p.idTriTemplate.sOut
  refine ((coordOneToPrimZeroGenProg_framedTriple (U_R := U_R) (hq := hprimR_lt)
      (hvpI := hvpI.with_frontier hfr₁.symm.le) (htabI := htab₁)
      hprimR_fit hprimR_deg hfit_degI (xR.val &&& (2 ^ p.idTriTemplate.sOut - 1))
      (by simp only [hθI, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
      (hxR_rec.symm ▸ xR.isLt) hr₁'
      (fun h0 => hxR_rec.symm ▸ hxR_fit h0) (fun h0 => hxR_rec.symm ▸ hxR_deg h0)
      hdisj_rstream hdisj_rclmul hwf₁).frame_mono (Set.union_comm _ _).subset).mono le_rfl
    fun r t ⟨hr_res, hfr, hwf⟩ => ⟨?_, hfr.trans hfr₁, hwf⟩
  simp only [hr_res, hr.eval_eq_of_modifies (hr.w_pos hwf₀) hmod₁ hdisj_sR,
    hxR_rec, Fin.eta, ← hf0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ## Section 3: Refinement of `TreeRouting.lean` coordinate equivalences -/

private theorem primZeroOne_layout_coords {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsR totalBitsI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
        s₀) :
    let c := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
    let hr_val := routerLevelLayout_valid hR_lay
    let f0 := routerRoundEval w (trinomialStep (P.routerRightUniv 0) (P.branchBits 0))
      (P.routerRightUniv 0) p.topRouter s₀.mem hr_val.deg_eq xR
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    c.node.val = xL.val ^^^ f0 ∧
    c.quot.val = xR.val >>> p.idTriTemplate.sOut ∧
    c.id.val = (xR.val &&& (2 ^ p.idTriTemplate.sOut - 1)) ^^^
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) tp1.kDeg
        (P.idCompRightUniv 1) tp1.sOut
        (extractTrinomialSeed tp1.streamBase tp1.seedBitOff tp1.cEff tp1.halfLimbs tp1.kDeg
          (trinomialStep (P.idCompRightUniv 1) (P.idBits 1)) w
          hI_lay.vp.two_mul_halfLimbs_mul_cEff s₀.mem) ⟨c.quot.val, c.quot.isLt⟩).val := by
  intro c hr_val f0 tp1
  set p1 := seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))
  have ha := seeds.primOneToCoordOneEquiv_apply p1
  have hsnd : p1.2 = _ := seeds.primZeroToOneEquiv_snd (⟨0, P.numNodes_pos 0⟩, (xL, xR))
  have hsOut : p.idTriTemplate.sOut = P.idBits 1 := hI_lay.sOut_eq
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [f0]
    rw [congrArg (·.node.val) ha, TreeSchedule.SeedAssignment.primZeroToOneEquiv_fst, h0_seed,
      ← routerRound_eq_extractRouterSeed hR_lay.toRouterLevelAgree hr_val.deg_eq xR]
    dsimp only [extractNodeSeed, TreeSchedule.routerSeedOfNodeSeed]
    simp only [P.val_childNodeEquiv, Nat.zero_shiftLeft, Nat.zero_add, FeistelPerm.val_feistelHead]
  · rw [congrArg (·.quot.val) ha, hsnd]
    exact (FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans
      (by simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient,
        Nat.shiftRight_eq_div_pow, hsOut])
  · have hnode : c.node = p1.1 := congrArg (·.node) ha
    have hq_eq : c.quot = p1.2.2 := congrArg (·.quot) ha
    rw [← idCompressor_eq_extractIdSeed hI_lay.toTrinomialLevelAgree
      hI_lay.vp.two_mul_halfLimbs_mul_cEff ⟨c.quot.val, c.quot.isLt⟩, congrArg (·.id.val) ha]
    simp only [FeistelPerm.feistelPair, FeistelPerm.val_feistelHead]
    rw [← hnode, h1_seed, ← hq_eq, hsnd, show (⟨c.quot.val, c.quot.isLt⟩ :
      Fin (P.idCompRightUniv 1)) = c.quot from rfl]
    refine congrArg (· ^^^ _) ((FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans ?_)
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow,
      Nat.and_two_pow_sub_one_eq_mod, hsOut]

/-- `primZeroToCoordOneGenProg` refines `primZeroToOneEquiv.trans primOneToCoordOneEquiv` on
seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
theorem primZeroToCoordOneGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsR totalBitsI : ℕ} {p : PrimZeroOneParams}
    {s₀ : Memory.State} (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0))
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : Fits w xR.val)
    (h1_seed :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay :
      let c := seeds.primOneToCoordOneEquiv
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream :
      Disjoint (routerScratchSet w p.topRouter) (triStreamSet w totalBitsI p.idTriTemplate))
    (hdisj_clmul :
      Disjoint (routerScratchSet w p.topRouter) (triClmulSet w p.idTriTemplate)) :
    let c := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀ (primZeroToCoordOneGenProg (p, (xL.val, xR.val)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      fun r t => r = ⟨c.node.val, c.id.val, c.quot.val⟩ ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  set c := seeds.primOneToCoordOneEquiv
    (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
  obtain ⟨hu1, hq, hid⟩ := primZeroOne_layout_coords seeds xL xR h0_seed hR_lay h1_seed hI_lay
  have hprimR_lt : xR.val >>> p.idTriTemplate.sOut < P.idCompRightUniv 1 := hq ▸ c.quot.isLt
  refine (primZeroToCoordOneGenProg_framedTriple (xL := xL.val) (xR := xR) (p := p)
    (routerLevelLayout_valid hR_lay) (fun _ => hxR_fit)
    (fun _ => xR.isLt.trans_le (le_two_pow_trinomialDeg _ _)) _ rfl
    (hu1 ▸ hI_lay.vp) hI_lay.tab hprimR_lt (hxR_fit.of_le (Nat.shiftRight_le _ _))
    (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hI_lay)
    hwf₀ hdisj_stream hdisj_clmul).mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  simp only [hr, c, ← hq, hid, ← hu1]

/-- `coordOneToPrimZeroGenProg` refines `(primZeroToOneEquiv.trans primOneToCoordOneEquiv).symm`
on seeds extracted via `extractNodeSeed` and `extractIdSeed`. -/
theorem coordOneToPrimZeroGenProg_refines {P : TreeSchedule} (seeds : P.SeedAssignment)
    {streamBase lvl0Off n_clmul w totalBitsI totalBitsR : ℕ} {p : PrimZeroOneParams}
    {c : P.LevelCoord 1} {s₀ : Memory.State}
    (h1_seed :
      P.idSeedOfNodeSeed (seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) c.node) =
        extractIdSeed P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
          n_clmul w s₀.mem)
    (hI_lay : let tp1 : TrinomialEvalParams :=
        { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
      IdLevelLayout P 1 streamBase (p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits)
        n_clmul w totalBitsI tp1 s₀)
    (h0_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase lvl0Off n_clmul w s₀.mem)
    (hR_lay : RouterLevelLayout P 0 streamBase lvl0Off n_clmul w totalBitsR p.topRouter s₀)
    (hxR_fit : let (_, _, xR0) :=
        (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
      Fits w xR0.val)
    (hdisj_stream :
      Disjoint (triScratchSet w p.idTriTemplate) (routerStreamSet w totalBitsR p.topRouter))
    (hdisj_clmul :
      Disjoint (triScratchSet w p.idTriTemplate) (routerClmulSet w p.topRouter))
    (hwf₀ : Memory.WellFormed w s₀) :
    let (_, xL0, xR0) := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple w s₀
      (coordOneToPrimZeroGenProg (p, ⟨c.node.val, c.id.val, c.quot.val⟩))
      (trinomialEvalCost tp1.halfLimbs tp1.kDeg + routerRoundCost p.topRouter)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      fun r t => r = (xL0.val, xR0.val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  rcases hp0 : (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c with
    ⟨u0, xL0, xR0⟩
  obtain rfl : u0 = ⟨0, P.numNodes_pos 0⟩ := Subsingleton.elim _ _
  simp only [hp0] at hxR_fit ⊢
  obtain rfl : seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv
      (⟨0, P.numNodes_pos 0⟩, (xL0, xR0))) = c := by
    simpa only [Equiv.trans_apply] using
      hp0 ▸ (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).apply_symm_apply c
  set c' := seeds.primOneToCoordOneEquiv
    (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL0, xR0)))
  obtain ⟨hu1, hq, hid⟩ := primZeroOne_layout_coords seeds xL0 xR0 h0_seed hR_lay h1_seed hI_lay
  have hxR_eq := hq.symm ▸
    Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft xR0.val p.idTriTemplate.sOut
  refine (coordOneToPrimZeroGenProg_framedTriple (U_I := P.idCompRightUniv 1) (p := p)
    (c := ⟨c'.node.val, c'.id.val, c'.quot.val⟩) (hq := c'.quot.isLt)
    hI_lay.vp hI_lay.tab (by simpa only [c', hq] using hxR_fit.of_le (Nat.shiftRight_le _ _))
    (c'.quot.isLt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hI_lay)
    (xR0.val &&& (2 ^ p.idTriTemplate.sOut - 1))
    (by simp only [c', hid, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
    (hxR_eq.symm ▸ xR0.isLt) (routerLevelLayout_valid hR_lay)
    (fun _ => hxR_eq.symm ▸ hxR_fit)
    (fun _ => (hxR_eq.symm ▸ xR0.isLt).trans_le (le_two_pow_trinomialDeg _ _))
    hdisj_stream hdisj_clmul hwf₀).mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
  simp only [hr, c', hxR_eq, Fin.eta, hu1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg

end
