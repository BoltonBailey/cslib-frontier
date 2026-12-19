/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.MPC.DPF.Tree
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level BGI GGM-tree DPF programs, PPT certificates, and typed equivalences

Word-level key generation, evaluation, single-server PIR query sampling, and padded dyadic hybrid
reductions for `CslibFrontier/Crypto/Protocols/MPC/DPF/Tree.lean`, together with uniform
strict-PPT certificates and exact equivalence theorems back to `treeDPF` and `treeDPFStepAdv`
(`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.dpfGenPairWord`, `Cslib.Crypto.Protocols.MPC.dpfEvalWord`,
  `Cslib.Crypto.Protocols.MPC.treeDPFKeyWord`, `Cslib.Crypto.Protocols.MPC.treeDPFPirZMod2KeyWord`,
  `Cslib.Crypto.Protocols.MPC.treeDPFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSampledKeyWord`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSampledWordReduction`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSampledWordChallenge`

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPT_treeDPFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_treeDPFSampledWordChallenge`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFSampledWordReduction_eq_challenge`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFWordReduction_eq_challenge`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_dpfGenPairWord`,
  `Cslib.Crypto.Protocols.MPC.dpfEvalWord_polyTime`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_treeDPFSampledKeyWord`
* `Cslib.Crypto.Protocols.MPC.eval_dpfGenPairWord`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFKeyWord`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFKeyWord_depth_zero`,
  `Cslib.Crypto.Protocols.MPC.mem_support_treeDPFKeyWord_level0_prefix`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFPirZMod2KeyWord_eq_take`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFPirZMod2KeyWord`,
  `Cslib.Crypto.Protocols.MPC.dpfEvalWord_eq`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFWordReduction_depth_zero`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFWordReduction_eq_stepAvg`

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998 (background context).
* E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015, and
  *Function Secret Sharing: Improvements and Extensions*, ACM CCS 2016 (background context).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Probability Turing.MultiTapeTM

/-! ### Pure word-level BGI GGM-tree routines and polynomial-time witnesses -/

private def dpfStepWordOut (κ : ℕ) (out : List Bool) (ctrl : Bool) (cw : List Bool)
    (dir : Bool) : List Bool × Bool :=
  if dir then
    (if ctrl then List.zipWith xor ((out.drop (κ + 1)).take κ) (cw.take κ)
      else (out.drop (κ + 1)).take κ,
     xor (out.getD (2 * κ + 1) false) (ctrl && cw.getD (κ + 1) false))
  else
    (if ctrl then List.zipWith xor (out.take κ) (cw.take κ) else out.take κ,
     xor (out.getD κ false) (ctrl && cw.getD κ false))

private def dpfCWWordFromOut (κ : ℕ) (outB outOther : List Bool) (keep : Bool) : List Bool :=
  (if keep then List.zipWith xor (outB.take κ) (outOther.take κ)
    else List.zipWith xor ((outB.drop (κ + 1)).take κ) ((outOther.drop (κ + 1)).take κ)) ++
  [if keep then xor (outB.getD κ false) (outOther.getD κ false)
    else xor (xor (outB.getD κ false) (outOther.getD κ false)) true,
   if keep then xor (xor (outB.getD (2 * κ + 1) false) (outOther.getD (2 * κ + 1) false)) true
    else xor (outB.getD (2 * κ + 1) false) (outOther.getD (2 * κ + 1) false)]

private def dpfGenTailStep (generator : List Bool → List Bool) (par : ℕ × List Bool)
    (st : (List Bool × Bool) × (List Bool × Bool) × List Bool) (i : ℕ) :
    (List Bool × Bool) × (List Bool × Bool) × List Bool :=
  let outB := generator st.fst.fst
  let outO := generator st.snd.fst.fst
  let keep := par.snd.getD i false
  let cw := dpfCWWordFromOut par.fst outB outO keep
  (dpfStepWordOut par.fst outB st.fst.snd cw keep,
   dpfStepWordOut par.fst outO st.snd.fst.snd cw keep,
   st.snd.snd ++ cw)

private def dpfGenTailWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (sOther : List Bool) (tOther : Bool)
    (α β : List Bool) : List Bool :=
  let fin := (List.range α.length).foldl (dpfGenTailStep generator (κ, α))
    ((sB, tB), (sOther, tOther), [])
  fin.snd.snd ++ List.zipWith xor (List.zipWith xor β fin.fst.fst) fin.snd.fst.fst

private def dpfPrefixStep (generator : List Bool → List Bool) (par : ℕ × List Bool × List Bool)
    (st : List Bool × Bool) (i : ℕ) : List Bool × Bool :=
  dpfStepWordOut par.fst (generator st.fst) st.snd
    ((par.snd.snd.drop (i * (par.fst + 2))).take (par.fst + 2))
    (par.snd.fst.getD i false)

private def dpfAdvancePrefixWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (α cwsPrefix : List Bool) (ω : ℕ) : List Bool × Bool :=
  (List.range ω).foldl (dpfPrefixStep generator (κ, α, cwsPrefix)) (sB, tB)

private def dpfAssembleTail (generator : List Bool → List Bool) (κ : ℕ)
    (stB : List Bool × Bool) (α β : List Bool) (ω : ℕ) (cwsPrefix prgOut : List Bool) :
    List Bool :=
  let cur := dpfAdvancePrefixWord generator κ stB.1 stB.2 α cwsPrefix ω
  let outB := generator cur.1
  let keep := α.getD ω false
  let cw := dpfCWWordFromOut κ outB prgOut keep
  let nextB := dpfStepWordOut κ outB cur.2 cw keep
  let nextO := dpfStepWordOut κ prgOut (!cur.2) cw keep
  cwsPrefix ++ cw ++
    dpfGenTailWord generator κ nextB.1 nextB.2 nextO.1 nextO.2 (α.drop (ω + 1)) β

private def treeDPFAssembleWord (generator : List Bool → List Bool) (κ : ℕ) (b : Bool)
    (α β : List Bool) (ω : ℕ) (sB cwsPrefix prgOut : List Bool) : List Bool :=
  sB ++ dpfAssembleTail generator κ (sB, b) α β ω cwsPrefix prgOut

/-- Word-level key-pair sampler for BGI's GGM-tree DPF with `Out = BitString κ` (`convert = id`),
returning `(encodeDPFTreeKey k₀, encodeDPFTreeKey k₁)`. -/
noncomputable def dpfGenPairWord (generator : List Bool → List Bool) (κ : ℕ) (α β : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let s₀ ← BitString.sampleList κ
  let s₁ ← BitString.sampleList κ
  let tail := dpfGenTailWord generator κ s₀ false s₁ true α β
  pure (s₀ ++ tail, s₁ ++ tail)

/-- Word-level evaluation of an encoded `BitString κ`-valued GGM-tree DPF key (`Out = BitString κ`,
`convert = id`) at party `b` and input word `x` of depth `d`. -/
def dpfEvalWord (generator : List Bool → List Bool) (κ d : ℕ) (b : Bool) (key x : List Bool) :
    List Bool :=
  let initSeed := key.take κ
  let cws := (key.drop κ).take (d * (κ + 2))
  let cwOut := (key.drop (κ + d * (κ + 2))).take κ
  let st := dpfAdvancePrefixWord generator κ initSeed b x cws d
  if st.2 then List.zipWith xor st.1 cwOut else st.1

/-- Word-level single-key sampler for BGI's GGM-tree DPF with `Out = BitString κ`
(`convert = id`). -/
noncomputable def treeDPFKeyWord (generator : List Bool → List Bool) (b : Bool)
    (α β : ℕ → List Bool) (κ : ℕ) : ProbComp (List Bool) := do
  let s₀ ← BitString.sampleList κ
  let s₁ ← BitString.sampleList κ
  pure ((if b then s₁ else s₀) ++
    dpfGenTailWord generator κ (if b then s₁ else s₀) b (if b then s₀ else s₁) (!b) (α κ) (β κ))

/-- Word-level single-server query sampler for 2-server PIR built on BGI's GGM-tree DPF over
`ZMod 2` (`convBit0`, seed length `κ + 1`). -/
noncomputable def treeDPFPirZMod2KeyWord (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α : ℕ → List Bool) (κ : ℕ) : ProbComp (List Bool) :=
  (fun w => w.take (κ + 1 + depth κ * (κ + 3) + 1)) <$>
    treeDPFKeyWord generator b (fun j => α (j - 1))
      (fun j => true :: List.replicate (j - 1) false) (κ + 1)

/-- Uniform strict-PPT word-level PRG distinguisher implementing the BGI GGM-tree DPF hybrid
reduction with a padded dyadic hop index `ω ← ProbComp.sampleDyadicIndex (depth κ)`. -/
noncomputable def treeDPFWordReduction (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher) : Distinguisher :=
  fun κ prgOut => do
    let ω ← ProbComp.sampleDyadicIndex (depth κ)
    if ω < depth κ then
      let sB ← BitString.sampleList κ
      let cwsPrefix ← BitString.sampleList (ω * (κ + 2))
      D κ (treeDPFAssembleWord generator κ b (α κ) (β κ) ω sB cwsPrefix prgOut)
    else
      pure false

/-- Party `b`'s encoded `BitString κ`-valued key for a target drawn by a sampler, followed by the
target's auxiliary word: draw `r ← sample κ`, generate the key for the point `point κ r` and the
payload `payload κ r` (`treeDPFKeyWord`), and append `aux κ r`. -/
@[expose] noncomputable def treeDPFSampledKeyWord (generator : List Bool → List Bool) (b : Bool)
    (sample : ℕ → ProbComp (List Bool)) (point payload aux : ℕ → List Bool → List Bool)
    (κ : ℕ) : ProbComp (List Bool) := do
  let r ← sample κ
  let key ← treeDPFKeyWord generator b (fun _ => point κ r) (fun _ => payload κ r) κ
  return key ++ aux κ r

/-- Uniform strict-PPT word-level PRG distinguisher for sampled targets: draw `r ← sample κ` and
run `treeDPFWordReduction` for the point `point κ r` and the payload `payload κ r`, appending
`aux κ r` to every key word handed to `D`. -/
@[expose] noncomputable def treeDPFSampledWordReduction (generator : List Bool → List Bool)
    (b : Bool) (depth : ℕ → ℕ) (sample : ℕ → ProbComp (List Bool))
    (point payload aux : ℕ → List Bool → List Bool) (D : Distinguisher) : Distinguisher :=
  fun κ prgOut => do
    let r ← sample κ
    treeDPFWordReduction generator b depth (fun _ => point κ r) (fun _ => payload κ r)
      (fun κ' word => D κ' (word ++ aux κ r)) κ prgOut

/-- Guarded front-end sampler for `treeDPFSampledWordReduction`: draws the target `r ← sample κ`
and dyadic hop index `ω`, returning `(true, (κ, assembledWord ++ aux κ r))` when `ω < depth κ`
and `(false, (0, []))` on padding indices. -/
noncomputable def treeDPFSampledWordChallenge (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (sample : ℕ → ProbComp (List Bool))
    (point payload aux : ℕ → List Bool → List Bool) (x : ℕ × List Bool) :
    ProbComp (Bool × (ℕ × List Bool)) := do
  let r ← sample x.1
  let ω ← ProbComp.sampleDyadicIndex (depth x.1)
  if ω < depth x.1 then
    let sB ← BitString.sampleList x.1
    let cwsPrefix ← BitString.sampleList (ω * (x.1 + 2))
    pure (true, (x.1,
      treeDPFAssembleWord generator x.1 b (point x.1 r) (payload x.1 r) ω sB cwsPrefix x.2 ++
        aux x.1 r))
  else
    pure (false, (0, []))

private theorem length_dpfStepWordOut_le (κ : ℕ) (out : List Bool) (ctrl : Bool)
    (cw : List Bool) (dir : Bool) : (dpfStepWordOut κ out ctrl cw dir).1.length ≤ κ := by
  dsimp only [dpfStepWordOut]
  cases dir <;> cases ctrl <;> simp

private theorem length_dpfCWWordFromOut_le (κ : ℕ) (outB outOther : List Bool) (keep : Bool) :
    (dpfCWWordFromOut κ outB outOther keep).length ≤ κ + 2 := by
  dsimp only [dpfCWWordFromOut]
  cases keep <;> simp

private abbrev encDPFTailState :
    ((List Bool × Bool) × (List Bool × Bool) × List Bool) ↪ List Bool :=
  encProd (encProd encBits encBool) (encProd (encProd encBits encBool) encBits)

private theorem dpfGenTailWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × (List Bool × Bool)) =>
        dpfGenTailWord generator x.1.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 x.1.2.1 x.1.2.2)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd (encProd encBits encBool) (encProd encBits encBool)))
      encBits := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits encBool) (encProd encBits encBool))
  have _ := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary encBits) (encL := encList encUnary)
    (encB := encDPFTailState) (encA := encUnary) (encIn := encIn)
    (par := fun x => (x.1.1, x.1.2.1)) (list := fun x => List.range x.1.2.1.length)
    (init := fun x => (x.2.1, x.2.2, ([] : List Bool)))
    (step := dpfGenTailStep generator)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt [dpfGenTailStep, dpfStepWordOut, dpfCWWordFromOut])
    (growth := fun x => 9 * x.1.1 + 12)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 9 * x.1.1 + 12) encIn encUnary)
        |>.polyBounded_length)
    (fun x st i _ => by
      simp only [encDPFTailState, dpfGenTailStep, length_encProd, encBits_apply,
        List.length_append, encBool_apply, List.length_singleton]
      grind [length_dpfStepWordOut_le, length_dpfCWWordFromOut_le])
  realize_ppt [dpfGenTailWord]

private theorem dpfAdvancePrefixWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × ℕ) =>
        dpfAdvancePrefixWord generator x.1.1 x.2.1.1 x.2.1.2 x.1.2.1 x.1.2.2 x.2.2)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd (encProd encBits encBool) encUnary))
      (encProd encBits encBool) := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits encBool) encUnary)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encBits encBits)) (encL := encList encUnary)
    (encB := encProd encBits encBool) (encA := encUnary) (encIn := encIn)
    (par := Prod.fst) (list := fun x => List.range x.2.2) (init := fun x => x.2.1)
    (step := dpfPrefixStep generator)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt [dpfPrefixStep, dpfStepWordOut])
    (growth := fun x => 2 * x.1.1 + 2)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 2 * x.1.1 + 2) encIn encUnary)
        |>.polyBounded_length)
    (fun x st i _ => by
      simp only [dpfPrefixStep, length_encProd, encBits_apply, encBool_apply,
        List.length_singleton]
      grind [length_dpfStepWordOut_le])

/-- Uniform strict-PPT certificate for `treeDPFSampledWordChallenge`. -/
@[program_certificate]
theorem isPPTOn_treeDPFSampledWordChallenge {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool (encProd encUnary encBits))
      (treeDPFSampledWordChallenge generator b depth sample point payload aux) := by
  have _ := dpfAdvancePrefixWord_polyTime hgen
  have _ := dpfGenTailWord_polyTime hgen
  realize_ppt [treeDPFSampledWordChallenge, treeDPFAssembleWord, dpfAssembleTail,
    dpfStepWordOut, dpfCWWordFromOut]

/-- Staged guarded-execution decomposition for `treeDPFSampledWordReduction`. -/
theorem eval_treeDPFSampledWordReduction_eq_challenge (generator : List Bool → List Bool)
    (b : Bool) (depth : ℕ → ℕ) (sample : ℕ → ProbComp (List Bool))
    (point payload aux : ℕ → List Bool → List Bool) (D : Distinguisher)
    (κ : ℕ) (prgOut : List Bool) :
    ProbComp.eval (treeDPFSampledWordReduction generator b depth sample point payload aux D κ
        prgOut) =
      ProbComp.eval (do
        let (ok, param, word) ←
          treeDPFSampledWordChallenge generator b depth sample point payload aux (κ, prgOut)
        let bit ← D param word
        pure (ok && bit)) := by
  simp only [treeDPFSampledWordReduction, treeDPFWordReduction, treeDPFSampledWordChallenge,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
  peel_binds r ω
  split_ifs
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Bool.true_and]
    peel_binds sB cwsPrefix
    exact (PMF.bind_pure _).symm
  · simp only [PMF.pure_bind, Bool.false_and, ProbComp.eval_pure]
    exact (PMF.bind_const _ _).symm

/-- Staged guarded-execution decomposition for `treeDPFWordReduction`. -/
theorem eval_treeDPFWordReduction_eq_challenge (generator : List Bool → List Bool)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (prgOut : List Bool) :
    ProbComp.eval (treeDPFWordReduction generator b depth α β D κ prgOut) =
      ProbComp.eval (do
        let (ok, param, word) ← treeDPFSampledWordChallenge generator b depth (fun _ => pure [])
          (fun m _ => α m) (fun m _ => β m) (fun _ _ => []) (κ, prgOut)
        let bit ← D param word
        pure (ok && bit)) := by
  rw [← eval_treeDPFSampledWordReduction_eq_challenge]
  simp only [treeDPFSampledWordReduction, ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_bind,
    List.append_nil]
  rfl

/-- **Uniform strict-PPT certificate for `treeDPFWordReduction`**: whenever `generator`, `depth`,
`α`, `β` are computable in deterministic polynomial time and `D` is a uniform strict-PPT
distinguisher, `treeDPFWordReduction generator b depth α β D` is a uniform strict-PPT
distinguisher. -/
@[program_certificate]
theorem isPPT_treeDPFWordReduction {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool} {D : Distinguisher}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hD : IsPPT encBool D) :
    IsPPT encBool (treeDPFWordReduction generator b depth α β D) := by
  have _ := isPPTOn_treeDPFSampledWordChallenge (sample := fun _ => pure [])
    (point := fun m _ => α m) (payload := fun m _ => β m) (aux := fun _ _ => [])
    b hgen hdepth (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (by realize_ppt : IsPPT encBool fun κ prgOut => do
      let (ok, param, word) ← treeDPFSampledWordChallenge generator b depth (fun _ => pure [])
        (fun m _ => α m) (fun m _ => β m) (fun _ _ => []) (κ, prgOut)
      let bit ← D param word
      pure (ok && bit)).congr fun κ prgOut =>
    (eval_treeDPFWordReduction_eq_challenge generator b depth α β D κ prgOut).symm

/-- **Uniform strict-PPT certificate for `dpfGenPairWord`**: generating an encoded BGI GGM-tree DPF
key pair on words is uniform strict PPT given a polynomial-time PRG. -/
@[program_certificate]
theorem isPPTOn_dpfGenPairWord {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits)
      fun p : ℕ × List Bool × List Bool => dpfGenPairWord generator p.1 p.2.1 p.2.2 := by
  have _ := dpfGenTailWord_polyTime hgen
  realize_ppt [dpfGenPairWord]

/-- **Polynomial-time certificate for `dpfEvalWord`**: evaluating an encoded BGI GGM-tree DPF key
on a word input is computable in deterministic polynomial time. -/
@[fun_prop]
theorem dpfEvalWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) (b : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        dpfEvalWord generator p.1.1 p.1.2 b p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBits := by
  have _ := dpfAdvancePrefixWord_polyTime hgen
  realize_ppt [dpfEvalWord]

/-- **Uniform strict-PPT certificate for `treeDPFSampledKeyWord`**: for a uniform strict-PPT target
sampler and point, payload and auxiliary maps computable in deterministic polynomial time, one
uniform strict-PPT program samples the key word followed by the auxiliary word. -/
theorem isPPTOn_treeDPFSampledKeyWord {generator : List Bool → List Bool} (b : Bool)
    {sample : ℕ → ProbComp (List Bool)} {point payload aux : ℕ → List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn encUnary encBits (treeDPFSampledKeyWord generator b sample point payload aux) := by
  have _ := dpfGenTailWord_polyTime hgen
  realize_ppt [treeDPFSampledKeyWord, treeDPFKeyWord]

/-! ### Exact equivalence between word-level and typed BGI GGM-tree routines -/

private theorem dpfCWOut_bitString_eq {κ : ℕ} (st₀ st₁ : DPFNode κ) (β : BitString κ) :
    dpfCWOut id st₀ st₁ β = β + st₀.seed + st₁.seed := by
  dsimp only [dpfCWOut, id_eq]
  cases st₁.ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, BitString.neg_eq_self, sub_eq_add_neg]

private theorem dpfGenTail_bitString_comm {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ) (α : Fin n → Bool) (β : BitString κ),
      dpfGenTail prg id st₀ st₁ α β = dpfGenTail prg id st₁ st₀ α β
  | 0, st₀, st₁, _, β => by
    simp only [dpfGenTail, dpfCWOut_bitString_eq, Prod.mk.injEq, true_and]
    abel
  | _ + 1, st₀, st₁, α, β => by
    dsimp only [dpfGenTail]
    rw [dpfGenCW_comm prg st₀.seed st₁.seed (α 0),
      dpfGenTail_bitString_comm prg _ _ (Fin.tail α) β]

private theorem ofFn_take_prg {κ : ℕ} (w : BitString (2 * κ + 2)) :
    (List.ofFn w).take κ = List.ofFn (BitString.ofList κ ((List.ofFn w).take κ)) :=
  (BitString.ofFn_ofList (by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)])).symm

private theorem ofFn_drop_take_prg {κ : ℕ} (w : BitString (2 * κ + 2)) :
    ((List.ofFn w).drop (κ + 1)).take κ =
      List.ofFn (BitString.ofList κ (((List.ofFn w).drop (κ + 1)).take κ)) :=
  (BitString.ofFn_ofList (by
    rw [List.length_take, List.length_drop, List.length_ofFn, Nat.min_eq_left (by omega)])).symm

private theorem dpfStepWordOut_eq {κ : ℕ} (out : BitString (2 * κ + 2)) (ctrl : Bool)
    (cw : DPFCW κ) (dir : Bool) :
    dpfStepWordOut κ (List.ofFn out) ctrl (encodeDPFCW cw) dir =
      ((dpfStepOut (prgOutEquiv κ out) ctrl cw dir).seed |> List.ofFn,
       (dpfStepOut (prgOutEquiv κ out) ctrl cw dir).ctrl) := by
  dsimp only [dpfStepWordOut, dpfStepOut, prgOutEquiv, Equiv.coe_fn_mk]
  have hcw : (encodeDPFCW cw).take κ = List.ofFn cw.seedCW ∧
      (encodeDPFCW cw).getD κ false = cw.ctrlL ∧
      (encodeDPFCW cw).getD (κ + 1) false = cw.ctrlR := by
    simp [encodeDPFCW, List.getD_eq_getElem?_getD]
  cases dir <;> cases ctrl <;>
    simp only [hcw, ↓reduceIte, Bool.false_eq_true,
      BitString.ofFn_add, ← ofFn_take_prg, ← ofFn_drop_take_prg]

section WordEquivHelpers

variable (generator : List Bool → List Bool)
variable (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
include hlen

private theorem generator_ofFn_eq {κ : ℕ} (s : BitString κ) :
    generator (List.ofFn s) =
      List.ofFn (BitString.ofList (2 * κ + 2) (generator (List.ofFn s))) :=
  (BitString.ofFn_ofList (by simp [hlen])).symm

private theorem dpfStepWordOut_generator_eq {κ : ℕ} (st : DPFNode κ) (cw : DPFCW κ) (dir : Bool) :
    dpfStepWordOut κ (generator (List.ofFn st.seed)) st.ctrl (encodeDPFCW cw) dir =
      ((dpfStep (wordPRG generator κ) st cw dir).seed |> List.ofFn,
       (dpfStep (wordPRG generator κ) st cw dir).ctrl) := by
  conv_lhs => rw [generator_ofFn_eq generator hlen st.seed]
  exact dpfStepWordOut_eq _ st.ctrl cw dir

private theorem dpfCWWordFromOut_eq {κ : ℕ} (sB : BitString κ) (outOther : BitString (2 * κ + 2))
    (keep : Bool) :
    dpfCWWordFromOut κ (generator (List.ofFn sB)) (List.ofFn outOther) keep =
      encodeDPFCW (dpfCWFromOut (wordPRG generator κ) sB (prgOutEquiv κ outOther) keep) := by
  conv_lhs => rw [generator_ofFn_eq generator hlen sB]
  dsimp only [dpfCWWordFromOut, dpfCWFromOut, encodeDPFCW]
  rw [show wordPRG generator κ sB =
      prgOutEquiv κ (BitString.ofList (2 * κ + 2) (generator (List.ofFn sB))) from rfl]
  dsimp only [prgOutEquiv, Equiv.coe_fn_mk]
  cases keep <;>
    simp only [↓reduceIte, Bool.false_eq_true, BitString.ofFn_add, ← ofFn_drop_take_prg,
      ← ofFn_take_prg]

private theorem dpfGenTailStep_eq {κ : ℕ} (stB stO : DPFNode κ) (α acc : List Bool) (i : ℕ) :
    let keep := α.getD i false
    let cw := dpfGenCW (wordPRG generator κ) stB.seed stO.seed keep
    dpfGenTailStep generator (κ, α)
        ((List.ofFn stB.seed, stB.ctrl), (List.ofFn stO.seed, stO.ctrl), acc) i =
      ((List.ofFn (dpfStep (wordPRG generator κ) stB cw keep).seed,
        (dpfStep (wordPRG generator κ) stB cw keep).ctrl),
       (List.ofFn (dpfStep (wordPRG generator κ) stO cw keep).seed,
        (dpfStep (wordPRG generator κ) stO cw keep).ctrl),
       acc ++ encodeDPFCW cw) := by
  dsimp only [dpfGenTailStep]
  have hcw : dpfCWWordFromOut κ (generator (List.ofFn stB.seed))
      (generator (List.ofFn stO.seed)) (α.getD i false) =
      encodeDPFCW (dpfGenCW (wordPRG generator κ) stB.seed stO.seed (α.getD i false)) := by
    conv_lhs => rw [generator_ofFn_eq generator hlen stO.seed]
    exact dpfCWWordFromOut_eq generator hlen stB.seed _ (α.getD i false)
  rw [hcw, dpfStepWordOut_generator_eq generator hlen stB,
    dpfStepWordOut_generator_eq generator hlen stO]

private theorem dpfGenTailStep_foldl_eq {κ : ℕ} :
    ∀ {n : ℕ} (stB stO : DPFNode κ) (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (acc : List Bool),
      let fin := (List.range n).foldl (dpfGenTailStep generator (κ, α))
        ((List.ofFn stB.seed, stB.ctrl), (List.ofFn stO.seed, stO.ctrl), acc)
      let res := dpfGenTail (wordPRG generator κ) id stB stO (BitString.ofList n α) β
      fin.snd.snd ++ List.zipWith xor (List.zipWith xor (List.ofFn β) fin.fst.fst)
          fin.snd.fst.fst =
        acc ++ (List.ofFn fun i => encodeDPFCW (res.fst i)).flatten ++ List.ofFn res.snd
  | 0, stB, stO, _, _, β, acc => by
    dsimp only [List.range_zero, List.foldl_nil, dpfGenTail]
    rw [List.ofFn_zero, List.flatten_nil, List.append_nil, dpfCWOut_bitString_eq,
      show (xor : Bool → Bool → Bool) = Bool.xor from rfl, ← BitString.ofFn_add,
      ← BitString.ofFn_add]
  | _ + 1, _, _, [], hα, _, _ => by simp at hα
  | _ + 1, stB, stO, a₀ :: αtl, hα, β, acc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
    set cw := dpfGenCW (wordPRG generator κ) stB.seed stO.seed a₀
    dsimp only
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      show (fun x y => dpfGenTailStep generator (κ, a₀ :: αtl) x y.succ) =
        dpfGenTailStep generator (κ, αtl) from rfl,
      dpfGenTailStep_eq generator hlen stB stO (a₀ :: αtl) acc 0]
    simp only [List.getD_cons_zero]
    rw [dpfGenTailStep_foldl_eq (dpfStep (wordPRG generator κ) stB cw a₀)
      (dpfStep (wordPRG generator κ) stO cw a₀) αtl hα β (acc ++ encodeDPFCW cw)]
    simp only [dpfGenTail, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
      List.append_assoc]
    rfl

private theorem dpfGenTailWord_eq {κ n : ℕ} (stB stO : DPFNode κ) (α : List Bool)
    (hα : α.length = n) (β : BitString κ) :
    dpfGenTailWord generator κ (List.ofFn stB.seed) stB.ctrl (List.ofFn stO.seed) stO.ctrl
        α (List.ofFn β) =
      let res := dpfGenTail (wordPRG generator κ) id stB stO (BitString.ofList n α) β
      (List.ofFn fun i => encodeDPFCW (res.fst i)).flatten ++ List.ofFn res.snd := by
  simpa only [dpfGenTailWord, hα, List.nil_append] using
    dpfGenTailStep_foldl_eq generator hlen stB stO α hα β []

end WordEquivHelpers

/-- `dpfGenPairWord` denotes the encoded key-pair distribution of `treeDPF` for
`Out = BitString κ` (`convert = id`). -/
theorem eval_dpfGenPairWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (κ d : ℕ) (α β : List Bool) (hα : α.length = d) (hβ : β.length = κ) :
    ProbComp.eval (dpfGenPairWord generator κ α β) =
      (ProbComp.eval ((treeDPF (wordPRG generator κ) id).gen
        (BitString.ofList d α) (BitString.ofList κ β))).map
        (Prod.map encodeDPFTreeKey encodeDPFTreeKey) := by
  simp only [dpfGenPairWord, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform,
    PMF.bind_map, PMF.map_bind, Function.comp_def]
  peel_binds s₀ s₁
  have htail := dpfGenTailWord_eq generator hlen ⟨s₀, false⟩ ⟨s₁, true⟩ α hα (BitString.ofList κ β)
  rw [BitString.ofFn_ofList hβ] at htail
  simp [encodeDPFTreeKey, htail, List.append_assoc]

/-- `treeDPFKeyWord` denotes the encoded single-key distribution of `treeDPF` for
`Out = BitString κ` (`convert = id`). -/
theorem eval_treeDPFKeyWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (α β : ℕ → List Bool) (κ n : ℕ)
    (hα : (α κ).length = n) (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDPFKeyWord generator b α β κ) =
      (ProbComp.eval (treeDPFKeyProg (wordPRG generator κ) id b
        (BitString.ofList n (α κ)) (BitString.ofList κ (β κ)))).map encodeDPFTreeKey := by
  rw [eval_treeDPFKeyProg]
  simp only [treeDPFKeyWord, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform,
    PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
  peel_binds s₀ s₁
  cases b
  · have htail := dpfGenTailWord_eq generator hlen ⟨s₀, false⟩ ⟨s₁, true⟩ (α κ) hα
      (BitString.ofList κ (β κ))
    rw [BitString.ofFn_ofList hβ] at htail
    simp [encodeDPFTreeKey, htail, List.append_assoc]
  · have htail := dpfGenTailWord_eq generator hlen ⟨s₁, true⟩ ⟨s₀, false⟩ (α κ) hα
      (BitString.ofList κ (β κ))
    rw [BitString.ofFn_ofList hβ, dpfGenTail_bitString_comm] at htail
    simp [encodeDPFTreeKey, htail, List.append_assoc]

/-- At depth `0` (`(α κ).length = 0`), `treeDPFKeyWord` evaluates identically to a uniform
`2 * κ`-bit string regardless of `generator`. -/
theorem eval_treeDPFKeyWord_depth_zero (generator : List Bool → List Bool)
    (b : Bool) (α β : ℕ → List Bool) (κ : ℕ) (hα : (α κ).length = 0)
    (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDPFKeyWord generator b α β κ) =
      BitString.uniformList (κ + 0 * (κ + 2) + κ) := by
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [BitString.uniformList_add]
  simp only [treeDPFKeyWord, dpfGenTailWord, hα, List.range_zero, List.foldl_nil, List.nil_append,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList,
    PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hshift (sB : BitString κ) :
      ((PMF.uniformOfFintype (BitString κ)).bind fun sO =>
        PMF.pure (List.ofFn sB ++ List.zipWith xor (List.zipWith xor (β κ) (List.ofFn sB))
          (List.ofFn sO))) =
      (PMF.uniformOfFintype (BitString κ)).map fun sO => List.ofFn sB ++ List.ofFn sO := by
    relabel_uniform (Equiv.addLeft (BitString.ofList κ (β κ) + sB)) with sO
    rw [Function.comp_def, Equiv.coe_addLeft, ← BitString.ofFn_ofList hβ, BitString.ofList_ofFn,
      show (xor : Bool → Bool → Bool) = Bool.xor from rfl, ← BitString.ofFn_add,
      ← BitString.ofFn_add]
  cases b
  · peel_binds s₀
    simpa only [Bool.false_eq_true, ↓reduceIte] using hshift s₀
  · rw [PMF.bind_comm]
    peel_binds s₁
    simpa only [↓reduceIte] using hshift s₁

private theorem dpfGenTailStep_foldl_prefix (generator : List Bool → List Bool)
    (par : ℕ × List Bool) :
    ∀ (l : List ℕ) (st : (List Bool × Bool) × (List Bool × Bool) × List Bool),
      ∃ tail : List Bool,
        (l.foldl (dpfGenTailStep generator par) st).snd.snd = st.snd.snd ++ tail
  | [], _ => ⟨[], (List.append_nil _).symm⟩
  | i :: l, st => by
    obtain ⟨tail, htail⟩ := dpfGenTailStep_foldl_prefix generator par l
      (dpfGenTailStep generator par st i)
    exact ⟨dpfCWWordFromOut par.fst (generator st.fst.fst) (generator st.snd.fst.fst)
        (par.snd.getD i false) ++ tail, by
      simpa only [List.foldl_cons, dpfGenTailStep, List.append_assoc] using htail⟩

/-- When `1 ≤ (α κ).length` and `generator` stretches `κ`-bit seeds to `2 * κ + 2` bits, every
key in `(ProbComp.eval (treeDPFKeyWord generator b α β κ)).support` begins with a `κ`-bit root
seed followed by the `(κ + 2)`-bit level-`0` correction word
`encodeDPFCW (dpfGenCW (wordPRG generator κ) sB sO ((α κ).getD 0 false))`, independently of `β`
and `(α κ).drop 1`. -/
theorem mem_support_treeDPFKeyWord_level0_prefix (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (α β : ℕ → List Bool) (κ : ℕ) (hα : 1 ≤ (α κ).length)
    {key : List Bool}
    (hmem : key ∈ (ProbComp.eval (treeDPFKeyWord generator b α β κ)).support) :
    ∃ sB sO : BitString κ, ∃ rest : List Bool,
      key = List.ofFn sB ++
        encodeDPFCW (dpfGenCW (wordPRG generator κ) sB sO ((α κ).getD 0 false)) ++ rest := by
  dsimp only [treeDPFKeyWord] at hmem
  supp_cases hmem with ⟨w₀, hw₀, w₁, hw₁, hkey⟩
  simp only [BitString.eval_sampleList, BitString.uniformList] at hw₀ hw₁
  supp_cases hw₀ with ⟨s₀, rfl⟩
  supp_cases hw₁ with ⟨s₁, rfl⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (α κ).length ≠ 0)
  let sB : BitString κ := if b then s₁ else s₀
  let sO : BitString κ := if b then s₀ else s₁
  have hsB : (if b then List.ofFn s₁ else List.ofFn s₀) = List.ofFn sB := by cases b <;> rfl
  have hsO : (if b then List.ofFn s₀ else List.ofFn s₁) = List.ofFn sO := by cases b <;> rfl
  obtain ⟨tail, htail⟩ := dpfGenTailStep_foldl_prefix generator (κ, α κ)
    ((List.range m).map (· + 1)) (dpfGenTailStep generator (κ, α κ)
      ((List.ofFn sB, b), (List.ofFn sO, !b), []) 0)
  refine ⟨sB, sO, ?_, ?eq⟩
  case eq =>
    rw [hkey, hsB, dpfGenTailWord, hm, hsO, List.range_succ_eq_map, List.foldl_cons]
    dsimp only
    rw [htail, dpfGenTailStep_eq generator hlen ⟨sB, b⟩ ⟨sO, !b⟩ (α κ) [] 0, List.nil_append]
    simp only [List.append_assoc]
    rfl

private theorem dpfGenTail_convBit0 {κ : ℕ}
    (prg : PRG.Generator (BitString (κ + 1))
      ((BitString (κ + 1) × Bool) × (BitString (κ + 1) × Bool))) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode (κ + 1)) (α : Fin n → Bool) (β : BitString (κ + 1)),
      (dpfGenTail prg (convBit0 κ) st₀ st₁ α (convBit0 κ β)).fst =
        (dpfGenTail prg id st₀ st₁ α β).fst ∧
      decide ((dpfGenTail prg (convBit0 κ) st₀ st₁ α (convBit0 κ β)).snd = 1) =
        (dpfGenTail prg id st₀ st₁ α β).snd 0
  | 0, ⟨s₀, _⟩, ⟨s₁, c₁⟩, _, β =>
    ⟨rfl, by
      dsimp only [dpfGenTail, dpfCWOut, convBit0, id_eq]
      cases c₁ <;> simp only [↓reduceIte, Bool.false_eq_true, BitString.neg_eq_self,
        sub_eq_add_neg, Pi.add_apply] <;>
        rcases _ : β 0 with _ | _ <;> rcases _ : s₀ 0 with _ | _ <;> rcases _ : s₁ 0 with _ | _ <;>
        rfl⟩
  | _ + 1, st₀, st₁, α, β =>
    let cw := dpfGenCW prg st₀.seed st₁.seed (α 0)
    let ih := dpfGenTail_convBit0 prg (dpfStep prg st₀ cw (α 0)) (dpfStep prg st₁ cw (α 0))
      (Fin.tail α) β
    ⟨by
      dsimp only [dpfGenTail]
      rw [ih.left], ih.right⟩

/-- `treeDPFPirZMod2KeyWord` is the prefix truncation of `treeDPFKeyWord` at seed length
`κ + 1`. -/
theorem eval_treeDPFPirZMod2KeyWord_eq_take (generator : List Bool → List Bool)
    (b : Bool) (depth : ℕ → ℕ) (α : ℕ → List Bool) (κ : ℕ) :
    ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ) =
      (ProbComp.eval (treeDPFKeyWord generator b (fun j => α (j - 1))
        (fun j => if j = 0 then [] else true :: List.replicate (j - 1) false) (κ + 1))).map
        (fun w => w.take (κ + 1 + depth κ * (κ + 3) + 1)) := by
  simp [treeDPFPirZMod2KeyWord, treeDPFKeyWord, ProbComp.eval_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

/-- `treeDPFPirZMod2KeyWord` denotes the encoded single-server query distribution of 2-server PIR
(`TwoPartyDPF.toPIRScheme`) built on `treeDPF` over `ZMod 2` with `convBit0` and seed length
`κ + 1`. -/
theorem eval_treeDPFPirZMod2KeyWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α : ℕ → List Bool) (κ : ℕ)
    (hα : (α κ).length = depth κ) :
    ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ) =
      (ProbComp.eval (((treeDPF (wordPRG generator (κ + 1)) (convBit0 κ)).toPIRScheme
          (M := ZMod 2)).serverQuery b (BitString.ofList (depth κ) (α κ)))).map
        encodeDPFTreeKeyZMod2 := by
  have hβ0 :
      convBit0 κ (BitString.ofList (κ + 1) (true :: List.replicate κ false)) = (1 : ZMod 2) := rfl
  rw [treeDPFPirZMod2KeyWord, ProbComp.eval_map,
    eval_treeDPFKeyWord generator hlen b (fun j => α (j - 1))
      (fun j => true :: List.replicate (j - 1) false) (κ + 1) (depth κ)
      (by simp [hα]) (by simp),
    eval_treeDPFKeyProg, PIR.IndexedScheme.eval_serverQuery, TwoPartyDPF.toPIRScheme]
  simp only [treeDPF, treeDPFGenOfSeeds, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_comp, PMF.map_bind, Function.comp_def]
  peel_binds s₀ s₁
  simp only [PMF.pure_map, Nat.add_sub_cancel]
  apply congrArg PMF.pure
  set α' := BitString.ofList (depth κ) (α κ)
  set β' := BitString.ofList (κ + 1) (true :: List.replicate κ false)
  set tId := dpfGenTail (wordPRG generator (κ + 1)) id ⟨s₀, false⟩ ⟨s₁, true⟩ α' β'
  set tZ := dpfGenTail (wordPRG generator (κ + 1)) (convBit0 κ) ⟨s₀, false⟩ ⟨s₁, true⟩ α' 1
  have htail : tZ.1 = tId.1 ∧ decide (tZ.2 = 1) = tId.2 0 := by
    simpa only [tId, tZ, hβ0] using
      dpfGenTail_convBit0 (wordPRG generator (κ + 1)) ⟨s₀, false⟩ ⟨s₁, true⟩ α' β'
  have htake (init : BitString (κ + 1)) :
      (encodeDPFTreeKey ⟨init, tId.1, tId.2⟩).take (κ + 1 + depth κ * (κ + 3) + 1) =
        encodeDPFTreeKeyZMod2 ⟨init, tZ.1, tZ.2⟩ := by
    have hplen : (List.ofFn init ++ (List.ofFn fun i => encodeDPFCW (tId.1 i)).flatten).length =
        κ + 1 + depth κ * (κ + 3) := by
      rw [List.length_append, List.length_ofFn, length_flatten_encodeDPFCW]
    dsimp only [encodeDPFTreeKey, encodeDPFTreeKeyZMod2]
    rw [List.take_append, hplen, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.ofFn_succ (f := tId.2), List.take_succ_cons, List.take_zero, htail.2, htail.1]
  cases b <;> exact htake _

section WordAdvanceHelpers

variable (generator : List Bool → List Bool)
variable (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
include hlen

private theorem dpfAdvancePrefixWord_step {κ : ℕ} (st : DPFNode κ) (a₀ : Bool) (αtl : List Bool)
    (cw₀ : DPFCW κ) (cwsRest : List Bool) (ω' : ℕ) :
    dpfAdvancePrefixWord generator κ (List.ofFn st.seed) st.ctrl (a₀ :: αtl)
        (encodeDPFCW cw₀ ++ cwsRest) (ω' + 1) =
      dpfAdvancePrefixWord generator κ
        (List.ofFn (dpfStep (wordPRG generator κ) st cw₀ a₀).seed)
        (dpfStep (wordPRG generator κ) st cw₀ a₀).ctrl αtl cwsRest ω' := by
  dsimp only [dpfAdvancePrefixWord]
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hhead : dpfPrefixStep generator (κ, a₀ :: αtl, encodeDPFCW cw₀ ++ cwsRest)
      (List.ofFn st.seed, st.ctrl) 0 =
      (List.ofFn (dpfStep (wordPRG generator κ) st cw₀ a₀).seed,
       (dpfStep (wordPRG generator κ) st cw₀ a₀).ctrl) := by
    simp only [dpfPrefixStep, Nat.zero_mul, List.drop_zero, List.getD_cons_zero]
    rw [List.take_left' (length_encodeDPFCW cw₀)]
    exact dpfStepWordOut_generator_eq generator hlen st cw₀ a₀
  rw [hhead]
  congr 1
  funext s i
  simp only [dpfPrefixStep, List.getD_cons_succ]
  rw [show (i + 1) * (κ + 2) = (κ + 2) + i * (κ + 2) by ring, ← List.drop_drop,
    List.drop_left' (length_encodeDPFCW cw₀)]

private theorem dpfAdvancePrefixWord_eq {κ : ℕ} :
    ∀ {d : ℕ} (st : DPFNode κ) (cws : Fin d → DPFCW κ) (x : BitString d),
      dpfAdvancePrefixWord generator κ (List.ofFn st.seed) st.ctrl (List.ofFn x)
          (List.ofFn fun i => encodeDPFCW (cws i)).flatten d =
        (List.ofFn (dpfEvalState (wordPRG generator κ) st cws x).seed,
         (dpfEvalState (wordPRG generator κ) st cws x).ctrl)
  | 0, _, _, _ => rfl
  | _ + 1, st, cws, x => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons,
      dpfAdvancePrefixWord_step generator hlen]
    exact dpfAdvancePrefixWord_eq _ (Fin.tail cws) (Fin.tail x)

private theorem eval_assemble_bind_eq_stepAdv {κ : ℕ} (b : Bool) (prgOut : BitString (2 * κ + 2)) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DPFNode κ) (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (f : List Bool → PMF Bool),
      (BitString.uniformList (ω.val * (κ + 2))).bind (fun cwsPrefix =>
        f (dpfAssembleTail generator κ (List.ofFn stB.seed, stB.ctrl) α (List.ofFn β)
          ω.val cwsPrefix (List.ofFn prgOut))) =
      treeDPFStepAdv b (wordPRG generator κ) id ω stB (BitString.ofList n α) β
        (fun tail => f ((List.ofFn fun i => encodeDPFCW (tail.1 i)).flatten ++ List.ofFn tail.2))
        (prgOutEquiv κ prgOut)
  | 0, ω, _, _, _, _, _ => Fin.elim0 ω
  | _ + 1, _, _, [], hα, _, _ => by simp at hα
  | _ + 1, ω, stB, a₀ :: αtl, hα, β, f => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
    rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
    · simp only [Fin.val_zero, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
        dpfAssembleTail, dpfAdvancePrefixWord, List.range_zero, List.foldl_nil,
        List.getD_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
        List.nil_append, treeDPFStepAdv, Fin.cases_zero]
      set cw := dpfCWFromOut (wordPRG generator κ) stB.seed (prgOutEquiv κ prgOut) a₀
      rw [dpfCWWordFromOut_eq generator hlen stB.seed prgOut a₀,
        dpfStepWordOut_generator_eq generator hlen stB cw a₀,
        dpfStepWordOut_eq prgOut (!stB.ctrl) cw a₀,
        dpfGenTailWord_eq generator hlen _ _ αtl hα β]
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons, List.append_assoc]
      cases b
      · rfl
      · simp only [↓reduceIte]
        rw [dpfGenTail_bitString_comm]
        rfl
    · simp only [Fin.val_succ, treeDPFStepAdv, Fin.cases_succ]
      rw [show (ω'.val + 1) * (κ + 2) = (κ + 2) + ω'.val * (κ + 2) by ring,
        BitString.uniformList_add, ← map_encodeDPFCW_uniform κ, PMF.bind_bind, PMF.bind_map]
      peel_binds cw₀
      dsimp only [Function.comp_def]
      rw [PMF.bind_map]
      convert eval_assemble_bind_eq_stepAdv b prgOut ω'
        (dpfStep (wordPRG generator κ) stB cw₀ a₀) αtl hα β
        (fun rest => f (encodeDPFCW cw₀ ++ rest)) using 1
      · peel_binds cwsRest
        dsimp only [Function.comp_def, dpfAssembleTail]
        rw [dpfAdvancePrefixWord_step generator hlen stB a₀ αtl cw₀ cwsRest ω'.val]
        simp only [List.getD_cons_succ, List.drop_succ_cons, List.append_assoc]
      · congr 1
        funext tail
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
          List.append_assoc]

end WordAdvanceHelpers

/-- Word-level DPF evaluation on an encoded key matches `treeDPF.eval` for `Out = BitString κ`
(`convert = id`). -/
theorem dpfEvalWord_eq {κ d : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (k : DPFTreeKey κ d (BitString κ)) (x : BitString d) :
    dpfEvalWord generator κ d b (encodeDPFTreeKey k) (List.ofFn x) =
      List.ofFn ((treeDPF (wordPRG generator κ) id).eval b k x) := by
  dsimp only [dpfEvalWord, treeDPF, dpfLeafShare, id_eq]
  rw [show (encodeDPFTreeKey k).take κ = List.ofFn k.initSeed by
      rw [encodeDPFTreeKey, List.append_assoc, List.take_left' (by simp)],
    show ((encodeDPFTreeKey k).drop κ).take (d * (κ + 2)) =
        (List.ofFn fun i => encodeDPFCW (k.cws i)).flatten by
      rw [encodeDPFTreeKey, List.append_assoc, List.drop_left' (by simp),
        List.take_left' (length_flatten_encodeDPFCW k.cws)],
    show ((encodeDPFTreeKey k).drop (κ + d * (κ + 2))).take κ = List.ofFn k.cwOut by
      rw [encodeDPFTreeKey,
        List.drop_left' (by rw [List.length_append, List.length_ofFn, length_flatten_encodeDPFCW]),
        List.take_of_length_le (by simp)],
    dpfAdvancePrefixWord_eq generator hlen ⟨k.initSeed, b⟩ k.cws x]
  cases b <;> cases (dpfEvalState (wordPRG generator κ) ⟨k.initSeed, _⟩ k.cws x).ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, BitString.neg_eq_self, add_zero, BitString.ofFn_add]

/-- At depth `0`, `treeDPFWordReduction` always outputs `false`. -/
theorem eval_treeDPFWordReduction_depth_zero (generator : List Bool → List Bool)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (h0 : depth κ = 0) (prgOut : List Bool) :
    ProbComp.eval (treeDPFWordReduction generator b depth α β D κ prgOut) = PMF.pure false := by
  simp only [treeDPFWordReduction, h0, Nat.not_lt_zero, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure]
  exact PMF.bind_const _ _

/-- Exact pointwise decomposition of `treeDPFWordReduction` into the uniform `Fin (depth κ)`
average of `treeDPFStepAdv` (with weight `depth κ / dyadicSize (depth κ)`) plus the padding
weight returning `false`. -/
theorem eval_treeDPFWordReduction_eq_stepAvg
    (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) [NeZero (depth κ)]
    (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ)
    (prgOut : BitString (2 * κ + 2)) (r : Bool) :
    ProbComp.eval (treeDPFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      ((depth κ : ENNReal) / (dyadicSize (depth κ) : ENNReal)) *
        ((PMF.uniformOfFintype (Fin (depth κ))).bind fun ω =>
          (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
            treeDPFStepAdv b (wordPRG generator κ) id ω ⟨sB, b⟩
              (BitString.ofList (depth κ) (α κ)) (BitString.ofList κ (β κ))
              (fun tail => ProbComp.eval (D κ (encodeDPFTreeKey
                { initSeed := sB, cws := tail.fst, cwOut := tail.snd })))
              (prgOutEquiv κ prgOut)) r +
      ((dyadicSize (depth κ) - depth κ : ℕ) : ENNReal) / (dyadicSize (depth κ) : ENNReal) *
        PMF.pure false r := by
  set m := depth κ
  set M := dyadicSize m
  let step : Fin m → PMF Bool := fun ω =>
    (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      treeDPFStepAdv b (wordPRG generator κ) id ω ⟨sB, b⟩ (BitString.ofList m (α κ))
        (BitString.ofList κ (β κ))
        (fun tail => ProbComp.eval (D κ (encodeDPFTreeKey
          { initSeed := sB, cws := tail.fst, cwOut := tail.snd })))
        (prgOutEquiv κ prgOut)
  have hstep_eq (ω : Fin m) :
      ProbComp.eval (do
        let sB ← BitString.sampleList κ
        let cwsPrefix ← BitString.sampleList (ω.val * (κ + 2))
        D κ (treeDPFAssembleWord generator κ b (α κ) (β κ) ω.val sB cwsPrefix
          (List.ofFn prgOut))) = step ω := by
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, step]
    change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
    rw [PMF.bind_map]
    peel_binds sB
    dsimp only [Function.comp_def, treeDPFAssembleWord]
    conv_lhs => rw [← BitString.ofFn_ofList hβ]
    simpa only [encodeDPFTreeKey, List.append_assoc] using
      eval_assemble_bind_eq_stepAdv generator hlen b prgOut ω ⟨sB, b⟩ (α κ) hα
        (BitString.ofList κ (β κ)) (fun rest => ProbComp.eval (D κ (List.ofFn sB ++ rest)))
  have hlhs : ProbComp.eval (treeDPFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      (M : ENNReal)⁻¹ * ∑ j : Fin M,
        (if h : j.val < m then (step ⟨j.val, h⟩) r else PMF.pure false r) := by
    simp only [treeDPFWordReduction, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin,
      Finset.mul_sum, Function.comp_def]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    split_ifs with h
    · rw [hstep_eq ⟨j.val, h⟩]
    · simp [ProbComp.eval_pure]
  have hred : ((PMF.uniformOfFintype (Fin m)).bind step) r =
      (m : ENNReal)⁻¹ * ∑ i : Fin m, (step i) r := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin,
      Finset.mul_sum]
  rw [hlhs, sum_fin_dyadic_split (lt_dyadicSize m).le (fun i => (step i) r) (PMF.pure false r),
    mul_add]
  congr 1
  · rw [hred, div_eq_mul_inv, mul_right_comm (m : ENNReal), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m),
      one_mul, mul_comm]
  · rw [div_eq_mul_inv, mul_right_comm, mul_comm (M : ENNReal)⁻¹]

end Cslib.Crypto.Protocols.MPC
