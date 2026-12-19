/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.UniformNat
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Two-party distributed point functions and GGM-tree steps

Intermediate formalization of two-party additive distributed point functions (DPFs), the
induced two-server `Cslib.Crypto.Protocols.PIR.Scheme` bridge, and asymptotic uniform
strict-PPT key-indistinguishability steps (`#5293`), with Boyle–Gilboa–Ishai (EUROCRYPT 2015 /
CCS 2016) and [Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998] as
background context:

1. **Point functions, two-party additive DPF, and `PIR.Scheme` bridge (`pointFn`, `TwoPartyDPF`,
   `TwoPartyDPF.toPIRScheme`):**
   `pointFn α β x` evaluates to `β` at `x = α` and `0` elsewhere over an additive commutative
   group. `TwoPartyDPF` packages key-pair generation `gen` and party evaluation `eval`, with
   additive correctness `TwoPartyDPF.Correct`, and `TwoPartyDPF.toPIRScheme` instantiates a
   one-round two-server `Cslib.Crypto.Protocols.PIR.Scheme` preserving correctness
   (`TwoPartyDPF.toPIRScheme_isCorrect`).
2. **Information-theoretic full-domain DPF (`tableDPF`):**
   Samples a uniform function table `k₀ : X → G` and sets `k₁ x := pointFn α β x - k₀ x`. We
   prove exact correctness (`tableDPF_correct`), exact marginal uniformity of each party's key
   (`tableDPF_key_eval`, giving `tableDPF_distAdvantage_eq_zero` and
   `tableDPF_toPIRScheme_isPrivate`).
3. **GGM-tree DPF (`treeDPF`):**
   Given a length-doubling PRG `prg : Generator (BitString κ) ((BitString κ × Bool) ×
   (BitString κ × Bool))` and an output conversion map `convert : BitString κ → Out`, keys consist
   of an initial root seed, `n` level correction words `(seedCW, ctrlL, ctrlR)` (`DPFCW`), and a
   final output correction word `cwOut : Out`. We prove the prefix tree invariant
   (`treeDPF_invariant`), exact additive correctness (`treeDPF_correct_of_seeds`,
   `treeDPF_correct`), and the concrete `n`-hop hybrid PRG identity (`treeDPF_privacy_eq`).
4. **Asymptotic uniform strict-PPT key-indistinguishability steps:**
   Given a uniform `PseudorandomGenerator generator (fun κ => 2 * κ + 2)` and deterministic
   polynomial-time families `(depth, α, β)`, `treeDPFKeyWord` produces flat bit-list encodings
   (`encodeDPFTreeKey`) of party `b`'s `Out = BitString κ` (`convert = id`) key, and
   `treeDPFPirZMod2KeyWord` produces flat bit-list encodings (`encodeDPFTreeKeyZMod2`) of party
   `b`'s two-server PIR query key over `ZMod 2` (`convBit0`, seed length `κ + 1`).
   - `treeDPFWordReduction` samples a padded dyadic hop index via `ProbComp.sampleDyadicIndex` and
     runs the word-level hybrid step (`isPPT_treeDPFWordReduction`), matching `treeDPFReduction`
     pointwise (`eval_treeDPFWordReduction_eq_treeDPFReduction`).
   - `treeDPF_word_indistinguishable` and `treeDPF_pir_word_indistinguishable` prove
     `ComputationallyIndistinguishable` privacy steps against uniform bit strings.
   - `treeDPF_word_gap` gives the signed concrete word-level hybrid identity for
     `treeDPFWordReduction`.
   - `treeDPF_word_indistinguishable_of_sampler` draws the point and payload from a uniform
     strict-PPT sampler and appends an auxiliary word computed from the same coins, so the
     distinguisher may know the point.

## Scope

This module is an intermediate building block (`#5293`), not a source-indexed formalization of the
full Boyle–Gilboa–Ishai or CGKS theorems; no primary-source theorem/page locators or
`CslibFrontierResults/` entries are claimed, and Boyle–Gilboa–Ishai (EUROCRYPT 2015 / CCS 2016)
and [ChorGoldreichKushilevitzSudan1998] are cited only as background context.

* The finite-type constructions and concrete bounds (`tableDPF_*`, `treeDPF_privacy_eq`) hold at
  fixed parameters `(κ, n, prg, D)` over arbitrary finite additive groups `Out` and unrestricted
  `PMF`-kernel distinguishers `D`.
* The asymptotic uniform strict-PPT steps (`treeDPF_word_indistinguishable`,
  `treeDPF_pir_word_indistinguishable`) specialize to deterministic polytime-computable target
  families `(depth, α, β)` (non-adaptive in the key) with `Out = BitString κ` (`convert = id`)
  and `Out = ZMod 2` (`convBit0`, 2-server PIR);
  `treeDPF_word_indistinguishable_of_sampler` allows targets drawn by a uniform strict-PPT
  sampler before the key, with correlated auxiliary output. Adaptive target selection, general
  polytime-encoded output groups `Out`, and asymptotic `Gen`/`Eval` efficiency certificates remain
  open for future work (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.pointFn`, `Cslib.Crypto.Protocols.MPC.TwoPartyDPF`
* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.Correct`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.toPIRScheme`
* `Cslib.Crypto.Protocols.MPC.tableDPF`
* `Cslib.Crypto.Protocols.MPC.DPFCW`, `Cslib.Crypto.Protocols.MPC.DPFNode`,
  `Cslib.Crypto.Protocols.MPC.DPFTreeKey`, `Cslib.Crypto.Protocols.MPC.treeDPFGenOfSeeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF`, `Cslib.Crypto.Protocols.MPC.treeDPFKeyProg`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSimKey`, `Cslib.Crypto.Protocols.MPC.treeDPFReduction`
* `Cslib.Crypto.Protocols.MPC.prgOutEquiv`, `Cslib.Crypto.Protocols.MPC.wordPRG`,
  `Cslib.Crypto.Protocols.MPC.encodeDPFCW`, `Cslib.Crypto.Protocols.MPC.encodeDPFTreeKey`,
  `Cslib.Crypto.Protocols.MPC.convBit0`, `Cslib.Crypto.Protocols.MPC.encodeDPFTreeKeyZMod2`,
  `Cslib.Crypto.Protocols.MPC.treeDPFKeyWord`, `Cslib.Crypto.Protocols.MPC.treeDPFPirZMod2KeyWord`,
  `Cslib.Crypto.Protocols.MPC.treeDPFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.treeDPFSampledKeyWord`

## Main results

* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.toPIRScheme_isCorrect`
* `Cslib.Crypto.Protocols.MPC.tableDPF_correct`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_key_eval`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_distAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_toPIRScheme_isPrivate`
* `Cslib.Crypto.Protocols.MPC.treeDPF_invariant`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct_of_seeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_privacy_eq`
* `Cslib.Crypto.Protocols.MPC.eval_treeDPFKeyWord`,
  `Cslib.Crypto.Protocols.MPC.mem_support_treeDPFKeyWord_level0_prefix`,
  `Cslib.Crypto.Protocols.MPC.eval_treeDPFPirZMod2KeyWord`,
  `Cslib.Crypto.Protocols.MPC.isPPT_treeDPFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_treeDPFSampledKeyWord`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_gap`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_word_indistinguishable`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishable_of_sampler`

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998 (background context).
* E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015, and
  *Function Secret Sharing: Improvements and Extensions*, ACM CCS 2016 (background context).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Probability
open scoped NNReal

section PointFunctions

/-- Point function equal to `β` at `α` and `0` everywhere else. -/
@[expose] def pointFn {X G : Type} [DecidableEq X] [Zero G] (α : X) (β : G) (x : X) : G :=
  if x = α then β else 0

@[simp]
theorem pointFn_self {X G : Type} [DecidableEq X] [Zero G] (α : X) (β : G) :
    pointFn α β α = β := by
  simp [pointFn]

@[simp]
theorem pointFn_of_ne {X G : Type} [DecidableEq X] [Zero G] {α x : X} (β : G) (h : x ≠ α) :
    pointFn α β x = 0 := by
  simp [pointFn, h]

end PointFunctions

section TwoPartyDPF

/-- A two-party additive distributed point function (DPF) for point functions `X → G` with keys in
`Key`. Party `false` (`0`) and party `true` (`1`) hold correlated key shares `(k₀, k₁)`. -/
structure TwoPartyDPF (X G Key : Type) [DecidableEq X] [AddCommGroup G] where
  /-- Key-pair generation sampling correlated key shares `(k₀, k₁)` for `pointFn α β`. -/
  gen : X → G → ProbComp (Key × Key)
  /-- Local single-point evaluation of key `k` by party `b`. -/
  eval : Bool → Key → X → G

namespace TwoPartyDPF

variable {X G Key : Type} [DecidableEq X] [AddCommGroup G]

/-- Additive correctness: for every `(k₀, k₁)` in the support of `gen α β` and every domain point
`x`, the two parties' shares sum to `pointFn α β x`. -/
@[expose] def Correct (dpf : TwoPartyDPF X G Key) : Prop :=
  ∀ α β x k₀ k₁, (k₀, k₁) ∈ (ProbComp.eval (dpf.gen α β)).support →
    dpf.eval false k₀ x + dpf.eval true k₁ x = pointFn α β x

section TwoServerPIR

variable {R M : Type} [Fintype X] [CommRing R] [AddCommGroup M] [Module R M]

/-- View a unit-ring-valued two-party DPF as a one-round two-server PIR scheme
(`Cslib.Crypto.Protocols.PIR.Scheme`) over database indices `X` and payload module `M`
([ChorGoldreichKushilevitzSudan1998]). -/
@[expose] noncomputable def toPIRScheme (dpf : TwoPartyDPF X R Key) :
    PIR.Scheme X Bool Unit Key M M where
  query α := (fun p => ((), fun b => if b then p.snd else p.fst)) <$> dpf.gen α (1 : R)
  answer b db k := ∑ x : X, dpf.eval b k x • db x
  reconstruct _ _ ans := ans false + ans true

theorem toPIRScheme_isCorrect {dpf : TwoPartyDPF X R Key} (hcorr : dpf.Correct) :
    (dpf.toPIRScheme (R := R) (M := M)).IsCorrect := by
  rw [PIR.IndexedScheme.isCorrect_iff]
  intro db α r q hq
  supp_cases hq [toPIRScheme] with ⟨⟨k₀, k₁⟩, hk, rfl, rfl⟩
  simp only [toPIRScheme, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  have hpoint (x : X) : dpf.eval false k₀ x • db x + dpf.eval true k₁ x • db x =
      pointFn α (1 : R) x • db x := by
    rw [← add_smul, hcorr α 1 x k₀ k₁ hk]
  simp_rw [hpoint]
  rw [Finset.sum_eq_single α]
  · simp [pointFn]
  · intro x _ hx
    simp [pointFn, hx]
  · intro hmem
    exact absurd (Finset.mem_univ α) hmem

end TwoServerPIR

end TwoPartyDPF

end TwoPartyDPF

section TableDPF

/-- Information-theoretic full-domain DPF: samples `k₀ ← uniform (X → G)` and sets
`k₁ := fun x => pointFn α β x - k₀ x`. -/
@[expose] noncomputable def tableDPF (X G : Type) [Fintype X] [DecidableEq X]
    [AddCommGroup G] [Fintype G] [Nonempty G] : TwoPartyDPF X G (X → G) where
  gen α β := do
    let k₀ ← ProbComp.uniform (X → G)
    pure (k₀, fun x => pointFn α β x - k₀ x)
  eval _ k x := k x

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [Nonempty G]

theorem tableDPF_correct : (tableDPF X G).Correct := by
  intro α β x k₀ k₁ hk
  supp_cases hk [tableDPF]
  exact add_sub_cancel (k₀ x) (pointFn α β x)

private def subPointFnEquiv (α : X) (β : G) : (X → G) ≃ (X → G) where
  toFun k x := pointFn α β x - k x
  invFun k x := pointFn α β x - k x
  left_inv k := funext fun x => sub_sub_cancel (pointFn α β x) (k x)
  right_inv k := funext fun x => sub_sub_cancel (pointFn α β x) (k x)

/-- Exact marginal uniformity for either party (`b = false` or `b = true`): party `b`'s key from
`tableDPF` is uniformly distributed on `X → G`, completely independent of `(α, β)`. -/
theorem tableDPF_key_eval (b : Bool) (α : X) (β : G) :
    ProbComp.eval ((tableDPF X G).gen α β >>= fun p => pure (if b then p.snd else p.fst)) =
      PMF.uniformOfFintype (X → G) := by
  cases b
  · simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte, PMF.bind_pure]
  · simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc, pure_bind, ↓reduceIte]
    change (PMF.uniformOfFintype (X → G)).map (subPointFnEquiv α β) =
      PMF.uniformOfFintype (X → G)
    exact PMF.uniformOfFintype_map_equiv (subPointFnEquiv α β)

/-- Every distinguisher has zero advantage between party `b`'s key from `tableDPF` and an
input-independent uniform table on `X → G`. -/
theorem tableDPF_distAdvantage_eq_zero (b : Bool) (α : X) (β : G)
    (D : (X → G) → Experiment) :
    distAdvantage ((tableDPF X G).gen α β >>= fun p => pure (if b then p.snd else p.fst))
      (ProbComp.uniform (X → G)) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (by rw [tableDPF_key_eval, ProbComp.eval_uniform]) D

/-- Exact single-server privacy (`PIR.Scheme.IsPrivate`) for 2-server PIR built on `tableDPF`. -/
theorem tableDPF_toPIRScheme_isPrivate {R M : Type} [CommRing R] [Fintype R] [Nonempty R]
    [AddCommGroup M] [Module R M] :
    ((tableDPF X R).toPIRScheme (M := M)).IsPrivate := by
  rw [PIR.IndexedScheme.isPrivate_iff]
  intro b α α'
  have hq (i : X) : ProbComp.eval (((tableDPF X R).toPIRScheme (M := M)).serverQuery b i) =
      PMF.uniformOfFintype (X → R) := by
    rw [PIR.IndexedScheme.eval_serverQuery, TwoPartyDPF.toPIRScheme, ProbComp.eval_map,
      PMF.map_comp]
    simpa [PMF.map, ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def] using
      tableDPF_key_eval b i (1 : R)
  rw [hq α, hq α']

end TableDPF

section TreeDPF

/-- One per-level correction word `(seedCW, ctrlL, ctrlR)` in BGI's GGM-tree DPF. -/
@[ext]
structure DPFCW (κ : ℕ) where
  /-- Seed correction mask applied on the off-path child branch. -/
  seedCW : BitString κ
  /-- Control-bit correction mask for the left child (`dir = false`). -/
  ctrlL : Bool
  /-- Control-bit correction mask for the right child (`dir = true`). -/
  ctrlR : Bool
  deriving DecidableEq

/-- Equivalence between `DPFCW κ` and its flat tuple representation. -/
def dpfCWEquivProd (κ : ℕ) : DPFCW κ ≃ BitString κ × Bool × Bool where
  toFun cw := (cw.seedCW, cw.ctrlL, cw.ctrlR)
  invFun | (seedCW, ctrlL, ctrlR) => { seedCW, ctrlL, ctrlR }
  left_inv _ := rfl
  right_inv _ := rfl

instance (κ : ℕ) : Fintype (DPFCW κ) :=
  Fintype.ofEquiv _ (dpfCWEquivProd κ).symm

instance (κ : ℕ) : Nonempty (DPFCW κ) :=
  ⟨{ seedCW := 0, ctrlL := false, ctrlR := false }⟩

/-- Current node state `(seed, ctrl)` along a GGM-tree evaluation path. -/
@[ext]
structure DPFNode (κ : ℕ) where
  /-- Current PRG seed of length `κ`. -/
  seed : BitString κ
  /-- Current control bit. -/
  ctrl : Bool
  deriving DecidableEq

/-- A party's key for BGI's depth-`n` GGM-tree DPF over output group `Out`. -/
@[ext]
structure DPFTreeKey (κ n : ℕ) (Out : Type) where
  /-- Root seed for this party. -/
  initSeed : BitString κ
  /-- Per-level correction words, one for each level `0, …, n - 1`. -/
  cws : Fin n → DPFCW κ
  /-- Final output group conversion correction word. -/
  cwOut : Out
  deriving DecidableEq

/-- Equivalence between `DPFTreeKey κ n Out` and its flat tuple representation. -/
def dpfTreeKeyEquivProd (κ n : ℕ) (Out : Type) :
    DPFTreeKey κ n Out ≃ BitString κ × (Fin n → DPFCW κ) × Out where
  toFun k := (k.initSeed, k.cws, k.cwOut)
  invFun | (initSeed, cws, cwOut) => { initSeed, cws, cwOut }
  left_inv _ := rfl
  right_inv _ := rfl

instance (κ n : ℕ) (Out : Type) [Fintype Out] : Fintype (DPFTreeKey κ n Out) :=
  Fintype.ofEquiv _ (dpfTreeKeyEquivProd κ n Out).symm

instance (κ n : ℕ) (Out : Type) [Nonempty Out] : Nonempty (DPFTreeKey κ n Out) :=
  ⟨{ initSeed := 0, cws := fun _ => Classical.arbitrary _, cwOut := Classical.arbitrary _ }⟩

/-- Expand a node state using a PRG output pair and apply correction word `cw` along branch
`dir` (`false` = left, `true` = right). -/
@[expose] def dpfStepOut {κ : ℕ} (out : (BitString κ × Bool) × (BitString κ × Bool))
    (ctrl : Bool) (cw : DPFCW κ) (dir : Bool) : DPFNode κ :=
  match out with
  | ((sL, tL), (sR, tR)) =>
    if dir then
      { seed := if ctrl then sR + cw.seedCW else sR
        ctrl := xor tR (ctrl && cw.ctrlR) }
    else
      { seed := if ctrl then sL + cw.seedCW else sL
        ctrl := xor tL (ctrl && cw.ctrlL) }

/-- Advance one level along `dir` from node `st` using length-doubling generator `prg` and
correction word `cw`. -/
@[expose] def dpfStep {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (st : DPFNode κ) (cw : DPFCW κ) (dir : Bool) : DPFNode κ :=
  dpfStepOut (prg st.seed) st.ctrl cw dir

/-- Evaluate `k` levels of a GGM-tree DPF key along `x : Fin n → Bool` starting from node `st`. -/
@[expose] def dpfEvalPrefix {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))) :
    {n : ℕ} → DPFNode κ → (Fin n → DPFCW κ) → (Fin n → Bool) → ℕ → DPFNode κ
  | _, st, _, _, 0 => st
  | 0, st, _, _, _ + 1 => st
  | _ + 1, st, cws, x, k + 1 =>
    dpfEvalPrefix prg (dpfStep prg st (cws 0) (x 0)) (Fin.tail cws) (Fin.tail x) k

/-- Full `n`-level GGM-tree traversal to the leaf state for `x : Fin n → Bool`. -/
@[expose] def dpfEvalState {κ n : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (st : DPFNode κ) (cws : Fin n → DPFCW κ) (x : Fin n → Bool) : DPFNode κ :=
  dpfEvalPrefix prg st cws x n

/-- Convert a leaf state `(seed, ctrl)` and final correction word `cwOut` into party `b`'s
additive share in `Out`. -/
@[expose] def dpfLeafShare {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (b : Bool) (st : DPFNode κ) (cwOut : Out) : Out :=
  let raw := convert st.seed + if st.ctrl then cwOut else 0
  if b then -raw else raw

/-- Compute a level correction word from party `b`'s seed `sB` and the other party's PRG output
pair `outOther` so that branch `keep` keeps opposite control bits and `!keep` cancels. -/
@[expose] def dpfCWFromOut {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (outOther : (BitString κ × Bool) × (BitString κ × Bool))
    (keep : Bool) : DPFCW κ :=
  match prg sB, outOther with
  | ((sBL, tBL), (sBR, tBR)), ((uL, vL), (uR, vR)) =>
    if keep then
      { seedCW := sBL + uL
        ctrlL := xor tBL vL
        ctrlR := xor (xor tBR vR) true }
    else
      { seedCW := sBR + uR
        ctrlL := xor (xor tBL vL) true
        ctrlR := xor tBR vR }

/-- Correction word at a level for seeds `(s₀, s₁)` and target path bit `keep`. -/
@[expose] def dpfGenCW {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) : DPFCW κ :=
  dpfCWFromOut prg s₀ (prg s₁) keep

/-- Final group-conversion correction word given leaf nodes `(st₀, st₁)` and payload `β`. -/
@[expose] def dpfCWOut {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (st₀ st₁ : DPFNode κ) (β : Out) : Out :=
  let diff := β - convert st₀.seed + convert st₁.seed
  if st₁.ctrl then -diff else diff

/-- Deterministic level-by-level generation of correction words and `cwOut` starting from
two root/internal node states `(st₀, st₁)`. -/
@[expose] def dpfGenTail {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → DPFNode κ → DPFNode κ → (Fin n → Bool) → Out → (Fin n → DPFCW κ) × Out
  | 0, st₀, st₁, _, β => (Fin.elim0, dpfCWOut convert st₀ st₁ β)
  | _ + 1, st₀, st₁, α, β =>
    let cw := dpfGenCW prg st₀.seed st₁.seed (α 0)
    let st₀' := dpfStep prg st₀ cw (α 0)
    let st₁' := dpfStep prg st₁ cw (α 0)
    let (cws, cwOut) := dpfGenTail prg convert st₀' st₁' (Fin.tail α) β
    (Fin.cons cw cws, cwOut)

/-- Deterministic key-pair generation for BGI's GGM-tree DPF from explicit root seeds
`(s₀, s₁)`. -/
@[expose] def treeDPFGenOfSeeds {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α : Fin n → Bool) (β : Out) :
    DPFTreeKey κ n Out × DPFTreeKey κ n Out :=
  let (cws, cwOut) := dpfGenTail prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ α β
  ({ initSeed := s₀, cws, cwOut }, { initSeed := s₁, cws, cwOut })

/-- Boyle–Gilboa–Ishai GGM-tree two-party DPF over depth `n`, seed length `κ`, PRG `prg`, and
output conversion `convert : BitString κ → Out`. -/
@[expose] noncomputable def treeDPF {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) : TwoPartyDPF (Fin n → Bool) Out (DPFTreeKey κ n Out) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString κ)
    let s₁ ← ProbComp.uniform (BitString κ)
    pure (treeDPFGenOfSeeds prg convert s₀ s₁ α β)
  eval b k x :=
    let st := dpfEvalState prg ⟨k.initSeed, b⟩ k.cws x
    dpfLeafShare convert b st k.cwOut

section TreeCorrectness

/-- Off-path GGM-tree step invariant: when `st₀` and `st₁` have opposite control bits, advancing
along `dir ≠ keep` with `dpfGenCW` sends both parties to identical child nodes. -/
theorem dpfStep_offPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true)
    {keep dir : Bool} (hne : dir ≠ keep) :
    dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) dir =
      dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) dir := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  simp only at hctrl
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  cases h₀ : prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases h₁ : prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> cases dir <;> try exact absurd rfl hne
  · cases t₀ <;> cases t₁ <;>
      first
      | exact absurd hctrl (by decide)
      | (simp only [↓reduceIte, Bool.false_eq_true, DPFNode.mk.injEq]
         exact ⟨by
           first
           | rw [← add_assoc, BitString.add_self, zero_add]
           | rw [add_comm s₀R s₁R, ← add_assoc, BitString.add_self, zero_add],
           by cases t₀R <;> cases t₁R <;> decide⟩)
  · cases t₀ <;> cases t₁ <;>
      first
      | exact absurd hctrl (by decide)
      | (simp only [↓reduceIte, Bool.false_eq_true, DPFNode.mk.injEq]
         exact ⟨by
           first
           | rw [← add_assoc, BitString.add_self, zero_add]
           | rw [add_comm s₀L s₁L, ← add_assoc, BitString.add_self, zero_add],
           by cases t₀L <;> cases t₁L <;> decide⟩)

/-- On-path GGM-tree step invariant: when `st₀` and `st₁` have opposite control bits, advancing
along `keep` with `dpfGenCW` preserves opposite control bits. -/
theorem dpfStep_onPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true) (keep : Bool) :
    xor (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl
      (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl = true := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  simp only at hctrl
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  cases h₀ : prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases h₁ : prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> cases t₀ <;> cases t₁ <;> cases t₀L <;> cases t₁L <;> cases t₀R <;>
    cases t₁R <;> simp_all

private theorem dpfEvalPrefix_invariant {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out) (k : ℕ),
        let (cws, _) := dpfGenTail prg convert st₀ st₁ α β
        let lf₀ := dpfEvalPrefix prg st₀ cws x k
        let lf₁ := dpfEvalPrefix prg st₁ cws x k
        (∀ i : Fin n, i.val < k → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true := by
  intro n
  induction n with
  | zero =>
    intro st₀ st₁ hctrl _ _ _ k _
    cases k <;> exact hctrl
  | succ m ih =>
    intro st₀ st₁ hctrl α x β k hagree
    cases k with
    | zero => exact hctrl
    | succ k' =>
      have hx0 : x 0 = α 0 := hagree 0 (Nat.zero_lt_succ k')
      dsimp only [dpfGenTail, dpfEvalPrefix]
      rw [Fin.cons_zero, Fin.tail_cons, hx0]
      exact ih
        (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep_onPath prg hctrl (α 0))
        (Fin.tail α) (Fin.tail x) β k'
        (fun j hj => hagree j.succ (Nat.succ_lt_succ hj))

private theorem dpfEvalPrefix_offPath {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out) (k : ℕ),
        (∃ i : Fin n, i.val < k ∧ x i ≠ α i) →
        let (cws, _) := dpfGenTail prg convert st₀ st₁ α β
        dpfEvalPrefix prg st₀ cws x k = dpfEvalPrefix prg st₁ cws x k := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    intro st₀ st₁ hctrl α x β k ⟨i, hik, hne⟩
    cases k with
    | zero => exact absurd hik (Nat.not_lt_zero _)
    | succ k' =>
      dsimp only [dpfGenTail, dpfEvalPrefix]
      rw [Fin.cons_zero, Fin.tail_cons]
      by_cases hx0 : x 0 = α 0
      · rw [hx0]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd hx0 hne
        · exact ih
            (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
            (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
            (dpfStep_onPath prg hctrl (α 0))
            (Fin.tail α) (Fin.tail x) β k' ⟨j, Nat.lt_of_succ_lt_succ hik, hne⟩
      · have hstep := dpfStep_offPath prg hctrl hx0
        rw [hstep]

/-- **BGI GGM-tree invariant**: at every depth `k`, starting from arbitrary root seeds `(s₀, s₁)`,
if `x` agrees with `α` on `0, …, k - 1`, the two parties hold opposite control bits; if `x`
disagrees with `α` strictly before `k`, they hold identical states `(seed, ctrl)`. -/
theorem treeDPF_invariant {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Out) (k : ℕ) :
    let (k₀, k₁) := treeDPFGenOfSeeds prg convert s₀ s₁ α β
    let lf₀ := dpfEvalPrefix prg ⟨k₀.initSeed, false⟩ k₀.cws x k
    let lf₁ := dpfEvalPrefix prg ⟨k₁.initSeed, true⟩ k₁.cws x k
    ((∀ i : Fin n, i.val < k → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true) ∧
      ((∃ i : Fin n, i.val < k ∧ x i ≠ α i) → lf₀ = lf₁) :=
  ⟨dpfEvalPrefix_invariant prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k,
   dpfEvalPrefix_offPath prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k⟩

private theorem dpfLeafShare_add_of_eq {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) (st : DPFNode κ) (cwOut : Out) :
    dpfLeafShare convert false st cwOut + dpfLeafShare convert true st cwOut = 0 := by
  simp [dpfLeafShare]

private theorem dpfLeafShare_add_of_onPath {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (convert : BitString κ → Out) {st₀ st₁ : DPFNode κ}
    (hctrl : xor st₀.ctrl st₁.ctrl = true) (β : Out) :
    dpfLeafShare convert false st₀ (dpfCWOut convert st₀ st₁ β) +
      dpfLeafShare convert true st₁ (dpfCWOut convert st₀ st₁ β) = β := by
  cases st₀ with | mk s₀ t₀ =>
  cases st₁ with | mk s₁ t₁ =>
  cases t₀ <;> cases t₁ <;> simp at hctrl
  · simp only [dpfLeafShare, dpfCWOut, ↓reduceIte, Bool.false_eq_true, add_zero]
    abel
  · simp only [dpfLeafShare, dpfCWOut, ↓reduceIte, Bool.false_eq_true, add_zero]
    abel

private theorem dpfGenTail_correct {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out),
        let (cws, cwOut) := dpfGenTail prg convert st₀ st₁ α β
        let lf₀ := dpfEvalState prg st₀ cws x
        let lf₁ := dpfEvalState prg st₁ cws x
        dpfLeafShare convert false lf₀ cwOut + dpfLeafShare convert true lf₁ cwOut =
          pointFn α β x
  | 0, st₀, st₁, hctrl, α, x, β => by
    have hx : x = α := Subsingleton.elim x α
    subst hx
    simpa [dpfGenTail, dpfEvalState, dpfEvalPrefix, pointFn] using
      dpfLeafShare_add_of_onPath convert hctrl β
  | m + 1, st₀, st₁, hctrl, α, x, β => by
    dsimp only [dpfGenTail, dpfEvalState, dpfEvalPrefix]
    rw [Fin.cons_zero, Fin.tail_cons]
    by_cases hx0 : x 0 = α 0
    · rw [hx0]
      have hsub := dpfGenTail_correct prg convert
        (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed (α 0)) (α 0))
        (dpfStep_onPath prg hctrl (α 0))
        (Fin.tail α) (Fin.tail x) β
      have hpoint : pointFn (Fin.tail α) β (Fin.tail x) = pointFn α β x := by
        by_cases htail : Fin.tail x = Fin.tail α
        · have hx : x = α := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact hx0
            · exact congrFun htail j
          simp [hx, pointFn]
        · have hx : x ≠ α := fun h => htail (by subst h; rfl)
          simp [hx, htail, pointFn]
      simpa [dpfEvalState, hpoint] using hsub
    · have hstep := dpfStep_offPath prg hctrl hx0
      rw [hstep]
      have hx : x ≠ α := fun h => hx0 (by subst h; rfl)
      simp [dpfLeafShare_add_of_eq, hx, pointFn]

/-- **BGI GGM-tree correctness from arbitrary seeds**: for every initial seed pair `(s₀, s₁)`
and every `α, x : Fin n → Bool`, `β : Out`, the generated keys satisfy additive reconstruction. -/
theorem treeDPF_correct_of_seeds {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Out) :
    let (k₀, k₁) := treeDPFGenOfSeeds prg convert s₀ s₁ α β
    (treeDPF prg convert).eval false k₀ x + (treeDPF prg convert).eval true k₁ x =
      pointFn α β x :=
  dpfGenTail_correct prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β

/-- **BGI GGM-tree correctness** against the probabilistic key generator `treeDPF.gen`. -/
theorem treeDPF_correct {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) : (treeDPF (n := n) prg convert).Correct := by
  intro α β x k₀ k₁ hk
  supp_cases hk [treeDPF] with ⟨s₀, s₁, rfl, rfl⟩
  exact treeDPF_correct_of_seeds prg convert s₀ s₁ α x β

end TreeCorrectness

section TreePrivacy

/-- Party `b`'s single-key distribution from BGI's GGM-tree DPF `(treeDPF prg convert).gen α β`. -/
noncomputable def treeDPFKeyProg {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (b : Bool) (α : Fin n → Bool) (β : Out) :
    ProbComp (DPFTreeKey κ n Out) := do
  let (k₀, k₁) ← (treeDPF prg convert).gen α β
  pure (if b then k₁ else k₀)

/-- Party `b`'s key law is the projection of the key-pair law of `treeDPF`. -/
theorem eval_treeDPFKeyProg {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (b : Bool) (α : Fin n → Bool) (β : Out) :
    ProbComp.eval (treeDPFKeyProg prg convert b α β) =
      (ProbComp.eval ((treeDPF prg convert).gen α β)).map fun keys =>
        if b then keys.2 else keys.1 := by
  simp only [treeDPFKeyProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  rfl

/-- Input-independent simulator key sampling a uniform root seed, uniform per-level correction
words, and a uniform final output correction word. -/
noncomputable def treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp (DPFTreeKey κ n Out) := do
  let initSeed ← ProbComp.uniform (BitString κ)
  let cws ← ProbComp.uniform (Fin n → DPFCW κ)
  let cwOut ← ProbComp.uniform Out
  pure { initSeed, cws, cwOut }

private def finConsEquiv (α : Type) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun | (hd, tl) => Fin.cons hd tl
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    cases p
    simp [Fin.cons_zero, Fin.tail_cons]
  right_inv f := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl

private theorem eval_treeDPFSimKey (κ n : ℕ) (Out : Type) [Fintype Out] [Nonempty Out] :
    ProbComp.eval (treeDPFSimKey κ n Out) = PMF.uniformOfFintype (DPFTreeKey κ n Out) := by
  simp only [treeDPFSimKey, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (dpfTreeKeyEquivProd κ n Out).symm

/-- Symmetric tail generation seen from party `b`'s viewpoint given `(stB, stOther)`. -/
private def dpfGenTailParty {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) {n : ℕ} (b : Bool)
    (stB stOther : DPFNode κ) (α : Fin n → Bool) (β : Out) : (Fin n → DPFCW κ) × Out :=
  if b then dpfGenTail prg convert stOther stB α β
  else dpfGenTail prg convert stB stOther α β

private theorem dpfGenCW_comm {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) :
    dpfGenCW prg s₀ s₁ keep = dpfGenCW prg s₁ s₀ keep := by
  dsimp only [dpfGenCW, dpfCWFromOut]
  cases prg s₀ with | mk p₀L p₀R =>
  cases p₀L with | mk s₀L t₀L =>
  cases p₀R with | mk s₀R t₀R =>
  cases prg s₁ with | mk p₁L p₁R =>
  cases p₁L with | mk s₁L t₁L =>
  cases p₁R with | mk s₁R t₁R =>
  cases keep <;> simp only [↓reduceIte, add_comm, Bool.xor_comm]

private theorem dpfGenTailParty_succ {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) {n : ℕ} (b : Bool)
    (stB stOther : DPFNode κ) (α : Fin (n + 1) → Bool) (β : Out) :
    dpfGenTailParty prg convert b stB stOther α β =
      let cw := dpfCWFromOut prg stB.seed (prg stOther.seed) (α 0)
      let stB' := dpfStep prg stB cw (α 0)
      let stOther' := dpfStep prg stOther cw (α 0)
      let (cws, cwOut) := dpfGenTailParty prg convert b stB' stOther' (Fin.tail α) β
      (Fin.cons cw cws, cwOut) := by
  cases b
  · rfl
  · dsimp only [dpfGenTailParty, dpfGenTail, ↓reduceIte]
    have hcw : dpfGenCW prg stOther.seed stB.seed (α 0) =
        dpfCWFromOut prg stB.seed (prg stOther.seed) (α 0) :=
      dpfGenCW_comm prg stOther.seed stB.seed (α 0)
    rw [hcw]
    rfl

private theorem dpfCWOut_map_uniform {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (stB : DPFNode κ) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).map (fun sOther =>
      (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩
        (Fin.elim0 : Fin 0 → Bool) β).snd) =
      PMF.uniformOfFintype Out := by
  have heq : (fun sOther : BitString κ =>
      (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩
        (Fin.elim0 : Fin 0 → Bool) β).snd) =
      (if b then
        (fun y : Out =>
          if stB.ctrl then -(β - y + convert stB.seed) else β - y + convert stB.seed)
      else
        (fun y : Out =>
          if !stB.ctrl then -(β - convert stB.seed + y) else β - convert stB.seed + y)) ∘
        convert := by
    funext sOther
    cases b <;> rfl
  rw [heq, ← PMF.map_comp, hconv]
  cases b <;> cases ht : stB.ctrl <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
  · relabel_uniform (fun y => -(β - convert stB.seed + y))
  · relabel_uniform (fun y => β - convert stB.seed + y)
  · relabel_uniform (fun y => β - y + convert stB.seed)
  · relabel_uniform (fun y => -(β - y + convert stB.seed))

private theorem dpfHopEquiv_left_inv {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (tB keep : Bool)
    (outOther : (BitString κ × Bool) × (BitString κ × Bool)) :
    (let cw := dpfCWFromOut prg sB outOther keep
     let sStep := if !tB then (dpfStepOut outOther (!tB) cw keep).seed + cw.seedCW
       else (dpfStepOut outOther (!tB) cw keep).seed
     match prg sB with
     | ((sBL, tBL), (sBR, tBR)) =>
       if keep then
         ((sBL + cw.seedCW, xor tBL cw.ctrlL), (sStep, xor (xor tBR cw.ctrlR) true))
       else
         ((sStep, xor (xor tBL cw.ctrlL) true), (sBR + cw.seedCW, xor tBR cw.ctrlR))) =
      outOther := by
  rcases outOther with ⟨⟨uL, vL⟩, ⟨uR, vR⟩⟩
  dsimp only [dpfCWFromOut, dpfStepOut]
  rcases prg sB with ⟨⟨sBL, tBL⟩, ⟨sBR, tBR⟩⟩
  cases keep <;> cases tB <;>
    simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    dsimp only <;>
    first
    | exact BitString.add_cancel_left _ _
    | exact BitString.add_cancel_right _ _
    | (cases vL <;> cases vR <;> cases tBL <;> cases tBR <;> decide)

private theorem dpfHopEquiv_right_inv {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (tB keep : Bool) (p : DPFCW κ × BitString κ) :
    (let cw := p.fst
     let sOther' := p.snd
     let sStep := if !tB then sOther' + cw.seedCW else sOther'
     let outOther := match prg sB with
       | ((sBL, tBL), (sBR, tBR)) =>
         if keep then
           ((sBL + cw.seedCW, xor tBL cw.ctrlL), (sStep, xor (xor tBR cw.ctrlR) true))
         else
           ((sStep, xor (xor tBL cw.ctrlL) true), (sBR + cw.seedCW, xor tBR cw.ctrlR))
     let cw' := dpfCWFromOut prg sB outOther keep
     (cw', (dpfStepOut outOther (!tB) cw' keep).seed)) = p := by
  rcases p with ⟨⟨seedCW, ctrlL, ctrlR⟩, sOther'⟩
  dsimp only [dpfCWFromOut, dpfStepOut]
  rcases prg sB with ⟨⟨sBL, tBL⟩, ⟨sBR, tBR⟩⟩
  cases keep <;> cases tB <;>
    simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
    refine Prod.ext ?_ (by
      first
      | exact rfl
      | (rw [BitString.add_cancel_left]; exact BitString.add_cancel_right _ _)) <;>
    rw [DPFCW.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact BitString.add_cancel_left _ _
    | (cases tBL <;> cases tBR <;> cases ctrlL <;> cases ctrlR <;> decide)

/-- Equivalence mapping a uniform PRG output pair `((uL, vL), (uR, vR))` to a correction
word `cw` and next-level other-party seed `sOther'`, given `prg sB`, `tB`, and `keep`. -/
def dpfHopEquiv {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (tB keep : Bool) :
    ((BitString κ × Bool) × (BitString κ × Bool)) ≃ DPFCW κ × BitString κ where
  toFun outOther :=
    let cw := dpfCWFromOut prg sB outOther keep
    let stOther' := dpfStepOut outOther (!tB) cw keep
    (cw, stOther'.seed)
  invFun p :=
    let cw := p.fst
    let sOther' := p.snd
    let sStep := if !tB then sOther' + cw.seedCW else sOther'
    match prg sB with
    | ((sBL, tBL), (sBR, tBR)) =>
      if keep then
        ((sBL + cw.seedCW, xor tBL cw.ctrlL), (sStep, xor (xor tBR cw.ctrlR) true))
      else
        ((sStep, xor (xor tBL cw.ctrlL) true), (sBR + cw.seedCW, xor tBR cw.ctrlR))
  left_inv := dpfHopEquiv_left_inv prg sB tB keep
  right_inv := dpfHopEquiv_right_inv prg sB tB keep

/-- Specification of `(dpfHopEquiv ...).symm (cw₀, sOther')`: it recovers `cw₀` as the
generated correction word and `(sOther', !(dpfStep ...).ctrl)` as the other party's next node. -/
theorem dpfHopEquiv_symm_spec {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (stB : DPFNode κ) (keep : Bool) (cw₀ : DPFCW κ) (sOther' : BitString κ) :
    let outOther := (dpfHopEquiv prg stB.seed stB.ctrl keep).symm (cw₀, sOther')
    dpfCWFromOut prg stB.seed outOther keep = cw₀ ∧
      dpfStepOut outOther (!stB.ctrl) cw₀ keep = ⟨sOther', !(dpfStep prg stB cw₀ keep).ctrl⟩ := by
  intro outOther
  have hpair := (dpfHopEquiv prg stB.seed stB.ctrl keep).apply_symm_apply (cw₀, sOther')
  have hcw : dpfCWFromOut prg stB.seed outOther keep = cw₀ := congrArg Prod.fst hpair
  have hs' : (dpfStepOut outOther (!stB.ctrl) cw₀ keep).seed = sOther' := by
    have hs'' : (dpfStepOut outOther (!stB.ctrl)
        (dpfCWFromOut prg stB.seed outOther keep) keep).seed = sOther' := congrArg Prod.snd hpair
    rwa [hcw] at hs''
  have hctrl : (dpfStep prg stB cw₀ keep).ctrl =
      !(dpfStepOut outOther (!stB.ctrl) cw₀ keep).ctrl := by
    simp only [outOther, dpfHopEquiv, Equiv.coe_fn_symm_mk, dpfStep, dpfStepOut]
    rcases prg stB.seed with ⟨⟨sBL, tBL⟩, ⟨sBR, tBR⟩⟩
    cases keep <;> cases stB.ctrl <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true] <;>
      cases tBL <;> cases tBR <;> cases cw₀.ctrlL <;> cases cw₀.ctrlR <;> decide
  exact ⟨hcw, by rw [DPFNode.mk.injEq]; exact ⟨hs', by rw [hctrl, Bool.not_not]⟩⟩

/-- Hybrid tail distribution after `j` levels of correction words have been replaced by independent
uniform `DPFCW κ` draws, starting from party `b`'s state `stB`. -/
private noncomputable def hybridTailDist {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → ℕ → Bool → DPFNode κ → (Fin n → Bool) → Out →
      PMF ((Fin n → DPFCW κ) × Out)
  | 0, _, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | _ + 1, 0, b, stB, α, β =>
    (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
      dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β
  | _ + 1, j + 1, b, stB, α, β =>
    (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
      (hybridTailDist prg convert j b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β).map fun tail =>
        (Fin.cons cw₀ tail.fst, tail.snd)

private theorem hybridTailDist_zero_eq_real {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (b : Bool) (α : Fin n → Bool) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
      (hybridTailDist prg convert 0 b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.fst, cwOut := tail.snd } : DPFTreeKey κ n Out)) =
      ProbComp.eval (treeDPFKeyProg prg convert b α β) := by
  have hhyb (sB : BitString κ) :
      hybridTailDist prg convert 0 b ⟨sB, b⟩ α β =
        (PMF.uniformOfFintype (BitString κ)).map fun sOther =>
          dpfGenTailParty prg convert b ⟨sB, b⟩ ⟨sOther, !b⟩ α β := by
    cases n <;> rfl
  simp only [hhyb, PMF.map_comp, treeDPFKeyProg, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Function.comp_def]
    rfl
  · simp only [↓reduceIte, Bool.not_true, Function.comp_def]
    rw [PMF.bind_comm]
    rfl

private theorem hybridTailDist_self_eq_uniform {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out) :
    ∀ {n : ℕ} (b : Bool) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out),
      hybridTailDist prg convert n b stB α β = PMF.uniformOfFintype ((Fin n → DPFCW κ) × Out)
  | 0, b, stB, α, β => by
    have helim (f : (Fin 0 → DPFCW κ) × Out) : (Fin.elim0, f.snd) = f :=
      Prod.ext (funext fun i => Fin.elim0 i) rfl
    have heq :
        hybridTailDist prg convert 0 b stB α β =
          ((PMF.uniformOfFintype (BitString κ)).map fun sOther =>
            (dpfGenTailParty prg convert b stB ⟨sOther, !stB.ctrl⟩ α β).snd).map
              fun out => (Fin.elim0, out) := by
      simp only [hybridTailDist]
      rw [PMF.map_comp]
      dsimp only [Function.comp_def]
      congr 1
      funext sOther
      exact (helim _).symm
    have hα : α = Fin.elim0 := Subsingleton.elim α Fin.elim0
    rw [heq, hα, dpfCWOut_map_uniform prg convert hconv b stB β]
    let e : Out ≃ (Fin 0 → DPFCW κ) × Out :=
      { toFun := fun out => (Fin.elim0, out)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun f => helim f }
    exact PMF.uniformOfFintype_map_equiv e
  | m + 1, b, stB, α, β => by
    simp only [hybridTailDist]
    have hih (cw₀ : DPFCW κ) :
        hybridTailDist prg convert m b (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β =
          PMF.uniformOfFintype ((Fin m → DPFCW κ) × Out) :=
      hybridTailDist_self_eq_uniform prg convert hconv b (dpfStep prg stB cw₀ (α 0))
        (Fin.tail α) β
    simp_rw [hih]
    relabel_uniform ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (finConsEquiv (DPFCW κ) m) (Equiv.refl _)))

private theorem hybridTailDist_n_eq_sim {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun sB =>
      (hybridTailDist prg convert n b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.fst, cwOut := tail.snd } : DPFTreeKey κ n Out)) =
      ProbComp.eval (treeDPFSimKey κ n Out) := by
  simp_rw [hybridTailDist_self_eq_uniform prg convert hconv b _ α β]
  rw [eval_treeDPFSimKey]
  relabel_uniform (dpfTreeKeyEquivProd κ n Out).symm

/-- Single-coordinate PRG reduction adversary for level `ω : Fin n`, given party `b`'s node
state `stB` at level `ω`. -/
private noncomputable def treeDPFStepAdv {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    {n : ℕ} → Fin n → DPFNode κ → (Fin n → Bool) → Out →
      (((Fin n → DPFCW κ) × Out) → PMF Bool) →
      PRG.Adversary ((BitString κ × Bool) × (BitString κ × Bool))
  | _ + 1, ω, stB, α, β, D, prgOut =>
    Fin.cases
      (let cw := dpfCWFromOut prg stB.seed prgOut (α 0)
       let stB' := dpfStep prg stB cw (α 0)
       let stOther' := dpfStepOut prgOut (!stB.ctrl) cw (α 0)
       let tail := dpfGenTailParty prg convert b stB' stOther' (Fin.tail α) β
       D (Fin.cons cw tail.fst, tail.snd))
      (fun ω' =>
        (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
          treeDPFStepAdv b prg convert ω' (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
            (fun tail => D (Fin.cons cw₀ tail.fst, tail.snd)) prgOut)
      ω

private theorem eval_stepAdv_real_and_ideal {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DPFNode κ) (α : Fin n → Bool) (β : Out)
      (D : ((Fin n → DPFCW κ) × Out) → PMF Bool),
      prg.realExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert ω.val b stB α β).bind D ∧
      PRG.Generator.idealExperiment (treeDPFStepAdv b prg convert ω stB α β D) =
        (hybridTailDist prg convert (ω.val + 1) b stB α β).bind D
  | 0, ω, _, _, _, _ => Fin.elim0 ω
  | m + 1, ω, stB, α, β, D => by
    rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
    · constructor
      · simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map,
          treeDPFStepAdv, Fin.cases_zero, Fin.val_zero, hybridTailDist]
        change (PMF.uniformOfFintype (BitString κ)).bind _ =
          (PMF.uniformOfFintype (BitString κ)).bind _
        congr 1 with sOther : 1
        dsimp only [Function.comp_def]
        rw [dpfGenTailParty_succ]
        rfl
      · simp only [PRG.Generator.idealExperiment, treeDPFStepAdv, Fin.cases_zero, Fin.val_zero]
        have hhyb1 : hybridTailDist prg convert 1 b stB α β =
            (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
              ((PMF.uniformOfFintype (BitString κ)).map fun sOther' =>
                dpfGenTailParty prg convert b (dpfStep prg stB cw₀ (α 0))
                  ⟨sOther', !(dpfStep prg stB cw₀ (α 0)).ctrl⟩ (Fin.tail α) β).map fun tail =>
                (Fin.cons cw₀ tail.fst, tail.snd) := by
          cases m <;> rfl
        rw [hhyb1]
        relabel_uniform (dpfHopEquiv prg stB.seed stB.ctrl (α 0)).symm with p
        obtain ⟨hcw, hnode⟩ := dpfHopEquiv_symm_spec prg stB (α 0) p.1 p.2
        rw [hcw, hnode]
    · have ih (cw₀ : DPFCW κ) := eval_stepAdv_real_and_ideal b prg convert ω'
        (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
        (fun tail => D (Fin.cons cw₀ tail.fst, tail.snd))
      constructor
      · simp only [PRG.Generator.realExperiment, treeDPFStepAdv, Fin.cases_succ, Fin.val_succ,
          hybridTailDist]
        peel_binds cw₀
        rw [PMF.bind_map]
        exact (ih cw₀).left
      · simp only [PRG.Generator.idealExperiment, treeDPFStepAdv, Fin.cases_succ, Fin.val_succ,
          hybridTailDist]
        peel_binds cw₀
        rw [PMF.bind_map]
        exact (ih cw₀).right

/-- Hybrid PRG reduction adversary for BGI's depth-`n` GGM-tree DPF when `NeZero n`: samples
a random root seed `sB` and uniform level index `ω : Fin n`, runs `treeDPFStepAdv` on the PRG
challenge `prgOut`, and evaluates distinguisher `D` on the resulting key. -/
noncomputable def treeDPFReduction {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    (b : Bool)
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    PRG.Adversary ((BitString κ × Bool) × (BitString κ × Bool)) :=
  fun prgOut =>
    (PMF.uniformOfFintype (Fin n)).bind fun ω =>
      (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
        treeDPFStepAdv b prg convert ω ⟨sB, b⟩ α β
          (fun tail => D { initSeed := sB, cws := tail.fst, cwOut := tail.snd }) prgOut

/-- Signed form of `treeDPF_privacy_eq`: the success gap of `D` between party `b`'s real key and
`treeDPFSimKey` is `n` times the success gap of `treeDPFReduction` between a generated and a
uniform PRG output. -/
private theorem treeDPF_privacy_gap {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.succProbability ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D) : ℝ) -
        Game.succProbability ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) =
      n * ((Game.succProbability (prg.realExperiment (treeDPFReduction b prg convert α β D)) : ℝ) -
        Game.succProbability
          (PRG.Generator.idealExperiment (treeDPFReduction b prg convert α β D))) := by
  let games : ℕ → Game := fun j =>
    ((PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      (hybridTailDist prg convert j b ⟨sB, b⟩ α β).map fun tail =>
        ({ initSeed := sB, cws := tail.fst, cwOut := tail.snd } : DPFTreeKey κ n Out)).bind D
  have havg := Game.succProbability_hybrid_average games n n le_rfl
  have h0 : games 0 = (ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D := by
    simp only [games, hybridTailDist_zero_eq_real]
  have hn_eq : games n = (ProbComp.eval (treeDPFSimKey κ n Out)).bind D := by
    simp only [games, hybridTailDist_n_eq_sim prg convert hconv]
  have hreal_red : prg.realExperiment (treeDPFReduction b prg convert α β D) =
      (PMF.uniformOfFintype (Fin n)).bind fun ω =>
        if ω.val < n then games ω.val else PMF.pure false := by
    unfold treeDPFReduction
    rw [PRG.Generator.realExperiment]
    peel_binds ω
    simp only [ω.isLt, ↓reduceIte, games]
    peel_binds sB
    rw [PMF.bind_map]
    exact (eval_stepAdv_real_and_ideal b prg convert ω ⟨sB, b⟩ α β
      (fun tail => D { initSeed := sB, cws := tail.fst, cwOut := tail.snd })).left
  have hideal_red : PRG.Generator.idealExperiment (treeDPFReduction b prg convert α β D) =
      (PMF.uniformOfFintype (Fin n)).bind fun ω =>
        if ω.val < n then games (ω.val + 1) else PMF.pure false := by
    unfold treeDPFReduction
    rw [PRG.Generator.idealExperiment]
    peel_binds ω
    simp only [ω.isLt, ↓reduceIte, games]
    peel_binds sB
    rw [PMF.bind_map]
    exact (eval_stepAdv_real_and_ideal b prg convert ω ⟨sB, b⟩ α β
      (fun tail => D { initSeed := sB, cws := tail.fst, cwOut := tail.snd })).right
  rw [h0, hn_eq, ← hreal_red, ← hideal_red] at havg
  exact havg

/-- **Concrete hybrid privacy identity for BGI's GGM-tree DPF (`[NeZero n]`)**: intermediate
concrete step (`#5293`) showing the distinguishing advantage between party `b`'s real key and
`treeDPFSimKey` equals `n * prg.advantage (treeDPFReduction ...)`. -/
theorem treeDPF_privacy_eq {κ n : ℕ} [NeZero n] {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin n → Bool) (β : Out)
    (D : DPFTreeKey κ n Out → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg prg convert b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey κ n Out)).bind D) : ℝ) =
      n * prg.advantage (treeDPFReduction b prg convert α β D) := by
  rw [PRG.Generator.advantage_eq_game, Game.coe_advantage, Game.coe_advantage,
    treeDPF_privacy_gap prg convert hconv b α β D, abs_mul, Nat.abs_cast]

private theorem eval_treeDPFKeyProg_zero {κ : ℕ} {Out : Type} [AddCommGroup Out]
    [Fintype Out] [Nonempty Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out)
    (hconv : (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype Out)
    (b : Bool) (α : Fin 0 → Bool) (β : Out) :
    ProbComp.eval (treeDPFKeyProg prg convert b α β) = ProbComp.eval (treeDPFSimKey κ 0 Out) := by
  rw [← hybridTailDist_zero_eq_real, ← hybridTailDist_n_eq_sim prg convert hconv]

end TreePrivacy

end TreeDPF

section Asymptotic

open Turing.MultiTapeTM

/-! ### Word-level encodings for BGI GGM-tree DPF and 2-server PIR -/

/-- Equivalence between a flat `(2 * κ + 2)`-bit word and a structured PRG output pair
`((sL, tL), (sR, tR))`. -/
@[expose] def prgOutEquiv (κ : ℕ) :
    BitString (2 * κ + 2) ≃ (BitString κ × Bool) × (BitString κ × Bool) where
  toFun u :=
    ((BitString.ofList κ ((List.ofFn u).take κ), (List.ofFn u).getD κ false),
     (BitString.ofList κ (((List.ofFn u).drop (κ + 1)).take κ),
      (List.ofFn u).getD (2 * κ + 1) false))
  invFun
    | ((sL, tL), (sR, tR)) =>
      BitString.ofList (2 * κ + 2) (List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR])
  left_inv u := by
    ext i
    simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_append,
      List.length_append, List.length_ofFn, List.length_singleton, List.getElem?_ofFn,
      List.getElem?_take, List.getElem?_drop]
    by_cases h1 : i.val < κ
    · simp [h1, show i.val < κ + 1 by omega, show i.val < κ + 1 + κ by omega, i.isLt]
    · by_cases h2 : i.val = κ
      · have hlt : κ < 2 * κ + 2 := by omega
        simp only [h2, lt_self_iff_false, ↓reduceIte, show κ < κ + 1 by omega,
          show κ < κ + 1 + κ by omega, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some, hlt, ↓reduceDIte]
        exact congrArg u (Fin.ext h2.symm)
      · by_cases h3 : i.val < 2 * κ + 1
        · simp [show ¬ i.val < κ + 1 by omega, show i.val < κ + 1 + κ by omega,
            show i.val - (κ + 1) < κ by omega, show κ + 1 + (i.val - (κ + 1)) = i.val by omega,
            i.isLt]
        · have h6 : i.val = 2 * κ + 1 := by omega
          have hlt : 2 * κ + 1 < 2 * κ + 2 := by omega
          simp only [h6, show ¬ 2 * κ + 1 < κ + 1 + κ by omega, ↓reduceIte,
            show 2 * κ + 1 - (κ + 1 + κ) = 0 by omega, List.getElem?_cons_zero,
            Option.getD_some, hlt, ↓reduceDIte]
          exact congrArg u (Fin.ext h6.symm)
  right_inv p := by
    rcases p with ⟨⟨sL, tL⟩, ⟨sR, tR⟩⟩
    have hfull_len :
        (List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR]).length = 2 * κ + 2 := by
      simp; omega
    have hof : List.ofFn (BitString.ofList (2 * κ + 2)
        (List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR])) =
        List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR] :=
      BitString.ofFn_ofList hfull_len
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · dsimp only; rw [hof]; ext i
      simp [BitString.ofList, List.getD_eq_getElem?_getD, i.isLt]
    · dsimp only; rw [hof]
      simp [List.getD_eq_getElem?_getD]
    · dsimp only; rw [hof]; ext i
      simp [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_append, i.isLt,
        show ¬ κ + 1 + i.val < κ by omega, show κ + 1 + i.val - κ = i.val + 1 by omega]
    · dsimp only; rw [hof]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, show ¬ 2 * κ + 1 < κ by omega,
        show 2 * κ + 1 - κ = κ + 1 by omega]

/-- Structured finite PRG at seed length `κ` induced by a word generator `List Bool → List Bool`. -/
@[expose] def wordPRG (generator : List Bool → List Bool) (κ : ℕ) :
    PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)) :=
  ⟨fun s => prgOutEquiv κ (BitString.ofList (2 * κ + 2) (generator (List.ofFn s)))⟩

/-- Flat `(κ + 2)`-bit encoding of a single-level correction word `DPFCW κ`. -/
@[expose] def encodeDPFCW {κ : ℕ} (cw : DPFCW κ) : List Bool :=
  List.ofFn cw.seedCW ++ [cw.ctrlL, cw.ctrlR]

private theorem length_encodeDPFCW {κ : ℕ} (cw : DPFCW κ) :
    (encodeDPFCW cw).length = κ + 2 := by
  simp [encodeDPFCW]

private theorem length_flatten_encodeDPFCW {κ n : ℕ} (cws : Fin n → DPFCW κ) :
    (List.ofFn fun i => encodeDPFCW (cws i)).flatten.length = n * (κ + 2) := by
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def, length_encodeDPFCW]

/-- Flat `(κ + n * (κ + 2) + κ)`-bit encoding of a `BitString κ`-valued GGM-tree DPF key. -/
@[expose] def encodeDPFTreeKey {κ n : ℕ} (k : DPFTreeKey κ n (BitString κ)) : List Bool :=
  List.ofFn k.initSeed ++ (List.ofFn fun i => encodeDPFCW (k.cws i)).flatten ++ List.ofFn k.cwOut

/-- Every encoded key has `κ + n * (κ + 2) + κ` bits. -/
theorem length_encodeDPFTreeKey {κ n : ℕ} (k : DPFTreeKey κ n (BitString κ)) :
    (encodeDPFTreeKey k).length = κ + n * (κ + 2) + κ := by
  rw [encodeDPFTreeKey, List.length_append, List.length_append, length_flatten_encodeDPFCW,
    List.length_ofFn, List.length_ofFn]

/-- Convert a `(κ + 1)`-bit leaf seed to `ZMod 2` by reading its first bit. -/
@[expose] def convBit0 (κ : ℕ) (s : BitString (κ + 1)) : ZMod 2 :=
  if s 0 then 1 else 0

/-- Flat `(κ + n * (κ + 2) + 1)`-bit encoding of a `ZMod 2`-valued GGM-tree DPF key. -/
@[expose] def encodeDPFTreeKeyZMod2 {κ n : ℕ} (k : DPFTreeKey κ n (ZMod 2)) : List Bool :=
  List.ofFn k.initSeed ++ (List.ofFn fun i => encodeDPFCW (k.cws i)).flatten ++
    [decide (k.cwOut = 1)]

/-- Mapping uniform `DPFCW κ` through `encodeDPFCW` produces a uniform `(κ + 2)`-bit word. -/
theorem map_encodeDPFCW_uniform (κ : ℕ) :
    (PMF.uniformOfFintype (DPFCW κ)).map encodeDPFCW = BitString.uniformList (κ + 2) := by
  let e : DPFCW κ ≃ BitString (κ + 2) :=
    { toFun := fun cw => BitString.ofList (κ + 2) (encodeDPFCW cw)
      invFun := fun u =>
        { seedCW := BitString.ofList κ ((List.ofFn u).take κ)
          ctrlL := (List.ofFn u).getD κ false
          ctrlR := (List.ofFn u).getD (κ + 1) false }
      left_inv := fun ⟨s, l, r⟩ => by
        have hof : List.ofFn (BitString.ofList (κ + 2) (encodeDPFCW ⟨s, l, r⟩)) =
            List.ofFn s ++ [l, r] :=
          BitString.ofFn_ofList (length_encodeDPFCW ⟨s, l, r⟩)
        ext i
        · dsimp only; rw [hof]
          simp [BitString.ofList, List.getD_eq_getElem?_getD, i.isLt]
        · dsimp only; rw [hof]
          simp [List.getD_eq_getElem?_getD]
        · dsimp only; rw [hof]
          simp [List.getD_eq_getElem?_getD]
      right_inv := fun u => by
        ext i
        simp only [encodeDPFCW, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_ofFn, List.getElem?_ofFn, List.getElem?_take]
        by_cases h1 : i.val < κ
        · simp [h1, i.isLt]
        · by_cases h2 : i.val = κ
          · have hlt : κ < κ + 2 := by omega
            simp only [h2, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some, hlt, ↓reduceDIte]
            exact congrArg u (Fin.ext h2.symm)
          · have h3 : i.val = κ + 1 := by omega
            have hlt : κ + 1 < κ + 2 := by omega
            simp only [h3, show ¬ κ + 1 < κ by omega, ↓reduceIte, show κ + 1 - κ = 1 by omega,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hlt, ↓reduceDIte]
            exact congrArg u (Fin.ext h3.symm) }
  rw [BitString.uniformList]
  relabel_uniform e with cw
  exact (BitString.ofFn_ofList (length_encodeDPFCW cw)).symm

private theorem map_flatten_encodeDPFCW_uniform (κ : ℕ) :
    ∀ n : ℕ,
      (PMF.uniformOfFintype (Fin n → DPFCW κ)).map
          (fun cws => (List.ofFn fun i => encodeDPFCW (cws i)).flatten) =
        BitString.uniformList (n * (κ + 2))
  | 0 => by
    simp only [Nat.zero_mul, BitString.uniformList_zero, List.ofFn_zero, List.flatten_nil]
    exact PMF.bind_const _ _
  | n + 1 => by
    rw [show (n + 1) * (κ + 2) = (κ + 2) + n * (κ + 2) by ring, BitString.uniformList_add,
      ← map_encodeDPFCW_uniform κ, ← map_flatten_encodeDPFCW_uniform κ n]
    relabel_uniform (finConsEquiv (DPFCW κ) n) with p
    simp [finConsEquiv, List.ofFn_succ]

private theorem eval_treeDPFSimKey_map_encode (κ n : ℕ) :
    (ProbComp.eval (treeDPFSimKey κ n (BitString κ))).map encodeDPFTreeKey =
      BitString.uniformList (κ + n * (κ + 2) + κ) := by
  rw [eval_treeDPFSimKey, BitString.uniformList_add, BitString.uniformList_add,
    ← map_flatten_encodeDPFCW_uniform κ n, BitString.uniformList]
  relabel_uniform (dpfTreeKeyEquivProd κ n (BitString κ)).symm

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
  (dpfStepWordOut par.fst (generator st.fst.fst) st.fst.snd
      (dpfCWWordFromOut par.fst (generator st.fst.fst) (generator st.snd.fst.fst)
        (par.snd.getD i false))
      (par.snd.getD i false),
   dpfStepWordOut par.fst (generator st.snd.fst.fst) st.snd.fst.snd
      (dpfCWWordFromOut par.fst (generator st.fst.fst) (generator st.snd.fst.fst)
        (par.snd.getD i false))
      (par.snd.getD i false),
   st.snd.snd ++ dpfCWWordFromOut par.fst (generator st.fst.fst) (generator st.snd.fst.fst)
      (par.snd.getD i false))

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

private def treeDPFAssembleWord (generator : List Bool → List Bool) (κ : ℕ) (b : Bool)
    (α β : List Bool) (ω : ℕ) (sB cwsPrefix prgOut : List Bool) : List Bool :=
  let cur := dpfAdvancePrefixWord generator κ sB b α cwsPrefix ω
  let outB := generator cur.fst
  let keep := α.getD ω false
  let cw := dpfCWWordFromOut κ outB prgOut keep
  let nextB := dpfStepWordOut κ outB cur.snd cw keep
  let nextO := dpfStepWordOut κ prgOut (!cur.snd) cw keep
  sB ++ cwsPrefix ++ cw ++
    dpfGenTailWord generator κ nextB.fst nextB.snd nextO.fst nextO.snd (α.drop (ω + 1)) β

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
noncomputable def treeDPFSampledWordReduction (generator : List Bool → List Bool)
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
    (cw : List Bool) (dir : Bool) :
    (dpfStepWordOut κ out ctrl cw dir).fst.length ≤ κ := by
  dsimp only [dpfStepWordOut]
  cases dir <;> cases ctrl <;> simp

private theorem length_dpfCWWordFromOut_le (κ : ℕ) (outB outOther : List Bool) (keep : Bool) :
    (dpfCWWordFromOut κ outB outOther keep).length ≤ κ + 2 := by
  dsimp only [dpfCWWordFromOut]
  cases keep <;> simp

private abbrev encDPFTailState :
    ((List Bool × Bool) × (List Bool × Bool) × List Bool) ↪ List Bool :=
  encProd (encProd encBits encBool) (encProd (encProd encBits encBool) encBits)

private theorem dpfGenTailStep_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ((List Bool × Bool) × (List Bool × Bool) × List Bool)) × ℕ =>
        dpfGenTailStep generator p.fst.fst p.fst.snd p.snd)
      (encProd (encProd (encProd encUnary encBits) encDPFTailState) encUnary)
      encDPFTailState := by
  realize_ppt [dpfGenTailStep, dpfStepWordOut, dpfCWWordFromOut]

private theorem dpfGenTailWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × (List Bool × Bool)) =>
        dpfGenTailWord generator x.fst.fst x.snd.fst.fst x.snd.fst.snd
          x.snd.snd.fst x.snd.snd.snd x.fst.snd.fst x.fst.snd.snd)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd (encProd encBits encBool) (encProd encBits encBool)))
      encBits := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits encBool) (encProd encBits encBool))
  have _ := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary encBits) (encL := encList encUnary)
    (encB := encDPFTailState) (encA := encUnary) (encIn := encIn)
    (par := fun x => (x.fst.fst, x.fst.snd.fst))
    (list := fun x => List.range x.fst.snd.fst.length)
    (init := fun x => (x.snd.fst, x.snd.snd, ([] : List Bool)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (dpfGenTailStep_polyTime hgen)
    (growth := fun x => 9 * x.fst.fst + 12)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 9 * x.fst.fst + 12) encIn encUnary)
        |>.polyBounded_length)
    (fun x st i _ => by
      have h1 := length_dpfStepWordOut_le x.fst.fst (generator st.fst.fst) st.fst.snd
        (dpfCWWordFromOut x.fst.fst (generator st.fst.fst) (generator st.snd.fst.fst)
          (x.fst.snd.fst.getD i false)) (x.fst.snd.fst.getD i false)
      have h2 := length_dpfStepWordOut_le x.fst.fst (generator st.snd.fst.fst) st.snd.fst.snd
        (dpfCWWordFromOut x.fst.fst (generator st.fst.fst) (generator st.snd.fst.fst)
          (x.fst.snd.fst.getD i false)) (x.fst.snd.fst.getD i false)
      have h3 := length_dpfCWWordFromOut_le x.fst.fst (generator st.fst.fst)
        (generator st.snd.fst.fst) (x.fst.snd.fst.getD i false)
      simp only [encDPFTailState, dpfGenTailStep, length_encProd, encBits_apply,
        List.length_append]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)
  realize_ppt [dpfGenTailWord]

private theorem dpfPrefixStep_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × (List Bool × Bool)) × ℕ =>
        dpfPrefixStep generator p.fst.fst p.fst.snd p.snd)
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) (encProd encBits encBool))
        encUnary)
      (encProd encBits encBool) := by
  realize_ppt [dpfPrefixStep, dpfStepWordOut]

private theorem dpfAdvancePrefixWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × ℕ) =>
        dpfAdvancePrefixWord generator x.fst.fst x.snd.fst.fst x.snd.fst.snd
          x.fst.snd.fst x.fst.snd.snd x.snd.snd)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd (encProd encBits encBool) encUnary))
      (encProd encBits encBool) := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits encBool) encUnary)
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encBits encBits)) (encL := encList encUnary)
    (encB := encProd encBits encBool) (encA := encUnary) (encIn := encIn)
    (par := Prod.fst) (list := fun x => List.range x.snd.snd) (init := fun x => x.snd.fst)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (dpfPrefixStep_polyTime hgen)
    (growth := fun x => 2 * x.fst.fst + 2)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 2 * x.fst.fst + 2) encIn encUnary)
        |>.polyBounded_length)
    (fun x st i _ => by
      have h1 := length_dpfStepWordOut_le x.fst.fst (generator st.fst) st.snd
        ((x.fst.snd.snd.drop (i * (x.fst.fst + 2))).take (x.fst.fst + 2))
        (x.fst.snd.fst.getD i false)
      simp only [dpfPrefixStep, length_encProd, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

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
  have _ := dpfAdvancePrefixWord_polyTime hgen
  have _ := dpfGenTailWord_polyTime hgen
  realize_ppt [treeDPFWordReduction, treeDPFAssembleWord, dpfStepWordOut, dpfCWWordFromOut]

/-- **Uniform strict-PPT certificate for `treeDPFSampledWordReduction`**: as
`isPPT_treeDPFWordReduction`, for a uniform strict-PPT target sampler and point, payload and
auxiliary maps computable in deterministic polynomial time from the parameter and the sample. -/
@[program_certificate]
private theorem isPPT_treeDPFSampledWordReduction {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool} {D : Distinguisher}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hD : IsPPT encBool D) :
    IsPPT encBool (treeDPFSampledWordReduction generator b depth sample point payload aux D) := by
  have _ := dpfAdvancePrefixWord_polyTime hgen
  have _ := dpfGenTailWord_polyTime hgen
  realize_ppt [treeDPFSampledWordReduction, treeDPFWordReduction, treeDPFAssembleWord,
    dpfStepWordOut, dpfCWWordFromOut]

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
  realize_ppt [treeDPFSampledWordChallenge, treeDPFAssembleWord, dpfStepWordOut, dpfCWWordFromOut]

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
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ω _ => ?_
  split_ifs
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Bool.true_and]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun sB _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cwsPrefix _ => ?_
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

/-! ### Exact equivalence between word-level and typed BGI GGM-tree reductions -/

private theorem ofFn_take_eq {κ : ℕ} (w : BitString (2 * κ + 2)) :
    (List.ofFn w).take κ = List.ofFn (BitString.ofList κ ((List.ofFn w).take κ)) :=
  (BitString.ofFn_ofList (by simp; omega)).symm

private theorem ofFn_drop_take_eq {κ : ℕ} (w : BitString (2 * κ + 2)) :
    ((List.ofFn w).drop (κ + 1)).take κ =
      List.ofFn (BitString.ofList κ (((List.ofFn w).drop (κ + 1)).take κ)) :=
  (BitString.ofFn_ofList (by simp; omega)).symm

private theorem dpfStepWordOut_eq {κ : ℕ} (out : BitString (2 * κ + 2)) (ctrl : Bool)
    (cw : DPFCW κ) (dir : Bool) :
    dpfStepWordOut κ (List.ofFn out) ctrl (encodeDPFCW cw) dir =
      ((dpfStepOut (prgOutEquiv κ out) ctrl cw dir).seed |> List.ofFn,
       (dpfStepOut (prgOutEquiv κ out) ctrl cw dir).ctrl) := by
  have hcw_take : (encodeDPFCW cw).take κ = List.ofFn cw.seedCW := by simp [encodeDPFCW]
  have hcw_l : (encodeDPFCW cw).getD κ false = cw.ctrlL := by
    simp [encodeDPFCW, List.getD_eq_getElem?_getD]
  have hcw_r : (encodeDPFCW cw).getD (κ + 1) false = cw.ctrlR := by
    simp [encodeDPFCW, List.getD_eq_getElem?_getD]
  have htake := ofFn_take_eq out
  have hdrop := ofFn_drop_take_eq out
  dsimp only [dpfStepWordOut, dpfStepOut, prgOutEquiv, Equiv.coe_fn_mk]
  rw [hcw_take, hcw_l, hcw_r]
  cases dir <;> cases ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true]
  · exact htake
  · rw [BitString.ofFn_add, ← htake]
  · exact hdrop
  · rw [BitString.ofFn_add, ← hdrop]

private theorem dpfStepWordOut_generator_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (st : DPFNode κ) (cw : DPFCW κ) (dir : Bool) :
    dpfStepWordOut κ (generator (List.ofFn st.seed)) st.ctrl (encodeDPFCW cw) dir =
      ((dpfStep (wordPRG generator κ) st cw dir).seed |> List.ofFn,
       (dpfStep (wordPRG generator κ) st cw dir).ctrl) := by
  set outB : BitString (2 * κ + 2) := BitString.ofList (2 * κ + 2) (generator (List.ofFn st.seed))
  have houtB : generator (List.ofFn st.seed) = List.ofFn outB :=
    (BitString.ofFn_ofList (by simp [hlen])).symm
  rw [houtB]
  exact dpfStepWordOut_eq outB st.ctrl cw dir

private theorem dpfCWWordFromOut_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (sB : BitString κ) (outOther : BitString (2 * κ + 2)) (keep : Bool) :
    dpfCWWordFromOut κ (generator (List.ofFn sB)) (List.ofFn outOther) keep =
      encodeDPFCW (dpfCWFromOut (wordPRG generator κ) sB (prgOutEquiv κ outOther) keep) := by
  set outB : BitString (2 * κ + 2) := BitString.ofList (2 * κ + 2) (generator (List.ofFn sB))
  have houtB : generator (List.ofFn sB) = List.ofFn outB :=
    (BitString.ofFn_ofList (by simp [hlen])).symm
  have hword : wordPRG generator κ sB = prgOutEquiv κ outB := rfl
  have htB := ofFn_take_eq outB
  have hdB := ofFn_drop_take_eq outB
  have htO := ofFn_take_eq outOther
  have hdO := ofFn_drop_take_eq outOther
  rw [houtB]
  dsimp only [dpfCWWordFromOut, dpfCWFromOut, encodeDPFCW]
  rw [hword]
  dsimp only [prgOutEquiv, Equiv.coe_fn_mk]
  cases keep <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [BitString.ofFn_add, ← hdB, ← hdO]
  · rw [BitString.ofFn_add, ← htB, ← htO]

private theorem dpfCWOut_bitString_eq {κ : ℕ} (b : Bool) (stB stO : DPFNode κ) (β : BitString κ) :
    (if b then dpfCWOut id stO stB β else dpfCWOut id stB stO β) =
      β + stB.seed + stO.seed := by
  have hneg : ∀ x : BitString κ, -x = x := BitString.neg_eq_self
  cases b <;> dsimp only [dpfCWOut, ↓reduceIte, Bool.false_eq_true, id_eq]
  · cases stO.ctrl <;> simp only [↓reduceIte, Bool.false_eq_true, hneg, sub_eq_add_neg]
  · cases stB.ctrl <;> simp only [↓reduceIte, Bool.false_eq_true, hneg, sub_eq_add_neg] <;> abel

private theorem dpfGenTailStep_foldl_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool) :
    ∀ {n : ℕ} (stB stO : DPFNode κ) (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (acc : List Bool),
      let fin := (List.range n).foldl (dpfGenTailStep generator (κ, α))
        ((List.ofFn stB.seed, stB.ctrl), (List.ofFn stO.seed, stO.ctrl), acc)
      let res := dpfGenTailParty (wordPRG generator κ) id b stB stO (BitString.ofList n α) β
      fin.snd.snd ++ List.zipWith xor (List.zipWith xor (List.ofFn β) fin.fst.fst)
          fin.snd.fst.fst =
        acc ++ (List.ofFn fun i => encodeDPFCW (res.fst i)).flatten ++ List.ofFn res.snd
  | 0, stB, stO, α, _, β, acc => by
    have hres : (dpfGenTailParty (wordPRG generator κ) id b stB stO
        (BitString.ofList 0 α) β).snd = β + stB.seed + stO.seed := by
      cases b
      · simpa [dpfGenTailParty, dpfGenTail] using dpfCWOut_bitString_eq false stB stO β
      · simpa [dpfGenTailParty, dpfGenTail] using dpfCWOut_bitString_eq true stB stO β
    dsimp only [List.range_zero, List.foldl_nil]
    rw [List.ofFn_zero, List.flatten_nil, List.append_nil, hres,
      show (xor : Bool → Bool → Bool) = Bool.xor from rfl, ← BitString.ofFn_add,
      ← BitString.ofFn_add]
  | m + 1, stB, stO, α, hα, β, acc => by
    cases α with
    | nil => simp at hα
    | cons a₀ αtl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
      have hα0 : BitString.ofList (m + 1) (a₀ :: αtl) 0 = a₀ := rfl
      have hαtl : Fin.tail (BitString.ofList (m + 1) (a₀ :: αtl)) = BitString.ofList m αtl := by
        ext i; rfl
      set outO : BitString (2 * κ + 2) :=
        BitString.ofList (2 * κ + 2) (generator (List.ofFn stO.seed))
      have houtO : generator (List.ofFn stO.seed) = List.ofFn outO :=
        (BitString.ofFn_ofList (by simp [hlen])).symm
      set cw := dpfCWFromOut (wordPRG generator κ) stB.seed (wordPRG generator κ stO.seed) a₀
      have hcw_eq : dpfCWWordFromOut κ (generator (List.ofFn stB.seed))
          (generator (List.ofFn stO.seed)) a₀ = encodeDPFCW cw := by
        rw [houtO]
        exact dpfCWWordFromOut_eq generator hlen stB.seed outO a₀
      have hstepB := dpfStepWordOut_generator_eq generator hlen stB cw a₀
      have hstepO := dpfStepWordOut_generator_eq generator hlen stO cw a₀
      have hrange : (List.range (m + 1)).foldl (dpfGenTailStep generator (κ, a₀ :: αtl))
          ((List.ofFn stB.seed, stB.ctrl), (List.ofFn stO.seed, stO.ctrl), acc) =
          (List.range m).foldl (dpfGenTailStep generator (κ, αtl))
            ((List.ofFn (dpfStep (wordPRG generator κ) stB cw a₀).seed,
              (dpfStep (wordPRG generator κ) stB cw a₀).ctrl),
             (List.ofFn (dpfStep (wordPRG generator κ) stO cw a₀).seed,
              (dpfStep (wordPRG generator κ) stO cw a₀).ctrl),
             acc ++ encodeDPFCW cw) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hhead : dpfGenTailStep generator (κ, a₀ :: αtl)
            ((List.ofFn stB.seed, stB.ctrl), (List.ofFn stO.seed, stO.ctrl), acc) 0 =
            ((List.ofFn (dpfStep (wordPRG generator κ) stB cw a₀).seed,
              (dpfStep (wordPRG generator κ) stB cw a₀).ctrl),
             (List.ofFn (dpfStep (wordPRG generator κ) stO cw a₀).seed,
              (dpfStep (wordPRG generator κ) stO cw a₀).ctrl),
             acc ++ encodeDPFCW cw) := by
          simp only [dpfGenTailStep, List.getD_cons_zero]
          rw [hcw_eq, hstepB, hstepO]
        rw [hhead]
        rfl
      have hih := dpfGenTailStep_foldl_eq generator hlen b
        (dpfStep (wordPRG generator κ) stB cw a₀)
        (dpfStep (wordPRG generator κ) stO cw a₀) αtl hα β (acc ++ encodeDPFCW cw)
      have htail_party := dpfGenTailParty_succ (wordPRG generator κ) id b stB stO
        (BitString.ofList (m + 1) (a₀ :: αtl)) β
      dsimp only
      rw [hrange, hih, htail_party]
      simp only [hα0, hαtl, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
        List.append_assoc]
      rfl

private theorem dpfGenTailWord_eq {κ n : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool)
    (stB stO : DPFNode κ) (α : List Bool) (hα : α.length = n) (β : BitString κ) :
    dpfGenTailWord generator κ (List.ofFn stB.seed) stB.ctrl (List.ofFn stO.seed) stO.ctrl
        α (List.ofFn β) =
      let res := dpfGenTailParty (wordPRG generator κ) id b stB stO (BitString.ofList n α) β
      (List.ofFn fun i => encodeDPFCW (res.fst i)).flatten ++ List.ofFn res.snd := by
  have h := dpfGenTailStep_foldl_eq generator hlen b stB stO α hα β []
  simpa only [dpfGenTailWord, hα, List.nil_append] using h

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
    BitString.eval_sampleList, ProbComp.eval_uniform]
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun s₁ => ?_)
  simp only [PMF.pure_map, Prod.map, encodeDPFTreeKey]
  have htail := dpfGenTailWord_eq generator hlen false ⟨s₀, false⟩ ⟨s₁, true⟩ α hα
    (BitString.ofList κ β)
  rw [BitString.ofFn_ofList hβ] at htail
  simp only [dpfGenTailParty, Bool.false_eq_true, ↓reduceIte] at htail
  simp [htail, List.append_assoc]

/-- `treeDPFKeyWord` denotes the encoded single-key distribution of `treeDPF` for
`Out = BitString κ` (`convert = id`). -/
theorem eval_treeDPFKeyWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (α β : ℕ → List Bool) (κ n : ℕ)
    (hα : (α κ).length = n) (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDPFKeyWord generator b α β κ) =
      (ProbComp.eval (treeDPFKeyProg (wordPRG generator κ) id b
        (BitString.ofList n (α κ)) (BitString.ofList κ (β κ)))).map encodeDPFTreeKey := by
  simp only [treeDPFKeyWord, treeDPFKeyProg, treeDPF, treeDPFGenOfSeeds,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun s₁ => ?_)
  simp only [PMF.map, PMF.pure_bind, Function.comp_def]
  apply congrArg PMF.pure
  have hβ_eq : β κ = List.ofFn (BitString.ofList κ (β κ)) := (BitString.ofFn_ofList hβ).symm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hβ_eq, dpfGenTailWord_eq generator hlen false ⟨s₀, false⟩ ⟨s₁, true⟩ (α κ) hα]
    simp [dpfGenTailParty, encodeDPFTreeKey, List.append_assoc]
  · simp only [↓reduceIte, Bool.not_true]
    rw [hβ_eq, dpfGenTailWord_eq generator hlen true ⟨s₁, true⟩ ⟨s₀, false⟩ (α κ) hα]
    simp [dpfGenTailParty, encodeDPFTreeKey, List.append_assoc]

/-- At depth `0` (`(α κ).length = 0`), `treeDPFKeyWord` evaluates identically to a uniform
`2 * κ`-bit string regardless of `generator`. -/
theorem eval_treeDPFKeyWord_depth_zero (generator : List Bool → List Bool)
    (b : Bool) (α β : ℕ → List Bool) (κ : ℕ) (hα : (α κ).length = 0)
    (hβ : (β κ).length = κ) :
    ProbComp.eval (treeDPFKeyWord generator b α β κ) =
      BitString.uniformList (κ + 0 * (κ + 2) + κ) := by
  let dummy : List Bool → List Bool := fun w => List.replicate (2 * w.length + 2) false
  have hdummy : ∀ w, (dummy w).length = 2 * w.length + 2 := fun w => by simp [dummy]
  have heq : ProbComp.eval (treeDPFKeyWord generator b α β κ) =
      ProbComp.eval (treeDPFKeyWord dummy b α β κ) := by
    simp [treeDPFKeyWord, dpfGenTailWord, List.length_eq_zero_iff.mp hα]
  rw [heq, eval_treeDPFKeyWord dummy hdummy b α β κ 0 hα hβ,
    eval_treeDPFKeyProg_zero (wordPRG dummy κ) id (PMF.map_id _) b _ _,
    eval_treeDPFSimKey_map_encode]

private theorem dpfGenTailStep_foldl_prefix (generator : List Bool → List Bool)
    (par : ℕ × List Bool) :
    ∀ (l : List ℕ) (st : (List Bool × Bool) × (List Bool × Bool) × List Bool),
      ∃ tail : List Bool,
        (l.foldl (dpfGenTailStep generator par) st).snd.snd = st.snd.snd ++ tail
  | [], st => ⟨[], (List.append_nil _).symm⟩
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
  let tB : Bool := b
  let tO : Bool := !b
  have hsB : (if b then List.ofFn s₁ else List.ofFn s₀) = List.ofFn sB := by
    cases b <;> rfl
  have hsO : (if b then List.ofFn s₀ else List.ofFn s₁) = List.ofFn sO := by
    cases b <;> rfl
  set outO : BitString (2 * κ + 2) :=
    BitString.ofList (2 * κ + 2) (generator (List.ofFn sO))
  have houtO : generator (List.ofFn sO) = List.ofFn outO :=
    (BitString.ofFn_ofList (by simp [hlen])).symm
  have hcw : dpfCWWordFromOut κ (generator (List.ofFn sB)) (generator (List.ofFn sO))
      ((α κ).getD 0 false) =
      encodeDPFCW (dpfGenCW (wordPRG generator κ) sB sO ((α κ).getD 0 false)) := by
    rw [houtO]
    exact dpfCWWordFromOut_eq generator hlen sB outO ((α κ).getD 0 false)
  have hfold : ∃ tail : List Bool,
      ((List.range (m + 1)).foldl (dpfGenTailStep generator (κ, α κ))
        ((List.ofFn sB, tB), (List.ofFn sO, tO), [])).snd.snd =
        encodeDPFCW (dpfGenCW (wordPRG generator κ) sB sO ((α κ).getD 0 false)) ++ tail := by
    rw [List.range_succ_eq_map, List.foldl_cons]
    obtain ⟨tail, htail⟩ := dpfGenTailStep_foldl_prefix generator (κ, α κ)
      ((List.range m).map (· + 1)) (dpfGenTailStep generator (κ, α κ)
        ((List.ofFn sB, tB), (List.ofFn sO, tO), []) 0)
    refine ⟨tail, ?_⟩
    simpa only [dpfGenTailStep, List.nil_append, hcw] using htail
  obtain ⟨tail, htail⟩ := hfold
  refine ⟨sB, sO, ?_, ?eq⟩
  case eq =>
    rw [hkey, hsB, dpfGenTailWord, hm, hsO]
    dsimp only
    rw [htail]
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
  | 0, st₀, st₁, _, β => by
    refine ⟨rfl, ?_⟩
    have hneg : ∀ x : BitString (κ + 1), -x = x := BitString.neg_eq_self
    rcases st₀ with ⟨s₀, c₀⟩
    rcases st₁ with ⟨s₁, c₁⟩
    dsimp only [dpfGenTail, dpfCWOut, convBit0, id_eq]
    cases c₁ <;>
      (simp only [↓reduceIte, Bool.false_eq_true, hneg, sub_eq_add_neg, Pi.add_apply];
       rcases _ : β 0 with _ | _ <;> rcases _ : s₀ 0 with _ | _ <;>
         rcases _ : s₁ 0 with _ | _ <;> rfl)
  | m + 1, st₀, st₁, α, β =>
    let cw := dpfGenCW prg st₀.seed st₁.seed (α 0)
    let ih := dpfGenTail_convBit0 prg (dpfStep prg st₀ cw (α 0)) (dpfStep prg st₁ cw (α 0))
      (Fin.tail α) β
    ⟨by dsimp only [dpfGenTail]; rw [ih.left], ih.right⟩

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
  have hβ_len : (true :: List.replicate κ false).length = κ + 1 := by simp
  have hβ0 :
      convBit0 κ (BitString.ofList (κ + 1) (true :: List.replicate κ false)) = (1 : ZMod 2) := rfl
  rw [treeDPFPirZMod2KeyWord, ProbComp.eval_map,
    eval_treeDPFKeyWord generator hlen b (fun j => α (j - 1))
      (fun j => true :: List.replicate (j - 1) false) (κ + 1) (depth κ)
      (by simp [hα]) (by simp [hβ_len]),
    PIR.IndexedScheme.eval_serverQuery, TwoPartyDPF.toPIRScheme]
  simp only [treeDPFKeyProg, treeDPF, treeDPFGenOfSeeds, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.map_comp, PMF.map_bind]
  congr 1; funext s₀
  congr 1; funext s₁
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, Nat.add_sub_cancel]
  apply congrArg PMF.pure
  have htail := dpfGenTail_convBit0 (wordPRG generator (κ + 1)) ⟨s₀, false⟩ ⟨s₁, true⟩
    (BitString.ofList (depth κ) (α κ)) (BitString.ofList (κ + 1) (true :: List.replicate κ false))
  rw [hβ0] at htail
  have htake_eq : ∀ (init : BitString (κ + 1)),
      (List.ofFn init ++
        (List.ofFn fun i => encodeDPFCW ((dpfGenTail (wordPRG generator (κ + 1)) id
          ⟨s₀, false⟩ ⟨s₁, true⟩ (BitString.ofList (depth κ) (α κ))
          (BitString.ofList (κ + 1) (true :: List.replicate κ false))).fst i)).flatten ++
        List.ofFn (dpfGenTail (wordPRG generator (κ + 1)) id ⟨s₀, false⟩ ⟨s₁, true⟩
          (BitString.ofList (depth κ) (α κ))
          (BitString.ofList (κ + 1) (true :: List.replicate κ false))).snd).take
          (κ + 1 + depth κ * (κ + 3) + 1) =
      List.ofFn init ++
        (List.ofFn fun i => encodeDPFCW ((dpfGenTail (wordPRG generator (κ + 1)) (convBit0 κ)
          ⟨s₀, false⟩ ⟨s₁, true⟩ (BitString.ofList (depth κ) (α κ)) 1).fst i)).flatten ++
        [decide ((dpfGenTail (wordPRG generator (κ + 1)) (convBit0 κ) ⟨s₀, false⟩ ⟨s₁, true⟩
          (BitString.ofList (depth κ) (α κ)) 1).snd = 1)] := by
    intro init
    set pref := List.ofFn init ++
      (List.ofFn fun i => encodeDPFCW ((dpfGenTail (wordPRG generator (κ + 1)) id
        ⟨s₀, false⟩ ⟨s₁, true⟩ (BitString.ofList (depth κ) (α κ))
        (BitString.ofList (κ + 1) (true :: List.replicate κ false))).fst i)).flatten
    have hpref_len : pref.length = κ + 1 + depth κ * (κ + 3) := by
      simp only [pref, List.length_append, List.length_ofFn, length_flatten_encodeDPFCW]
    rw [List.take_append, hpref_len,
      List.take_of_length_le (by omega : pref.length ≤ κ + 1 + depth κ * (κ + 3) + 1),
      show κ + 1 + depth κ * (κ + 3) + 1 - (κ + 1 + depth κ * (κ + 3)) = 1 by omega,
      List.ofFn_succ, List.take_succ_cons, List.take_zero, htail.right]
    simp only [pref, htail.left]
  cases b
  · simpa [Function.comp_def, encodeDPFTreeKey, encodeDPFTreeKeyZMod2] using htake_eq s₀
  · simpa [Function.comp_def, encodeDPFTreeKey, encodeDPFTreeKeyZMod2] using htake_eq s₁

private theorem dpfAdvancePrefixWord_step {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (st : DPFNode κ) (a₀ : Bool) (αtl : List Bool) (cw₀ : DPFCW κ) (cwsRest : List Bool) (ω' : ℕ) :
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

private theorem dpfAdvancePrefixWord_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) :
    ∀ {d : ℕ} (st : DPFNode κ) (cws : Fin d → DPFCW κ) (x : BitString d),
      dpfAdvancePrefixWord generator κ (List.ofFn st.seed) st.ctrl (List.ofFn x)
          (List.ofFn fun i => encodeDPFCW (cws i)).flatten d =
        (List.ofFn (dpfEvalState (wordPRG generator κ) st cws x).seed,
         (dpfEvalState (wordPRG generator κ) st cws x).ctrl)
  | 0, _, _, _ => rfl
  | m + 1, st, cws, x => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons,
      dpfAdvancePrefixWord_step generator hlen]
    exact dpfAdvancePrefixWord_eq generator hlen _ (Fin.tail cws) (Fin.tail x)

/-- Word-level DPF evaluation on an encoded key matches `treeDPF.eval` for `Out = BitString κ`
(`convert = id`). -/
theorem dpfEvalWord_eq {κ d : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (k : DPFTreeKey κ d (BitString κ)) (x : BitString d) :
    dpfEvalWord generator κ d b (encodeDPFTreeKey k) (List.ofFn x) =
      List.ofFn ((treeDPF (wordPRG generator κ) id).eval b k x) := by
  have h1 : (encodeDPFTreeKey k).take κ = List.ofFn k.initSeed := by
    rw [encodeDPFTreeKey, List.append_assoc, List.take_left' (by simp)]
  have h2 : ((encodeDPFTreeKey k).drop κ).take (d * (κ + 2)) =
      (List.ofFn fun i => encodeDPFCW (k.cws i)).flatten := by
    rw [encodeDPFTreeKey, List.append_assoc, List.drop_left' (by simp),
      List.take_left' (length_flatten_encodeDPFCW k.cws)]
  have h3 : ((encodeDPFTreeKey k).drop (κ + d * (κ + 2))).take κ = List.ofFn k.cwOut := by
    rw [encodeDPFTreeKey,
      List.drop_left' (by rw [List.length_append, List.length_ofFn, length_flatten_encodeDPFCW]),
      List.take_of_length_le (by simp)]
  dsimp only [dpfEvalWord, treeDPF, dpfLeafShare, id_eq]
  rw [h1, h2, h3, dpfAdvancePrefixWord_eq generator hlen ⟨k.initSeed, b⟩ k.cws x]
  cases b <;> cases (dpfEvalState (wordPRG generator κ) ⟨k.initSeed, _⟩ k.cws x).ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, BitString.neg_eq_self, add_zero, BitString.ofFn_add]

private theorem eval_assemble_bind_eq_stepAdv {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool)
    (prgOut : BitString (2 * κ + 2)) :
    ∀ {n : ℕ} (ω : Fin n) (stB : DPFNode κ) (α : List Bool), α.length = n →
      ∀ (β : BitString κ) (f : List Bool → PMF Bool) (pref : List Bool),
      (BitString.uniformList (ω.val * (κ + 2))).bind (fun cwsPrefix =>
        let cur := dpfAdvancePrefixWord generator κ (List.ofFn stB.seed) stB.ctrl α cwsPrefix ω.val
        let outB := generator cur.fst
        let keep := α.getD ω.val false
        let cw := dpfCWWordFromOut κ outB (List.ofFn prgOut) keep
        let nextB := dpfStepWordOut κ outB cur.snd cw keep
        let nextO := dpfStepWordOut κ (List.ofFn prgOut) (!cur.snd) cw keep
        f (pref ++ cwsPrefix ++ cw ++
          dpfGenTailWord generator κ nextB.fst nextB.snd nextO.fst nextO.snd
            (α.drop (ω.val + 1)) (List.ofFn β))) =
      treeDPFStepAdv b (wordPRG generator κ) id ω stB (BitString.ofList n α) β
        (fun tail => f (pref ++ (List.ofFn fun i => encodeDPFCW (tail.fst i)).flatten ++
          List.ofFn tail.snd))
        (prgOutEquiv κ prgOut)
  | 0, ω, _, _, _, _, _, _ => Fin.elim0 ω
  | m + 1, ω, stB, α, hα, β, f, pref => by
    cases α with
    | nil => simp at hα
    | cons a₀ αtl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hα
      have hα0 : BitString.ofList (m + 1) (a₀ :: αtl) 0 = a₀ := rfl
      have hαtl : Fin.tail (BitString.ofList (m + 1) (a₀ :: αtl)) = BitString.ofList m αtl := by
        ext i; rfl
      rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
      · simp only [Fin.val_zero, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
          dpfAdvancePrefixWord, List.range_zero, List.foldl_nil, List.getD_cons_zero,
          Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.append_nil,
          treeDPFStepAdv, Fin.cases_zero, hα0, hαtl]
        have hcw := dpfCWWordFromOut_eq generator hlen stB.seed prgOut a₀
        set cw := dpfCWFromOut (wordPRG generator κ) stB.seed (prgOutEquiv κ prgOut) a₀
        have hstepB := dpfStepWordOut_generator_eq generator hlen stB cw a₀
        have hstepO := dpfStepWordOut_eq prgOut (!stB.ctrl) cw a₀
        rw [hcw, hstepB, hstepO, dpfGenTailWord_eq generator hlen b _ _ αtl hα β]
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
          List.append_assoc]
      · simp only [Fin.val_succ, treeDPFStepAdv, Fin.cases_succ, hα0, hαtl]
        rw [show (ω'.val + 1) * (κ + 2) = (κ + 2) + ω'.val * (κ + 2) by ring,
          BitString.uniformList_add, ← map_encodeDPFCW_uniform κ, PMF.bind_bind, PMF.bind_map]
        congr 1; funext cw₀
        dsimp only [Function.comp_def]
        rw [PMF.bind_map]
        have hih := eval_assemble_bind_eq_stepAdv generator hlen b prgOut ω'
          (dpfStep (wordPRG generator κ) stB cw₀ a₀) αtl hα β f (pref ++ encodeDPFCW cw₀)
        convert hih using 1
        · congr 1; funext cwsRest
          dsimp only [Function.comp_def]
          rw [dpfAdvancePrefixWord_step generator hlen stB a₀ αtl cw₀ cwsRest ω'.val]
          simp only [List.getD_cons_succ, List.drop_succ_cons, List.append_assoc]
        · congr 1; funext tail
          simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
            List.append_assoc]

/-- Exact pointwise decomposition linking `treeDPFWordReduction` directly to the typed hybrid
reduction `treeDPFReduction` (at `Out = BitString κ`, `convert = id`): indices below `depth κ`
run `treeDPFReduction` with weight `depth κ / dyadicSize (depth κ)`, and padding indices output
`false`. -/
private theorem eval_treeDPFWordReduction_eq_treeDPFReduction
    (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) [NeZero (depth κ)]
    (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ)
    (prgOut : BitString (2 * κ + 2)) (r : Bool) :
    ProbComp.eval (treeDPFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      ((depth κ : ENNReal) / (dyadicSize (depth κ) : ENNReal)) *
        treeDPFReduction b (wordPRG generator κ) id (BitString.ofList (depth κ) (α κ))
          (BitString.ofList κ (β κ)) (fun key => ProbComp.eval (D κ (encodeDPFTreeKey key)))
          (prgOutEquiv κ prgOut) r +
      ((dyadicSize (depth κ) - depth κ : ℕ) : ENNReal) / (dyadicSize (depth κ) : ENNReal) *
        PMF.pure false r := by
  set m := depth κ
  set M := dyadicSize m
  have hm_pos : 0 < m := NeZero.pos m
  have hle : m ≤ M := (lt_dyadicSize m).le
  have hβ_eq : β κ = List.ofFn (BitString.ofList κ (β κ)) := (BitString.ofFn_ofList hβ).symm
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
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
    rw [PMF.bind_map]
    congr 1; funext sB
    dsimp only [Function.comp_def, treeDPFAssembleWord]
    conv_lhs => rw [hβ_eq]
    simpa only [encodeDPFTreeKey] using
      eval_assemble_bind_eq_stepAdv generator hlen b prgOut ω ⟨sB, b⟩ (α κ) hα
        (BitString.ofList κ (β κ)) (fun w => ProbComp.eval (D κ w)) (List.ofFn sB)
  have hlhs : ProbComp.eval (treeDPFWordReduction generator b depth α β D κ (List.ofFn prgOut)) r =
      (M : ENNReal)⁻¹ * ∑ j : Fin M,
        (if h : j.val < m then (step ⟨j.val, h⟩) r else PMF.pure false r) := by
    simp only [treeDPFWordReduction, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
      PMF.bind_map, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [Function.comp_def]
    split_ifs with h
    · rw [hstep_eq ⟨j.val, h⟩]
    · simp [ProbComp.eval_pure]
  have hred :
      treeDPFReduction b (wordPRG generator κ) id (BitString.ofList m (α κ))
        (BitString.ofList κ (β κ)) (fun key => ProbComp.eval (D κ (encodeDPFTreeKey key)))
        (prgOutEquiv κ prgOut) r = (m : ENNReal)⁻¹ * ∑ i : Fin m, (step i) r := by
    simp only [treeDPFReduction, step, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.card_fin, Finset.mul_sum]
  rw [hlhs, sum_fin_dyadic_split hle (fun i => (step i) r) (PMF.pure false r), mul_add]
  congr 1
  · rw [hred, div_eq_mul_inv, mul_right_comm (m : ENNReal), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
        (ENNReal.natCast_ne_top m), one_mul, mul_comm]
  · rw [div_eq_mul_inv, mul_right_comm, mul_comm (M : ENNReal)⁻¹]

/-! ### Asymptotic uniform strict-PPT privacy steps for BGI DPF and 2-server PIR -/

private theorem eval_wordReduction_on_map {γ : Type} (κ : ℕ) (ν : PMF γ)
    (toWord : γ → BitString (2 * κ + 2))
    (generator : List Bool → List Bool) (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (αf βf : ℕ → List Bool) (D : Distinguisher)
    [NeZero (depth κ)] (hα : (αf κ).length = depth κ) (hβ : (βf κ).length = κ) :
    distinguishingGame (ν.map fun a => List.ofFn (toWord a))
        (treeDPFWordReduction generator b depth αf βf D κ) true =
      ((depth κ : ENNReal) / (dyadicSize (depth κ) : ENNReal)) *
        (ν.bind fun a =>
          treeDPFReduction b (wordPRG generator κ) id (BitString.ofList (depth κ) (αf κ))
            (BitString.ofList κ (βf κ)) (fun key => ProbComp.eval (D κ (encodeDPFTreeKey key)))
            (prgOutEquiv κ (toWord a))) true := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm]
  congr 1
  have hpt := eval_treeDPFWordReduction_eq_treeDPFReduction generator hlen b depth αf βf D κ
    hα hβ (toWord a) true
  simpa only [Function.comp_def, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    mul_zero, add_zero] using hpt

/-- Signed word-level BGI GGM-tree hybrid for one fixed target: the success gap of `D` between
party `b`'s encoded key and a uniform word is `dyadicSize (depth κ)` times the success gap of
`treeDPFWordReduction` between a generated and a uniform PRG output. -/
theorem treeDPF_word_gap (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ) :
    (Game.succProbability
        (distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ)) (D κ)) : ℝ) -
      Game.succProbability
        (distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ)) (D κ)) =
      ((dyadicSize (depth κ) : ℝ≥0) : ℝ) *
        ((Game.succProbability (distinguishingGame (generatorEnsemble generator κ)
            (treeDPFWordReduction generator b depth α β D κ)) : ℝ) -
          Game.succProbability (distinguishingGame (BitString.uniformList (2 * κ + 2))
            (treeDPFWordReduction generator b depth α β D κ))) := by
  by_cases hm0 : depth κ = 0
  · have heq : ProbComp.eval (treeDPFKeyWord generator b α β κ) =
        BitString.uniformList (κ + depth κ * (κ + 2) + κ) := by
      rw [eval_treeDPFKeyWord generator hlen b α β κ 0 (hα.trans hm0) hβ,
        eval_treeDPFKeyProg_zero (wordPRG generator κ) id (PMF.map_id _) b _ _,
        eval_treeDPFSimKey_map_encode, hm0]
    simp [heq, treeDPFWordReduction, hm0, distinguishingGame_eq_bind]
  · have : NeZero (depth κ) := ⟨hm0⟩
    set m := depth κ
    set M := dyadicSize m
    have hM_ne : (M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le m) (lt_dyadicSize m)))
    let D' : DPFTreeKey κ m (BitString κ) → PMF Bool :=
      fun key => ProbComp.eval (D κ (encodeDPFTreeKey key))
    let adv := treeDPFReduction b (wordPRG generator κ) id
      (BitString.ofList m (α κ)) (BitString.ofList κ (β κ)) D'
    have hreal_true :
        distinguishingGame (generatorEnsemble generator κ)
            (treeDPFWordReduction generator b depth α β D κ) true =
          ((m : ENNReal) / (M : ENNReal)) * (wordPRG generator κ).realExperiment adv true := by
      have hgen : generatorEnsemble generator κ = (PMF.uniformOfFintype (BitString κ)).map fun s =>
          List.ofFn (BitString.ofList (2 * κ + 2) (generator (List.ofFn s))) := by
        simp only [generatorEnsemble, BitString.uniformList, PMF.map_comp]
        congr 1
        funext s
        exact (BitString.ofFn_ofList (by simp [hlen])).symm
      rw [hgen, PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map]
      exact eval_wordReduction_on_map κ (PMF.uniformOfFintype (BitString κ))
        (fun s => BitString.ofList (2 * κ + 2) (generator (List.ofFn s)))
        generator hlen b depth α β D hα hβ
    have hideal : PRG.Generator.idealExperiment adv =
        (PMF.uniformOfFintype (BitString (2 * κ + 2))).bind (adv ∘ prgOutEquiv κ) := by
      unfold PRG.Generator.idealExperiment
      relabel_uniform (prgOutEquiv κ)
    have hideal_true : distinguishingGame (BitString.uniformList (2 * κ + 2)) _ true =
        ((m : ENNReal) / (M : ENNReal)) * PRG.Generator.idealExperiment adv true :=
      hideal.symm ▸ eval_wordReduction_on_map κ (PMF.uniformOfFintype (BitString (2 * κ + 2))) id
        generator hlen b depth α β D hα hβ
    have htarget :
        (Game.succProbability
            (distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ)) (D κ)) : ℝ) -
          Game.succProbability
            (distinguishingGame (BitString.uniformList (κ + m * (κ + 2) + κ)) (D κ)) =
        (m : ℝ) * ((Game.succProbability ((wordPRG generator κ).realExperiment adv) : ℝ) -
          Game.succProbability (PRG.Generator.idealExperiment adv)) := by
      rw [eval_treeDPFKeyWord generator hlen b α β κ m hα hβ, ← eval_treeDPFSimKey_map_encode κ m,
        distinguishingGame_eq_bind, distinguishingGame_eq_bind]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
      exact treeDPF_privacy_gap (wordPRG generator κ) id (PMF.map_id _) b _ _ D'
    rw [htarget, Game.coe_succProbability, Game.coe_succProbability, Game.coe_succProbability,
      Game.coe_succProbability, hreal_true, hideal_true, NNReal.coe_natCast]
    ennreal_to_real
    field_simp

/-- The sampled-target hybrid identity: the advantage of `D` between `treeDPFSampledKeyWord` and
its uniform counterpart is `dyadicSize (depth κ)` times the PRG advantage of
`treeDPFSampledWordReduction`. -/
theorem treeDPF_sampled_word_advantage_eq (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool) (depth : ℕ → ℕ)
    (sample : ℕ → ProbComp (List Bool)) (point payload aux : ℕ → List Bool → List Bool)
    (D : Distinguisher) (κ : ℕ)
    (hpoint : ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload : ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    Game.advantage
        (distinguishingGame
          (ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ)) (D κ))
        (distinguishingGame (ProbComp.eval (do
          let r ← sample κ
          let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
          return key ++ aux κ r)) (D κ)) =
      dyadicSize (depth κ) *
        Game.advantage
          (distinguishingGame (generatorEnsemble generator κ)
            (treeDPFSampledWordReduction generator b depth sample point payload aux D κ))
          (distinguishingGame (BitString.uniformList (2 * κ + 2))
            (treeDPFSampledWordReduction generator b depth sample point payload aux D κ)) := by
  let red (r : List Bool) := treeDPFWordReduction generator b depth (fun _ => point κ r)
    (fun _ => payload κ r) (fun κ' word => D κ' (word ++ aux κ r)) κ
  have hswap (X : PMF (List Bool)) :
      distinguishingGame X
          (treeDPFSampledWordReduction generator b depth sample point payload aux D κ) =
        (ProbComp.eval (sample κ)).bind fun r => distinguishingGame X (red r) := by
    simp only [distinguishingGame_eq_bind, treeDPFSampledWordReduction, red, PMF.monad_bind_eq_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  apply Game.advantage_eq_mul_of_sub_eq
  simp only [treeDPFSampledKeyWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    BitString.eval_sampleList] at hswap ⊢
  rw [hswap, hswap]
  refine Game.succProbability_bind_gap _ _ _ _ _ _ fun r hr => ?_
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, NNReal.coe_natCast] using
    treeDPF_word_gap generator hlen b depth (fun _ => point κ r) (fun _ => payload κ r)
      (fun κ' word => D κ' (word ++ aux κ r)) κ (hpoint r hr) (hpayload r hr)

/-- **Asymptotic uniform strict-PPT key-indistinguishability step for sampled targets
(`#5293`)**: given any uniform `PseudorandomGenerator generator (fun κ => 2 * κ + 2)`, a uniform
strict-PPT sampler `sample` and maps `point`, `payload`, `aux` computable in deterministic
polynomial time from `(κ, r)`, party `b`'s encoded `BitString κ`-valued DPF key for the point
`point κ r` and payload `payload κ r`, followed by `aux κ r` (`treeDPFSampledKeyWord`), is
computationally indistinguishable from a uniform word of the key length followed by `aux κ r`, for
`r ← sample κ`. The auxiliary word may depend on the point, so the distinguisher may know it. -/
theorem treeDPF_word_indistinguishable_of_sampler {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2)) (b : Bool) {depth : ℕ → ℕ}
    {sample : ℕ → ProbComp (List Bool)} {point payload aux : ℕ → List Bool → List Bool}
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpoint_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ))
      (fun κ => ProbComp.eval (do
        let r ← sample κ
        let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
        return key ++ aux κ r)) := by
  intro D hD
  obtain ⟨_, _, evaluate, heval_pt, heval_supp, _⟩ :=
    IsPPTOn.exists_total_seeded_evaluator hsample
  have hdepth : ComputableInPolyTime depth encUnary encUnary := by
    have harg : ComputableInPolyTime (fun κ => (κ, ([] : List Bool)))
        encUnary (encProd encUnary encBits) := by realize_ppt
    have _ : ComputableInPolyTime (fun κ => evaluate κ []) encUnary encBits :=
      heval_pt.comp harg
    have heq : depth = fun κ => (point κ (evaluate κ [])).length :=
      funext fun κ => (hpoint_len κ (evaluate κ []) (heval_supp κ [])).symm
    rw [heq]
    realize_ppt
  have hneg := hprg.indistinguishable
    (treeDPFSampledWordReduction generator b depth sample point payload aux D)
    (isPPT_treeDPFSampledWordReduction b hprg.polyTime hdepth hsample hpoint hpayload haux hD)
  negligible using fun κ =>
    (treeDPF_sampled_word_advantage_eq generator hprg.length_eq b depth sample point payload aux D
      κ (hpoint_len κ) (hpayload_len κ)).le

/-- **Asymptotic uniform strict-PPT key-indistinguishability step (`#5293`)**: given any uniform
`PseudorandomGenerator generator (fun κ => 2 * κ + 2)` and deterministic polynomial-time depth
and point-function families `(depth, α, β)`, party `b`'s encoded `BitString κ`-valued DPF key
(`treeDPFKeyWord`) is computationally indistinguishable from a uniform bit string of length
`κ + depth κ * (κ + 2) + κ` (fixed non-adaptive target family, `Out = BitString κ`; see
`treeDPF_word_indistinguishable_of_sampler` for sampled targets with auxiliary output). -/
theorem treeDPF_word_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2))
    (b : Bool) {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (β κ).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFKeyWord generator b α β κ))
      (fun κ => BitString.uniformList (κ + depth κ * (κ + 2) + κ)) := by
  intro D hD
  have hneg := hprg.indistinguishable (treeDPFWordReduction generator b depth α β D)
    (isPPT_treeDPFWordReduction b hprg.polyTime hdepth hα hβ hD)
  negligible using fun κ => (Game.advantage_eq_mul_of_sub_eq
    (treeDPF_word_gap generator hprg.length_eq b depth α β D κ (hα_len κ) (hβ_len κ))).le

/-- **Asymptotic uniform strict-PPT two-server PIR query-indistinguishability step (`#5293`)**:
given any uniform `PseudorandomGenerator generator (fun κ => 2 * κ + 2)` and deterministic
polynomial-time depth and index families `(depth, α)`, server `b`'s encoded PIR query key
(`treeDPFPirZMod2KeyWord`, matching `treeDPF.toPIRScheme.serverQuery` at seed length `κ + 1` via
`eval_treeDPFPirZMod2KeyWord`) is computationally indistinguishable from a uniform bit string of
length `κ + 1 + depth κ * (κ + 3) + 1`. -/
theorem treeDPF_pir_word_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2))
    (b : Bool) {depth : ℕ → ℕ} {α : ℕ → List Bool}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ))
      (fun κ => BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) := by
  have hbase := (treeDPF_word_indistinguishable hprg b
    (depth := fun j => depth (j - 1)) (α := fun j => α (j - 1))
    (β := fun j => if j = 0 then [] else true :: List.replicate (j - 1) false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun j => hα_len (j - 1))
    (fun j => by cases j <;> simp)).shift 1
  have hmap := hbase.map (f := fun κ w => w.take (κ + 1 + depth κ * (κ + 3) + 1)) (by realize_ppt)
  have hleft :
      (fun κ => (ProbComp.eval (treeDPFKeyWord generator b (fun j => α (j - 1))
          (fun j => if j = 0 then [] else true :: List.replicate (j - 1) false) (κ + 1))).map
          (fun w => w.take (κ + 1 + depth κ * (κ + 3) + 1))) =
        fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ) :=
    funext fun κ => (eval_treeDPFPirZMod2KeyWord_eq_take generator b depth α κ).symm
  have hright :
      (fun κ => (BitString.uniformList (κ + 1 + depth (κ + 1 - 1) * (κ + 1 + 2) + (κ + 1))).map
          (fun w => w.take (κ + 1 + depth κ * (κ + 3) + 1))) =
        fun κ => BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1) := by
    funext κ
    simpa [show κ + 1 - 1 = κ by omega, show κ + 1 + 2 = κ + 3 by omega] using
      BitString.uniformList_take (n := κ + 1 + depth κ * (κ + 3) + (κ + 1))
        (k := κ + 1 + depth κ * (κ + 3) + 1) (by omega)
  rwa [hleft, hright] at hmap

end Asymptotic

end Cslib.Crypto.Protocols.MPC
