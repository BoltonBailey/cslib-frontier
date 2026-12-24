/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.BitString
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Two-party distributed point functions: core, GGM-tree construction, and wire encodings

Core definitions, additive correctness, single-hop bijection, and flat bit-list wire encodings
for two-party additive distributed point functions (DPFs), supporting
`CslibFrontier/Crypto/Protocols/MPC/DPF.lean` (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.pointFn`, `Cslib.Crypto.Protocols.MPC.TwoPartyDPF`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.Correct`,
  `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.toPIRScheme`, `Cslib.Crypto.Protocols.MPC.tableDPF`
* `Cslib.Crypto.Protocols.MPC.DPFCW`, `Cslib.Crypto.Protocols.MPC.DPFNode`,
  `Cslib.Crypto.Protocols.MPC.DPFTreeKey`, `Cslib.Crypto.Protocols.MPC.treeDPFGenOfSeeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF`, `Cslib.Crypto.Protocols.MPC.treeDPFKeyProg`,
  `Cslib.Crypto.Protocols.MPC.dpfHopEquiv`, `Cslib.Crypto.Protocols.MPC.treeDPFStepAdv`
* `Cslib.Crypto.Protocols.MPC.prgOutEquiv`, `Cslib.Crypto.Protocols.MPC.wordPRG`,
  `Cslib.Crypto.Protocols.MPC.encodeDPFCW`, `Cslib.Crypto.Protocols.MPC.encodeDPFTreeKey`,
  `Cslib.Crypto.Protocols.MPC.convBit0`, `Cslib.Crypto.Protocols.MPC.encodeDPFTreeKeyZMod2`

## Main results

* `Cslib.Crypto.Protocols.MPC.TwoPartyDPF.toPIRScheme_isCorrect`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_correct`, `Cslib.Crypto.Protocols.MPC.tableDPF_key_eval`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_distAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_toPIRScheme_isPrivate`
* `Cslib.Crypto.Protocols.MPC.dpfStep_offPath`, `Cslib.Crypto.Protocols.MPC.dpfStep_onPath`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_invariant`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct_of_seeds`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_correct`, `Cslib.Crypto.Protocols.MPC.dpfHopEquiv_symm_spec`,
  `Cslib.Crypto.Protocols.MPC.length_encodeDPFTreeKey`,
  `Cslib.Crypto.Protocols.MPC.map_encodeDPFCW_uniform`

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information
  Retrieval*][ChorGoldreichKushilevitzSudan1998], J. ACM 45(6), 1998 (background context).
* E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015, and
  *Function Secret Sharing: Improvements and Extensions*, ACM CCS 2016 (background context).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Probability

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
  simp only [toPIRScheme, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib, ← add_smul]
  simp_rw [hcorr α 1 _ k₀ k₁ hk, pointFn, ite_smul, one_smul, zero_smul]
  simp

end TwoServerPIR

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

/-- Exact marginal uniformity for either party (`b = false` or `b = true`): party `b`'s key from
`tableDPF` is uniformly distributed on `X → G`, completely independent of `(α, β)`. -/
theorem tableDPF_key_eval (b : Bool) (α : X) (β : G) :
    ProbComp.eval ((tableDPF X G).gen α β >>= fun p => pure (if b then p.snd else p.fst)) =
      PMF.uniformOfFintype (X → G) := by
  cases b
  · simp [tableDPF]
  · simp only [tableDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      bind_assoc, pure_bind, ↓reduceIte]
    exact PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight fun x => Equiv.subLeft (pointFn α β x))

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
    simpa [PIR.IndexedScheme.eval_serverQuery, TwoPartyDPF.toPIRScheme, ProbComp.eval_map,
      PMF.map_comp, PMF.map, ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def] using
      tableDPF_key_eval b i (1 : R)
  rw [hq α, hq α']

end TableDPF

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

instance (κ : ℕ) : Fintype (DPFCW κ) := Fintype.ofEquiv _ (dpfCWEquivProd κ).symm
instance (κ : ℕ) : Nonempty (DPFCW κ) := ⟨{ seedCW := 0, ctrlL := false, ctrlR := false }⟩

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
@[expose] def dpfTreeKeyEquivProd (κ n : ℕ) (Out : Type) :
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

private def dpfEvalPrefixLoop {κ n : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (cws : Fin n → DPFCW κ) (x : Fin n → Bool) :
    ℕ → ℕ → DPFNode κ → DPFNode κ
  | _, 0, st => st
  | off, k + 1, st =>
    if h : off < n then
      let idx : Fin n := ⟨off, h⟩
      dpfEvalPrefixLoop prg cws x (off + 1) k (dpfStep prg st (cws idx) (x idx))
    else
      st

private theorem dpfEvalPrefixLoop_eq {κ n : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (cws : Fin n → DPFCW κ) (x : Fin n → Bool) :
    ∀ (rem off : ℕ) (_ : off + rem = n) (k : ℕ) (st : DPFNode κ),
      dpfEvalPrefixLoop prg cws x off k st =
        dpfEvalPrefix prg st (fun j : Fin rem => cws ⟨off + j.val, by omega⟩)
          (fun j : Fin rem => x ⟨off + j.val, by omega⟩) k
  | 0, _, _, 0, _ => rfl
  | 0, off, h, _ + 1, st => by
    have hn : ¬ off < n := by omega
    simp [dpfEvalPrefixLoop, dpfEvalPrefix, hn]
  | _ + 1, _, _, 0, _ => rfl
  | rem + 1, off, h, k + 1, st => by
    have hlt : off < n := by omega
    simp only [dpfEvalPrefixLoop, dite_eq_left hlt, dpfEvalPrefix, Fin.val_zero, Nat.add_zero]
    rw [dpfEvalPrefixLoop_eq prg cws x rem (off + 1) (by omega) k]
    refine congrArg₂ (fun f g => dpfEvalPrefix prg _ f g k)
      (funext fun j => congrArg cws (Fin.ext (by dsimp [Fin.tail]; omega)))
      (funext fun j => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega)))

/-- Tail-recursive direct-indexing compiler implementation of `dpfEvalPrefix`. -/
def dpfEvalPrefixImpl {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {n : ℕ} (st : DPFNode κ) (cws : Fin n → DPFCW κ) (x : Fin n → Bool) (k : ℕ) : DPFNode κ :=
  dpfEvalPrefixLoop prg cws x 0 k st

/-- Compiled code replaces `dpfEvalPrefix` with `dpfEvalPrefixImpl`, indexing `cws` and `x`
directly without `Fin.tail` closure chains. -/
@[csimp] theorem dpfEvalPrefix_eq_dpfEvalPrefixImpl :
    @dpfEvalPrefix = @dpfEvalPrefixImpl := by
  funext κ prg n st cws x k
  simpa [dpfEvalPrefixImpl] using (dpfEvalPrefixLoop_eq prg cws x n 0 (Nat.zero_add n) k st).symm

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
      { seedCW := sBL + uL, ctrlL := xor tBL vL, ctrlR := xor (xor tBR vR) true }
    else
      { seedCW := sBR + uR, ctrlL := xor (xor tBL vL) true, ctrlR := xor tBR vR }

/-- Correction word at a level for seeds `(s₀, s₁)` and target path bit `keep`. -/
@[expose] def dpfGenCW {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) : DPFCW κ :=
  dpfCWFromOut prg s₀ (prg s₁) keep

/-- Per-level correction words are symmetric in the two parties' seeds. -/
theorem dpfGenCW_comm {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) :
    dpfGenCW prg s₀ s₁ keep = dpfGenCW prg s₁ s₀ keep := by
  dsimp only [dpfGenCW, dpfCWFromOut]
  rcases prg s₀ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases prg s₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  cases keep <;> simp only [↓reduceIte, add_comm, Bool.xor_comm]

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

private def dpfGenTailLoop {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (α : Fin n → Bool) (β : Out) :
    (rem off : ℕ) → off + rem = n → DPFNode κ → DPFNode κ →
      Array (DPFCW κ) → Array (DPFCW κ) × Out
  | 0, _, _, st₀, st₁, acc => (acc, dpfCWOut convert st₀ st₁ β)
  | rem + 1, off, h, st₀, st₁, acc =>
    let a := α ⟨off, by omega⟩
    let cw := dpfGenCW prg st₀.seed st₁.seed a
    dpfGenTailLoop prg convert α β rem (off + 1) (by omega)
      (dpfStep prg st₀ cw a) (dpfStep prg st₁ cw a) (acc.push cw)

private theorem dpfGenTailLoop_spec {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (α : Fin n → Bool) (β : Out) :
    ∀ (rem off : ℕ) (h : off + rem = n) (st₀ st₁ : DPFNode κ) (acc : Array (DPFCW κ)),
      let res := dpfGenTailLoop prg convert α β rem off h st₀ st₁ acc
      let spec := dpfGenTail prg convert st₀ st₁
        (fun j : Fin rem => α ⟨off + j.val, by omega⟩) β
      res.1.size = acc.size + rem ∧
        res.2 = spec.2 ∧
        (∀ k < acc.size, res.1[k]? = acc[k]?) ∧
        (∀ j : Fin rem, res.1[acc.size + j.val]? = some (spec.1 j))
  | 0, _, _, _, _, acc => ⟨Nat.add_zero _, rfl, fun _ _ => rfl, fun j => j.elim0⟩
  | rem + 1, off, h, st₀, st₁, acc => by
    dsimp only [dpfGenTailLoop]
    set a := α ⟨off, by omega⟩
    set cw := dpfGenCW prg st₀.seed st₁.seed a
    have htail : (fun j : Fin rem => α ⟨off + 1 + j.val, by omega⟩) =
        Fin.tail (fun j : Fin (rem + 1) => α ⟨off + j.val, by omega⟩) :=
      funext fun j => congrArg α (Fin.ext (by dsimp [Fin.tail]; omega))
    obtain ⟨hsz, hout, hpre, hsuf⟩ := dpfGenTailLoop_spec prg convert α β rem (off + 1) (by omega)
      (dpfStep prg st₀ cw a) (dpfStep prg st₁ cw a) (acc.push cw)
    refine ⟨by rw [hsz, Array.size_push]; omega, ?_, fun k hk => ?_, ?_⟩
    · simpa only [dpfGenTail, Fin.val_zero, Nat.add_zero, htail] using hout
    · have hkp : k < (acc.push cw).size := by rw [Array.size_push]; omega
      rw [hpre k hkp]
      simp [Array.getElem?_push, Nat.ne_of_lt hk]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [Fin.val_zero, Nat.add_zero]
        rw [hpre acc.size (by simp)]
        simp [dpfGenTail, a, cw]
      · have hidx : acc.size + j'.succ.val = (acc.push cw).size + j'.val := by
          simp [Array.size_push]; omega
        rw [hidx, hsuf j']
        simp [dpfGenTail, htail, a, cw]

/-- Materialized `Vector`-backed compiler implementation of `dpfGenTail`, building all `n`
correction words in `O(n)` steps with `O(1)` lookup per level. -/
def dpfGenTailImpl {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) {n : ℕ} (st₀ st₁ : DPFNode κ)
    (α : Fin n → Bool) (β : Out) : (Fin n → DPFCW κ) × Out :=
  let res := dpfGenTailLoop prg convert α β n 0 (Nat.zero_add n) st₀ st₁
    (Array.emptyWithCapacity n)
  let vec : Vector (DPFCW κ) n :=
    ⟨res.1, by
      rw [(dpfGenTailLoop_spec prg convert α β n 0 (Nat.zero_add n)
        st₀ st₁ (Array.emptyWithCapacity n)).1]
      simp⟩
  (vec.get, res.2)

/-- Compiled code replaces `dpfGenTail` with `dpfGenTailImpl`, avoiding exponential `Fin.cons`
closure traversal. -/
@[csimp] theorem dpfGenTail_eq_dpfGenTailImpl : @dpfGenTail = @dpfGenTailImpl := by
  funext κ Out _ prg convert n st₀ st₁ α β
  set emp : Array (DPFCW κ) := Array.emptyWithCapacity n
  obtain ⟨hsz, hout, _, hsuf⟩ :=
    dpfGenTailLoop_spec prg convert α β n 0 (Nat.zero_add n) st₀ st₁ emp
  have hα : (fun j : Fin n => α ⟨0 + j.val, by omega⟩) = α :=
    funext fun j => congrArg α (Fin.ext (Nat.zero_add j.val))
  rw [hα] at hout hsuf
  refine Prod.ext (funext fun i => ?_) hout.symm
  have hget := hsuf i
  have hemp : emp.size = 0 := rfl
  have hi : i.val < (dpfGenTailLoop prg convert α β n 0 (Nat.zero_add n) st₀ st₁ emp).1.size := by
    rw [hsz, hemp, Nat.zero_add]; exact i.isLt
  rw [hemp, Nat.zero_add, Array.getElem?_eq_getElem hi] at hget
  exact (Option.some.inj hget).symm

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

/-- Off-path GGM-tree step invariant: when `st₀` and `st₁` have opposite control bits, advancing
along `dir ≠ keep` with `dpfGenCW` sends both parties to identical child nodes. -/
theorem dpfStep_offPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true)
    {keep dir : Bool} (hne : dir ≠ keep) :
    dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) dir =
      dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) dir := by
  rcases st₀, st₁ with ⟨⟨s₀, t₀⟩, ⟨s₁, t₁⟩⟩
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  rcases prg s₀ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases prg s₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  cases keep <;> cases dir <;> try exact absurd rfl hne
  all_goals
    cases t₀ <;> cases t₁ <;>
      simp_all [Bool.xor_comm, Bool.xor_left_comm, add_left_comm]

/-- On-path GGM-tree step invariant: when `st₀` and `st₁` have opposite control bits, advancing
along `keep` with `dpfGenCW` preserves opposite control bits. -/
theorem dpfStep_onPath {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    {st₀ st₁ : DPFNode κ} (hctrl : xor st₀.ctrl st₁.ctrl = true) (keep : Bool) :
    xor (dpfStep prg st₀ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl
      (dpfStep prg st₁ (dpfGenCW prg st₀.seed st₁.seed keep) keep).ctrl = true := by
  rcases st₀, st₁ with ⟨⟨s₀, t₀⟩, ⟨s₁, t₁⟩⟩
  dsimp only [dpfStep, dpfStepOut, dpfGenCW, dpfCWFromOut]
  rcases prg s₀ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases prg s₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  cases keep <;> cases t₀ <;> cases t₁ <;>
    simp_all [Bool.xor_comm, Bool.xor_left_comm]

private theorem dpfEvalPrefix_spec {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α x : Fin n → Bool) (β : Out) (k : ℕ),
        let (cws, _) := dpfGenTail prg convert st₀ st₁ α β
        let lf₀ := dpfEvalPrefix prg st₀ cws x k
        let lf₁ := dpfEvalPrefix prg st₁ cws x k
        ((∀ i : Fin n, i.val < k → x i = α i) → xor lf₀.ctrl lf₁.ctrl = true) ∧
          ((∃ i : Fin n, i.val < k ∧ x i ≠ α i) → lf₀ = lf₁)
  | 0, _, _, hctrl, _, _, _, k =>
    ⟨fun _ => by cases k <;> exact hctrl, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | _ + 1, _, _, hctrl, _, _, _, 0 =>
    ⟨fun _ => hctrl, fun ⟨_, hik, _⟩ => absurd hik (Nat.not_lt_zero _)⟩
  | _ + 1, st₀, st₁, hctrl, α, x, β, k' + 1 => by
    dsimp only [dpfGenTail, dpfEvalPrefix]
    rw [Fin.cons_zero, Fin.tail_cons]
    have hih := dpfEvalPrefix_spec prg convert _ _
      (dpfStep_onPath prg hctrl (α 0)) (Fin.tail α) (Fin.tail x) β k'
    refine ⟨fun hagree => ?_, fun ⟨i, hik, hne⟩ => ?_⟩
    · rw [hagree 0 (Nat.zero_lt_succ k')]
      exact hih.1 fun j hj => hagree j.succ (Nat.succ_lt_succ hj)
    · by_cases hx0 : x 0 = α 0
      · rw [hx0]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd hx0 hne
        · exact hih.2 ⟨j, Nat.lt_of_succ_lt_succ hik, hne⟩
      · rw [dpfStep_offPath prg hctrl hx0]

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
  dpfEvalPrefix_spec prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl α x β k

private theorem dpfGenTail_onPath {κ : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) :
    ∀ {n : ℕ} (st₀ st₁ : DPFNode κ), xor st₀.ctrl st₁.ctrl = true →
      ∀ (α : Fin n → Bool) (β : Out),
        let (cws, cwOut) := dpfGenTail prg convert st₀ st₁ α β
        dpfLeafShare convert false (dpfEvalState prg st₀ cws α) cwOut +
          dpfLeafShare convert true (dpfEvalState prg st₁ cws α) cwOut = β
  | 0, ⟨_, t₀⟩, ⟨_, t₁⟩, hctrl, _, β => by
    cases t₀ <;> cases t₁ <;> simp at hctrl
    all_goals
      simp only [dpfGenTail, dpfEvalState, dpfEvalPrefix, dpfLeafShare, dpfCWOut, ↓reduceIte,
        Bool.false_eq_true, add_zero]
      abel
  | _ + 1, st₀, st₁, hctrl, α, β => by
    dsimp only [dpfGenTail, dpfEvalState, dpfEvalPrefix]
    rw [Fin.cons_zero, Fin.tail_cons]
    exact dpfGenTail_onPath prg convert _ _ (dpfStep_onPath prg hctrl (α 0)) (Fin.tail α) β

/-- **BGI GGM-tree correctness from arbitrary seeds**: for every initial seed pair `(s₀, s₁)`
and every `α, x : Fin n → Bool`, `β : Out`, the generated keys satisfy additive reconstruction. -/
theorem treeDPF_correct_of_seeds {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) (s₀ s₁ : BitString κ) (α x : Fin n → Bool) (β : Out) :
    let (k₀, k₁) := treeDPFGenOfSeeds prg convert s₀ s₁ α β
    (treeDPF prg convert).eval false k₀ x + (treeDPF prg convert).eval true k₁ x =
      pointFn α β x := by
  by_cases hx : x = α
  · subst hx
    simpa [treeDPF, treeDPFGenOfSeeds] using
      dpfGenTail_onPath prg convert ⟨s₀, false⟩ ⟨s₁, true⟩ rfl x β
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have heq := (treeDPF_invariant prg convert s₀ s₁ α x β n).2 ⟨i, i.isLt, hi⟩
    simp only [treeDPF, treeDPFGenOfSeeds, dpfEvalState] at heq ⊢
    rw [heq]
    simp [dpfLeafShare, pointFn, hx]

/-- **BGI GGM-tree correctness** against the probabilistic key generator `treeDPF.gen`. -/
theorem treeDPF_correct {κ n : ℕ} {Out : Type} [AddCommGroup Out]
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (convert : BitString κ → Out) : (treeDPF (n := n) prg convert).Correct := by
  intro α β x k₀ k₁ hk
  supp_cases hk [treeDPF] with ⟨s₀, s₁, rfl, rfl⟩
  exact treeDPF_correct_of_seeds prg convert s₀ s₁ α x β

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

/-- Equivalence mapping a uniform PRG output pair `((uL, vL), (uR, vR))` to a correction
word `cw` and next-level other-party seed `sOther'`, given `prg sB`, `tB`, and `keep`. -/
def dpfHopEquiv {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (sB : BitString κ) (tB keep : Bool) :
    ((BitString κ × Bool) × (BitString κ × Bool)) ≃ DPFCW κ × BitString κ where
  toFun outOther :=
    let cw := dpfCWFromOut prg sB outOther keep
    (cw, (dpfStepOut outOther (!tB) cw keep).seed)
  invFun p :=
    let cw := p.fst
    let sStep := if !tB then p.snd + cw.seedCW else p.snd
    match prg sB with
    | ((sBL, tBL), (sBR, tBR)) =>
      if keep then
        ((sBL + cw.seedCW, xor tBL cw.ctrlL), (sStep, xor (xor tBR cw.ctrlR) true))
      else
        ((sStep, xor (xor tBL cw.ctrlL) true), (sBR + cw.seedCW, xor tBR cw.ctrlR))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
    dsimp only [dpfCWFromOut, dpfStepOut]
    rcases prg sB with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    cases keep <;> cases tB <;>
      simp [BitString.add_cancel_left, BitString.add_cancel_right, Bool.xor_comm,
        Bool.xor_left_comm]
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => by
    dsimp only [dpfCWFromOut, dpfStepOut]
    rcases prg sB with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    cases keep <;> cases tB <;>
      simp [BitString.add_cancel_left, BitString.add_cancel_right, Bool.xor_comm,
        Bool.xor_left_comm]

/-- Specification of `(dpfHopEquiv ...).symm (cw₀, sOther')`: it recovers `cw₀` as the
generated correction word and `(sOther', !(dpfStep ...).ctrl)` as the other party's next node. -/
theorem dpfHopEquiv_symm_spec {κ : ℕ}
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (stB : DPFNode κ) (keep : Bool) (cw₀ : DPFCW κ) (sOther' : BitString κ) :
    let outOther := (dpfHopEquiv prg stB.seed stB.ctrl keep).symm (cw₀, sOther')
    dpfCWFromOut prg stB.seed outOther keep = cw₀ ∧
      dpfStepOut outOther (!stB.ctrl) cw₀ keep = ⟨sOther', !(dpfStep prg stB cw₀ keep).ctrl⟩ := by
  intro outOther
  simp only [outOther, dpfHopEquiv, Equiv.coe_fn_symm_mk, dpfCWFromOut, dpfStep, dpfStepOut]
  rcases prg stB.seed with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  cases keep <;> cases stB.ctrl <;>
    simp [BitString.add_cancel_left, BitString.add_cancel_right, Bool.xor_comm,
      Bool.xor_left_comm]

/-- Single-coordinate PRG reduction adversary for level `ω : Fin n`, given party `b`'s node
state `stB` at level `ω`. -/
@[expose] noncomputable def treeDPFStepAdv {κ : ℕ} {Out : Type} [AddCommGroup Out]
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
       let tail :=
         if b then dpfGenTail prg convert stOther' stB' (Fin.tail α) β
         else dpfGenTail prg convert stB' stOther' (Fin.tail α) β
       D (Fin.cons cw tail.fst, tail.snd))
      (fun ω' =>
        (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
          treeDPFStepAdv b prg convert ω' (dpfStep prg stB cw₀ (α 0)) (Fin.tail α) β
            (fun tail => D (Fin.cons cw₀ tail.fst, tail.snd)) prgOut)
      ω

private theorem prgOutEquiv_left_inv (κ : ℕ) (u : BitString (2 * κ + 2)) :
    BitString.ofList (2 * κ + 2)
      (List.ofFn (BitString.ofList κ ((List.ofFn u).take κ)) ++ [(List.ofFn u).getD κ false] ++
        List.ofFn (BitString.ofList κ (((List.ofFn u).drop (κ + 1)).take κ)) ++
        [(List.ofFn u).getD (2 * κ + 1) false]) = u := by
  have hlen : (List.ofFn u).length = 2 * κ + 2 := List.length_ofFn
  have hget {i : ℕ} (hi : i < (List.ofFn u).length) :
      (List.ofFn u).getD i false = (List.ofFn u)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have h1 : ((List.ofFn u).take κ).length = κ := by
    rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
  have h2 : (((List.ofFn u).drop (κ + 1)).take κ).length = κ := by
    rw [List.length_take, List.length_drop, hlen, Nat.min_eq_left (by omega)]
  have hdrop : (List.ofFn u).drop (2 * κ + 1) = [(List.ofFn u).getD (2 * κ + 1) false] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), hget]
  have hmid : ((List.ofFn u).drop (κ + 1)).take κ ++ (List.ofFn u).drop (2 * κ + 1) =
      (List.ofFn u).drop (κ + 1) := by
    simpa only [List.drop_drop, show κ + 1 + κ = 2 * κ + 1 by omega] using
      List.take_append_drop κ ((List.ofFn u).drop (κ + 1))
  rw [BitString.ofFn_ofList h1, BitString.ofFn_ofList h2, ← hdrop, List.append_assoc,
    List.append_assoc, hmid, List.singleton_append, hget (by omega),
    ← List.drop_eq_getElem_cons (by omega), List.take_append_drop, BitString.ofList_ofFn]

private theorem prgOutEquiv_right_inv (κ : ℕ) :
    ∀ p : (BitString κ × Bool) × (BitString κ × Bool),
      let w := List.ofFn (BitString.ofList (2 * κ + 2)
        (List.ofFn p.1.1 ++ [p.1.2] ++ List.ofFn p.2.1 ++ [p.2.2]))
      ((BitString.ofList κ (w.take κ), w.getD κ false),
       (BitString.ofList κ ((w.drop (κ + 1)).take κ), w.getD (2 * κ + 1) false)) = p
  | ((sL, tL), (sR, tR)) => by
    have hof : List.ofFn (BitString.ofList (2 * κ + 2)
        (List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR])) =
        List.ofFn sL ++ [tL] ++ List.ofFn sR ++ [tR] :=
      BitString.ofFn_ofList (by simp [two_mul, add_assoc])
    dsimp only
    rw [hof]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [List.append_assoc, List.append_assoc, List.take_left' (by simp), BitString.ofList_ofFn]
    · simp [List.getD_eq_getElem?_getD]
    · rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp),
        BitString.ofList_ofFn]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append,
        show ¬ 2 * κ + 1 < κ by omega, show 2 * κ + 1 - κ = κ + 1 by omega]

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
  left_inv u := by exact prgOutEquiv_left_inv κ u
  right_inv p := by exact prgOutEquiv_right_inv κ p

/-- Structured finite PRG at seed length `κ` induced by a word generator `List Bool → List Bool`. -/
@[expose] def wordPRG (generator : List Bool → List Bool) (κ : ℕ) :
    PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)) :=
  ⟨fun s => prgOutEquiv κ (BitString.ofList (2 * κ + 2) (generator (List.ofFn s)))⟩

/-- Flat `(κ + 2)`-bit encoding of a single-level correction word `DPFCW κ`. -/
@[expose] def encodeDPFCW {κ : ℕ} (cw : DPFCW κ) : List Bool :=
  List.ofFn cw.seedCW ++ [cw.ctrlL, cw.ctrlR]

/-- Every encoded correction word has `κ + 2` bits. -/
theorem length_encodeDPFCW {κ : ℕ} (cw : DPFCW κ) : (encodeDPFCW cw).length = κ + 2 := by
  simp [encodeDPFCW]

/-- Flattening `n` encoded correction words produces `n * (κ + 2)` bits. -/
theorem length_flatten_encodeDPFCW {κ n : ℕ} (cws : Fin n → DPFCW κ) :
    (List.ofFn fun i => encodeDPFCW (cws i)).flatten.length = n * (κ + 2) := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, length_encodeDPFCW]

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
  rw [BitString.uniformList_snoc, BitString.uniformList_snoc, BitString.uniformList]
  relabel_uniform (dpfCWEquivProd κ).symm with p
  simp [encodeDPFCW, dpfCWEquivProd]

end Cslib.Crypto.Protocols.MPC
