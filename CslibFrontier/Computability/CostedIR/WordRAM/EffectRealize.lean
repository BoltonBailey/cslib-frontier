/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Comp
public import CslibFrontier.Computability.CostedIR.WordRAM.Realize
public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Oracle.Defs
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits

/-!
# Width-Uniform Probabilistic Sampler and Oracle Interface Realizations for `CostedIR`

Extends the deterministic `CostedIR` Word-RAM realization layer
(`CslibFrontier/Computability/CostedIR/WordRAM/Realize.lean`) with width-uniform Word-RAM
contracts for probabilistic samplers (`UniformSampRealization`, stated in terms of
`Cslib.WordRAM.ExecRandLaw` and `Cslib.WordRAM.Realization.RealizesRand`) and external oracle
marshalling (`UniformIfaceRealization`, stated in terms of `Cslib.WordRAM.FunctionOracleCodec`,
`Cslib.WordRAM.SliceInBounds`, `Cslib.WordRAM.OracleReplyValid`, and `Cslib.WordRAM.runOracleWith`).

## Design and scope

- **Functional observation (`ValRep.decode?`):** Because `ValRep` is functional (`ValRep.unique`),
  each `(hp, mem, ptr)` determines at most one `v : t.denote S`. `ValRep.decode?` exposes this
  partial inverse as a total `Option (t.denote S)` observation function for `WordRAM.ExecRandLaw`.
- **Probabilistic samplers (`UniformSampRealization`):** Certifies one width-blind
  `Code .standard r` per sampler tag `s : X.Samp` with worst-case instruction (`timeFactor`), arena
  allocation (`spaceFactor`), and `rand`-call (`randFactor`) bounds linear in `X.sCost s + 1`,
  using the decoupled width guard `W + X.sWidthDelta s ≤ w` and matching
  `(SI.samp s a).eval.map Option.some` exactly via `ExecRandLaw`. Provides 1-instruction primitive
  coin samplers (`unifFin`, `unifBool`), disjoint-union composition (`sum`), and a bridge from
  finite families of `WordRAM.Realization.RealizesRand` certificates (`ofRealizesRand`) using a
  shared canonical 4-register header `(argReg = 0, resReg = 1, hpReg = 2, oneReg = 3)`.
- **External oracle marshalling (`UniformIfaceRealization`):** Pairs a `UniformSampRealization` for
  internal samplers `II.smp` (on an independent register bank `rSmp`) with deterministic,
  width-blind request-encoding (`encCode`) and reply-decoding (`decCode`) routines mediated by a
  width-independent `(reqOfWords, repToWords)` wire codec, with specialization to
  `WordRAM.FunctionOracleCodec` and a round-trip execution theorem (`exec_query_roundTrip`)
  composing `encCode`, a `WordRAM.runOracleWith` `.oracle` step, the 2-instruction reply-pointer
  glue `advanceReplyCode`, and `decCode`.
- **Deferred follow-ups (tracked under #2205):** No `Comp`-to-Word-RAM compiler consumes these
  contracts yet. Linking `II.fwdU` to `ProbOracleComp.sample ∘ ProbComp.unifFin`, adding
  reply-length honesty / codec totality, lifting exact-equality postconditions to
  `SemEquiv` / `ValMapValid` for map-valued codomains, and width-aware marshalling for
  `FunctionOracleCodec.packed w` are deferred to the `Comp` compiler under #2205.

## Main definitions

- `ValRep.decode?`: functional partial inverse of `ValRep` for `ExecRandLaw` observations.
- `UniformSampRealization`, `UniformSampRealization.empty`, `UniformSampRealization.rename`:
  width-uniform probabilistic Word-RAM realization of `SampInterp`.
- `SampSig.unifFin`, `SampInterp.unifFin`, `UniformSampRealization.unifFin`, `SampSig.unifBool`,
  `SampInterp.unifBool`, `UniformSampRealization.unifBool`, `UniformSampRealization.sum`:
  1-instruction uniform coin samplers and signature-sum realizations (over `SampSig.sum` /
  `SampInterp.sum` from `CslibFrontier/Computability/CostedIR/Comp.lean`).
- `UniformIfaceRealization`, `UniformIfaceRealization.FunctionOracle`,
  `UniformIfaceRealization.rename`, `UniformIfaceRealization.advanceReplyCode`: width-uniform
  Word-RAM realization of `IfaceInterp` (`smp`, `enc`, `dec`) and its 2-instruction reply glue.

## Main results

- `ValRep.decode?_eq_some_iff`: exact characterization of `ValRep.decode?`.
- `UniformSampRealization.exec_support`: every supported halting path produces a valid `ValRep`
  whose value lies in `(SI.samp s a).support`.
- `SampInterp.unifFin_sizeHonest`, `SampInterp.unifBool_sizeHonest`: size-honesty with
  `sWidthDelta = 0` for primitive coin samplers.
- `UniformSampRealization.ofRealizesRand`: lifts any finite family of
  `WordRAM.Realization.RealizesRand Bs` certificates (for any `Bs` simulating `.standard`) into
  `UniformSampRealization` with the canonical `(0, 1, 2, 3)` register header.
- `UniformIfaceRealization.exec_query_roundTrip`: composes `encCode`, a `WordRAM.runOracleWith`
  `.oracle` step, `advanceReplyCode`, and `decCode` with explicit request-length, tick, and arena
  bounds.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.DataStructure Cslib.Probability Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## 1. Functional Arena Observation (`ValRep.decode?`) -/

/-- Partial semantic decoder inverting `ValRep`: returns `some v` iff `ValRep BRep hp mem t v ptr`
holds (uniquely by `ValRep.unique`), and `none` otherwise. -/
noncomputable def ValRep.decode? {B : Type} {S : SortInterp B} {w : ℕ}
    (BRep : BaseRepr S w) (hp : ℕ) (mem : ℕ → ℕ) (t : Ty B) (ptr : ℕ) : Option (t.denote S) :=
  open Classical in
  if h : ∃ v, ValRep BRep hp mem t v ptr then some h.choose else none

/-- `ValRep.decode?` returns `some v` iff `ptr` represents `v`. -/
theorem ValRep.decode?_eq_some_iff {B : Type} {S : SortInterp B} {w : ℕ}
    {BRep : BaseRepr S w} {hp : ℕ} {mem : ℕ → ℕ} {t : Ty B} {ptr : ℕ} {v : t.denote S} :
    ValRep.decode? BRep hp mem t ptr = some v ↔ ValRep BRep hp mem t v ptr := by
  classical
  unfold ValRep.decode?
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun heq => heq ▸ h.choose_spec, fun hv => ValRep.unique h.choose_spec hv⟩
  · simp only [false_iff]
    exact fun hv => h ⟨v, hv⟩

/-! ## 2. Width-Uniform Probabilistic Sampler Realization (`UniformSampRealization`) -/

/-- Width-uniform probabilistic Word-RAM realization of a coin-only sampler signature
`X : SampSig B` interpreted by `SI : SampInterp S X`. Each sampler tag `s` has one fixed
width-independent routine `code s : Code .standard r` certified via `WordRAM.ExecRandLaw` within
linear multiples of `X.sCost s + 1` instructions, arena words, and `rand` calls under the decoupled
width guard `W + X.sWidthDelta s ≤ w`. The output law is stated up to `=` on `ValRep` (suitable for
map-free codomains; `SemEquiv` / `ValMapValid` lifting is tracked under #2205). -/
structure UniformSampRealization {B : Type} {S : SortInterp B} {X : SampSig B}
    (SI : SampInterp S X) (BRep : ∀ w, BaseRepr S w) (r : ℕ) where
  /-- Register holding the input argument word. -/
  argReg : Fin r
  /-- Register receiving the sampled output word. -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Input registers `[argReg, hpReg, oneReg]` are pairwise distinct. -/
  inputRegs_nodup : List.Nodup [argReg, hpReg, oneReg]
  /-- Linear instruction-count multiplier per unit of `X.sCost s + 1`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier per unit of `X.sCost s + 1`. -/
  spaceFactor : ℕ
  /-- Linear `rand`-call multiplier per unit of `X.sCost s + 1`. -/
  randFactor : ℕ
  /-- Fixed width-independent randomized Word-RAM routine for each sampler tag. -/
  code : X.Samp → Code .standard r
  /-- Every sampler routine is independent of the physical word width `w`. -/
  not_readsWidth : ∀ s, ¬(code s).ReadsWidth
  /-- Randomized execution law valid uniformly across all widths `w` on bounded data `x`. -/
  exec : ∀ (w : ℕ) (s : X.Samp) (x : Data r) (a : (X.sDom s).denote S) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (X.sDom s).Fits S W a →
    W + X.sWidthDelta s ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (X.sDom s) a (x.regs argReg) →
    Fits w (x.regs hpReg + spaceFactor * (X.sCost s + 1)) →
    ExecRandLaw w (code s) x
      (fun y =>
        PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
        y.regs hpReg ≤ x.regs hpReg + spaceFactor * (X.sCost s + 1))
      (timeFactor * (X.sCost s + 1))
      (randFactor * (X.sCost s + 1))
      (fun y => ValRep.decode? (BRep w) (y.regs hpReg) y.mem (X.sTy s) (y.regs resReg))
      ((SI.samp s a).eval.map Option.some)

/-- Strengthen `UniformSampRealization.exec` via `ExecRandLaw.withSupport`: every supported halting
state `y` represents a value `v ∈ (SI.samp s a).support`. -/
theorem UniformSampRealization.exec_support {B : Type} {S : SortInterp B} {X : SampSig B}
    {SI : SampInterp S X} {BRep : ∀ w, BaseRepr S w} {r : ℕ}
    (R : UniformSampRealization SI BRep r) (w : ℕ) (s : X.Samp) (x : Data r)
    (a : (X.sDom s).denote S) (W : ℕ) (hbdd : x.Bounded w) (hpos : 1 ≤ x.regs R.hpReg)
    (hone : x.regs R.oneReg = 1) (haFits : (X.sDom s).Fits S W a)
    (hW : W + X.sWidthDelta s ≤ w)
    (haRep : ValRep (BRep w) (x.regs R.hpReg) x.mem (X.sDom s) a (x.regs R.argReg))
    (hSpace : Fits w (x.regs R.hpReg + R.spaceFactor * (X.sCost s + 1))) :
    ExecRandLaw w (R.code s) x
      (fun y =>
        PrefixFrame (x.regs R.hpReg) (x.regs R.hpReg) (y.regs R.hpReg) x.mem y.mem ∧
        y.regs R.hpReg ≤ x.regs R.hpReg + R.spaceFactor * (X.sCost s + 1) ∧
        ∃ v ∈ (SI.samp s a).support,
          ValRep (BRep w) (y.regs R.hpReg) y.mem (X.sTy s) v (y.regs R.resReg))
      (R.timeFactor * (X.sCost s + 1))
      (R.randFactor * (X.sCost s + 1))
      (fun y => ValRep.decode? (BRep w) (y.regs R.hpReg) y.mem (X.sTy s) (y.regs R.resReg))
      ((SI.samp s a).eval.map Option.some) := by
  refine ((R.exec w s x a W hbdd hpos hone haFits hW haRep hSpace).withSupport).mono
    (fun y ⟨⟨hext, hsp⟩, hsup⟩ => ?_) le_rfl le_rfl
  rw [PMF.mem_support_map_iff] at hsup
  obtain ⟨v, hv, hdec⟩ := hsup
  rw [ProbComp.support_eval] at hv
  exact ⟨hext, hsp, v, hv, ValRep.decode?_eq_some_iff.1 hdec.symm⟩

/-- Trivial `UniformSampRealization` for an empty sampler signature (`IsEmpty X.Samp`). -/
@[expose] def UniformSampRealization.empty {B : Type} {S : SortInterp B} {X : SampSig B}
    (hE : IsEmpty X.Samp) (SI : SampInterp S X) (BRep : ∀ w, BaseRepr S w) :
    UniformSampRealization SI BRep 4 where
  argReg := 0
  resReg := 1
  hpReg := 2
  oneReg := 3
  inputRegs_nodup := by decide
  timeFactor := 1
  spaceFactor := 0
  randFactor := 0
  code s := hE.elim s
  not_readsWidth s := hE.elim s
  exec _ s := hE.elim s

/-- Embed a `UniformSampRealization` into a larger register file along an injective map `f`. -/
@[expose] def UniformSampRealization.rename {B : Type} {S : SortInterp B} {X : SampSig B}
    {SI : SampInterp S X} {BRep : ∀ w, BaseRepr S w} {r r' : ℕ}
    (R : UniformSampRealization SI BRep r) (f : Fin r → Fin r') (hf : f.Injective) :
    UniformSampRealization SI BRep r' where
  argReg := f R.argReg
  resReg := f R.resReg
  hpReg := f R.hpReg
  oneReg := f R.oneReg
  inputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using R.inputRegs_nodup.map hf
  timeFactor := R.timeFactor
  spaceFactor := R.spaceFactor
  randFactor := R.randFactor
  code s := (R.code s).rename f
  not_readsWidth s := by exact mt (Code.readsWidth_rename f (R.code s)).mp (R.not_readsWidth s)
  exec w s x a W hbdd hpos hone haFits hW haRep hSpace := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    have h := (R.exec w s (x.comap f) a W hbdd' hpos hone haFits hW haRep hSpace).rename hf
    refine (h.congr_obs fun _ _ => rfl).mono ?_ le_rfl le_rfl
    rintro y' ⟨y, ⟨hext, hsp⟩, rfl⟩
    exact ⟨by simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext,
      by simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl,
        Data.comap_regs] using hsp⟩

/-! ## 3. Primitive Coin Samplers and Signature Sums -/

/-- Primitive 1-tag sampler signature drawing uniformly from `{0, …, n}` (`sCost = 1`,
`sWidthDelta = 0`). -/
@[expose] def SampSig.unifFin (B : Type) : SampSig B where
  Samp := Unit
  sDom := fun _ => .nat
  sTy := fun _ => .nat
  sCost := fun _ => 1
  sWidthDelta := fun _ => 0

/-- Semantic interpretation of `SampSig.unifFin` via `ProbComp.unifFin`. -/
@[expose] def SampInterp.unifFin {B : Type} (S : SortInterp B) :
    SampInterp S (SampSig.unifFin B) where
  samp _ n := Fin.val <$> ProbComp.unifFin n

/-- `SampInterp.unifFin` is size-honest with zero width growth (`sWidthDelta = 0`). -/
theorem SampInterp.unifFin_sizeHonest {B : Type} (S : SortInterp B) :
    (SampInterp.unifFin S).SizeHonest := by
  intro _ n W hn y hy
  obtain ⟨k, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.1 hy
  have hle : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hbl : RAM.bitLength n ≤ W := hn
  exact (RAM.bitLength_mono hle).trans (by simpa only [SampSig.unifFin, Nat.add_zero] using hbl)

/-- 1-instruction Word-RAM realization (`Code.rand 1 0`) of `SampInterp.unifFin`. -/
@[expose] def UniformSampRealization.unifFin {B : Type} {S : SortInterp B}
    (BRep : ∀ w, BaseRepr S w) :
    UniformSampRealization (SampInterp.unifFin S) BRep 4 where
  argReg := 0
  resReg := 1
  hpReg := 2
  oneReg := 3
  inputRegs_nodup := by decide
  timeFactor := 1
  spaceFactor := 0
  randFactor := 1
  code _ := .rand 1 0
  not_readsWidth _ := id
  exec w _ x n _ _ _ _ _ _ haRep _ := by
    obtain ⟨harg, hfit⟩ := haRep
    have hrand := ExecRandLaw.rand (B := .standard) (w := w) (x := x) (dst := 1) (src := 0)
      (P := fun y =>
        PrefixFrame (x.regs 2) (x.regs 2) (y.regs 2) x.mem y.mem ∧
        y.regs 2 ≤ x.regs 2 + 0 * (1 + 1))
      (f := fun y => ValRep.decode? (BRep w) (y.regs 2) y.mem .nat (y.regs 1))
      (harg ▸ hfit) fun _ => ⟨by simpa [Data.set] using PrefixFrame.refl le_rfl, by simp [Data.set]⟩
    refine (hrand.mono (fun _ h => h) (by omega) (by omega)).congr_law ?_
    let m : ℕ := n
    change _ = (ProbComp.eval (Fin.val <$> ProbComp.unifFin m)).map Option.some
    rw [ProbComp.eval_map, ProbComp.eval_unifFin m, PMF.map_comp,
      ← PMF.uniformOfFintype_map_equiv (finCongr (by rw [harg] : x.regs 0 + 1 = m + 1)),
      PMF.map_comp]
    congr 1 with k : 1
    have hrep : ValRep (BRep w) ((x.set 1 k.val).regs 2) (x.set 1 k.val).mem .nat k.val
        ((x.set 1 k.val).regs 1) := ⟨by simp [Data.set], by fits [k.isLt, harg]⟩
    exact ValRep.decode?_eq_some_iff.2 hrep

/-- Primitive 1-tag sampler signature drawing a uniform Boolean coin (`sCost = 1`,
`sWidthDelta = 0`). -/
@[expose] def SampSig.unifBool (B : Type) : SampSig B where
  Samp := Unit
  sDom := fun _ => .unit
  sTy := fun _ => .bool
  sCost := fun _ => 1
  sWidthDelta := fun _ => 0

/-- Semantic interpretation of `SampSig.unifBool` via `ProbComp.uniform Bool`. -/
@[expose] noncomputable def SampInterp.unifBool {B : Type} (S : SortInterp B) :
    SampInterp S (SampSig.unifBool B) where
  samp _ _ := ProbComp.uniform Bool

/-- `SampInterp.unifBool` is size-honest with zero width growth (`sWidthDelta = 0`). -/
theorem SampInterp.unifBool_sizeHonest {B : Type} (S : SortInterp B) :
    (SampInterp.unifBool S).SizeHonest :=
  fun _ _ _ _ _ _ => trivial

/-- 1-instruction Word-RAM realization (`Code.rand 1 3`, reading constant `1` from `oneReg`) of
`SampInterp.unifBool`. -/
@[expose] def UniformSampRealization.unifBool {B : Type} {S : SortInterp B}
    (BRep : ∀ w, BaseRepr S w) :
    UniformSampRealization (SampInterp.unifBool S) BRep 4 where
  argReg := 0
  resReg := 1
  hpReg := 2
  oneReg := 3
  inputRegs_nodup := by decide
  timeFactor := 1
  spaceFactor := 0
  randFactor := 1
  code _ := .rand 1 3
  not_readsWidth _ := id
  exec w _ x _ _ hbdd _ hone _ _ _ _ := by
    have hrand := ExecRandLaw.rand (B := .standard) (w := w) (x := x) (dst := 1) (src := 3)
      (P := fun y =>
        PrefixFrame (x.regs 2) (x.regs 2) (y.regs 2) x.mem y.mem ∧
        y.regs 2 ≤ x.regs 2 + 0 * (1 + 1))
      (f := fun y => ValRep.decode? (BRep w) (y.regs 2) y.mem .bool (y.regs 1))
      (hbdd.1 3) fun _ => ⟨by simpa [Data.set] using PrefixFrame.refl le_rfl, by simp [Data.set]⟩
    refine (hrand.mono (fun _ h => h) (by omega) (by omega)).congr_law ?_
    change _ = (ProbComp.eval (ProbComp.uniform Bool)).map Option.some
    rw [ProbComp.eval_uniform Bool, ← PMF.uniformOfFintype_map_equiv finTwoEquiv,
      ← PMF.uniformOfFintype_map_equiv (finCongr (by rw [hone] : x.regs 3 + 1 = 2)),
      PMF.map_comp, PMF.map_comp]
    congr 1 with k : 1
    have hlt : k.val < 2 := by have := k.isLt; omega
    obtain h0 | h1 : k.val = 0 ∨ k.val = 1 := by omega
    · exact ValRep.decode?_eq_some_iff.2 (by simp [ValRep, Data.set, finTwoEquiv, Fin.ext_iff, h0])
    · exact ValRep.decode?_eq_some_iff.2 (by simp [ValRep, Data.set, finTwoEquiv, Fin.ext_iff, h1])

/-- Combine two `UniformSampRealization`s sharing a register calling convention onto their disjoint
union `X₁.sum X₂`. All built-in constructors (`empty`, `unifFin`, `unifBool`, `ofRealizesRand`) use
the canonical header `(argReg = 0, resReg = 1, hpReg = 2, oneReg = 3)` and align via `Fin.castLE`.
-/
@[expose] def UniformSampRealization.sum {B : Type} {S : SortInterp B} {X₁ X₂ : SampSig B}
    {SI₁ : SampInterp S X₁} {SI₂ : SampInterp S X₂} {BRep : ∀ w, BaseRepr S w} {r : ℕ}
    (R₁ : UniformSampRealization SI₁ BRep r) (R₂ : UniformSampRealization SI₂ BRep r)
    (hArg : R₁.argReg = R₂.argReg) (hRes : R₁.resReg = R₂.resReg)
    (hHp : R₁.hpReg = R₂.hpReg) (hOne : R₁.oneReg = R₂.oneReg) :
    UniformSampRealization (SI₁.sum SI₂) BRep r where
  argReg := R₁.argReg
  resReg := R₁.resReg
  hpReg := R₁.hpReg
  oneReg := R₁.oneReg
  inputRegs_nodup := R₁.inputRegs_nodup
  timeFactor := max R₁.timeFactor R₂.timeFactor
  spaceFactor := max R₁.spaceFactor R₂.spaceFactor
  randFactor := max R₁.randFactor R₂.randFactor
  code := Sum.elim R₁.code R₂.code
  not_readsWidth
    | .inl s => R₁.not_readsWidth s
    | .inr s => R₂.not_readsWidth s
  exec w s x a W hbdd hpos hone haFits hW haRep hSpace := by
    cases s with
    | inl s =>
      dsimp only [SampSig.sum, Sum.elim] at hSpace
      have hmul := Nat.mul_le_mul_right (X₁.sCost s + 1) (le_max_left R₁.spaceFactor R₂.spaceFactor)
      have hsp : Fits w (x.regs R₁.hpReg + R₁.spaceFactor * (X₁.sCost s + 1)) := by fits [hmul]
      exact (R₁.exec w s x a W hbdd hpos hone haFits hW haRep hsp).mono
        (fun y hy => ⟨hy.1, hy.2.trans (Nat.add_le_add_left hmul _)⟩)
        (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    | inr s =>
      dsimp only [SampSig.sum, Sum.elim] at hSpace
      have hmul :=
        Nat.mul_le_mul_right (X₂.sCost s + 1) (le_max_right R₁.spaceFactor R₂.spaceFactor)
      have hsp : Fits w (x.regs R₂.hpReg + R₂.spaceFactor * (X₂.sCost s + 1)) := by
        rw [← hHp]
        fits [hmul]
      have h := R₂.exec w s x a W hbdd (hHp ▸ hpos) (hOne ▸ hone) haFits hW
        (hHp ▸ hArg ▸ haRep) hsp
      have h' := h.mono
        (Q := fun y =>
          PrefixFrame (x.regs R₂.hpReg) (x.regs R₂.hpReg) (y.regs R₂.hpReg) x.mem y.mem ∧
          y.regs R₂.hpReg ≤ x.regs R₂.hpReg + max R₁.spaceFactor R₂.spaceFactor * (X₂.sCost s + 1))
        (fun y hy => ⟨hy.1, hy.2.trans (Nat.add_le_add_left hmul _)⟩)
        (Nat.mul_le_mul_right _ (le_max_right R₁.timeFactor R₂.timeFactor))
        (Nat.mul_le_mul_right _ (le_max_right R₁.randFactor R₂.randFactor))
      simpa only [← hHp, ← hRes, SampSig.sum, SampInterp.sum, Sum.elim] using h'

/-! ## 4. Bridge from `WordRAM.Realization.RealizesRand` -/

private def canonicalTmp {N n : ℕ} (hn : n ≤ N) : Fin (1 + n + 1) → Fin (N + 5) := fun j =>
  if j.val = 0 then ⟨1, by omega⟩ else ⟨3 + j.val, by omega⟩

private theorem canonicalTmp_valid {N n : ℕ} (hn : n ≤ N) :
    let argR : Fin (N + 5) := ⟨0, by omega⟩
    let hpR : Fin (N + 5) := ⟨2, by omega⟩
    let srcF : Fin 1 → Fin (N + 5) := fun _ => argR
    Function.Injective (canonicalTmp hn) ∧
    (∀ i j, srcF i ≠ canonicalTmp hn j) ∧
    (∀ j, canonicalTmp hn j ≠ hpR) ∧
    (∀ i, srcF i ≠ hpR) := by
  refine ⟨fun i j h => Fin.ext (by
      simp only [canonicalTmp] at h
      split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega),
    fun _ j h => by
      simp only [canonicalTmp] at h
      split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega,
    fun j h => by
      simp only [canonicalTmp] at h
      split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega,
    fun _ h => by simp only [Fin.mk.injEq] at h; omega⟩

/-- Lift a finite family of `WordRAM.Realization.RealizesRand Bs` certificates (for any basis `Bs`
simulating `.standard`, e.g. `Basis.Simulates.refl` for `.standard` or `.exactStandard` for
`.exact`) into a width-uniform `CostedIR.UniformSampRealization` with the canonical 4-register
header `(argReg = 0, resReg = 1, hpReg = 2, oneReg = 3)` so it composes directly with `unifFin` and
`unifBool` via `Fin.castLE` and `UniformSampRealization.sum`. -/
theorem UniformSampRealization.ofRealizesRand {Bs : Basis} {B : Type} {S : SortInterp B}
    {X : SampSig B} [Finite X.Samp] (ψ : Bs.Simulates .standard)
    (SI : SampInterp S X) (BRep : ∀ w, BaseRepr S w)
    (prog : X.Samp → ℕ → ProbOracleComp Memory.Op.Result ℕ)
    (safe : X.Samp → ℕ → ℕ → Memory.State → Prop)
    (time calls : X.Samp → ℕ → Memory.State → ℕ)
    (costFactor spaceFactor randFactor : ℕ)
    (hreal : ∀ s, RealizesRand Bs (prog s)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe s) (time s) (calls s))
    (hspec : ∀ (w : ℕ) (s : X.Samp) (st : Memory.State) (ptr : ℕ)
        (a : (X.sDom s).denote S) (W : ℕ),
      Memory.WellFormed w st →
      1 ≤ st.frontier →
      (X.sDom s).Fits S W a →
      W + X.sWidthDelta s ≤ w →
      ValRep (BRep w) st.frontier st.mem (X.sDom s) a ptr →
      Fits w (st.frontier + spaceFactor * (X.sCost s + 1)) →
      safe s w ptr st ∧
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid st (prog s ptr) ∧
      time s ptr st + 1 ≤ costFactor * (X.sCost s + 1) ∧
      calls s ptr st ≤ randFactor * (X.sCost s + 1) ∧
      (∀ res st',
        (res, st') ∈ ((Memory.spec w).toRandomized.withCoins.run (prog s ptr) st).support →
          PrefixFrame st.frontier st.frontier st'.frontier st.mem st'.mem ∧
          st'.frontier ≤ st.frontier + spaceFactor * (X.sCost s + 1)) ∧
      ((Memory.spec w).toRandomized.withCoins.run (prog s ptr) st).map
          (fun (res, st') => ValRep.decode? (BRep w) st'.frontier st'.mem (X.sTy s) res) =
        (SI.samp s a).eval.map Option.some) :
    ∃ r, Nonempty { R : UniformSampRealization SI BRep r //
      R.argReg.val = 0 ∧ R.resReg.val = 1 ∧ R.hpReg.val = 2 ∧ R.oneReg.val = 3 ∧
      R.spaceFactor = spaceFactor ∧ R.randFactor = randFactor } := by
  classical
  have : Fintype X.Samp := Fintype.ofFinite X.Samp
  have hstd : ∀ s, RealizesRand .standard (prog s)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe s) (time s) (calls s) := fun s => (hreal s).mapSimulates ψ
  let nOf (s : X.Samp) : ℕ := (hstd s).choose
  let COf (s : X.Samp) : ℕ := (hstd s).choose_spec.choose
  let emitOf (s : X.Samp) : ∀ {r : ℕ}, Fin r → (Fin 1 → Fin r) →
      (Fin (1 + nOf s + 1) → Fin r) → Code .standard r :=
    (hstd s).choose_spec.choose_spec.choose
  have hSpecOf (s : X.Samp) :
      RealizesRand.Spec .standard (prog s) (WordEncoding.encode (α := ℕ))
        (WordEncoding.encode (α := ℕ)) (safe s) (time s) (calls s) (nOf s) (COf s) (emitOf s) :=
    (hstd s).choose_spec.choose_spec.choose_spec
  let N : ℕ := Finset.univ.sup nOf
  let C : ℕ := Finset.univ.sup COf
  let r : ℕ := N + 5
  let argR : Fin r := ⟨0, by omega⟩
  let resR : Fin r := ⟨1, by omega⟩
  let hpR : Fin r := ⟨2, by omega⟩
  let oneR : Fin r := ⟨3, by omega⟩
  let srcF : Fin 1 → Fin r := fun _ => argR
  let tmpF (s : X.Samp) : Fin (1 + nOf s + 1) → Fin r :=
    canonicalTmp (Finset.le_sup (f := nOf) (Finset.mem_univ s))
  have hLayout (s : X.Samp) :=
    let h := canonicalTmp_valid (Finset.le_sup (f := nOf) (Finset.mem_univ s))
    hSpecOf s hpR srcF (tmpF s) h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨r, ⟨⟨{
    argReg := argR, resReg := resR, hpReg := hpR, oneReg := oneR
    inputRegs_nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true, argR, hpR, oneR, Fin.mk.injEq]
      omega
    timeFactor := C * costFactor, spaceFactor := spaceFactor, randFactor := randFactor
    code := fun s => emitOf s hpR srcF (tmpF s)
    not_readsWidth := fun s => (hLayout s).1
    exec := fun w s x a W hbdd hpos _ haFits hW haRep hSpace => by
      obtain ⟨hsafe, hdv, htime, hcalls, hsup, hlaw⟩ :=
        hspec w s (memoryState hpR x) (x.regs argR) a W (wellFormed_memoryState hbdd) hpos
          haFits hW haRep hSpace
      have hrun :=
        ((hLayout s).2 w (x.regs argR) x hbdd (funext fun _ => rfl) hsafe hdv).withSupport
      have hmap := hrun.map fun (v, st') =>
        ValRep.decode? (BRep w) st'.frontier st'.mem (X.sTy s) (v 0)
      have hT : COf s * (time s (x.regs argR) (memoryState hpR x) + 1) ≤
          C * costFactor * (X.sCost s + 1) :=
        (Nat.mul_le_mul (Finset.le_sup (f := COf) (Finset.mem_univ s)) htime).trans_eq
          (Nat.mul_assoc ..).symm
      refine ((hmap.congr_obs fun y _ => rfl).mono ?_ hT hcalls).congr_law ?_
      · rintro y ⟨_, hmem⟩
        rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨res, st'⟩, hres, heq⟩ := hmem
        have hst : memoryState hpR y = st' := (congrArg Prod.snd heq).symm
        simpa only [← hst, memoryState] using hsup res st' hres
      · rw [PMF.map_comp]
        exact hlaw }, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-! ## 5. Width-Uniform External Oracle Interface Realization (`UniformIfaceRealization`) -/

/-- Width-uniform Word-RAM realization of an external oracle interface `II : IfaceInterp S I T`
relative to a width-independent RAM-slice wire codec `(reqOfWords, repToWords)`. Pairs an
independent-bank `UniformSampRealization` for internal samplers `II.smp` (`rSmp` registers) with
deterministic, width-blind request-encoding (`encCode`) and reply-decoding (`decCode`) routines
(`r` registers) stated in terms of `WordRAM.SliceInBounds` and `WordRAM.readMemSlice`.

Note (tracked under #2205):
- `II.fwdU` is not constrained here; a `Comp` compiler targeting `probOracleSpec` must additionally
  assume `II.fwdU = fun n => ProbOracleComp.sample (ProbComp.unifFin n)`.
- Reply-length bounds and codec totality (`repToWords ≠ none` on oracle responses) are supplied by
  the external oracle or game rather than this structure.
- `dec_exec` certifies `II.dec` up to `=` on `ValRep` (suitable for map-free codomains; `SemEquiv`
  and `ValMapValid` lifting is deferred to #2205). -/
structure UniformIfaceRealization {B : Type} {S : SortInterp B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (II : IfaceInterp S I T) (BRep : ∀ w, BaseRepr S w)
    (reqOfWords : I.Tag → List ℕ → ι)
    (repToWords : I.Tag → ∀ (q : ι), T q → Option (List ℕ)) (rSmp r : ℕ) where
  /-- Width-uniform probabilistic realization of internal samplers `II.smp` (own register bank). -/
  smp : UniformSampRealization II.smp BRep rSmp
  /-- Register holding the input query argument word (`ValRep` of `I.dom g`). -/
  argReg : Fin r
  /-- Register receiving the request slice start address (`reqPtr`) after `encCode`. -/
  reqPtrReg : Fin r
  /-- Register receiving the request slice word length (`reqLen`) after `encCode`. -/
  reqLenReg : Fin r
  /-- Register holding the reply slice start address (`repPtr`) before `decCode`. -/
  repPtrReg : Fin r
  /-- Register holding the reply slice word length (`repLen`) before `decCode`. -/
  repLenReg : Fin r
  /-- Register receiving the decoded result word (`ValRep` of `I.cod g`) after `decCode`. -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Decoder input registers `[argReg, repPtrReg, repLenReg, hpReg, oneReg]` are pairwise distinct
  (implying `[argReg, hpReg, oneReg]` are also pairwise distinct). -/
  decInputRegs_nodup : List.Nodup [argReg, repPtrReg, repLenReg, hpReg, oneReg]
  /-- Linear instruction multiplier per unit of `I.qCost g + 1`. -/
  timeFactor : ℕ
  /-- Linear arena-word and request-length multiplier per unit of `I.qCost g + 1`. -/
  spaceFactor : ℕ
  /-- Deterministic, width-blind request encoder routine for each oracle tag. -/
  encCode : I.Tag → Code .standard r
  /-- Deterministic, width-blind reply decoder routine for each oracle tag. -/
  decCode : I.Tag → Code .standard r
  /-- Every request encoder is `rand`-free. -/
  enc_isRandFree : ∀ g, (encCode g).IsRandFree
  /-- Every reply decoder is `rand`-free. -/
  dec_isRandFree : ∀ g, (decCode g).IsRandFree
  /-- Every request encoder is independent of physical word width `w`. -/
  enc_not_readsWidth : ∀ g, ¬(encCode g).ReadsWidth
  /-- Every reply decoder is independent of physical word width `w`. -/
  dec_not_readsWidth : ∀ g, ¬(decCode g).ReadsWidth
  /-- Request-encoding execution certificate matching `II.enc g a` via `reqOfWords`. -/
  enc_exec : ∀ (w : ℕ) (g : I.Tag) (x : Data r) (a : (I.dom g).denote S) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (I.dom g).Fits S W a →
    W + I.qWidthDelta g ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (I.dom g) a (x.regs argReg) →
    Fits w (x.regs hpReg + spaceFactor * (I.qCost g + 1)) →
    ∃ y,
      ExecWithin w (encCode g) x y (timeFactor * (I.qCost g + 1)) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * (I.qCost g + 1) ∧
      y.regs argReg = x.regs argReg ∧
      y.regs oneReg = 1 ∧
      y.regs reqLenReg ≤ spaceFactor * (I.qCost g + 1) ∧
      SliceInBounds w (y.regs reqPtrReg) (y.regs reqLenReg) ∧
      reqOfWords g (readMemSlice y.mem (y.regs reqPtrReg) (y.regs reqLenReg)) = II.enc g a
  /-- Reply-decoding execution certificate matching `II.dec g a resp` from a reply slice below
  `hp`. (`Fits w repWords.length`, word-boundedness of `repWords`, and `SliceInBounds` all follow
  from `x.Bounded w`, `x.regs repLenReg = repWords.length`, `x.regs repPtrReg + repWords.length ≤
  x.regs hpReg`, and `readMemSlice`.) -/
  dec_exec : ∀ (w : ℕ) (g : I.Tag) (x : Data r) (a : (I.dom g).denote S)
      (resp : T (II.enc g a)) (repWords : List ℕ) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (I.dom g).Fits S W a →
    W + I.qWidthDelta g ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (I.dom g) a (x.regs argReg) →
    repToWords g (II.enc g a) resp = some repWords →
    x.regs repPtrReg + repWords.length ≤ x.regs hpReg →
    x.regs repLenReg = repWords.length →
    readMemSlice x.mem (x.regs repPtrReg) repWords.length = repWords →
    Fits w (x.regs hpReg + spaceFactor * (I.qCost g + 1)) →
    ∃ y,
      ExecWithin w (decCode g) x y (timeFactor * (I.qCost g + 1)) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * (I.qCost g + 1) ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (I.cod g) (II.dec g a resp) (y.regs resReg)

/-- Specialization of `UniformIfaceRealization` to `WordRAM.FunctionOracleComp` bitstring oracles
(`probOracleSpec (fun _ : I.Tag × List Bool => List Bool)`) mediated by a fixed width-independent
`WordRAM.FunctionOracleCodec` (for example, `FunctionOracleCodec.packed 1` for 1-bit-per-word
encoding or `FunctionOracleCodec.packed 8` for byte-packed encoding). Restricts `II.enc g a` to
have the form `Sum.inr (g, reqBits)` so the machine oracle tag equals the IR tag `g`. Note that
width-dependent codecs such as `FunctionOracleCodec.packed w` cannot be realized uniformly by
`¬ReadsWidth` marshalling code on multi-word payloads; width-aware marshalling is tracked under
#2205. -/
abbrev UniformIfaceRealization.FunctionOracle {B : Type} {S : SortInterp B} {I : IfaceSig B}
    (II : IfaceInterp S I (probOracleSpec fun _ : I.Tag × List Bool => List Bool))
    (BRep : ∀ w, BaseRepr S w) (codec : FunctionOracleCodec) (rSmp r : ℕ) :=
  UniformIfaceRealization II BRep
    (fun g ws => Sum.inr (g, codec.encodeReq ws))
    (fun _ q resp => match q, resp with
      | .inl _, _ => none
      | .inr _, bs => codec.decodeRep bs) rSmp r

/-- Embed the marshalling register bank of a `UniformIfaceRealization` into a larger register file
along an injective map `f` (leaving the independent `smp` register bank unchanged). -/
@[expose] def UniformIfaceRealization.rename {B : Type} {S : SortInterp B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {II : IfaceInterp S I T} {BRep : ∀ w, BaseRepr S w}
    {reqOfWords : I.Tag → List ℕ → ι}
    {repToWords : I.Tag → ∀ (q : ι), T q → Option (List ℕ)} {rSmp r r' : ℕ}
    (R : UniformIfaceRealization II BRep reqOfWords repToWords rSmp r)
    (f : Fin r → Fin r') (hf : f.Injective) :
    UniformIfaceRealization II BRep reqOfWords repToWords rSmp r' where
  smp := R.smp
  argReg := f R.argReg
  reqPtrReg := f R.reqPtrReg
  reqLenReg := f R.reqLenReg
  repPtrReg := f R.repPtrReg
  repLenReg := f R.repLenReg
  resReg := f R.resReg
  hpReg := f R.hpReg
  oneReg := f R.oneReg
  decInputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using R.decInputRegs_nodup.map hf
  timeFactor := R.timeFactor
  spaceFactor := R.spaceFactor
  encCode g := (R.encCode g).rename f
  decCode g := (R.decCode g).rename f
  enc_isRandFree g := by exact Code.isRandFree_rename f (R.enc_isRandFree g)
  dec_isRandFree g := by exact Code.isRandFree_rename f (R.dec_isRandFree g)
  enc_not_readsWidth g := by
    exact mt (Code.readsWidth_rename f (R.encCode g)).mp (R.enc_not_readsWidth g)
  dec_not_readsWidth g := by
    exact mt (Code.readsWidth_rename f (R.decCode g)).mp (R.dec_not_readsWidth g)
  enc_exec w g x a W hbdd hpos hone haFits hW haRep hSpace := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, hy, hext, hsp, harg, hone', hlen, hsib, hreq⟩ :=
      R.enc_exec w g (x.comap f) a W hbdd' hpos hone haFits hW haRep hSpace
    refine ⟨y.extend f x, hy.rename hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simpa only [Data.extend_regs_of_eq hf y x _ (f _) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem]
  dec_exec w g x a resp repWords W hbdd hpos hone haFits hW haRep hrep hbelow hlen hread hSpace :=
    by
      have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
      obtain ⟨y, hy, hext, hsp, hval⟩ :=
        R.dec_exec w g (x.comap f) a resp repWords W hbdd' hpos hone haFits hW haRep hrep hbelow
          hlen hread hSpace
      refine ⟨y.extend f x, hy.rename hf, ?_, ?_, ?_⟩ <;>
        simpa only [Data.extend_regs_of_eq hf y x _ (f _) rfl, Data.extend_mem,
          Data.comap_regs, Data.comap_mem]

/-- Two-instruction reply-pointer glue run after `.oracle g reqPtrReg reqLenReg hpReg repLenReg`:
copies the reply base `hpReg` into `repPtrReg` and advances `hpReg` by `repLenReg`. -/
@[expose] def UniformIfaceRealization.advanceReplyCode {B : Type} {S : SortInterp B}
    {I : IfaceSig B} {ι : Type} {T : OracleSpec ι} {II : IfaceInterp S I T}
    {BRep : ∀ w, BaseRepr S w} {reqOfWords : I.Tag → List ℕ → ι}
    {repToWords : I.Tag → ∀ (q : ι), T q → Option (List ℕ)} {rSmp r : ℕ}
    (R : UniformIfaceRealization II BRep reqOfWords repToWords rSmp r) : Code .standard r :=
  .seq (.op (.copy R.repPtrReg R.hpReg)) (.op (.bin .add R.hpReg R.hpReg R.repLenReg))

/-- **Single-query round-trip composition.** Composes `encCode g`, a `WordRAM.runOracleWith`
`.oracle g reqPtrReg reqLenReg hpReg repLenReg` step at `pc` taking
`1 + y₁.regs reqLenReg + repWords.length` ticks (with `y₁.regs reqLenReg ≤ spaceFactor * (qCost +
1)`), the 2-instruction `advanceReplyCode` glue, and `decCode g`, yielding a valid `ValRep` of
`II.dec g a resp` while preserving `PrefixFrame` and bounding arena growth by
`2 * spaceFactor * (I.qCost g + 1) + repWords.length`. Using `hpReg` as the oracle reply-pointer
operand avoids clobbering `reqPtrReg`/`reqLenReg` under any permitted register aliasing. -/
theorem UniformIfaceRealization.exec_query_roundTrip {B : Type} {S : SortInterp B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {II : IfaceInterp S I T} {BRep : ∀ w, BaseRepr S w}
    {reqOfWords : I.Tag → List ℕ → ι}
    {repToWords : I.Tag → ∀ (q : ι), T q → Option (List ℕ)} {rSmp r : ℕ}
    {Query : Type} {spec : Query → Type}
    (R : UniformIfaceRealization II BRep reqOfWords repToWords rSmp r)
    (w pc : ℕ) (p : OracleProgram .standard r I.Tag)
    (doQuery : I.Tag → List ℕ → ProbOracleComp spec (Option (List ℕ)))
    (g : I.Tag) (x : Data r) (a : (I.dom g).denote S) (resp : T (II.enc g a))
    (repWords : List ℕ) (W : ℕ)
    (hp : p[pc]? = some (.oracle g R.reqPtrReg R.reqLenReg R.hpReg R.repLenReg))
    (hdoQuery : ∀ ws, reqOfWords g ws = II.enc g a → doQuery g ws = pure (some repWords))
    (hbdd : x.Bounded w) (hpos : 1 ≤ x.regs R.hpReg) (hone : x.regs R.oneReg = 1)
    (haFits : (I.dom g).Fits S W a) (hW : W + I.qWidthDelta g ≤ w)
    (haRep : ValRep (BRep w) (x.regs R.hpReg) x.mem (I.dom g) a (x.regs R.argReg))
    (hrep : repToWords g (II.enc g a) resp = some repWords)
    (hfitV : ∀ v ∈ repWords, Fits w v)
    (hSpace : Fits w (x.regs R.hpReg + 2 * R.spaceFactor * (I.qCost g + 1) + repWords.length)) :
    ∃ y₁ yMid x₂ y₂,
      ExecWithin w (R.encCode g) x y₁ (R.timeFactor * (I.qCost g + 1)) ∧
      y₁.regs R.reqLenReg ≤ R.spaceFactor * (I.qCost g + 1) ∧
      SliceInBounds w (y₁.regs R.reqPtrReg) (y₁.regs R.reqLenReg) ∧
      reqOfWords g (readMemSlice y₁.mem (y₁.regs R.reqPtrReg) (y₁.regs R.reqLenReg)) =
        II.enc g a ∧
      OracleReplyValid w ⟨pc, y₁⟩ R.hpReg repWords ∧
      runOracleWith w p doQuery (1 + y₁.regs R.reqLenReg + repWords.length) (.running ⟨pc, y₁⟩) =
        pure (.running ⟨pc + 1, yMid⟩) ∧
      ExecWithin w R.advanceReplyCode yMid x₂ 2 ∧
      ExecWithin w (R.decCode g) x₂ y₂ (R.timeFactor * (I.qCost g + 1)) ∧
      PrefixFrame (x.regs R.hpReg) (x.regs R.hpReg) (y₂.regs R.hpReg) x.mem y₂.mem ∧
      y₂.regs R.hpReg ≤ x.regs R.hpReg + 2 * R.spaceFactor * (I.qCost g + 1) + repWords.length ∧
      ValRep (BRep w) (y₂.regs R.hpReg) y₂.mem (I.cod g) (II.dec g a resp) (y₂.regs R.resReg) := by
  have hnd := R.decInputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨y₁, hy₁, hext₁, hsp₁, harg₁, hone₁, hreqLen, hsib₁, hreq₁⟩ :=
    R.enc_exec w g x a W hbdd hpos hone haFits hW haRep (by fits)
  have hy₁Bdd : y₁.Bounded w := hy₁.bounded hbdd
  have hfitL : Fits w repWords.length := by fits
  have hfitAdv : Fits w (y₁.regs R.hpReg + repWords.length) := by fits
  have horv : OracleReplyValid w ⟨pc, y₁⟩ R.hpReg repWords :=
    ⟨hfitL, hfitV, Nat.le_of_lt hfitAdv⟩
  set yMid : Data r := (writeSlice y₁ (y₁.regs R.hpReg) repWords).set R.repLenReg repWords.length
  have hrunO := runOracleWith_oracle (w := w) (p := p) (doQuery := doQuery) (s := ⟨pc, y₁⟩) hp hsib₁
    (hdoQuery _ hreq₁) horv
  rw [length_readMemSlice] at hrunO
  set z₁ : Data r := yMid.set R.repPtrReg (y₁.regs R.hpReg)
  set x₂ : Data r := z₁.set R.hpReg (y₁.regs R.hpReg + repWords.length)
  have eCopy : Exec (B := .standard) w (.op (.copy R.repPtrReg R.hpReg)) yMid z₁ 1 := by
    simpa [yMid, z₁, Data.set, Ne.symm hnd.2.2.1.1] using
      Exec.copy (B := .standard) (w := w) (x := yMid) (d := R.repPtrReg) (s := R.hpReg)
  have eAdd : Exec (B := .standard) w (.op (.bin .add R.hpReg R.hpReg R.repLenReg)) z₁ x₂ 1 := by
    simpa [yMid, z₁, x₂, Data.set, BinOp.eval, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2.1,
      Ne.symm hnd.2.2.1.1] using
      Exec.bin (w := w) (x := z₁) (f := .add) (d := R.hpReg) (i := R.hpReg) (j := R.repLenReg)
        (by simpa [yMid, z₁, Data.set, BinOp.eval, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2.1,
          Ne.symm hnd.2.2.1.1] using hfitAdv)
  have hAdv : ExecWithin w R.advanceReplyCode yMid x₂ 2 := ⟨2, le_rfl, eCopy.seq eAdd⟩
  have hx₂Bdd : x₂.Bounded w :=
    (((hy₁Bdd.writeSlice _ hfitV).set hfitL).set (hy₁Bdd.1 R.hpReg)).set hfitAdv
  have hx₂Hp : x₂.regs R.hpReg = y₁.regs R.hpReg + repWords.length := by simp [x₂, Data.set]
  have hx₂Arg : x₂.regs R.argReg = x.regs R.argReg := by
    simp [x₂, z₁, yMid, Data.set, hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, harg₁]
  have hx₂One : x₂.regs R.oneReg = 1 := by
    simp [x₂, z₁, yMid, Data.set, Ne.symm hnd.2.1.2.2, Ne.symm hnd.2.2.1.2,
      Ne.symm hnd.2.2.2.1, hone₁]
  have hx₂RepPtr : x₂.regs R.repPtrReg = y₁.regs R.hpReg := by
    simp [x₂, z₁, Data.set, hnd.2.1.2.1]
  have hx₂RepLen : x₂.regs R.repLenReg = repWords.length := by
    simp [x₂, z₁, yMid, Data.set, Ne.symm hnd.2.1.1, hnd.2.2.1.1]
  have hextMid : PrefixFrame (y₁.regs R.hpReg) (y₁.regs R.hpReg) (x₂.regs R.hpReg) y₁.mem x₂.mem :=
    ⟨le_rfl, by omega, fun a ha => writeSlice_mem_of_lt repWords ha⟩
  have hrep₂ : ValRep (BRep w) (x₂.regs R.hpReg) x₂.mem (I.dom g) a (x₂.regs R.argReg) :=
    hx₂Arg.symm ▸ ValRep.frame (hext₁.trans_frontier hextMid) haRep
  have hread₂ : readMemSlice x₂.mem (x₂.regs R.repPtrReg) repWords.length = repWords := by
    simpa only [x₂, z₁, yMid, Data.set_mem, hx₂RepPtr] using
      readMemSlice_writeSlice y₁ (y₁.regs R.hpReg) repWords
  have h2sp : 2 * R.spaceFactor * (I.qCost g + 1) =
      R.spaceFactor * (I.qCost g + 1) + R.spaceFactor * (I.qCost g + 1) := by
    rw [two_mul, Nat.add_mul]
  obtain ⟨y₂, hy₂, hext₂, hsp₂, hval₂⟩ :=
    R.dec_exec w g x₂ a resp repWords W hx₂Bdd (by have := hext₁.le; omega) hx₂One haFits hW
      hrep₂ hrep (by omega) hx₂RepLen hread₂ (by fits)
  exact ⟨y₁, yMid, x₂, y₂, hy₁, hreqLen, hsib₁, hreq₁, horv, hrunO, hAdv, hy₂,
    (hext₁.trans_frontier hextMid).trans_frontier hext₂, by omega, hval₂⟩

end Cslib.Computability.CostedIR
