/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Schedule
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Generic Suffix-Propagation and DH-Anchor Soundness Engine for the Noise Pattern Compiler

Provides the reusable inductive hybrid machinery shared by all pattern-compiler security theorems
in `CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security`:

1. **Inductive suffix propagation (`suffixStage`, `suffixStepPRF2`, `suffixStepPRF3`,
   `suffixSplitKDF`, `suffixStage_zero_adv_le`)**: once an anchor mixing event at schedule index
   `k` has been idealized to a fresh uniform triple `(ck, th, ek)`, propagates pseudorandomness
   inductively across all subsequent mixing events `k + 1, …, |mixSchedule| - 1` (calling
   `S.hkdf2` for non-PSK events and `S.hkdf3` for `.psk` events) and finishes with the `Split`
   KDF hop.
2. **Master DH-anchor reduction (`dhAnchorToDDH`, `dhAnchorToDualPRF`,
   `noiseCompiler_dhAnchor_adv_le`)**: reduces any unique DH mixing event (`ee`, `se`, or `es`)
   from `ddhRealExperiment` to `suffixStage` via DDH + Dual-PRF on `fun z ck => S.hkdf2 ck z`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.sampleOverrides`
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.suffixStage`,
  `suffixStepPRF2`, `suffixStepPRF3`, `suffixStepAdv`, `suffixChainAdv`, `suffixSplitKDF`
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.dhAnchorBase`,
  `dhAnchorToDDH`, `dhAnchorToDualPRF`, `DHAnchorEmbedding`

## Main results

* `NoiseCompilerScheme.suffixStep_adv_le`, `suffixChain_adv_le`, `suffixStage_zero_adv_le`
* `NoiseCompilerScheme.dhAnchor_to_suffixZero_adv_le`, `noiseCompiler_dhAnchor_adv_le`
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 0. List-count uniqueness helpers -/

/-- If `a` appears with multiplicity `1` in `l` and `l[k] = a`, then no distinct index `i ≠ k`
also holds `a`. -/
theorem list_getElem_ne_of_count_eq_one {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} {k i : ℕ} (hk : k < l.length) (hi : i < l.length)
    (hAt : l[k] = a) (hcnt : l.count a = 1) (hne : i ≠ k) : l[i] ≠ a := by
  rw [List.count_eq_countP] at hcnt
  obtain ⟨u, _, hu⟩ := List.existsUnique_fin_of_countP_eq_one hcnt
  intro hiEq
  have hkEq : (⟨k, hk⟩ : Fin l.length) = u := hu ⟨k, hk⟩ (by simpa using hAt)
  have hiEq' : (⟨i, hi⟩ : Fin l.length) = u := hu ⟨i, hi⟩ (by simpa using hiEq)
  exact hne (congrArg Fin.val (hiEq'.trans hkEq.symm))

namespace NoiseCompilerScheme

/-! ### 1. Shared inductive suffix-propagation and Split-KDF engine -/

section SuffixEngine

variable {G K D PSK CTStatic CTEmpty Ctx : Type} {q : ℕ}
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype G] [DecidableEq G]
  [Fintype PSK] [DecidableEq PSK]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Sample `m` independent uniformly random override triples `(ck, tempH, k) ∈ K × D × K`. -/
@[expose] noncomputable def sampleOverrides : ℕ → ProbComp (List (K × D × K))
  | 0 => pure []
  | m + 1 => do
    let pre ← sampleOverrides m
    let ck ← $ᵗ K
    let th ← $ᵗ D
    let ek ← $ᵗ K
    return pre ++ [(ck, th, ek)]

omit [DecidableEq K] [DecidableEq D] [Fintype G] [DecidableEq G] [Fintype PSK] [DecidableEq PSK] in
/-- Every list emitted by `sampleOverrides m` has exact length `m`. -/
theorem length_eq_of_mem_supp_sampleOverrides (m : ℕ) {ov : List (K × D × K)}
    (hov : ov ∈ (ProbComp.eval (sampleOverrides (K := K) (D := D) m)).support) :
    ov.length = m := by
  induction m generalizing ov with
  | zero =>
    simp only [sampleOverrides] at hov
    supp_cases hov
    rfl
  | succ m ih =>
    simp only [sampleOverrides] at hov
    supp_cases hov
    simp [ih ‹_›]

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype G] [DecidableEq G] [Fintype PSK] [DecidableEq PSK] in
/-- Replacing the `tempH` field of the last override at a non-PSK event leaves `evalPatternWith`
unchanged. -/
theorem evalPatternWith_lastTh_indep (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (cap cutStart : ℕ) (pre : List (K × D × K)) (ck ek : K) (th₁ th₂ : D)
    (hlt : cutStart + pre.length < p.mixSchedule.length)
    (hne : p.mixSchedule[cutStart + pre.length] ≠ .psk) :
    S.evalPatternWith p inp cap cutStart (pre ++ [(ck, th₁, ek)]) =
      S.evalPatternWith p inp cap cutStart (pre ++ [(ck, th₂, ek)]) := by
  refine S.evalPatternBy_congr p cap _ _ rfl rfl rfl rfl fun i hi st => ?_
  simp only [overrideHandler, List.length_append, List.length_singleton]
  split_ifs with h
  · by_cases hltP : i - cutStart < pre.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hltP]
    · have hiEq : i = cutStart + pre.length := by omega
      simp only [show i - cutStart = pre.length by omega, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      subst hiEq
      cases hev : p.mixSchedule[cutStart + pre.length] with
      | psk => exact absurd hev hne
      | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS => rfl
  · rfl

/-- Generic suffix hybrid stage `r`: overrides the `r + 1` mixing events `[k, k + r]` with fresh
independent uniform triples `(ck, th, ek)` and gives `A` either real split keys (`ideal = false`)
or uniformly random transport keys (`ideal = true`). -/
@[expose] noncomputable def suffixStage (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : Experiment := do
  let (inp, ctx) ← base
  let pre ← sampleOverrides (K := K) (D := D) r
  let ck ← $ᵗ K
  let th ← $ᵗ D
  let ek ← $ᵗ K
  let (tr, stF, _) := S.evalPatternWith p inp k k (pre ++ [(ck, th, ek)])
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A ctx tr stF.core.handshakeHash keys

/-- Single-query PRF reduction against `S.hkdf2 : K → G → K × K` for non-PSK mixing event `evJ`
at schedule index `k + r + 1`. -/
@[expose] noncomputable def suffixStepPRF2 (p : HandshakePattern) (k r : ℕ) (evJ : MixEvent)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : ProbOracleComp (fun _ : G => K × K) Bool := do
  let (inp, ctx) ← ProbOracleComp.sample base
  let pre ← ProbOracleComp.sample (sampleOverrides (K := K) (D := D) r)
  let th ← ProbOracleComp.sample ($ᵗ D)
  let ek ← ProbOracleComp.sample ($ᵗ K)
  let (ck', ek') ← ProbOracleComp.query (inp.mixGroupInput evJ)
  let (tr, stF, _) := S.evalPatternWith p inp k k
    (pre ++ [(S.initChainingKey, th, ek), (ck', S.initHash, ek')])
  let keys ← ProbOracleComp.sample (if ideal then $ᵗ (K × K) else pure (S.split stF))
  ProbOracleComp.sample (A ctx tr stF.core.handshakeHash keys)

/-- Single-query PRF reduction against `S.hkdf3 : K → PSK → K × D × K` for a `.psk` mixing event
at schedule index `k + r + 1`. -/
@[expose] noncomputable def suffixStepPRF3 (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : ProbOracleComp (fun _ : PSK => K × D × K) Bool := do
  let (inp, ctx) ← ProbOracleComp.sample base
  let pre ← ProbOracleComp.sample (sampleOverrides (K := K) (D := D) r)
  let th ← ProbOracleComp.sample ($ᵗ D)
  let ek ← ProbOracleComp.sample ($ᵗ K)
  let triple ← ProbOracleComp.query inp.psk
  let (tr, stF, _) := S.evalPatternWith p inp k k
    (pre ++ [(S.initChainingKey, th, ek), triple])
  let keys ← ProbOracleComp.sample (if ideal then $ᵗ (K × K) else pure (S.split stF))
  ProbOracleComp.sample (A ctx tr stF.core.handshakeHash keys)

/-- Per-step PRF advantage term at suffix offset `r` (`k + r + 1`). -/
@[expose] noncomputable def suffixStepAdv (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : ℝ≥0 :=
  match p.mixSchedule[k + r + 1]? with
  | some .psk => PRF.advantage S.hkdf3 (S.suffixStepPRF3 p k r base A ideal)
  | some evJ => PRF.advantage S.hkdf2 (S.suffixStepPRF2 p k r evJ base A ideal)
  | none => 0

/-- Total suffix-propagation PRF advantage over `d` post-anchor mixing events starting after `k`. -/
@[expose] noncomputable def suffixChainAdv (p : HandshakePattern) (k : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : ℕ → ℝ≥0
  | 0 => 0
  | d + 1 => suffixChainAdv p k base A ideal d + S.suffixStepAdv p k d base A ideal

/-- Final `Split` KDF distinguisher receiving challenge transport keys `keys : K × K` after all
mixing events from `k` through the end of `p.mixSchedule` are idealized. -/
@[expose] noncomputable def suffixSplitKDF (p : HandshakePattern) (k : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (keys : K × K) : Experiment := do
  let (inp, ctx) ← base
  let pre ← sampleOverrides (K := K) (D := D) (p.mixSchedule.length - 1 - k)
  let th ← $ᵗ D
  let ek ← $ᵗ K
  let (tr, stF, _) := S.evalPatternWith p inp k k (pre ++ [(S.initChainingKey, th, ek)])
  A ctx tr stF.core.handshakeHash keys

omit [DecidableEq K] [DecidableEq D] in
/-- Single suffix-propagation hop (`r → r + 1`): replacing the real `hkdf2`/`hkdf3` evaluation at
schedule index `k + r + 1` with fresh uniform outputs costs at most `suffixStepAdv p k r`. -/
theorem suffixStep_adv_le (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (hlt : k + r + 1 < p.mixSchedule.length) :
    Game.advantage (ProbComp.eval (S.suffixStage p k r base A ideal))
      (ProbComp.eval (S.suffixStage p k (r + 1) base A ideal)) ≤
      S.suffixStepAdv p k r base A ideal := by
  simp only [suffixStepAdv, List.getElem?_eq_getElem hlt]
  cases hev : p.mixSchedule[k + r + 1] <;>
    · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
      · simp only [suffixStage, PRF.realExperiment, suffixStepPRF3, suffixStepPRF2,
          ProbComp.eval_uniform, runWith_norm, pmf_norm]
        peel_binds p₀ pre
        have hlen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) r pre_mem
        pmf_swap with ck th ek
        have hstep := S.evalPatternWith_step_eq p p₀.1 k k pre ck S.initChainingKey th ek (by omega)
        simp only [hlen, hev, realMixTriple] at hstep
        cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, pmf_norm, hstep.1, hstep.2]
      · simp only [suffixStage, sampleOverrides, PRF.eval_idealExperiment_eq_runWith_memoize,
          suffixStepPRF3, suffixStepPRF2, memoize, List.lookup, ProbComp.eval_uniform,
          runWith_norm, pmf_norm]
        peel_binds p₀ pre
        have hlen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) r pre_mem
        simp_rw [← PMF.uniformOfFintype_prod]
        simp only [pmf_norm, Function.comp_def]
        have hind (ck₀ th ek ck' th' ek') := S.evalPatternWith_prevCK_indep p p₀.1 k k pre ck₀
          S.initChainingKey th ek (ck', th', ek') (by omega)
        dsimp only at hind
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          fun ck₀ th ek ck' th' ek' => (hind ck₀ th ek ck' th' ek').1,
          fun ck₀ th ek ck' th' ek' => (hind ck₀ th ek ck' th' ek').2, pmf_norm]
        try
          have hth (th ek ck' th' ek') := S.evalPatternWith_lastTh_indep p p₀.1 k k
            (pre ++ [(S.initChainingKey, th, ek)]) ck' ek' th' S.initHash
            (by simp only [List.length_append, List.length_singleton, hlen]; omega)
            (by
              simp only [List.length_append, List.length_singleton, hlen, ← Nat.add_assoc, hev]
              decide)
          simp only [List.append_assoc, List.cons_append, List.nil_append] at hth
          simp only [hth, pmf_norm]
        cases ideal <;> (
          simp only [↓reduceIte, Bool.false_eq_true, pmf_norm]
          pmf_swap)

omit [DecidableEq K] [DecidableEq D] in
/-- Inductive suffix propagation across `d` post-anchor mixing events starting at `k`. -/
theorem suffixChain_adv_le (p : HandshakePattern) (k d : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (hlt : k + d < p.mixSchedule.length) :
    Game.advantage (ProbComp.eval (S.suffixStage p k 0 base A ideal))
      (ProbComp.eval (S.suffixStage p k d base A ideal)) ≤
      S.suffixChainAdv p k base A ideal d := by
  induction d with
  | zero => simp [suffixChainAdv]
  | succ d ih =>
    game_trans [ProbComp.eval (S.suffixStage p k d base A ideal)]
      using [ih (by omega), S.suffixStep_adv_le p k d base A ideal hlt]
    exact le_rfl

omit [DecidableEq K] [DecidableEq D] in
/-- Full suffix-plus-`Split` bound: from `suffixStage p k 0 base A false` to
`suffixStage p k 0 base A true`. -/
theorem suffixStage_zero_adv_le (p : HandshakePattern) (k : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hk : k < p.mixSchedule.length) :
    Game.advantage (ProbComp.eval (S.suffixStage p k 0 base A false))
      (ProbComp.eval (S.suffixStage p k 0 base A true)) ≤
      S.suffixChainAdv p k base A false (p.mixSchedule.length - 1 - k) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)) +
      S.suffixChainAdv p k base A true (p.mixSchedule.length - 1 - k) := by
  let d := p.mixSchedule.length - 1 - k
  have hSplitReal : ProbComp.eval (S.suffixStage p k d base A false) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)) := by
    simp only [suffixStage, KeyDerivation.realOutput, suffixSplitKDF, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_uniform, pmf_norm, d]
    pmf_hoist (ProbComp.eval base)
    peel_binds p₀
    pmf_hoist (ProbComp.eval (sampleOverrides (K := K) (D := D) d))
    peel_binds pre ck th ek
    have hpreLen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) d pre_mem
    have hfin := S.evalPatternWith_final_eq p p₀.1 k k pre ck S.initChainingKey th ek (by omega)
    dsimp only at hfin
    simp only [split, hfin.1, hfin.2.1, hfin.2.2]
  have hSplitIdeal : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)) =
      ProbComp.eval (S.suffixStage p k d base A true) := by
    simp only [suffixStage, KeyDerivation.idealOutput, PMF.bind_const, suffixSplitKDF,
      ↓reduceIte, ProbComp.eval_uniform, pmf_norm, d]
    peel_binds keys p₀ pre
    have hpreLen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) d pre_mem
    have hfin (ck : K) (th : D) (ek : K) :=
      S.evalPatternWith_final_eq p p₀.1 k k pre ck S.initChainingKey th ek (by omega)
    dsimp only at hfin
    simp only [fun ck th ek => (hfin ck th ek).1, fun ck th ek => (hfin ck th ek).2.1,
      PMF.bind_const]
  game_trans [
    KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
      (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)),
    KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype (K × K))
      (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys))]
    using [hSplitReal ▸ S.suffixChain_adv_le p k d base A false (by omega), le_rfl,
      hSplitIdeal ▸ (Game.advantage_comm _ _ ▸ S.suffixChain_adv_le p k d base A true (by omega))]
  exact le_of_eq (by simp only [KeyDerivation.advantage]; ring)

end SuffixEngine

/-! ### 2. Master DH-anchor soundness engine (`dhEE`, `dhSE`, `dhES`) -/

section DHAnchorEngine

variable {G K D PSK CTStatic CTEmpty Ctx : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype PSK] [DecidableEq PSK]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Base sampler for a DH-anchor reduction: draws both anchor scalars via `sampleExp`, samples
auxiliary context `ctx ← sampleCtx (a • g) (b • g)`, and injects a dummy `0` at the overridden
anchor DH slot. -/
@[expose] noncomputable def dhAnchorBase (sampleExp : ProbComp (ZMod q))
    (sampleCtx : G → G → ProbComp Ctx)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK) :
    ProbComp (HandshakeDHInputs G PSK × Ctx) := do
  let a ← sampleExp
  let b ← sampleExp
  let ctx ← sampleCtx (a • S.g) (b • S.g)
  return (mkInputs (a • S.g) (b • S.g) 0 ctx, ctx)

/-- Generic DDH distinguisher embedding `(X, Y, Z)` into a pattern's unique DH anchor event. -/
@[expose] noncomputable def dhAnchorToDDH (p : HandshakePattern)
    (sampleCtx : G → G → ProbComp Ctx)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (X Y Z : G) : Experiment := do
  let ctx ← sampleCtx X Y
  let (tr, stF) := S.evalPattern p (mkInputs X Y Z ctx)
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A ctx tr stF.core.handshakeHash keys

/-- Generic Dual-PRF reduction on `fun z ck => S.hkdf2 ck z` (keyed by uniform `z ∈ G`) at a
pattern's unique DH anchor index `k`. Draws anchor exponents from `sampleExp`. -/
@[expose] noncomputable def dhAnchorToDualPRF (sampleExp : ProbComp (ZMod q))
    (p : HandshakePattern) (k : ℕ) (sampleCtx : G → G → ProbComp Ctx)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) : ProbOracleComp (fun _ : K => K × K) Bool := do
  let a ← ProbOracleComp.sample sampleExp
  let b ← ProbOracleComp.sample sampleExp
  let ctx ← ProbOracleComp.sample (sampleCtx (a • S.g) (b • S.g))
  let inp₀ := mkInputs (a • S.g) (b • S.g) 0 ctx
  let (_, _, capCK) := S.evalPatternWith p inp₀ k k []
  let (ck', ek') ← ProbOracleComp.query capCK
  let (tr, stF, _) := S.evalPatternWith p inp₀ k k [(ck', S.initHash, ek')]
  let keys ← ProbOracleComp.sample (if ideal then $ᵗ (K × K) else pure (S.split stF))
  ProbOracleComp.sample (A ctx tr stF.core.handshakeHash keys)

/-- Isolation hypothesis for `mkInputs X Y Z ctx` relative to anchor event `evAnchor ≠ .psk`:
public keys and all mixing events other than `evAnchor` are independent of `Z`, while `evAnchor`
reads `Z`. -/
structure DHAnchorEmbedding (evAnchor : MixEvent)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK) : Prop where
  /-- Anchor event is a DH event, not `.psk`. -/
  ne_psk : evAnchor ≠ .psk
  /-- Initiator static public key is independent of `Z`. -/
  sIPub_indep : ∀ X Y Z₁ Z₂ ctx, (mkInputs X Y Z₁ ctx).sIPub = (mkInputs X Y Z₂ ctx).sIPub
  /-- Responder static public key is independent of `Z`. -/
  sRPub_indep : ∀ X Y Z₁ Z₂ ctx, (mkInputs X Y Z₁ ctx).sRPub = (mkInputs X Y Z₂ ctx).sRPub
  /-- Initiator ephemeral public key is independent of `Z`. -/
  eIPub_indep : ∀ X Y Z₁ Z₂ ctx, (mkInputs X Y Z₁ ctx).eIPub = (mkInputs X Y Z₂ ctx).eIPub
  /-- Responder ephemeral public key is independent of `Z`. -/
  eRPub_indep : ∀ X Y Z₁ Z₂ ctx, (mkInputs X Y Z₁ ctx).eRPub = (mkInputs X Y Z₂ ctx).eRPub
  /-- Every mixing event other than `evAnchor` agrees across any `Z₁, Z₂`. -/
  other_indep : ∀ X Y Z₁ Z₂ ctx ev, ev ≠ evAnchor →
    S.applyMixEvent (mkInputs X Y Z₁ ctx) ev = S.applyMixEvent (mkInputs X Y Z₂ ctx) ev
  /-- The anchor mixing event reads `Z`. -/
  anchor_val : ∀ X Y Z ctx, (mkInputs X Y Z ctx).mixGroupInput evAnchor = Z

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D] [Fintype PSK] [DecidableEq PSK] in
/-- Anchor-substitution congruence: when `inp₁` and `inp₀` share all public keys and agree on
`applyMixEvent` at every schedule index `i ≠ k`, evaluating `p` on `inp₁` produces the exact same
transcript and final state as evaluating `p` on `inp₀` with the single override
`S.realMixTriple inp₁ p.mixSchedule[k] ck₀` at index `k`, where `ck₀` is the chaining key captured
at `k` under `inp₀`. -/
theorem evalPattern_eq_anchor_replace (p : HandshakePattern) {k : ℕ}
    (hk : k < p.mixSchedule.length) (inp₁ inp₀ : HandshakeDHInputs G PSK)
    (hsI : inp₁.sIPub = inp₀.sIPub) (hsR : inp₁.sRPub = inp₀.sRPub)
    (heI : inp₁.eIPub = inp₀.eIPub) (heR : inp₁.eRPub = inp₀.eRPub)
    (hOther : ∀ i (hi : i < p.mixSchedule.length), i ≠ k →
      S.applyMixEvent inp₁ p.mixSchedule[i] = S.applyMixEvent inp₀ p.mixSchedule[i]) :
    let (_, _, ck₀) := S.evalPatternWith p inp₀ k k []
    let (tr₁, st₁) := S.evalPattern p inp₁
    let (tr₂, st₂, _) := S.evalPatternWith p inp₀ k k [S.realMixTriple inp₁ p.mixSchedule[k] ck₀]
    tr₁ = tr₂ ∧ st₁ = st₂ := by
  have hCap := S.evalPatternWith_capturedCK_congr p k hsI hsR heI heR fun i hi hlt st =>
    congrFun (hOther i hlt (by omega)) st
  have hAnch := S.evalPatternWith_anchor_eq p inp₁ k hk
  have hCongr := S.evalPatternWith_congr_inp p k k
    [S.realMixTriple inp₁ p.mixSchedule[k] (S.evalPatternWith p inp₁ k k []).2.2]
    hsI hsR heI heR fun i hi hnot st =>
      congrFun (hOther i hi (by simp only [List.length_singleton] at hnot; omega)) st
  have hCap0 := S.evalPatternWith_captureIdx_indep p inp₁ 0 k 0 []
  have hCut0 : S.evalPatternWith p inp₁ k 0 [] = S.evalPatternWith p inp₁ k k [] :=
    S.evalPatternBy_congr p k _ _ rfl rfl rfl rfl fun _ _ _ => by simp [overrideHandler]
  rw [hCut0] at hCap0
  dsimp only at hCap hAnch hCap0 ⊢
  rw [hCap] at hAnch hCongr
  exact ⟨hCap0.1.trans (hAnch.1.trans (congrArg Prod.fst hCongr)),
    hCap0.2.trans (hAnch.2.trans (congrArg (fun r => r.2.1) hCongr))⟩

omit [DecidableEq G] [DecidableEq D] [Fintype PSK] [DecidableEq PSK] in
/-- Single-world (`ideal ∈ {false, true}`) hop from `ddhRealExperiment` to `suffixStage p k 0`
through `ddhRandomExperiment` and Dual-PRF on `hkdf2` at unique DH anchor `k`. -/
theorem dhAnchor_to_suffixZero_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {evAnchor : MixEvent} {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = evAnchor)
    (hUniq : p.mixSchedule.count evAnchor = 1)
    (sampleCtx : G → G → ProbComp Ctx)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (hEmb : S.DHAnchorEmbedding evAnchor mkInputs)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A ideal)))
      (ProbComp.eval (S.suffixStage p k 0 (S.dhAnchorBase sampleExp sampleCtx mkInputs) A ideal)) ≤
      ddhAdvantage q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A ideal) +
      PRF.advantage (fun z ck => S.hkdf2 ck z)
        (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal) +
      2 * δ := by
  simp only [ddhAdvantage, Experiment.advantage, PRF.advantage]
  game_trans [
    ProbComp.eval (ddhRandomExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A ideal)),
    ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
      (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal)),
    ProbComp.eval (PRF.idealExperiment
      (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal))]
    using [le_rfl, _, le_rfl, _]
  · refine (Game.closeTo_iff_advantage_le (ε := 2 * δ)).mp ?_
    have hZ (a b : ZMod q) := uniformOfFintype_bind_smul hg fun z =>
      ProbComp.eval (S.dhAnchorToDDH p sampleCtx mkInputs A ideal (a • S.g) (b • S.g) z)
    simp only [ddhRandomExperiment, ProbComp.eval_uniform, pmf_norm, hZ]
    refine (congrArg (CloseTo _ · _) ?_).mpr
      (by simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _)
    simp only [PRF.realExperiment, dhAnchorToDualPRF, dhAnchorToDDH, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    pmf_swap with a b z ctx
    have hAnch := S.evalPattern_eq_anchor_replace p hk
      (mkInputs (a • S.g) (b • S.g) z ctx) (mkInputs (a • S.g) (b • S.g) 0 ctx)
      (hEmb.sIPub_indep _ _ _ _ _) (hEmb.sRPub_indep _ _ _ _ _)
      (hEmb.eIPub_indep _ _ _ _ _) (hEmb.eRPub_indep _ _ _ _ _)
      fun i hi hne => hEmb.other_indep _ _ _ _ _ _
        (list_getElem_ne_of_count_eq_one hk hi hAt hUniq hne)
    have hTrip (ck : K) : S.realMixTriple (mkInputs (a • S.g) (b • S.g) z ctx) p.mixSchedule[k] ck =
        ((S.hkdf2 ck z).1, S.initHash, (S.hkdf2 ck z).2) := by
      rw [hAt]
      cases hev : evAnchor with
      | psk => exact absurd hev hEmb.ne_psk
      | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
        simp only [realMixTriple, ← hev, hEmb.anchor_val]
    dsimp only at hAnch
    rw [hTrip] at hAnch
    cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, pmf_norm, hAnch.1, hAnch.2]
  · refine le_of_eq ((congrArg (Game.advantage · _) ?_).trans (Game.advantage_self _))
    simp only [PRF.eval_idealExperiment_eq_runWith_memoize, dhAnchorToDualPRF, suffixStage,
      dhAnchorBase, sampleOverrides, memoize, List.lookup, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    peel_binds a b ctx
    simp_rw [← PMF.uniformOfFintype_prod, List.nil_append]
    simp only [pmf_norm, Function.comp_def]
    have hth (ck' ek' : K) (th' : D) := S.evalPatternWith_lastTh_indep p
      (mkInputs (a • S.g) (b • S.g) 0 ctx) k k [] ck' ek' th' S.initHash
      (by simpa using hk) (by simpa [hAt] using hEmb.ne_psk)
    simp only [List.nil_append] at hth
    simp only [hth, pmf_norm]
    cases ideal <;> (
      simp only [↓reduceIte, Bool.false_eq_true, pmf_norm]
      pmf_swap)
  · exact le_of_eq (by ring)

omit [DecidableEq D] in
/-- **Master DH-anchor soundness theorem (`noiseCompiler_dhAnchor_adv_le`)**: for any pattern `p`
with a unique DH mixing event `evAnchor` at index `k`, distinguishing real vs uniform transport
keys starting from `ddhRealExperiment` is bounded by DDH + Dual-PRF on `evAnchor` + suffix PRF
chain + `Split` KDF + `4 * δ`. -/
theorem noiseCompiler_dhAnchor_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {evAnchor : MixEvent} {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = evAnchor)
    (hUniq : p.mixSchedule.count evAnchor = 1)
    (sampleCtx : G → G → ProbComp Ctx)
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (hEmb : S.DHAnchorEmbedding evAnchor mkInputs)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment) :
    Game.advantage
      (ProbComp.eval (ddhRealExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A false)))
      (ProbComp.eval (ddhRealExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A true))) ≤
      (ddhAdvantage q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A false) +
       PRF.advantage (fun z ck => S.hkdf2 ck z)
         (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A false) +
       S.suffixChainAdv p k (S.dhAnchorBase sampleExp sampleCtx mkInputs) A false
         (p.mixSchedule.length - 1 - k)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval
          (S.suffixSplitKDF p k (S.dhAnchorBase sampleExp sampleCtx mkInputs) A keys)) +
      (ddhAdvantage q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A true) +
       PRF.advantage (fun z ck => S.hkdf2 ck z)
         (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A true) +
       S.suffixChainAdv p k (S.dhAnchorBase sampleExp sampleCtx mkInputs) A true
         (p.mixSchedule.length - 1 - k)) +
      4 * δ := by
  have hF := S.dhAnchor_to_suffixZero_adv_le hg sampleExp hExp p hk hAt hUniq sampleCtx mkInputs
    hEmb A false
  have hT := S.dhAnchor_to_suffixZero_adv_le hg sampleExp hExp p hk hAt hUniq sampleCtx mkInputs
    hEmb A true
  have hM := S.suffixStage_zero_adv_le p k (S.dhAnchorBase sampleExp sampleCtx mkInputs) A hk
  game_trans [
    ProbComp.eval (S.suffixStage p k 0 (S.dhAnchorBase sampleExp sampleCtx mkInputs) A false),
    ProbComp.eval (S.suffixStage p k 0 (S.dhAnchorBase sampleExp sampleCtx mkInputs) A true)]
    using [hF, hM, Game.advantage_comm _ _ ▸ hT]

end DHAnchorEngine

end NoiseCompilerScheme

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
