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
/-- For any non-PSK mixing event, `applyOverride` ignores the `tempH` component. -/
private theorem applyOverride_th_indep {ev : MixEvent} (hne : ev ≠ .psk)
    (st : CompilerSymmetricState K D) (ck ek : K) (th₁ th₂ : D) :
    S.applyOverride ev st (ck, th₁, ek) = S.applyOverride ev st (ck, th₂, ek) := by
  cases ev with
  | psk => exact absurd rfl hne
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS => rfl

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
    · have heq : i - cutStart = pre.length := by omega
      have hiEq : i = cutStart + pre.length := by omega
      simp only [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      subst hiEq
      exact S.applyOverride_th_indep hne st ck ek th₁ th₂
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

omit [DecidableEq K] [DecidableEq D] [Fintype G] [DecidableEq G] [Fintype PSK] [DecidableEq PSK] in
/-- Helper rewriting `suffixStage` at `r` to a real-oracle call at step `k + r + 1`. -/
private theorem eval_suffixStage_eq_realStep (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (hlt : k + r + 1 < p.mixSchedule.length) :
    ProbComp.eval (S.suffixStage p k r base A ideal) =
      (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
        (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
          (PMF.uniformOfFintype D).bind fun th =>
            (PMF.uniformOfFintype K).bind fun ck =>
              (PMF.uniformOfFintype K).bind fun ek =>
                let evJ := p.mixSchedule[k + r + 1]
                let (tr, stF, _) := S.evalPatternWith p inp k k
                  (pre ++ [(S.initChainingKey, th, ek), S.realMixTriple inp evJ ck])
                ProbComp.eval
                  ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                    A ctx tr stF.core.handshakeHash) := by
  simp only [suffixStage, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun ⟨inp, ctx⟩ => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  have hlen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) r hpre
  pmf_swap with th ck ek
  have hstep := S.evalPatternWith_step_eq p inp k k pre ck S.initChainingKey th ek (by omega)
  dsimp only at hstep
  have hevIdx : p.mixSchedule[k + pre.length + 1] = p.mixSchedule[k + r + 1] := by simp only [hlen]
  rw [hevIdx] at hstep
  cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm, hstep.1, hstep.2]

omit [DecidableEq K] [DecidableEq D] [Fintype G] [DecidableEq G] [Fintype PSK] [DecidableEq PSK] in
/-- Helper rewriting `suffixStage` at `r + 1` to drop the shadowed chaining key at `k + r`. -/
private theorem eval_suffixStage_succ_eq (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (hlt : k + r + 1 < p.mixSchedule.length) :
    ProbComp.eval (S.suffixStage p k (r + 1) base A ideal) =
      (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
        (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
          (PMF.uniformOfFintype D).bind fun th =>
            (PMF.uniformOfFintype K).bind fun ek =>
              (PMF.uniformOfFintype K).bind fun ck' =>
                (PMF.uniformOfFintype D).bind fun th' =>
                  (PMF.uniformOfFintype K).bind fun ek' =>
                    let (tr, stF, _) := S.evalPatternWith p inp k k
                      (pre ++ [(S.initChainingKey, th, ek), (ck', th', ek')])
                    ProbComp.eval
                      ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                        A ctx tr stF.core.handshakeHash) := by
  simp only [suffixStage, sampleOverrides, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, pmf_norm]
  refine congrArg _ (funext fun ⟨inp, ctx⟩ => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  have hlen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) r hpre
  refine (congrArg _ (funext fun ck₀ => ?_)).trans (PMF.bind_const _ _)
  refine congrArg _ (funext fun th => congrArg _ (funext fun ek =>
    congrArg _ (funext fun ck' => congrArg _ (funext fun th' =>
      congrArg _ (funext fun ek' => ?_)))))
  have hind := S.evalPatternWith_prevCK_indep p inp k k pre ck₀ S.initChainingKey th ek
    (ck', th', ek') (by omega)
  dsimp only at hind
  cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_assoc, List.cons_append,
    List.nil_append, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hind.1, hind.2]

omit [Fintype G] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [Fintype PSK] [DecidableEq PSK] in
private theorem eval_suffixStepPRF3_real (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) :
    ProbComp.eval (PRF.realExperiment S.hkdf3 (S.suffixStepPRF3 p k r base A ideal)) =
      (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
        (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
          (PMF.uniformOfFintype D).bind fun th =>
            (PMF.uniformOfFintype K).bind fun ck =>
              (PMF.uniformOfFintype K).bind fun ek =>
                let (tr, stF, _) := S.evalPatternWith p inp k k
                  (pre ++ [(S.initChainingKey, th, ek), S.realMixTriple inp .psk ck])
                ProbComp.eval
                  ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                    A ctx tr stF.core.handshakeHash) := by
  simp only [PRF.realExperiment, suffixStepPRF3, realMixTriple, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
  symm
  pmf_hoist (PMF.uniformOfFintype K)

omit [Fintype G] [DecidableEq G] [DecidableEq K] [DecidableEq D]
  [Fintype PSK] [DecidableEq PSK] in
private theorem eval_suffixStepPRF2_real (p : HandshakePattern) (k r : ℕ) (ev : MixEvent)
    (hev : ev ≠ .psk) (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) :
    ProbComp.eval (PRF.realExperiment S.hkdf2 (S.suffixStepPRF2 p k r ev base A ideal)) =
      (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
        (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
          (PMF.uniformOfFintype D).bind fun th =>
            (PMF.uniformOfFintype K).bind fun ck =>
              (PMF.uniformOfFintype K).bind fun ek =>
                let (tr, stF, _) := S.evalPatternWith p inp k k
                  (pre ++ [(S.initChainingKey, th, ek), S.realMixTriple inp ev ck])
                ProbComp.eval
                  ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                    A ctx tr stF.core.handshakeHash) := by
  cases ev with
  | psk => exact absurd rfl hev
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    simp only [PRF.realExperiment, suffixStepPRF2, realMixTriple, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
    symm
    pmf_hoist (PMF.uniformOfFintype K)

omit [DecidableEq K] [DecidableEq D] [Fintype PSK] [DecidableEq PSK] in
private theorem eval_suffixStepPRF2_ideal (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (ideal : Bool) (hlt : k + r + 1 < p.mixSchedule.length)
    (hne : p.mixSchedule[k + r + 1] ≠ .psk) :
    ProbComp.eval (PRF.idealExperiment
        (S.suffixStepPRF2 p k r p.mixSchedule[k + r + 1] base A ideal)) =
      (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
        (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
          (PMF.uniformOfFintype D).bind fun th =>
            (PMF.uniformOfFintype K).bind fun ek =>
              (PMF.uniformOfFintype K).bind fun ck' =>
                (PMF.uniformOfFintype D).bind fun th' =>
                  (PMF.uniformOfFintype K).bind fun ek' =>
                    let (tr, stF, _) := S.evalPatternWith p inp k k
                      (pre ++ [(S.initChainingKey, th, ek), (ck', th', ek')])
                    ProbComp.eval
                      ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                        A ctx tr stF.core.handshakeHash) := by
  simp only [PRF.eval_idealExperiment_eq_runWith_memoize, suffixStepPRF2,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
    memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm,
    show (fun x : Bool => x) = id from rfl, PMF.map_id]
  refine congrArg _ (funext fun ⟨inp, ctx⟩ => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  have hlen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) r hpre
  simp_rw [← PMF.uniformOfFintype_prod]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun th => congrArg _ (funext fun ek =>
    congrArg _ (funext fun ck' => ?_)))
  have hthIndep : ∀ th' : D, ∀ ek' : K,
      S.evalPatternWith p inp k k
        (pre ++ [(S.initChainingKey, th, ek), (ck', S.initHash, ek')]) =
      S.evalPatternWith p inp k k
        (pre ++ [(S.initChainingKey, th, ek), (ck', th', ek')]) := fun th' ek' => by
    have hlt' : k + (pre ++ [(S.initChainingKey, th, ek)]).length < p.mixSchedule.length := by
      simp only [List.length_append, List.length_singleton, hlen]
      omega
    have hne' : p.mixSchedule[k + (pre ++ [(S.initChainingKey, th, ek)]).length] ≠ .psk := by
      have heq : k + (pre ++ [(S.initChainingKey, th, ek)]).length = k + r + 1 := by
        simp only [List.length_append, List.length_singleton, hlen]
        omega
      simpa only [heq] using hne
    simpa [List.append_assoc] using S.evalPatternWith_lastTh_indep p inp k k
      (pre ++ [(S.initChainingKey, th, ek)]) ck' ek' S.initHash th' hlt' hne'
  symm
  pmf_swap with ek'
  simp_rw [← hthIndep _ ek']
  exact PMF.bind_const _ _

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
  have hget : p.mixSchedule[k + r + 1]? = some p.mixSchedule[k + r + 1] :=
    List.getElem?_eq_getElem hlt
  simp only [suffixStepAdv, hget]
  rw [S.eval_suffixStage_eq_realStep p k r base A ideal hlt,
    S.eval_suffixStage_succ_eq p k r base A ideal hlt]
  cases hev : p.mixSchedule[k + r + 1] with
  | psk =>
    have hI : ProbComp.eval (PRF.idealExperiment (S.suffixStepPRF3 p k r base A ideal)) =
        (ProbComp.eval base).bind fun ⟨inp, ctx⟩ =>
          (ProbComp.eval (sampleOverrides (K := K) (D := D) r)).bind fun pre =>
            (PMF.uniformOfFintype D).bind fun th =>
              (PMF.uniformOfFintype K).bind fun ek =>
                (PMF.uniformOfFintype K).bind fun ck' =>
                  (PMF.uniformOfFintype D).bind fun th' =>
                    (PMF.uniformOfFintype K).bind fun ek' =>
                      let (tr, stF, _) := S.evalPatternWith p inp k k
                        (pre ++ [(S.initChainingKey, th, ek), (ck', th', ek')])
                      ProbComp.eval
                        ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                          A ctx tr stF.core.handshakeHash) := by
      simp only [PRF.eval_idealExperiment_eq_runWith_memoize, suffixStepPRF3,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
        memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm,
        show (fun x : Bool => x) = id from rfl, PMF.map_id]
      simp_rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
    rw [← S.eval_suffixStepPRF3_real p k r base A ideal, ← hI]
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    have hne : p.mixSchedule[k + r + 1] ≠ .psk := by rw [hev]; decide
    have hR := S.eval_suffixStepPRF2_real p k r p.mixSchedule[k + r + 1] hne base A ideal
    have hI := S.eval_suffixStepPRF2_ideal p k r base A ideal hlt hne
    rw [hev] at hR hI
    rw [← hR, ← hI]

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
    have hstep := S.suffixStep_adv_le p k d base A ideal hlt
    have hprev := ih (by omega)
    calc Game.advantage (ProbComp.eval (S.suffixStage p k 0 base A ideal))
          (ProbComp.eval (S.suffixStage p k (d + 1) base A ideal))
        ≤ Game.advantage (ProbComp.eval (S.suffixStage p k 0 base A ideal))
            (ProbComp.eval (S.suffixStage p k d base A ideal)) +
          Game.advantage (ProbComp.eval (S.suffixStage p k d base A ideal))
            (ProbComp.eval (S.suffixStage p k (d + 1) base A ideal)) :=
          Game.advantage_triangle _ _ _
      _ ≤ S.suffixChainAdv p k base A ideal d + S.suffixStepAdv p k d base A ideal :=
          add_le_add hprev hstep
      _ = S.suffixChainAdv p k base A ideal (d + 1) := rfl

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
  have hlen : k + d + 1 = p.mixSchedule.length := by omega
  have hSplitReal : ProbComp.eval (S.suffixStage p k d base A false) =
      KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)) := by
    simp only [suffixStage, KeyDerivation.realOutput, suffixSplitKDF, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, d]
    pmf_hoist (occ := 1) (PMF.uniformOfFintype K)
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ⟨inp, ctx⟩ => ?_))
    refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
    have hpreLen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) d hpre
    refine congrArg _ (funext fun th => congrArg _ (funext fun ek => ?_))
    have hfin := S.evalPatternWith_final_eq p inp k k pre ck S.initChainingKey th ek (by omega)
    dsimp only at hfin
    simp only [split, hfin.1, hfin.2.1, hfin.2.2]
  have hSplitIdeal : KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)) =
      ProbComp.eval (S.suffixStage p k d base A true) := by
    simp only [suffixStage, KeyDerivation.idealOutput, PMF.bind_const, suffixSplitKDF,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, d]
    symm
    pmf_hoist (PMF.uniformOfFintype (K × K))
    refine congrArg _ (funext fun keys => congrArg _ (funext fun ⟨inp, ctx⟩ => ?_))
    refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
    have hpreLen := length_eq_of_mem_supp_sampleOverrides (K := K) (D := D) d hpre
    have hfin : ∀ ck : K,
        ((PMF.uniformOfFintype D).bind fun th =>
          (PMF.uniformOfFintype K).bind fun ek =>
            ProbComp.eval (A ctx (S.evalPatternWith p inp k k (pre ++ [(ck, th, ek)])).1
              (S.evalPatternWith p inp k k (pre ++ [(ck, th, ek)])).2.1.core.handshakeHash keys)) =
        ((PMF.uniformOfFintype D).bind fun th =>
          (PMF.uniformOfFintype K).bind fun ek =>
            ProbComp.eval (A ctx
              (S.evalPatternWith p inp k k (pre ++ [(S.initChainingKey, th, ek)])).1
              (S.evalPatternWith p inp k k
                (pre ++ [(S.initChainingKey, th, ek)])).2.1.core.handshakeHash keys)) := by
      intro ck
      refine congrArg _ (funext fun th => congrArg _ (funext fun ek => ?_))
      have hf := S.evalPatternWith_final_eq p inp k k pre ck S.initChainingKey th ek (by omega)
      dsimp only at hf
      simp only [hf.1, hf.2.1]
    simp_rw [hfin]
    exact PMF.bind_const _ _
  have hF := S.suffixChain_adv_le p k d base A false (by omega)
  have hT := S.suffixChain_adv_le p k d base A true (by omega)
  game_trans [
    KeyDerivation.realOutput (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
      (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys)),
    KeyDerivation.idealOutput (PMF.uniformOfFintype K) (fun _ => ())
      (PMF.uniformOfFintype (K × K))
      (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k base A keys))]
    using [hSplitReal ▸ hF, le_rfl, hSplitIdeal ▸ (Game.advantage_comm _ _ ▸ hT)]
  refine le_of_eq ?_
  simp only [KeyDerivation.advantage]
  ring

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
  have hCap : (S.evalPatternWith p inp₁ k k []).2.2 = (S.evalPatternWith p inp₀ k k []).2.2 :=
    S.evalPatternWith_capturedCK_congr p k hsI hsR heI heR fun i hi hlt st =>
      congrFun (hOther i hlt (by omega)) st
  have hAnch := S.evalPatternWith_anchor_eq p inp₁ k hk
  dsimp only at hAnch
  have hCongr : S.evalPatternWith p inp₁ k k
        [S.realMixTriple inp₁ p.mixSchedule[k] (S.evalPatternWith p inp₁ k k []).2.2] =
      S.evalPatternWith p inp₀ k k
        [S.realMixTriple inp₁ p.mixSchedule[k] (S.evalPatternWith p inp₁ k k []).2.2] :=
    S.evalPatternWith_congr_inp p k k _ hsI hsR heI heR fun i hi hnot st =>
      have hne : i ≠ k := by simp only [List.length_singleton] at hnot; omega
      congrFun (hOther i hi hne) st
  have hCap0 := S.evalPatternWith_captureIdx_indep p inp₁ 0 k 0 []
  have hCut0 : S.evalPatternWith p inp₁ k 0 [] = S.evalPatternWith p inp₁ k k [] := by
    simp only [evalPatternWith, evalPatternBy]
    have hoh : S.overrideHandler inp₁ 0 [] = S.overrideHandler inp₁ k [] := by
      funext idx ev st; simp [overrideHandler]
    rw [hoh]
  rw [hCut0] at hCap0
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
  have hNe : ∀ i (hi : i < p.mixSchedule.length), i ≠ k → p.mixSchedule[i] ≠ evAnchor :=
    fun i hi hne => list_getElem_ne_of_count_eq_one hk hi hAt hUniq hne
  have hRandToDualReal :
      Game.advantage
        (ProbComp.eval (ddhRandomExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A ideal)))
        (ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
          (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal))) ≤ 2 * δ := by
    have hRealEq : ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
          (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal)) =
        (ProbComp.eval sampleExp).bind fun a =>
          (ProbComp.eval sampleExp).bind fun b =>
            (PMF.uniformOfFintype G).bind fun z =>
              ProbComp.eval
                (S.dhAnchorToDDH p sampleCtx mkInputs A ideal (a • S.g) (b • S.g) z) := by
      simp only [PRF.realExperiment, dhAnchorToDualPRF, dhAnchorToDDH,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
      pmf_swap with a b z ctx
      let inpZ := mkInputs (a • S.g) (b • S.g) z ctx
      let inp0 := mkInputs (a • S.g) (b • S.g) 0 ctx
      have hAnch : (S.evalPattern p inpZ).1 =
            (S.evalPatternWith p inp0 k k
              [S.realMixTriple inpZ p.mixSchedule[k] (S.evalPatternWith p inp0 k k []).2.2]).1 ∧
          (S.evalPattern p inpZ).2 =
            (S.evalPatternWith p inp0 k k
              [S.realMixTriple inpZ p.mixSchedule[k] (S.evalPatternWith p inp0 k k []).2.2]).2.1 :=
        S.evalPattern_eq_anchor_replace p hk inpZ inp0
          (hEmb.sIPub_indep _ _ _ _ _) (hEmb.sRPub_indep _ _ _ _ _)
          (hEmb.eIPub_indep _ _ _ _ _) (hEmb.eRPub_indep _ _ _ _ _)
          fun i hi hne => hEmb.other_indep _ _ _ _ _ _ (hNe i hi hne)
      obtain ⟨hTrEq, hStEq⟩ := hAnch
      have hTriple : S.realMixTriple inpZ p.mixSchedule[k] (S.evalPatternWith p inp0 k k []).2.2 =
          ((S.hkdf2 (S.evalPatternWith p inp0 k k []).2.2 z).1, S.initHash,
            (S.hkdf2 (S.evalPatternWith p inp0 k k []).2.2 z).2) := by
        rw [hAt]
        cases hev : evAnchor with
        | psk => exact absurd hev hEmb.ne_psk
        | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
          simp only [realMixTriple, inpZ, ← hev, hEmb.anchor_val]
      rw [hTriple] at hTrEq hStEq
      dsimp only [inpZ, inp0] at hTrEq hStEq
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm, hTrEq, hStEq]
    rw [hRealEq]
    refine Game.closeTo_iff_advantage_le.mp ?_
    have hDDHRand : ProbComp.eval (ddhRandomExperiment q S.g
          (S.dhAnchorToDDH p sampleCtx mkInputs A ideal)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          (PMF.uniformOfFintype (ZMod q)).bind fun b =>
            (PMF.uniformOfFintype G).bind fun z =>
              ProbComp.eval
                (S.dhAnchorToDDH p sampleCtx mkInputs A ideal (a • S.g) (b • S.g) z) := by
      simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
      exact uniformOfFintype_bind_smul hg fun z =>
        ProbComp.eval (S.dhAnchorToDDH p sampleCtx mkInputs A ideal (a • S.g) (b • S.g) z)
    rw [hDDHRand]
    have h2 := hExp.bind fun a _ => hExp.bind_left fun b =>
      (PMF.uniformOfFintype G).bind fun z =>
        ProbComp.eval (S.dhAnchorToDDH p sampleCtx mkInputs A ideal (a • S.g) (b • S.g) z)
    simpa only [two_mul, ENNReal.coe_add] using h2
  have hDualIdealEq :
      ProbComp.eval (PRF.idealExperiment
          (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal)) =
      ProbComp.eval
        (S.suffixStage p k 0 (S.dhAnchorBase sampleExp sampleCtx mkInputs) A ideal) := by
    simp only [PRF.eval_idealExperiment_eq_runWith_memoize, dhAnchorToDualPRF, suffixStage,
      dhAnchorBase, sampleOverrides, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_query, memoize, List.lookup, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b =>
      congrArg _ (funext fun ctx => ?_)))
    simp_rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm, Function.comp_def]
    refine congrArg _ (funext fun ck' => ?_)
    symm
    pmf_swap with ek'
    have hth : ∀ th' : D,
        S.evalPatternWith p (mkInputs (a • S.g) (b • S.g) 0 ctx) k k [(ck', th', ek')] =
        S.evalPatternWith p (mkInputs (a • S.g) (b • S.g) 0 ctx) k k [(ck', S.initHash, ek')] :=
      fun th' => S.evalPatternWith_lastTh_indep p _ k k [] ck' ek' th' S.initHash
        (by simpa using hk) (by simpa [hAt] using hEmb.ne_psk)
    simp_rw [List.nil_append, hth]
    rw [PMF.bind_const]
    cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm]
  rw [← hDualIdealEq]
  game_trans [
    ProbComp.eval (ddhRandomExperiment q S.g (S.dhAnchorToDDH p sampleCtx mkInputs A ideal)),
    ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
      (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal))]
    using [le_rfl, hRandToDualReal, le_rfl]
  refine le_of_eq ?_
  simp only [ddhAdvantage, PRF.advantage]
  ring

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
