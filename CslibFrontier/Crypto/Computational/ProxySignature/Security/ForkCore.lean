/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.Security.Adversary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Shared Context, Extraction Algebra, and Query-Order Partition for Proxy-Signature Forking

Internal Layer-A foundation under `Cslib.Crypto.ProxySignature.Internal` shared by
`Security.OrderBounds` and `Security`:

* `ProxySample`, `ForkCtx`, and `unifTape`: named sample, fixed-parameter reduction context, and
  uniform answer-tape distribution.
* `extractE1_smul_eq`, `extractInner_smul_eq`, `extractE2_smul_eq`: discrete-logarithm extraction
  algebra for both query orders.
* `listOfFn_splice_words`, `of_onTapes_isSome`, `toReal_map_le_fork`, `typedProxy_fork_pair_eq`:
  answer-tape splicing, direct `Probability.Forking.le_add_sqrt_fork` bridge, and unified two-run
  transcript alignment.
* `order1HitAt`, `order2HitAt`, `prob_typedProxy_won_le`: three-way query-order partition.

## Main definitions

* `Cslib.Crypto.ProxySignature.Internal.ProxySample`, `ForkCtx`, `unifTape`: named sample,
  reduction context, and uniform answer-tape distribution.
* `Cslib.Crypto.ProxySignature.Internal.order1HitAt`, `order2HitAt`: query-order winning events.

## Main results

* `Cslib.Crypto.ProxySignature.Internal.extractE1_smul_eq`, `extractInner_smul_eq`,
  `extractE2_smul_eq`: discrete-logarithm extraction equations.
* `Cslib.Crypto.ProxySignature.Internal.typedProxy_fork_pair_eq`: unified two-run transcript
  alignment for `typedProxyProgram`.
* `Cslib.Crypto.ProxySignature.Internal.toReal_map_le_fork`: direct forking-lemma bridge.
* `Cslib.Crypto.ProxySignature.Internal.prob_typedProxy_won_le`: three-way query-order partition.
-/

public section

namespace Cslib.Crypto.ProxySignature.Internal

open scoped NNReal ENNReal
open Cslib.Crypto Cslib.Crypto.ProxySignature Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.DecodablePrimeOrderGroupFamily Cslib.Probability
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM

/-! ### Named sample and fixed-parameter reduction context -/

/-- Uniform distribution over `q`-entry `m`-bit random-oracle answer tapes. -/
noncomputable abbrev unifTape (q m : ℕ) : PMF (Fin q → BitString m) :=
  PMF.uniformOfFintype (Fin q → BitString m)

/-- Sampled reduction state `(xO, xP, coins, trs)` drawn once before forking. -/
structure ProxySample (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) where
  /-- Original signer secret key `xO`. -/
  xO : ZMod (F.order d)
  /-- Proxy signer secret key `xP`. -/
  xP : ZMod (F.order d)
  /-- Forger's saved coin tape. -/
  coins : List Bool
  /-- Presampled Schnorr delegation transcripts `(K, c, z)`. -/
  trs : List (List Bool × BitString m × List Bool)

/-- Fixed-parameter context bundling the group family, native forger machine, and replay budget. -/
structure ForkCtx where
  /-- Underlying decodable prime-order group family. -/
  F : DecodablePrimeOrderGroupFamily
  /-- Number of tapes of the native forger machine. -/
  k : ℕ
  /-- Control state type of the native forger machine. -/
  Control : Type
  /-- Native oracle-PTM forger. -/
  machine : Turing.MultiTapePTM k Bool Control Bool
  /-- Polynomial step-bound constant factor `c`. -/
  c : ℕ
  /-- Polynomial step-bound degree `e`. -/
  e : ℕ
  /-- Polynomial key-length constant factor `keyC`. -/
  keyC : ℕ
  /-- Polynomial key-length degree `keyD`. -/
  keyD : ℕ
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Challenge bit-length `m`. -/
  m : ℕ
  /-- Group description `d`. -/
  d : F.Desc

namespace ForkCtx

/-- Saved-coin step/query budget `B` for the reduction context. -/
@[expose] def budget (ctx : ForkCtx) : ℕ :=
  savedCoinBudget ctx.c ctx.e ctx.keyC ctx.keyD ctx.n

/-- Total random-oracle answer budget `Q = B + 2`. -/
@[expose] def Q (ctx : ForkCtx) : ℕ := ctx.budget + 2

/-- The answer budget `ctx.Q` is always at least `2`. -/
theorem two_le_Q (ctx : ForkCtx) : 2 ≤ ctx.Q := Nat.le_add_left 2 ctx.budget

/-- Decoded typed forger corresponding to `ctx.machine` at `(c, e, keyC, keyD, n)`. -/
@[expose] noncomputable def forger (ctx : ForkCtx) :
    Forger (ctx.F.Carrier ctx.d × ctx.F.Carrier ctx.d × ZMod (ctx.F.order ctx.d))
      (List Bool) (List Bool) (List Bool) (BitString ctx.m) :=
  ctx.F.proxyWarrantDecodedForger ctx.d
    (savedCoinForger ctx.machine (encBitString ctx.m) ctx.c ctx.e ctx.keyC ctx.keyD ctx.n)

/-- Encoded `ProxyWarrantKeys` word for `(xO, xP)`. -/
@[expose] def keysWord (ctx : ForkCtx) (xO xP : ZMod (ctx.F.order ctx.d)) : List Bool :=
  encProxyWarrantKeys
    ⟨ctx.F.encode ctx.d (xO • ctx.F.generator ctx.d),
      ctx.F.encode ctx.d (xP • ctx.F.generator ctx.d),
      ctx.F.toPrimeOrderGroupFamily.encScalar ctx.d xP⟩

/-- Typed proxy-signature oracle program instantiated on sample `s`. -/
@[expose] noncomputable def prog (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) :
    OracleComp (fun _ : List Bool => BitString ctx.m) (ProxyOutcome ctx.m) :=
  ctx.F.typedProxyProgram ctx.d ctx.m ctx.forger
    (s.xO • ctx.F.generator ctx.d, s.xP • ctx.F.generator ctx.d, s.xP) s.coins s.trs

/-- Deterministic execution of `ctx.prog s` on an answer vector `h`. -/
@[expose] noncomputable def run (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (h : Fin ctx.Q → BitString ctx.m) : ProxyOutcome ctx.m × List (List Bool) :=
  OracleComp.runWithAnswers (fun _ => false) (ctx.prog s) (List.ofFn h)

/-- Real probability that a word-producing `ProbComp` recovers `xO` modulo `ctx.F.order ctx.d`. -/
@[expose] noncomputable def dlogHit (ctx : ForkCtx) (xO : ZMod (ctx.F.order ctx.d))
    (p : ProbComp (List Bool)) : ℝ :=
  ((ProbComp.eval p).map (fun w => decide ((ofBits w : ZMod (ctx.F.order ctx.d)) = xO)) true).toReal

/-- Order-1 extractor `ProbComp` instantiated on sample `s`. -/
@[expose] noncomputable def progE1 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) :
    ProbComp (List Bool) :=
  proxyForkE1 ctx.F ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.m ctx.d ctx.n
    (ctx.keysWord s.xO s.xP) s.coins (s.trs.map transcriptWords)

/-- Order-2 extractor `ProbComp` instantiated on sample `s` at index `k`. -/
@[expose] noncomputable def progE2 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) (k : ℕ) :
    ProbComp (List Bool) :=
  proxyForkE2 ctx.F ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.m ctx.d ctx.n
    (ctx.keysWord s.xO s.xP) s.coins (s.trs.map transcriptWords) k

/-- Success probability of `ctx.progE1 s`. -/
@[expose] noncomputable def winE1 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) : ℝ :=
  ctx.dlogHit s.xO (ctx.progE1 s)

/-- Success probability of `ctx.progE2 s gW.val`. -/
@[expose] noncomputable def winE2 (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) : ℝ :=
  ctx.dlogHit s.xO (ctx.progE2 s gW.val)

/-- `ctx.forger` makes at most `ctx.budget` delegation and random-oracle calls. -/
theorem callBounded (ctx : ForkCtx) : ctx.forger.CallBounded ctx.budget ctx.budget :=
  ctx.F.callBounded_proxyWarrantDecodedForger ctx.d
    (callBounded_savedCoinForger ctx.machine (encBitString ctx.m) ctx.c ctx.e ctx.keyC ctx.keyD
      ctx.n)

/-- `ctx.prog s` asks at most `ctx.Q` random-oracle queries. -/
theorem isQueryBounded (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) :
    (ctx.prog s).IsQueryBounded ctx.Q :=
  ctx.F.isQueryBounded_typedProxyProgram ctx.d ctx.m ctx.forger ctx.callBounded
    (s.xO • ctx.F.generator ctx.d, s.xP • ctx.F.generator ctx.d, s.xP) s.coins s.trs

/-- Evaluation of one native `proxyForkPass` on sample `s` and answer vector `ans`. -/
theorem evalPass (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (htrs : ctx.budget ≤ s.trs.length) (ans : Fin ctx.Q → BitString ctx.m) :
    ProbComp.eval (ctx.F.proxyForkPass ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.d
      ⟨ctx.n, ctx.keysWord s.xO s.xP, s.coins,
        ⟨s.trs.map transcriptWords, (List.ofFn ans).map List.ofFn⟩⟩) =
      PMF.pure (proxyForkOutWords ctx.Q (ctx.run s ans)) :=
  ctx.F.eval_proxyForkPass ctx.machine ctx.c ctx.e ctx.keyC ctx.keyD ctx.n ctx.d
    (s.xO • ctx.F.generator ctx.d) (s.xP • ctx.F.generator ctx.d) s.xP s.coins s.trs htrs ans
    (fun _ => false)

/-- Query-index extraction invariant for `ctx.run s h` whenever the execution wins. -/
theorem run_won_spec (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (h : Fin ctx.Q → BitString ctx.m) (hwon : (ctx.run s h).1.won = true) :
    let r := ctx.run s h
    let uO := s.xO • ctx.F.generator ctx.d
    let uP := s.xP • ctx.F.generator ctx.d
    ∃ iW iM : ℕ, r.1.posW = some iW ∧ r.1.posM = some iM ∧ iW ≠ iM ∧
      iW < r.2.length ∧ iM < r.2.length ∧
      r.2[iW]? = some (proxyHwPoint (r.1.warrant, ctx.F.encode ctx.d uP, r.1.commitK)) ∧
      r.2[iM]? = some (proxyHmPoint (r.1.warrant, r.1.commitK, r.1.msg, r.1.sigR)) ∧
      (List.ofFn h).getD iW (fun _ => false) = r.1.chalW ∧
      (List.ofFn h).getD iM (fun _ => false) = r.1.chalM ∧
      ctx.F.proxyVerifyWord (ctx.d, ctx.F.encode ctx.d uO, ctx.F.encode ctx.d uP,
        ⟨r.1.warrant, r.1.commitK, r.1.sigR, r.1.sigS⟩,
        List.ofFn r.1.chalW, List.ofFn r.1.chalM) = true :=
  ctx.F.runWithAnswers_typedProxyProgram ctx.d (fun _ => false) ctx.forger
    (s.xO • ctx.F.generator ctx.d, s.xP • ctx.F.generator ctx.d, s.xP) s.coins s.trs (List.ofFn h)
    (show OracleComp.runWithAnswers (fun _ => false) (ctx.prog s) (List.ofFn h) =
      ((ctx.run s h).1, (ctx.run s h).2) from rfl) hwon

/-- Prefix agreement of answers implies prefix agreement of queries for `ctx.run`. -/
theorem take_run_queries (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    {h₁ h₂ : Fin ctx.Q → BitString ctx.m} {k : ℕ}
    (htake : (List.ofFn h₁).take k = (List.ofFn h₂).take k) :
    (ctx.run s h₁).2.take (k + 1) = (ctx.run s h₂).2.take (k + 1) :=
  OracleComp.take_runWithAnswers (fun _ => false) (ctx.prog s) htake

end ForkCtx

/-! ### Bit-string arithmetic and discrete-log extraction algebra -/

private theorem ofBits_listOfFn_injective {m : ℕ} :
    Function.Injective (fun c : BitString m => ofBits (List.ofFn c)) :=
  fun _ _ h => List.ofFn_injective (ofBits_injective_of_length_eq (by simp) h)

private theorem ofBits_listOfFn_lt {m : ℕ} (c : BitString m) : ofBits (List.ofFn c) < 2 ^ m := by
  simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c)

private theorem zmod_ofBits_ne (F : DecodablePrimeOrderGroupFamily) {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {a b : BitString m} (hab : a ≠ b) :
    (ofBits (List.ofFn a) : ZMod (F.order d)) ≠ ofBits (List.ofFn b) := by
  intro heq
  have ha : ofBits (List.ofFn a) < F.order d := (ofBits_listOfFn_lt a).trans_le hm
  have hb : ofBits (List.ofFn b) < F.order d := (ofBits_listOfFn_lt b).trans_le hm
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab (ofBits_listOfFn_injective hval)

private theorem zmod_ofBits_ne_zero (F : DecodablePrimeOrderGroupFamily) {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {e : BitString m} (he : e ≠ fun _ => false) :
    (ofBits (List.ofFn e) : ZMod (F.order d)) ≠ 0 := by
  simpa [ofBits_replicate_false] using zmod_ofBits_ne F hm he

private theorem extractNat_smul_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {c₁ c₂ s₁ s₂ : List Bool} {x : F.Carrier d}
    (hne : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂)
    (hdiff : ((ofBits s₁ : ZMod (F.order d)) - ofBits s₂) • F.generator d =
      ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂) • x) :
    (ofBits (F.proxyExtractOriginalSk d c₁ s₁ c₂ s₂) : ZMod (F.order d)) • F.generator d = x := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hcast : ((ofBits (F.proxyExtractOriginalSk d c₁ s₁ c₂ s₂) : ℕ) : ZMod (F.order d)) =
      ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂)⁻¹ *
        ((ofBits s₁ : ZMod (F.order d)) - ofBits s₂) := by
    simp only [proxyExtractOriginalSk, ofBits_bits]
    exact extractNat_cast hne
  rw [hcast, mul_smul, hdiff, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private theorem proxyVerifyWord_pair_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {uO uP : F.Carrier d} {w kWord rWord s₁ s₂ cW₁ cW₂ eM₁ eM₂ : List Bool}
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₁⟩, cW₁, eM₁) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₂⟩, cW₂, eM₂) = true) :
    ∃ K R : F.Carrier d, F.encode d K = kWord ∧
      (ofBits s₁ : ZMod (F.order d)) • F.generator d =
        R + (ofBits eM₁ : ZMod (F.order d)) •
          (K + (ofBits cW₁ : ZMod (F.order d)) • uO + uP) ∧
      (ofBits s₂ : ZMod (F.order d)) • F.generator d =
        R + (ofBits eM₂ : ZMod (F.order d)) •
          (K + (ofBits cW₂ : ZMod (F.order d)) • uO + uP) := by
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₁ with ⟨K₁, R₁, hK₁, hR₁, hs₁⟩
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₂ with ⟨K₂, R₂, hK₂, hR₂, hs₂⟩
  obtain rfl : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans hK₂)
  obtain rfl : R₁ = R₂ := F.encode_injective d (hR₁.symm.trans hR₂)
  exact ⟨K₁, R₁, hK₁.symm, hs₁, hs₂⟩

/-- Order-1 (`iM < iW`, `eM ≠ 0`) discrete-logarithm extraction from two accepting proxy signatures
sharing `(w, K, R, eM)` with distinct delegation challenges `cW₁ ≠ cW₂`. -/
theorem extractE1_smul_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {uO uP : F.Carrier d} {w kWord rWord s₁ s₂ : List Bool}
    {cW₁ cW₂ eM : BitString m} (hcW : cW₁ ≠ cW₂) (heM : eM ≠ fun _ => false)
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₁⟩, List.ofFn cW₁, List.ofFn eM) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₂⟩, List.ofFn cW₂, List.ofFn eM) = true) :
    (ofBits (F.proxyExtractOriginalSk d
      (ofBits (List.ofFn eM) * ofBits (List.ofFn cW₁)).bits s₁
      (ofBits (List.ofFn eM) * ofBits (List.ofFn cW₂)).bits s₂) :
      ZMod (F.order d)) • F.generator d = uO := by
  rcases proxyVerifyWord_pair_eq F d h₁ h₂ with ⟨_, _, _, hs₁, hs₂⟩
  have heZ : (ofBits (List.ofFn eM) : ZMod (F.order d)) ≠ 0 := zmod_ofBits_ne_zero F hm heM
  have hne : ((ofBits (List.ofFn eM) * ofBits (List.ofFn cW₁) : ℕ) : ZMod (F.order d)) ≠
      ((ofBits (List.ofFn eM) * ofBits (List.ofFn cW₂) : ℕ) : ZMod (F.order d)) := by
    simpa only [Nat.cast_mul] using fun h => zmod_ofBits_ne F hm hcW (mul_left_cancel₀ heZ h)
  refine extractNat_smul_eq F d (by simpa only [ofBits_bits] using hne) ?_
  rw [sub_smul, hs₁, hs₂]
  simp only [ofBits_bits, Nat.cast_mul, smul_add, sub_smul, mul_smul]
  abel

/-- Inner Order-2 extraction: recovers the proxy secret for `K + cW • uO + uP` from two accepting
proxy signatures sharing `(w, K, R, cW)` with distinct message challenges `eM₁ ≠ eM₂`. -/
theorem extractInner_smul_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {uO uP : F.Carrier d} {w kWord rWord s₁ s₂ : List Bool}
    {cW eM₁ eM₂ : BitString m} (heM : eM₁ ≠ eM₂)
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₁⟩, List.ofFn cW, List.ofFn eM₁) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₂⟩, List.ofFn cW, List.ofFn eM₂) = true) :
    ∃ K : F.Carrier d, F.encode d K = kWord ∧
      (ofBits (F.proxyExtractOriginalSk d (List.ofFn eM₁) s₁ (List.ofFn eM₂) s₂) :
        ZMod (F.order d)) • F.generator d =
        K + (ofBits (List.ofFn cW) : ZMod (F.order d)) • uO + uP := by
  rcases proxyVerifyWord_pair_eq F d h₁ h₂ with ⟨K, _, hK, hs₁, hs₂⟩
  refine ⟨K, hK, extractNat_smul_eq F d (zmod_ofBits_ne F hm heM) ?_⟩
  rw [sub_smul, hs₁, hs₂, sub_smul]
  abel

/-- Outer Order-2 extraction: recovers `uO` from two extracted proxy secrets `z₁, z₂` sharing
`(K, uO, uP)` with distinct delegation challenges `cW₁ ≠ cW₂`. -/
theorem extractE2_smul_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {K uO uP : F.Carrier d} {z₁ z₂ : List Bool}
    {cW₁ cW₂ : BitString m} (hcW : cW₁ ≠ cW₂)
    (h₁ : (ofBits z₁ : ZMod (F.order d)) • F.generator d =
      K + (ofBits (List.ofFn cW₁) : ZMod (F.order d)) • uO + uP)
    (h₂ : (ofBits z₂ : ZMod (F.order d)) • F.generator d =
      K + (ofBits (List.ofFn cW₂) : ZMod (F.order d)) • uO + uP) :
    (ofBits (F.proxyExtractOriginalSk d (List.ofFn cW₁) z₁ (List.ofFn cW₂) z₂) :
      ZMod (F.order d)) • F.generator d = uO := by
  refine extractNat_smul_eq F d (zmod_ofBits_ne F hm hcW) ?_
  rw [sub_smul, h₁, h₂, sub_smul]
  abel

/-! ### Shared list-splicing, forking, and transcript-alignment helpers -/

attribute [local grind =] List.getD_ofFn

/-- Splicing the `take j` prefix and `drop j` suffix of word-encoded answer tapes matches
`List.ofFn` of the piecewise spliced tape. -/
theorem listOfFn_splice_words {q m : ℕ} (j : ℕ) (r r' : Fin q → BitString m) :
    ((List.ofFn r).map List.ofFn).take j ++ ((List.ofFn r').map List.ofFn).drop j =
      (List.ofFn (fun i : Fin q => if i.val < j then r i else r' i)).map List.ofFn := by
  rw [← List.map_take, ← List.map_drop, ← List.map_append]
  refine congrArg (List.map List.ofFn) (List.ext_getElem (by grind) fun i hi₁ hi₂ => ?_)
  simp only [List.length_ofFn] at hi₂
  simp only [List.getElem_ofFn]
  by_cases hlt : i < j
  · rw [List.getElem_append_left (by simp [hlt, hi₂]), List.getElem_take, List.getElem_ofFn]
    simp only [hlt, ↓reduceIte]
  · rw [List.getElem_append_right (by grind), List.getElem_drop, List.getElem_ofFn,
      ite_eq_right_iff.mpr fun h => absurd h hlt]
    exact congrArg r' (Fin.ext (by grind))

/-- Unpacking a successful `Forking.onTapes` replay into its shared index and distinct replies. -/
theorem of_onTapes_isSome {H β : Type} [DecidableEq H] {q : ℕ}
    {alg : Unit → (Fin q → H) → Option (Fin q) × β} {h₁ h₂ : Fin q → H}
    (hon : (Forking.onTapes alg () h₁ h₂).isSome = true) :
    ∃ j : Fin q, (alg () h₁).1 = some j ∧ (alg () (Forking.splice j h₁ h₂)).1 = some j ∧
      h₁ j ≠ h₂ j := by
  rcases Option.isSome_iff_exists.mp hon with ⟨⟨j, _, _⟩, hpair⟩
  simp only [Forking.onTapes] at hpair
  cases hidx : (alg () h₁).1 with
  | none => simp [hidx] at hpair
  | some j₀ =>
    rw [hidx] at hpair
    dsimp only at hpair
    split_ifs at hpair with hcond
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Option.some.inj hpair)
    exact ⟨j₀, rfl, hcond.1, hcond.2⟩

/-- Direct bridge from a boolean event on uniform answer tapes to `Probability.Forking.fork` via
`Probability.Forking.le_add_sqrt_fork`. -/
theorem toReal_map_le_fork {m q : ℕ} {β : Type}
    (alg : Unit → (Fin q → BitString m) → Option (Fin q) × β)
    (pred : (Fin q → BitString m) → Bool)
    (himp : ∀ h : Fin q → BitString m, pred h = true → (alg () h).1.isSome = true) :
    ((unifTape q m).map pred true).toReal ≤
      (q : ℝ) / 2 ^ m +
        √((q : ℝ) * ((Forking.fork (PMF.pure ()) alg).map Option.isSome true).toReal) := by
  have hacc : (unifTape q m).map pred true ≤ Forking.accept (PMF.pure ()) alg true := by
    simp only [Forking.accept, pmf_norm]
    exact Probability.PMF.map_true_mono _ fun h _ hp => himp h hp
  have hle := Forking.le_add_sqrt_fork (PMF.pure ()) alg
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hle
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hacc).trans hle

/-- Unified Layer-A two-run transcript alignment for `typedProxyProgram`: two winning runs agreeing
on answers before `max iW iM` with identical `(posW, posM) = (some iW, some iM)` share
`(warrant, commitK, sigR)`, resolve challenges directly from `h₁, h₂`, and satisfy
`proxyVerifyWord` on the shared forgery fields. -/
theorem typedProxy_fork_pair_eq (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    {h₁ h₂ : Fin ctx.Q → BitString ctx.m} {iW iM : Fin ctx.Q}
    (htake : (List.ofFn h₁).take (max iW.val iM.val) = (List.ofFn h₂).take (max iW.val iM.val))
    (hw₁ : (ctx.run s h₁).1.won = true) (hW₁ : (ctx.run s h₁).1.posW = some iW.val)
    (hM₁ : (ctx.run s h₁).1.posM = some iM.val)
    (hw₂ : (ctx.run s h₂).1.won = true) (hW₂ : (ctx.run s h₂).1.posW = some iW.val)
    (hM₂ : (ctx.run s h₂).1.posM = some iM.val) :
    let r₁ := ctx.run s h₁
    let r₂ := ctx.run s h₂
    let uO := s.xO • ctx.F.generator ctx.d
    let uP := s.xP • ctx.F.generator ctx.d
    r₁.2[iW.val]? = some (proxyHwPoint (r₁.1.warrant, ctx.F.encode ctx.d uP, r₁.1.commitK)) ∧
      r₁.1.chalW = h₁ iW ∧ r₂.1.chalW = h₂ iW ∧
      r₁.1.chalM = h₁ iM ∧ r₂.1.chalM = h₂ iM ∧
      ctx.F.proxyVerifyWord (ctx.d, ctx.F.encode ctx.d uO, ctx.F.encode ctx.d uP,
        ⟨r₁.1.warrant, r₁.1.commitK, r₁.1.sigR, r₁.1.sigS⟩,
        List.ofFn (h₁ iW), List.ofFn (h₁ iM)) = true ∧
      ctx.F.proxyVerifyWord (ctx.d, ctx.F.encode ctx.d uO, ctx.F.encode ctx.d uP,
        ⟨r₁.1.warrant, r₁.1.commitK, r₁.1.sigR, r₂.1.sigS⟩,
        List.ofFn (h₂ iW), List.ofFn (h₂ iM)) = true := by
  intro r₁ r₂ uO uP
  obtain ⟨jW₁, jM₁, hW₁', hM₁', -, -, -, hqW₁, hqM₁, hcW₁, hcM₁, hv₁⟩ :=
    ctx.run_won_spec s h₁ hw₁
  obtain ⟨jW₂, jM₂, hW₂', hM₂', -, -, -, hqW₂, hqM₂, hcW₂, hcM₂, hv₂⟩ :=
    ctx.run_won_spec s h₂ hw₂
  obtain rfl : jW₁ = iW.val := Option.some.inj (hW₁'.symm.trans hW₁)
  obtain rfl : jW₂ = iW.val := Option.some.inj (hW₂'.symm.trans hW₂)
  obtain rfl : jM₁ = iM.val := Option.some.inj (hM₁'.symm.trans hM₁)
  obtain rfl : jM₂ = iM.val := Option.some.inj (hM₂'.symm.trans hM₂)
  have hq_eq {k : ℕ} (hk : k ≤ max iW.val iM.val) : r₁.2[k]? = r₂.2[k]? := by
    simpa [List.getElem?_take, Nat.lt_succ_of_le hk] using
      congrArg (·[k]?) (ctx.take_run_queries s htake)
  have hwK := proxyHwPoint.injective
    (Option.some.inj (hqW₁.symm.trans ((hq_eq (le_max_left _ _)).trans hqW₂)))
  have hmR := proxyHmPoint.injective
    (Option.some.inj (hqM₁.symm.trans ((hq_eq (le_max_right _ _)).trans hqM₂)))
  simp only [Prod.mk.injEq] at hwK hmR
  have hcW₁' : r₁.1.chalW = h₁ iW := by grind
  have hcW₂' : r₂.1.chalW = h₂ iW := by grind
  have hcM₁' : r₁.1.chalM = h₁ iM := by grind
  have hcM₂' : r₂.1.chalM = h₂ iM := by grind
  refine ⟨hqW₁, hcW₁', hcW₂', hcM₁', hcM₂', ?_, ?_⟩
  · rwa [← hcW₁', ← hcM₁']
  · rw [hwK.1, hwK.2.2, hmR.2.2.2, ← hcW₂', ← hcM₂']
    exact hv₂

/-! ### Query-order partition (`E₀`, `E₁`, `E₂`) -/

private def zeroQueryHit {q m : ℕ} (h : Fin q → BitString m) : Bool :=
  decide (∃ j : Fin q, h j = fun _ => false)

/-- Order-1 winning event at `H_m` position `gM`: wins with `posM = some gM`, nonzero `chalM`,
and `posW = some iW` with `gM < iW`. -/
@[expose] noncomputable def order1HitAt (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gM : Fin ctx.Q) (h : Fin ctx.Q → BitString ctx.m) : Bool :=
  let out := (ctx.run s h).1
  out.won && decide (out.posM = some gM.val) && decide (out.chalM ≠ fun _ => false) &&
    decide (∃ iW : ℕ, out.posW = some iW ∧ gM.val < iW)

/-- Order-2 winning event at `H_w` position `gW`: wins with `posW = some gW` and `posM = some iM`
with `gW < iM`. -/
@[expose] noncomputable def order2HitAt (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (gW : Fin ctx.Q) (h : Fin ctx.Q → BitString ctx.m) : Bool :=
  let out := (ctx.run s h).1
  out.won && decide (out.posW = some gW.val) &&
    decide (∃ iM : ℕ, out.posM = some iM ∧ gW.val < iM)

private theorem typedProxy_won_cases (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m)
    (h : Fin ctx.Q → BitString ctx.m) (hwon : (ctx.run s h).1.won = true) :
    zeroQueryHit h = true ∨
      (∃ gM : Fin ctx.Q, order1HitAt ctx s gM h = true) ∨
      (∃ gW : Fin ctx.Q, order2HitAt ctx s gW h = true) := by
  obtain ⟨iW, iM, hposW, hposM, hne, hiW, hiM, _, _, _, hchalM, _⟩ := ctx.run_won_spec s h hwon
  have hlen : (ctx.run s h).2.length ≤ ctx.Q :=
    (ctx.isQueryBounded s).length_runWithAnswers_le (fun _ => false) (List.ofFn h)
  have hiWq : iW < ctx.Q := by omega
  have hiMq : iM < ctx.Q := by omega
  by_cases hcM0 : (ctx.run s h).1.chalM = fun _ => false
  · exact Or.inl (decide_eq_true ⟨⟨iM, hiMq⟩,
      (List.getD_ofFn h ⟨iM, hiMq⟩ (fun _ => false)).symm.trans (hchalM.trans hcM0)⟩)
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inr (Or.inr ⟨⟨iW, hiWq⟩, by simp [order2HitAt, hwon, hposW, hposM, hlt]⟩)
    · exact Or.inr (Or.inl ⟨⟨iM, hiMq⟩, by simp [order1HitAt, hwon, hposM, hcM0, hposW, hlt]⟩)

private theorem prob_zeroQueryHit_le (q m : ℕ) :
    ((unifTape q m).map (@zeroQueryHit q m) true).toReal ≤ (q : ℝ) / 2 ^ m := by
  have hunion : ((unifTape q m).map (@zeroQueryHit q m) true) ≤
      ∑ j : Fin q, (unifTape q m).map (fun h => decide (h j = fun _ => false)) true :=
    Probability.PMF.map_true_le_sum _ Finset.univ fun _ _ hz =>
      let ⟨j, hj⟩ := of_decide_eq_true hz; ⟨j, Finset.mem_univ j, decide_eq_true hj⟩
  have hcoord (j : Fin q) :
      (unifTape q m).map (fun h => decide (h j = fun _ => false)) true =
        ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    have hproj : (unifTape q m).map (fun h => h j) = PMF.uniformOfFintype (BitString m) := by
      unfold unifTape
      rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]
    have hcomp : (unifTape q m).map (fun h => decide (h j = fun _ => false)) =
        (PMF.uniformOfFintype (BitString m)).map (fun b => decide (b = fun _ => false)) := by
      rw [← hproj, PMF.map_comp]
      rfl
    rw [hcomp, PMF.map_apply, tsum_eq_single (fun _ => false) fun b hb => by simp [hb]]
    simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
  have hsum : ((unifTape q m).map (@zeroQueryHit q m) true) ≤
      ((q : ℕ) : ℝ≥0∞) * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := hunion.trans_eq (by simp [hcoord])
  ennreal_to_real at hsum
  simpa [div_eq_mul_inv] using hsum

/-- Partition of `typedProxyProgram` winning probability into the zero-`H_m` error `Q / 2 ^ m`,
the Order-1 (`iM < iW`) sum, and the Order-2 (`iW < iM`) sum. -/
theorem prob_typedProxy_won_le (ctx : ForkCtx) (s : ProxySample ctx.F ctx.d ctx.m) :
    (((OracleComp.interpret OracleComp.countingUniform (ctx.prog s)).run 0).map
        (fun r => r.1.won) true).toReal ≤
      (ctx.Q : ℝ) / 2 ^ ctx.m +
        ∑ gM : Fin ctx.Q, ((unifTape ctx.Q ctx.m).map (order1HitAt ctx s gM) true).toReal +
        ∑ gW : Fin ctx.Q, ((unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true).toReal := by
  have heq : ((OracleComp.interpret OracleComp.countingUniform (ctx.prog s)).run 0).map
        (fun r => r.1.won) =
      (unifTape ctx.Q ctx.m).map fun h => (ctx.run s h).1.won := by
    rw [OracleComp.run_interpret_countingUniform_eq (fun _ => false) _ (ctx.isQueryBounded s) 0,
      PMF.map_comp]
    rfl
  let o1 := fun h => decide (∃ gM : Fin ctx.Q, order1HitAt ctx s gM h = true)
  let o2 := fun h => decide (∃ gW : Fin ctx.Q, order2HitAt ctx s gW h = true)
  have hle : ((unifTape ctx.Q ctx.m).map fun h => (ctx.run s h).1.won) true ≤
      (unifTape ctx.Q ctx.m).map (@zeroQueryHit ctx.Q ctx.m) true +
        ∑ gM : Fin ctx.Q, (unifTape ctx.Q ctx.m).map (order1HitAt ctx s gM) true +
        ∑ gW : Fin ctx.Q, (unifTape ctx.Q ctx.m).map (order2HitAt ctx s gW) true := by
    have h12 : ((unifTape ctx.Q ctx.m).map fun h => (ctx.run s h).1.won) true ≤
        (unifTape ctx.Q ctx.m).map (@zeroQueryHit ctx.Q ctx.m) true +
          (unifTape ctx.Q ctx.m).map (fun h => o1 h || o2 h) true :=
      Probability.PMF.map_true_le_add _ fun h _ hwon => by
        rcases typedProxy_won_cases ctx s h hwon with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (by simp [o1, h1])
        · exact Or.inr (by simp [o2, h2])
    have h23 : (unifTape ctx.Q ctx.m).map (fun h => o1 h || o2 h) true ≤
        (unifTape ctx.Q ctx.m).map o1 true + (unifTape ctx.Q ctx.m).map o2 true :=
      Probability.PMF.map_true_le_add _ fun _ _ h => by simpa using h
    have hsum (P : Fin ctx.Q → (Fin ctx.Q → BitString ctx.m) → Bool) :
        (unifTape ctx.Q ctx.m).map (fun h => decide (∃ i, P i h = true)) true ≤
          ∑ i : Fin ctx.Q, (unifTape ctx.Q ctx.m).map (P i) true :=
      Probability.PMF.map_true_le_sum _ Finset.univ fun _ _ ho =>
        let ⟨i, hi⟩ := of_decide_eq_true ho; ⟨i, Finset.mem_univ i, hi⟩
    exact ((h12.trans (add_le_add le_rfl h23)).trans_eq (add_assoc _ _ _).symm).trans
      (add_le_add (add_le_add le_rfl (hsum (order1HitAt ctx s))) (hsum (order2HitAt ctx s)))
  ennreal_to_real at hle
  rw [heq]
  linarith [prob_zeroQueryHit_le ctx.Q ctx.m, hle]

end Cslib.Crypto.ProxySignature.Internal
