/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.INDCCA2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational `C2PRI` Puncturing Hop and Dual-Leg IND-CCA2 for CK and Two-KEM X-Wing

This module closes the unconditional-binding gap tracked in `#18317` by proving full pre- and
post-challenge `WordKEM.INDCCA2` security for the CK combiner (`ckWordKEM`) and its two-KEM
X-Wing specialization (`xWingWordKEM`, requiring `kemTrad.INDCCA2 id`, as opposed to concrete
Section 5.5 CG X-Wing over raw X25519 under ROM Gap-DH) under **computational `WordKEM.C2PRI`**
([ConnollyBarnesGrubbs2026], Sections 5.6, 6.1.2, 6.2.1, and PR `#130` Section 6.4.1, commits
`7f5e2c605c22` and `f66e61012992`):

* On the random-function puncturing hop between `prfIdealGame true` and `prfIdealGame false` in
  `hybridToLeftPRF2`, any Phase-2 query `(ct₁*, ct₂)` with `ct₂ ≠ ct₂*` that collides with the
  challenge PRF input `ss₂* ++ ctx*` must satisfy `kem₂.decaps n sk₂ ct₂ = some ss₂*` (a `C2PRI`
  second preimage for `kem₂`).
* `Game.runStatelessOracle_le_runFinderOracle` bounds this hop by an eager finder game, and
  `RandomOracle.interpret_prob_eq_memoize_map` bridges the eager table to the explicit uniform
  strict-PPT closed reduction `hybridToSecondC2PRI` using an association-list `Cslib.memoize`
  cache (`isPPTOn_hybridToSecondC2PRI`).
* Component-swap symmetry (`eval_kemCCA2Game_swapHybridCCA2Adversary`) transfers this to the
  traditional-secure leg of CK and two-KEM X-Wing, yielding `ckWordKEM_bestOfBothWorlds_indCCA2`
  and `xWingWordKEM_bestOfBothWorlds_indCCA2`. That traditional-secure leg omits `kemPQ.Correct`
  and relies solely on `kemPQ.C2PRI`, covering compressing implicit-rejection KEMs such as ML-KEM
  on the traditional leg; the PQ-secure leg assumes exact (`δ = 0`) correctness `kemPQ.Correct`
  (nonzero decryption-failure `δ`-correctness is outside this module and tracked under `#20918`).

## Model boundaries and formal-setting differences

Compared with the draft specification ([ConnollyBarnesGrubbs2026], Sections 5.6, 6.1.2, 6.2.1, and
PR `#130` Section 6.4.1):

* **Two-KEM CK (§5.6) vs. concrete CG (§5.5) X-Wing**: `xWingWordKEM_bestOfBothWorlds_indCCA2`
  specializes the two-KEM CK theorem to `xWingWordKEM` (requiring `kemTrad.INDCCA2 id`), rather
  than concrete Section 5.5 CG X-Wing (`MLKEM768-X25519` over raw X25519 under ROM Gap-DH, split
  into a follow-up module under `#20918`).
* **Exact (`δ = 0`) correctness on the secure leg**: every IND-CCA2 leg assumes exact zero-failure
  `WordKEM.Correct` on the IND-CCA2 component; the `WordKEM.C2PRI` / traditional-secure leg omits
  `kemPQ.Correct`, while `δ`-correctness on the PQ-secure leg is tracked under `#20918`.
* **Expanded-key format**: `ckWordKEM` / `xWingWordKEM` store expanded component secret keys rather
  than the Section 5.2 shared-seed `DeriveKeyPair` representation (transferred in a follow-up
  module under `#20918`).
* **Equal `n`-bit shared secrets, infallible `keyGen`/`encaps`, and framed bit-string encodings**:
  `WordKEM.WellFormed` fixes both component shared-secret lengths to `n` bits (arbitrary KDF output
  length `outLen n`), `keyGen`/`encaps` return values without `Option` failure while `decaps` uses
  explicit `none` rejection, and encodings use framed `List Bool` words with no formal bridge yet
  to `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks`.
* **Classical uniform strict-PPT, standard-model dual-PRF, leaked-key `C2PRI`, and `AdvCCA'`**:
  adversaries are classical uniform strict (oracle-)PPT (not QPT), `kdfLeft`/`kdfRight` are
  standard-model `PseudorandomFunctionOver`, the puncturing reduction targets leaked-key
  `WordKEM.C2PRI`, and `WordKEM.INDCCA2` uses two-experiment `AdvCCA'`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridToSecondC2PRI`: explicit uniform strict-PPT
  computational `C2PRI` reduction using an association-list lazy random-function simulator.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_hybridToSecondC2PRI`: uniform strict-PPT
  certificate for `hybridToSecondC2PRI`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_hybridWordKEM_cca2_le_left_c2pri`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridWordKEM_indCCA2_of_left_c2pri`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridWordKEM_indCCA2_of_right_c2pri`: concrete
  5-term bound and asymptotic `WordKEM.INDCCA2` theorems using computational `WordKEM.C2PRI`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckWordKEM_bestOfBothWorlds_indCCA2`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.xWingWordKEM_bestOfBothWorlds_indCCA2`: full
  pre+post-challenge dual-leg IND-CCA2 theorems for CK and two-KEM X-Wing under computational
  `C2PRI`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.6, 6.1.2, 6.2.1, and PR `#130` Section 6.4.1
  (commits `7f5e2c605c22` and `f66e61012992`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7 (Difference Lemma).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Computational `C2PRI` Reduction (`hybridToSecondC2PRI`) & Certificate -/

/-- State carried by `c2priLazyPRFHandler` during Phase 2: the latest detected `C2PRI` collision
ciphertext (`found`) together with the association-list lazy random-function cache (`cache`). -/
private structure C2PRILazyState where
  /-- Candidate second-component colliding ciphertext `ct₂ ≠ ct₂*` decapsulating to `ss₂*`. -/
  found : Option (List Bool)
  /-- Association-list lazy cache mapping PRF query words to `outLen n`-bit replies. -/
  cache : List (List Bool × List Bool)
  deriving DecidableEq

/-- Framed encoding of `C2PRILazyState` as `(found, cache)` via `encSilentOption` and
`encMemoCache`. -/
private enc_structure encC2PRILazyState : C2PRILazyState where
  found : (encSilentOption encBits), cache : (encMemoCache encBits encBits)

/-- Closed stateful Phase-2 decapsulation handler for `hybridToSecondC2PRI`: answers `ct.pq ==
ct₁Star` queries with a lazy uniform `outLen n`-bit random function (`Cslib.memoize`) while
recording `ct.trad` into `st.found` whenever `kem₂.decaps n sk₂ ct.trad == some ss₂Star`. -/
private noncomputable def c2priLazyPRFHandler (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star : List Bool)
    (req : Unit × List Bool) (st : C2PRILazyState) :
    ProbComp (List Bool × C2PRILazyState) :=
  let ct := decHybridCiphertext.decode req.2
  if req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
      !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    pure ([], st)
  else if ct.pq == ct₁Star then
    match kem₂.decaps n sk₂ ct.trad with
    | none => pure ([], st)
    | some ss₂ => do
      let found' := if ss₂ == ss₂Star then some ct.trad else st.found
      let q := ss₂ ++ ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩
      let res ← Cslib.memoize (fun _ => BitString.sampleList (outLen n)) q st.cache
      return (encSilentOption encBits (some res.1), ⟨found', res.2⟩)
  else
    pure (encSilentOption encBits
      ((kem₁.decaps n sk₁ ct.pq).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩)), st)

/-- Bundled Phase-2 caller input for `c2priPhase2Run` inside `hybridToSecondC2PRI`. -/
private structure C2PRICaller where
  /-- Outer `C2PRI` challenge `(n, pk₂, sk₂, ct₂*, ss₂*)`. -/
  chal : C2PRIChallenge
  /-- Sampled first-component public key `pk₁`. -/
  pk₁ : List Bool
  /-- Sampled first-component secret key `sk₁`. -/
  sk₁ : List Bool
  /-- Phase-1 adversary state word. -/
  stA : List Bool
  /-- Sampled first-component challenge ciphertext `ct₁*`. -/
  ct₁ : List Bool
  /-- Sampled uniform hybrid challenge key `k*`. -/
  kStar : List Bool
  deriving DecidableEq

/-- Framed encoding of `C2PRICaller`. -/
private enc_structure encC2PRICaller : C2PRICaller where
  chal : encC2PRIChallenge, pk₁ : encBits, sk₁ : encBits, stA : encBits, ct₁ : encBits,
  kStar : encBits

/-- Phase-2 lazy-cache execution helper for `hybridToSecondC2PRI`. -/
private noncomputable def c2priPhase2Run (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (A : KEMCCA2Adversary)
    (c : C2PRICaller) : ProbComp (Bool × C2PRILazyState) :=
  let challenge := encKEMChallenge (encHybridPublicKey ⟨c.pk₁, c.chal.pk⟩,
    (c.kStar, encHybridCiphertext ⟨c.ct₁, c.chal.ct⟩))
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen c.chal.secParam
        c.pk₁ c.sk₁ c.ct₁ c.chal.pk c.chal.sk c.chal.ct c.chal.ss))
    (A.phase2 c.chal.secParam c.stA challenge)).run ⟨none, []⟩

/-- Explicit uniform strict-PPT `C2PRI` reduction against `kem₂` extracted from a `KEMCCA2Adversary`
against `hybridWordKEM kem₁ kem₂ kdf ctx`: given `⟨n, pk₂, sk₂, ct₂*, ss₂*⟩`, generates a fresh
`kem₁` key pair, runs Phase 1 locally, encapsulates `ct₁*`, samples uniform `kStar`, simulates
Phase 2 with a lazy random-function cache handler, and outputs any colliding ciphertext
`ct₂' ≠ ct₂*` found. -/
noncomputable def hybridToSecondC2PRI (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (A : KEMCCA2Adversary)
    (chal : C2PRIChallenge) : ProbComp (List Bool) := do
  let k1 ← kem₁.keyGen chal.secParam
  let stA ← hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨chal.secParam, k1.1, k1.2, chal.pk, chal.sk⟩
  let e1 ← kem₁.encaps chal.secParam k1.1
  let kStar ← BitString.sampleList (outLen chal.secParam)
  let res ← c2priPhase2Run kem₁ kem₂ kdf ctx outLen A ⟨chal, k1.1, k1.2, stA, e1.2, kStar⟩
  return res.2.found.getD []

private theorem isPPTOn_c2priLazyPRFHandler {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encHandlerCall encC2PRICaller (encFinEnum Unit) encC2PRILazyState)
      (encProd encBits encC2PRILazyState)
      (fun ⟨c, req, st⟩ => c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen c.chal.secParam
        c.pk₁ c.sk₁ c.ct₁ c.chal.pk c.chal.sk c.chal.ct c.chal.ss req st) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff1.decaps_poly
  have _ := hEff2.decaps_poly
  unfold c2priLazyPRFHandler
  realize_ppt [encHandlerCall]

private theorem length_decHybridCiphertext_trad_le {w : List Bool}
    (hcan : isCanonicalHybridCT w = true) :
    (decHybridCiphertext.decode w).trad.length ≤ w.length := by
  have hEq := (beq_iff_eq.mp hcan).symm
  conv_rhs => rw [hEq]
  enc_len [encHybridCiphertext_apply]

private theorem c2priLazyPRFHandler_growth {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff2 : kem₂.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ growth : C2PRICaller → List Bool → ℕ,
      PolyBounded (fun p : C2PRICaller × List Bool => (encProd encC2PRICaller encBits p).length)
        (fun ⟨c, w⟩ => growth c w) ∧
      ∀ (c : C2PRICaller) (req : Unit × List Bool) (st : C2PRILazyState),
        ∀ res ∈ (ProbComp.eval (c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen c.chal.secParam
          c.pk₁ c.sk₁ c.ct₁ c.chal.pk c.chal.sk c.chal.ct c.chal.ss req st)).support,
          (encC2PRILazyState res.2).length ≤ (encC2PRILazyState st).length + growth c req.2 := by
  have _ := hEff2.decaps_poly
  let qWord (p : C2PRICaller × List Bool) : List Bool :=
    let ct := decHybridCiphertext.decode p.2
    (kem₂.decaps p.1.chal.secParam p.1.chal.sk ct.trad).elim [] fun ss₂ =>
      ss₂ ++ ctx ⟨p.1.chal.secParam, p.1.ct₁, ct.trad, p.1.pk₁, p.1.chal.pk⟩
  have hq : ComputableInPolyTime qWord (encProd encC2PRICaller encBits) encBits := by
    realize_ppt [qWord]
  have hqLen := hq.polyBounded_length
  simp only [encBits_apply] at hqLen
  refine ⟨fun c w => 2 * w.length + 4 * (qWord (c, w)).length + 2 * outLen c.chal.secParam + 6,
    by growth_poly, fun c req st res hres => ?_⟩
  dsimp only [c2priLazyPRFHandler] at hres
  split_ifs at hres with hbad hpq
  · supp_cases hres
    exact Nat.le_add_right _ _
  · cases hd : kem₂.decaps c.chal.secParam c.chal.sk (decHybridCiphertext.decode req.2).trad with
    | none =>
      simp only [hd] at hres
      supp_cases hres
      exact Nat.le_add_right _ _
    | some ss₂ =>
      simp only [hd] at hres
      supp_cases hres with ⟨mres, hmres, rfl⟩
      have htrad := length_decHybridCiphertext_trad_le (hybrid_valid_of_not_bad hbad).2.1
      have hcache := memoize_cache_growth_le encBits encBits
        (fun _ => BitString.uniformList (outLen c.chal.secParam)) (qWord (c, req.2))
        st.cache (outLen c.chal.secParam)
        (fun v hv => (BitString.length_of_mem_support_uniformList hv).le) mres
        (by simpa only [qWord, hd, Option.elim_some, ProbComp.eval_memoize,
          BitString.eval_sampleList] using hmres)
      have hfound : (encSilentOption encBits
          (if ss₂ == c.chal.ss then some (decHybridCiphertext.decode req.2).trad
           else st.found)).length ≤
            (encSilentOption encBits st.found).length + req.2.length + 1 := by
        split_ifs
        · simp only [encSilentOption_some, encBits_apply, List.length_cons]
          omega
        · omega
      simp only [encBits_apply] at hcache
      enc_len [encC2PRILazyState_apply, hfound, hcache]
  · supp_cases hres
    exact Nat.le_add_right _ _

/-- **Uniform strict-PPT certificate** for `hybridToSecondC2PRI`. -/
theorem isPPTOn_hybridToSecondC2PRI {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn encC2PRIChallenge encBits
      (hybridToSecondC2PRI kem₁ kem₂ kdf ctx outLen A) := by
  have _ := hEff1.keyGen_ppt
  have _ := hEff1.encaps_ppt
  have _ := isPPTOn_hybridLocalPhase1 hEff1 hEff2 hkdf hctx hA
  obtain ⟨growth, hgrowthPoly, hgrowth⟩ := c2priLazyPRFHandler_growth (kem₁ := kem₁) (kdf := kdf)
    hEff2 hctx houtLen
  have hrun : IsPPTOn encC2PRICaller (encProd encBool encC2PRILazyState)
      (c2priPhase2Run kem₁ kem₂ kdf ctx outLen A) :=
    hA.phase2.run_interpret_preprocess_of_bounded_growth
      (input := encC2PRICaller)
      (operationEncoding := encFinEnum Unit) (stateEncoding := encC2PRILazyState)
      (prepare := fun c : C2PRICaller =>
        (c.chal.secParam, c.stA, encKEMChallenge (encHybridPublicKey ⟨c.pk₁, c.chal.pk⟩,
          (c.kStar, encHybridCiphertext ⟨c.ct₁, c.chal.ct⟩))))
      (handler := fun c req st => c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen c.chal.secParam
        c.pk₁ c.sk₁ c.ct₁ c.chal.pk c.chal.sk c.chal.ct c.chal.ss req st)
      (initial := fun _ => ⟨none, []⟩)
      (by realize_ppt) (isPPTOn_c2priLazyPRFHandler hEff1 hEff2 hkdf hctx houtLen)
      (by realize_ppt) (fun _ _ => True) (fun _ => trivial) hgrowthPoly
      (fun c req st _ res hres => ⟨trivial, hgrowth c req st res hres⟩)
  unfold hybridToSecondC2PRI
  realize_ppt

/-! ### Section 2: Puncturing Hop via `runStatelessOracle_le_runFinderOracle` & Memoization -/

section C2PRIHop

variable {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
variable {inLen outLen : ℕ → ℕ}

private def c2priBadQuery (kem₁ kem₂ : WordKEM) (n : ℕ)
    (sk₂ ct₁Star ct₂Star ss₂Star w : List Bool) : Bool :=
  let ct := decHybridCiphertext.decode w
  !(w == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩) &&
    isCanonicalHybridCT w && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad &&
    (ct.pq == ct₁Star) && (kem₂.decaps n sk₂ ct.trad == some ss₂Star)

private def c2priStatelessOracle (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (inLen outLen : ℕ → ℕ) (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star : List Bool)
    (table : BitString (inLen n) → BitString (outLen n)) (w : List Bool) : List Bool :=
  let ct := decHybridCiphertext.decode w
  if w == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
      !(isCanonicalHybridCT w && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    []
  else if ct.pq == ct₁Star then
    (kem₂.decaps n sk₂ ct.trad).elim [] fun ss₂ =>
      encSilentOption encBits (some (List.ofFn
        (table (BitString.ofList (inLen n) (ss₂ ++ ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩)))))
  else
    encSilentOption encBits
      ((kem₁.decaps n sk₁ ct.pq).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩))

private theorem c2priStatelessOracle_eq_run (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) {n : ℕ}
    {k1 k2 e1 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support) (ct₂Star : List Bool)
    (table : BitString (inLen n) → BitString (outLen n)) (req : Unit × List Bool) :
    (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star req).run
        (fun q => pure (randomFunctionOracle (inLen n) table q.2)) =
      pure (c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n
        k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star table req.2) := by
  simp only [hybridLeftPRFHandler, c2priStatelessOracle]
  split_ifs with hbad hpq <;> try rfl
  cases hd2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode req.2).trad with
  | none => rfl
  | some ss₂ =>
    obtain ⟨_, _, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
    have hpk1 := hWF1.pk_length n k1 hk1
    have hqLen := query_length_of_ctxLenSpec hctxLen (hWF2.decaps_length _ _ _ _ hd2)
      (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length _ _ hsp2)
      hpk1 (hWF2.pk_length n k2 hk2)
    simp only [Option.elim_some, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind,
      randomFunctionOracle, hqLen, ↓reduceIte, List.take_of_length_le (List.length_ofFn.le)]

private theorem c2priStatelessOracle_agree (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) {n : ℕ}
    {k1 k2 e1 e2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (he2 : e2 ∈ (ProbComp.eval (kem₂.encaps n k2.1)).support)
    (table : BitString (inLen n) → BitString (outLen n)) (y : BitString (outLen n))
    (w : List Bool) (hnotBad : c2priBadQuery kem₁ kem₂ n k2.2 e1.2 e2.2 e2.1 w = false) :
    c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2
        (Function.update table
          (BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)) y) w =
      c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2
        table w := by
  simp only [c2priStatelessOracle]
  split_ifs with hbad hpq <;> try rfl
  cases hd2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode w).trad with
  | none => rfl
  | some ss₂ =>
    obtain ⟨hnotChal, hcan, hsp1, hsp2⟩ := hybrid_valid_of_not_bad hbad
    have hssNe : ss₂ ≠ e2.1 := fun hEq => by
      simp only [c2priBadQuery, hnotChal, Bool.not_false, hcan, hsp1, hsp2, hpq, hd2, hEq,
        beq_self_eq_true, Bool.and_self] at hnotBad
      exact Bool.noConfusion hnotBad
    have hpk1 := hWF1.pk_length n k1 hk1
    have hpk2 := hWF2.pk_length n k2 hk2
    have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen hk1 hk2 he1 he2
    have hqLen := query_length_of_ctxLenSpec hctxLen (hWF2.decaps_length _ _ _ _ hd2)
      (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length _ _ hsp2) hpk1 hpk2
    have hNeBit : BitString.ofList (inLen n)
        (ss₂ ++ ctx ⟨n, e1.2, (decHybridCiphertext.decode w).trad, k1.1, k2.1⟩) ≠
        BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩) := fun hEq =>
      hssNe (List.append_inj (by
        simpa only [BitString.ofFn_ofList hqLen, BitString.ofFn_ofList hqLenStar] using
          congrArg List.ofFn hEq)
        ((hWF2.decaps_length _ _ _ _ hd2).trans (hWF2.encaps_length n k2.1 e2 hpk2 he2).1.symm)).1
    simp only [Option.elim_some, Function.update_of_ne hNeBit]

private theorem c2priBadQuery_implies_win (n : ℕ) (sk₂ ct₁Star ct₂Star ss₂Star w : List Bool)
    (hbad : c2priBadQuery kem₁ kem₂ n sk₂ ct₁Star ct₂Star ss₂Star w = true) :
    isC2PRIWin (kem₂.toKEM n) sk₂ ct₂Star ss₂Star (decHybridCiphertext.decode w).trad = true := by
  simp only [c2priBadQuery, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨hneW, hcan⟩, _⟩, hsp2⟩, hpq⟩, hdec2⟩
  have hneCt2 : (decHybridCiphertext.decode w).trad ≠ ct₂Star := fun hEq =>
    hneW ((beq_iff_eq.mp hcan).symm.trans
      (congrArg encHybridCiphertext (HybridCiphertext.ext hpq hEq)))
  simp only [isC2PRIWin_eq_true_iff, WordKEM.toKEM, hsp2, ↓reduceIte]
  exact ⟨hneCt2, hdec2⟩

private def c2priFinderStep (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (inLen : ℕ → ℕ) (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star : List Bool)
    (req : Unit × List Bool) (found : Option (List Bool)) :
    ProbOracleComp (fun _ : BitString (inLen n) => List Bool) (List Bool × Option (List Bool)) :=
  let ct := decHybridCiphertext.decode req.2
  if req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
      !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    pure ([], found)
  else if ct.pq == ct₁Star then
    match kem₂.decaps n sk₂ ct.trad with
    | none => pure ([], found)
    | some ss₂ => do
      let found' := if ss₂ == ss₂Star then some ct.trad else found
      let v ← ProbOracleComp.query
        (BitString.ofList (inLen n) (ss₂ ++ ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩))
      return (encSilentOption encBits (some v), found')
  else
    pure (encSilentOption encBits
      ((kem₁.decaps n sk₁ ct.pq).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩)), found)

private def c2priFinderOracleProg (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (inLen : ℕ → ℕ) (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star : List Bool)
    (prog : FunctionOracleComp Unit Bool) :
    ProbOracleComp (fun _ : BitString (inLen n) => List Bool) (Option (List Bool)) :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (c2priFinderStep kem₁ kem₂ kdf ctx inLen n pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star))
    prog).run none

private theorem eval_c2priFinderOracleProg_eager (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star : List Bool)
    (table : BitString (inLen n) → BitString (outLen n))
    (prog : FunctionOracleComp Unit Bool) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (List.ofFn (table q))))
        (c2priFinderOracleProg kem₁ kem₂ kdf ctx inLen n
          pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star prog) =
      (ProbComp.eval ((prog.runState
        (Game.finderPhase2Oracle
          (c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n
            pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star table)
          (c2priBadQuery kem₁ kem₂ n sk₂ ct₁Star ct₂Star ss₂Star)
          (fun w => (decHybridCiphertext.decode w).trad))).run none)).map Prod.snd := by
  rw [c2priFinderOracleProg, OracleComp.interpret_map, ← OracleComp.evalWith_eq_interpret,
    ← ProbOracleComp.runWith_map_fst_of_reply
      (fun q (u : Unit) => (PMF.pure (List.ofFn (table q))).map (·, u))
      (fun q => PMF.pure (List.ofFn (table q))) (fun _ _ => by simp) _ (),
    ProbOracleComp.eval_runState]
  simp only [PMF.monad_map_eq_map, PMF.map_comp]
  have hsim := congrArg (PMF.map Prod.snd) <|
    ProbOracleComp.runWith_run_interpret_map_state
      (c2priFinderStep kem₁ kem₂ kdf ctx inLen n pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star ss₂Star)
      (fun q (u : Unit) => (PMF.pure (List.ofFn (table q))).map (·, u))
      (fun req s => ProbComp.eval (Game.finderPhase2Oracle
        (c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n
          pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star table)
        (c2priBadQuery kem₁ kem₂ n sk₂ ct₁Star ct₂Star ss₂Star)
        (fun w => (decHybridCiphertext.decode w).trad) req s))
      (fun (s : Option (List Bool)) (_ : Unit) => s)
      (fun req s _ => by
        simp only [StateT.run, Game.finderPhase2Oracle, c2priStatelessOracle, c2priBadQuery,
          c2priFinderStep, ProbComp.eval_pure]
        by_cases hbad : (req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
            !(isCanonicalHybridCT req.2 && kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq &&
              kem₂.ctSpace n (decHybridCiphertext.decode req.2).trad)) = true
        · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hbad
          rcases hbad with h1 | ((h2 | h3) | h4) <;>
            simp_all [ProbOracleComp.runWith_pure]
        · obtain ⟨hnotChal, hcan, hsp1, hsp2⟩ := hybrid_valid_of_not_bad hbad
          by_cases hpq : ((decHybridCiphertext.decode req.2).pq == ct₁Star) = true
          · simp only [hnotChal, Bool.not_false, hcan, hsp1, hsp2, hpq, Bool.and_self,
              Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            cases kem₂.decaps n sk₂ (decHybridCiphertext.decode req.2).trad with
            | none => simp [ProbOracleComp.runWith_pure]
            | some ss₂ =>
              simp only [Option.elim_some, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.pure_map,
                PMF.pure_bind]
              rfl
          · simp only [hnotChal, Bool.not_false, hcan, hsp1, hsp2, hpq, Bool.and_self,
              Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map])
      prog none ()
  simpa only [PMF.map_comp, Function.comp_def, StateT.run] using hsim

private theorem eval_c2priLazyPRF_eq_memoize (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) {n : ℕ}
    {k1 k2 e1 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (ct₂Star ss₂Star : List Bool) (prog : FunctionOracleComp Unit Bool) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen n
            k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star ss₂Star))
        prog).run ⟨none, []⟩)).map (fun r => r.2.found) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (fun q : BitString (inLen n) =>
            Cslib.memoize (fun _ => BitString.uniformList (outLen n)) (List.ofFn q)))
        (c2priFinderOracleProg kem₁ kem₂ kdf ctx inLen n
          k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star ss₂Star prog)).run []).map Prod.fst := by
  rw [c2priFinderOracleProg, OracleComp.interpret_map, StateT.run_map,
    ← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [PMF.monad_map_eq_map, PMF.map_comp]
  have hsim := congrArg (PMF.map fun r : Bool × C2PRILazyState => r.2.found) <|
    ProbOracleComp.runWith_run_interpret_map_state
      (c2priFinderStep kem₁ kem₂ kdf ctx inLen n k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star ss₂Star)
      (fun q : BitString (inLen n) =>
        Cslib.memoize (fun _ => BitString.uniformList (outLen n)) (List.ofFn q))
      (fun req st => ProbComp.eval (c2priLazyPRFHandler kem₁ kem₂ kdf ctx outLen n
        k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star ss₂Star req st))
      (fun found cache => (⟨found, cache⟩ : C2PRILazyState))
      (fun req found cache => by
        simp only [StateT.run, c2priLazyPRFHandler, c2priFinderStep]
        split_ifs with hbad hpq
        · simp only [ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]
        · obtain ⟨_, _, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
          cases hd2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode req.2).trad with
          | none => simp only [ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]
          | some ss₂ =>
            have hpk1 := hWF1.pk_length n k1 hk1
            have hqLen := query_length_of_ctxLenSpec hctxLen (hWF2.decaps_length _ _ _ _ hd2)
              (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length _ _ hsp2)
              hpk1 (hWF2.pk_length n k2 hk2)
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
              BitString.eval_sampleList, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, BitString.ofFn_ofList hqLen, PMF.map_bind,
              PMF.pure_map]
        · simp only [ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure])
      prog none []
  simpa only [PMF.map_comp, Function.comp_def, StateT.run] using hsim.symm

private theorem eval_prfIdealGame_hybridToLeftPRF2_eq_stateless
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) (b : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (prfIdealGame inLen outLen
        (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen b A) n) =
      (ProbComp.eval (kem₂.keyGen n)).bind fun k2 =>
      (ProbComp.eval (kem₂.encaps n k2.1)).bind fun e2 =>
      (ProbComp.eval (kem₁.keyGen n)).bind fun k1 =>
      (ProbComp.eval (hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩)).bind
        fun stA =>
      (ProbComp.eval (kem₁.encaps n k1.1)).bind fun e1 =>
      (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun table =>
      (PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
        let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
        let tbl := if b then Function.update table xStar y else table
        Game.runStatelessOracle
          (c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n
            k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 tbl)
          (A.phase2 n stA (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
            (List.ofFn y, encHybridCiphertext ⟨e1.2, e2.2⟩)))) PMF.pure := by
  simp only [prfIdealGame, hybridToLeftPRF2, hybridToLeftPRFBody, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind]
  pmf_hoist (ProbComp.eval (kem₂.keyGen n))
  peel_binds k2
  pmf_hoist (ProbComp.eval (kem₂.encaps n k2.1))
  peel_binds e2
  pmf_hoist (ProbComp.eval (kem₁.keyGen n))
  peel_binds k1
  pmf_hoist (ProbComp.eval (hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩))
  peel_binds stA
  pmf_hoist (ProbComp.eval (kem₁.encaps n k1.1))
  peel_binds e1
  have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
  let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, pmf_norm]
    peel_binds table y
    rw [ProbOracleComp.run_simulate,
      funext fun req => c2priStatelessOracle_eq_run (kdf := kdf) (outLen := outLen)
        hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2.2 table req,
      Game.runStatelessOracle_eq_run, PMF.bind_pure]
  | true =>
    simp only [↓reduceIte, ProbComp.eval_uniform, pmf_norm]
    rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => xStar) (fun _ _ => rfl)]
    peel_binds table y
    have hChal : randomFunctionOracle (inLen n) (Function.update table xStar y)
        (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩) = List.ofFn y := by
      simp only [randomFunctionOracle, hqLenStar, ↓reduceIte, xStar, Function.update_self]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      map_pure, pure_bind, hChal, List.take_of_length_le (List.length_ofFn.le),
      ProbOracleComp.run_simulate]
    rw [funext fun req => c2priStatelessOracle_eq_run (kdf := kdf) (outLen := outLen)
        hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2.2 (Function.update table xStar y) req,
      Game.runStatelessOracle_eq_run, PMF.bind_pure]

private theorem eval_c2priGame_hybridToSecondC2PRI_eq_eager
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (c2priGame kem₂ (hybridToSecondC2PRI kem₁ kem₂ kdf ctx outLen A) n) =
      (ProbComp.eval (kem₂.keyGen n)).bind fun k2 =>
      (ProbComp.eval (kem₂.encaps n k2.1)).bind fun e2 =>
      (ProbComp.eval (kem₁.keyGen n)).bind fun k1 =>
      (ProbComp.eval (hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩)).bind
        fun stA =>
      (ProbComp.eval (kem₁.encaps n k1.1)).bind fun e1 =>
      (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun table =>
      (PMF.uniformOfFintype (BitString (outLen n))).bind fun y =>
        (ProbComp.eval (((A.phase2 n stA (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
          (List.ofFn y, encHybridCiphertext ⟨e1.2, e2.2⟩)))).runState
          (Game.finderPhase2Oracle
            (c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n
              k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 table)
            (c2priBadQuery kem₁ kem₂ n k2.2 e1.2 e2.2 e2.1)
            (fun w => (decHybridCiphertext.decode w).trad))).run none)).bind fun out =>
          PMF.pure (isC2PRIWin (kem₂.toKEM n) k2.2 e2.2 e2.1 (out.2.getD [])) := by
  simp only [c2priGame, hybridToSecondC2PRI, c2priPhase2Run, BitString.eval_sampleList,
    BitString.uniformList, pmf_norm]
  peel_binds k2 e2 k1 stA e1
  rw [PMF.bind_comm (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n)))]
  peel_binds y
  let prog := A.phase2 n stA (encKEMChallenge
    (encHybridPublicKey ⟨k1.1, k2.1⟩, (List.ofFn y, encHybridCiphertext ⟨e1.2, e2.2⟩)))
  have hMemo := eval_c2priLazyPRF_eq_memoize (kdf := kdf) (outLen := outLen)
    hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2.2 e2.1 prog
  have hEager := RandomOracle.interpret_prob_eq_memoize_map
    ⟨List.ofFn, List.ofFn_injective⟩ (List.ofFn : BitString (outLen n) → List Bool)
    (fun _ : BitString (inLen n) => PMF.uniformOfFintype (BitString (outLen n)))
    (fun _ : List Bool => BitString.uniformList (outLen n)) (fun _ => rfl)
    (c2priFinderOracleProg kem₁ kem₂ kdf ctx inLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 e2.1 prog)
  rw [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] at hEager
  have hMap := congrArg (PMF.map fun f? : Option (List Bool) =>
    isC2PRIWin (kem₂.toKEM n) k2.2 e2.2 e2.1 (f?.getD [])) (hMemo.trans hEager.symm)
  simpa only [prog, Function.comp_def, eval_c2priFinderOracleProg_eager, PMF.map, PMF.bind_bind,
    PMF.pure_bind] using hMap

private theorem advantage_prfIdealGame_hybridToLeftPRF2_c2pri_le
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) (A : KEMCCA2Adversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prfIdealGame inLen outLen
          (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n))
        (ProbComp.eval (prfIdealGame inLen outLen
          (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n)) ≤
      Game.succProbability
        (ProbComp.eval (c2priGame kem₂
          (hybridToSecondC2PRI kem₁ kem₂ kdf ctx outLen A) n)) := by
  rw [eval_prfIdealGame_hybridToLeftPRF2_eq_stateless hWF1 hWF2 hctxLen true A n,
    eval_prfIdealGame_hybridToLeftPRF2_eq_stateless hWF1 hWF2 hctxLen false A n,
    eval_c2priGame_hybridToSecondC2PRI_eq_eager hWF1 hWF2 hctxLen A n]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun k2 hk2 =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun e2 he2 =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun k1 hk1 =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun stA _ =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun e1 he1 =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun table _ =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun y _ => ?_
  let o := c2priStatelessOracle kem₁ kem₂ kdf ctx inLen outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2
  let bad := c2priBadQuery kem₁ kem₂ n k2.2 e1.2 e2.2 e2.1
  let prog := A.phase2 n stA (encKEMChallenge
    (encHybridPublicKey ⟨k1.1, k2.1⟩, (List.ofFn y, encHybridCiphertext ⟨e1.2, e2.2⟩)))
  let win := isC2PRIWin (kem₂.toKEM n) k2.2 e2.2 e2.1
  have hStep := Game.runStatelessOracle_le_runFinderOracle
    (o (Function.update table (BitString.ofList (inLen n)
      (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)) y))
    (o table) bad (fun w => (decHybridCiphertext.decode w).trad) win
    (c2priStatelessOracle_agree hWF1 hWF2 hctxLen hk1 hk2 he1 he2 table y)
    (c2priBadQuery_implies_win n k2.2 e1.2 e2.2 e2.1) prog PMF.pure true
  have hMono : Game.runFinderOracle (o table) bad (fun w => (decHybridCiphertext.decode w).trad)
      prog none win true ≤
      ((ProbComp.eval ((prog.runState (Game.finderPhase2Oracle (o table) bad
        (fun w => (decHybridCiphertext.decode w).trad))).run none)).bind fun out =>
        PMF.pure (win (out.2.getD []))) true := by
    refine Probability.PMF.bind_apply_mono_on_support _ true fun out _ => ?_
    cases out.2 with
    | none => simp only [Option.elim_none, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | some _ => simp only [Option.elim_some, Option.getD_some, le_rfl]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _)
    (hStep.1.trans (add_le_add le_rfl hMono)) (hStep.2.trans (add_le_add le_rfl hMono))
  exact NNReal.coe_le_coe.mp (by
    simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hadv)

/-- **Concrete 5-term pre+post-challenge IND-CCA2 bound via computational `C2PRI`** for
`hybridWordKEM`: replaces `CombinerDistinct` with the explicit `C2PRI` collision-finding
reduction `hybridToSecondC2PRI` against `kem₂`. -/
theorem advantage_hybridWordKEM_cca2_le_left_c2pri
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (A : KEMCCA2Adversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCA2RealGame (hybridWordKEM kem₁ kem₂ kdf ctx) A n))
        (ProbComp.eval (kemCCA2IdealGame (hybridWordKEM kem₁ kem₂ kdf ctx) outLen A n)) ≤
      Game.advantage
          (ProbComp.eval (kemCCA2RealGame kem₁
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (kemCCA2IdealGame kem₁ id
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.succProbability
          (ProbComp.eval (c2priGame kem₂
            (hybridToSecondC2PRI kem₁ kem₂ kdf ctx outLen A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n)) +
      Game.advantage
          (ProbComp.eval (kemCCA2RealGame kem₁
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (kemCCA2IdealGame kem₁ id
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen false A) n)) := by
  let f := hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen
  let p := hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen
  have h0 := eval_kemCCA2RealGame_hybridToLeftKEMCCA2 kem₂ kdf ctx outLen hWF1 hCorr1 true A n
  have h7 := eval_kemCCA2RealGame_hybridToLeftKEMCCA2 kem₂ kdf ctx outLen hWF1 hCorr1 false A n
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h7
  have h12 := eval_kemCCA2IdealGame_hybridToLeftKEMCCA2_eq_prfReal hWF1 hWF2 hctxLen hkdfLen
    true A n
  have h65 := eval_kemCCA2IdealGame_hybridToLeftKEMCCA2_eq_prfReal hWF1 hWF2 hctxLen hkdfLen
    false A n
  have h34 := advantage_prfIdealGame_hybridToLeftPRF2_c2pri_le (kdf := kdf) (outLen := outLen)
    hWF1 hWF2 hctxLen A n
  rw [← h0, ← h7]
  game_trans [ProbComp.eval (kemCCA2IdealGame kem₁ id (f true A) n),
    ProbComp.eval (prfIdealGame inLen outLen (p true A) n),
    ProbComp.eval (prfIdealGame inLen outLen (p false A) n),
    ProbComp.eval (kemCCA2IdealGame kem₁ id (f false A) n)]
    using [le_rfl, by rw [h12], h34,
      by rw [h65, Game.advantage_comm], by rw [Game.advantage_comm]]

/-- **Asymptotic full pre+post-challenge IND-CCA2 security via computational `C2PRI`**
([ConnollyBarnesGrubbs2026], Section 6.2.1): `kem₁.INDCCA2 id`, exact (`δ = 0`) correctness
`kem₁.Correct`, `PseudorandomFunctionOver inLen outLen (kdfLeft kdf)`, and `kem₂.C2PRI` (with
no correctness assumption on `kem₂`) imply `(hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen` for
any fixed-width context `ctx`. -/
theorem hybridWordKEM_indCCA2_of_left_c2pri
    (hCCA₁ : kem₁.INDCCA2 id)
    (hPRF : PseudorandomFunctionOver inLen outLen (kdfLeft kdf))
    (hC2PRI₂ : kem₂.C2PRI)
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen := by
  have houtLen := hPRF.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  intro A hA
  have hB1 := hCCA₁ _ (isPPT_hybridToLeftKEMCCA2 hEff1 hEff2 hkdf hctx houtLen true hA)
  have hB2 := hCCA₁ _ (isPPT_hybridToLeftKEMCCA2 hEff1 hEff2 hkdf hctx houtLen false hA)
  have hD1 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF2 hEff1 hEff2 hkdf hctx houtLen true hA)
  have hD2 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF2 hEff1 hEff2 hkdf hctx houtLen false hA)
  have hC := hC2PRI₂ _ (isPPTOn_hybridToSecondC2PRI hEff1 hEff2 hkdf hctx houtLen hA)
  negligible using
    advantage_hybridWordKEM_cca2_le_left_c2pri hWF1 hWF2 hCorr1 hctxLen hPRF.length_eq A

/-- **Asymptotic full pre+post-challenge IND-CCA2 security (right/traditional-secure leg under
computational `C2PRI`)**: derived by component-swap symmetry from
`hybridWordKEM_indCCA2_of_left_c2pri` for any fixed-width context `ctx`, requiring exact (`δ = 0`)
correctness `kem₂.Correct` on `kem₂` and `kem₁.C2PRI` (with no correctness assumption on `kem₁`,
covering compressing implicit-rejection PQ KEMs such as ML-KEM on this leg). -/
theorem hybridWordKEM_indCCA2_of_right_c2pri
    (hCCA₂ : kem₂.INDCCA2 id)
    (hPRFRight : PseudorandomFunctionOver inLen outLen (kdfRight kdf))
    (hC2PRI₁ : kem₁.C2PRI)
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr2 : kem₂.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen := by
  have houtLen := hPRFRight.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  have hSwapSec := hybridWordKEM_indCCA2_of_left_c2pri (kem₁ := kem₂) (kem₂ := kem₁)
    (kdf := kdf ∘ swapKDFInput) (ctx := ctx ∘ swapContextInput)
    hCCA₂ hPRFRight hC2PRI₁ hEff2 hEff1 hWF2 hWF1 hCorr2
    (hkdf.comp (by realize_ppt [swapKDFInput]))
    (hctx.comp (by realize_ppt [swapContextInput]))
    (fun c hc2 hc1 hp2 hp1 => hctxLen (swapContextInput c) hc1 hc2 hp1 hp2)
  intro A hA
  refine (hSwapSec _ (isPPT_swapHybridCCA2Adversary houtLen hA)).congr fun n => ?_
  have hT := eval_kemCCA2Game_swapHybridCCA2Adversary (kdf := kdf) hWF1 hWF2 hctxLen
    hPRFRight.length_eq true A n
  have hF := eval_kemCCA2Game_swapHybridCCA2Adversary (kdf := kdf) hWF1 hWF2 hctxLen
    hPRFRight.length_eq false A n
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF
  exact congrArg₂ Game.advantage hT.symm hF.symm

end C2PRIHop

/-! ### Section 3: Headline CK and X-Wing Dual-Leg IND-CCA2 Theorems -/

/-- **Best-of-Both-Worlds Full Pre+Post-Challenge IND-CCA2 Security for CK**
([ConnollyBarnesGrubbs2026], Sections 5.6, 6.2.1, and PR `#130` Section 6.4.1):
`ckWordKEM kemPQ kemTrad kdf label` achieves `WordKEM.INDCCA2 outLen` whenever **either** `kemPQ`
is `WordKEM.INDCCA2`-secure with exact (`δ = 0`) correctness (`kemPQ.Correct`) and `kdfLeft kdf`
is a PRF (even if `kemTrad` is broken), **or** `kemTrad` is `WordKEM.INDCCA2`-secure with exact
(`δ = 0`) correctness (`kemTrad.Correct`), `kdfRight kdf` is a PRF, and `kemPQ` satisfies
computational `WordKEM.C2PRI` (omitting `kemPQ.Correct`, so compressing implicit-rejection KEMs
such as ML-KEM are covered on the traditional leg; `δ`-correctness on the PQ leg is tracked under
`#20918`). -/
theorem ckWordKEM_bestOfBothWorlds_indCCA2
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool} {label : ℕ → List Bool}
    {outLen : ℕ → ℕ}
    (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hlabel : ComputableInPolyTime label encUnary encBits)
    (hBest :
      (kemPQ.INDCCA2 id ∧ kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + (label n).length + n)
          outLen (kdfLeft kdf)) ∨
      (kemTrad.INDCCA2 id ∧ kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + (label n).length + n)
          outLen (kdfRight kdf) ∧
        kemPQ.C2PRI)) :
    (ckWordKEM kemPQ kemTrad kdf label).INDCCA2 outLen := by
  have hctx : ComputableInPolyTime (c2priWordContext label) encContextInput encBits := by
    realize_ppt [c2priWordContext]
  have hctxLen : ∀ c : ContextInput, c.ct₁.length = kemPQ.ctLen c.secParam →
      c.ct₂.length = kemTrad.ctLen c.secParam → c.pk₁.length = kemPQ.pkLen c.secParam →
      c.pk₂.length = kemTrad.pkLen c.secParam →
      (c2priWordContext label c).length + c.secParam =
        kemTrad.ctLen c.secParam + kemTrad.pkLen c.secParam +
          (label c.secParam).length + c.secParam :=
    fun c _ h2 _ h4 => by simp only [c2priWordContext, List.length_append, h2, h4]
  rcases hBest with ⟨hCCA, hCorr, hPRF⟩ | ⟨hCCA, hCorr, hPRF, hC2PRI⟩
  · exact hybridWordKEM_indCCA2_of_left hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_c2pri_pq label hWF2)
  · exact hybridWordKEM_indCCA2_of_right_c2pri hCCA hPRF hC2PRI hEff1 hEff2 hWF1 hWF2 hCorr
      hkdf hctx hctxLen

/-- **Best-of-Both-Worlds Full Pre+Post-Challenge IND-CCA2 Security for Two-KEM X-Wing under
Computational `C2PRI`** ([ConnollyBarnesGrubbs2026], Sections 5.6 and 6.2.1; supersedes the
post-challenge unconditional-binding stand-in tracked in `#18317`): direct specialization of
`ckWordKEM_bestOfBothWorlds_indCCA2` to the two-KEM CK specialization `xWingWordKEM` with 6-byte
label `xWingLabelBits` (requiring `kemTrad.INDCCA2 id` and exact `δ = 0` correctness on the secure
leg, as distinct from concrete Section 5.5 CG X-Wing over raw X25519 under ROM Gap-DH). -/
theorem xWingWordKEM_bestOfBothWorlds_indCCA2
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hBest :
      (kemPQ.INDCCA2 id ∧ kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + 48 + n) outLen (kdfLeft kdf)) ∨
      (kemTrad.INDCCA2 id ∧ kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + 48 + n) outLen (kdfRight kdf) ∧
        kemPQ.C2PRI)) :
    (xWingWordKEM kemPQ kemTrad kdf).INDCCA2 outLen := by
  have hBest' :
      (kemPQ.INDCCA2 id ∧ kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + xWingLabelBits.length + n)
          outLen (kdfLeft kdf)) ∨
      (kemTrad.INDCCA2 id ∧ kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + xWingLabelBits.length + n)
          outLen (kdfRight kdf) ∧
        kemPQ.C2PRI) := by
    simpa only [length_xWingLabelBits] using hBest
  have hEq : xWingWordKEM kemPQ kemTrad kdf =
      ckWordKEM kemPQ kemTrad kdf (fun _ => xWingLabelBits) := by
    unfold xWingWordKEM ckWordKEM
    rw [c2priWordContext_xWing]
  rw [hEq]
  exact ckWordKEM_bestOfBothWorlds_indCCA2 hEff1 hEff2 hWF1 hWF2 hkdf
    (ComputableInPolyTime.const xWingLabelBits) hBest'

end Cslib.Crypto.Protocols.KEM.HybridCombiner
