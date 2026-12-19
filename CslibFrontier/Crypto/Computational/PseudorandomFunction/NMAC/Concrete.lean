/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Sharpness Attacks for NMAC

Concrete boundary collapses, single-query concrete transfer, and necessity/sharpness separations
complementing `CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC` ([BonehShoup2023],
v0.6, Section 6.5.1.2, Theorem 6.7 and Equation (6.20), pp. 233–234):

1. **Sharp boundary collapses:** Three sharp boundary regimes avoid unnecessary cascade and birthday
   loss beyond `PRF.advantage_nmac_le`:
   * `PRF.advantage_nmac_zero_eq`: at `n = 0`, every valid output collapses to `[]`, giving exact
     `0` advantage for arbitrary adversaries.
   * `PRF.advantage_nmac_eq_outer_of_queryBounded_one` and
     `PRF.advantage_nmac_eq_outer_of_zero_blocks`: when `A` makes at most `1` query or when
     `ℓ n = 0 ∨ width n = 0`, no digest collision can occur and NMAC's advantage equals the outer
     PRF reduction's advantage.
2. **Single-query concrete transfer:**
   * `PRF.indistinguishableWithin_nmac_oneQuery`: zero-loss concrete transfer for `Q ≤ 1`
     (`(fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D)`, non-vacuously witnessed by
     `List.zipWith xor` at `εF = 0` via `PRF.advantage_prf_zipWithXor_oneQuery_eq_zero`). For
     computational security at `q ≥ 2`, see `Cslib.Crypto.PRF.advantage_nmac_le` and its uniform
     wrapper certificates (`PRF.isOraclePPT_hashThenPRFWordReduction`,
     `PRF.isQueryBounded_hashThenPRFWordReduction`, `UHF.isOraclePPT_cascadeMultiQueryReduction`,
     and `UHF.isQueryBounded_cascadeMultiQueryReduction`) in
     `CslibFrontier/Crypto/Computational/PseudorandomFunction/NMAC.lean`.
3. **Necessity, linearity, and universal `O(2 ^ n)`-query pigeonhole separations:**
   * `PRF.widthGuardedFamily` + `PRF.nmacLengthDistinguisher`: preserves
     `PseudorandomFunctionOver width outLen` for any secure base PRF `F`, yet achieves `1`-query
     `IsOraclePPT` advantage `= 1` whenever `width n < n`, proving necessity of `n ≤ width n`.
   * `List.zipWith xor` + `PRF.nmacXorDistinguisher`: achieves exact `0` NMAC advantage at
     `Q ≤ 1` query while breaking with `IsOraclePPT` `2`-query advantage `1 - 2 ^ (-n)` at
     `Q = 2`.
   * `PRF.nmacCascadeCollisionDistinguisher`: makes `3 * (2 ^ n + 1)` valid distinct queries for
     `1 ≤ n ≤ width n` and `3 ≤ ℓ n`, achieving advantage at least `1 - 2 ^ (-n)` against every
     deterministic fixed length-preserving base realization `F` (note that
     `PRF.not_indistinguishableWithin_nmac_universal` quantifies `F` outside
     `Game.IndistinguishableWithin`, giving an `O(2 ^ n)`-query pigeonhole chaining-state
     collision floor rather than a `Θ(2 ^ (n / 2))` birthday bound, whereas an unbounded
     `F`-dependent key-enumeration distinguisher already succeeds in `3` queries for
     `1 - 2 ^ (-n)`).

## Main definitions

* `Cslib.Crypto.PRF.widthGuardedFamily`: width-checking wrapper returning `[]` outside
  `width key.length`.
* `Cslib.Crypto.PRF.nmacLengthDistinguisher`: `1`-query distinguisher witnessing necessity of
  `n ≤ width n`.
* `Cslib.Crypto.PRF.nmacXorDistinguisher`: `2`-query XOR-shift distinguisher against
  `List.zipWith xor`.
* `Cslib.Crypto.PRF.nmacCascadeCollisionDistinguisher`: `3 * (2 ^ n + 1)`-query chaining-state
  collision distinguisher.

## Main results

* `Cslib.Crypto.PRF.advantage_nmac_zero_eq`,
  `Cslib.Crypto.PRF.advantage_nmac_eq_outer_of_queryBounded_one`,
  `Cslib.Crypto.PRF.advantage_nmac_eq_outer_of_zero_blocks`: exact boundary collapses at `n = 0`,
  `Q ≤ 1`, and `ℓ n = 0 ∨ width n = 0`.
* `Cslib.Crypto.PRF.indistinguishableWithin_nmac_oneQuery`: zero-loss `1`-query concrete transfer.
* `Cslib.Crypto.PRF.pseudorandomFunctionOver_widthGuardedFamily`,
  `Cslib.Crypto.PRF.isQueryBounded_nmacLengthDistinguisher`,
  `Cslib.Crypto.PRF.isOraclePPT_nmacLengthDistinguisher`,
  `Cslib.Crypto.PRF.advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one`,
  `Cslib.Crypto.PRF.not_indistinguishableWithin_nmac_of_width_lt`: necessity of `n ≤ width n`.
* `Cslib.Crypto.PRF.advantage_nmac_zipWithXor_oneQuery_eq_zero`,
  `Cslib.Crypto.PRF.isQueryBounded_nmacXorDistinguisher`,
  `Cslib.Crypto.PRF.isOraclePPT_nmacXorDistinguisher`,
  `Cslib.Crypto.PRF.advantage_nmac_zipWithXor_twoQuery_eq`: sharp `Q ≤ 1` vs `Q = 2` separation.
* `Cslib.Crypto.PRF.isQueryBounded_nmacCascadeCollisionDistinguisher`,
  `Cslib.Crypto.PRF.advantage_nmac_cascadeCollision_ge`,
  `Cslib.Crypto.PRF.not_indistinguishableWithin_nmac_universal`: universal `O(2 ^ n)`-query
  pigeonhole chaining-state collision floor across arbitrary `{Within}`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 6.5.1.2 (Figure 6.5b, Theorem 6.7, and Equation (6.20),
  pp. 233–234).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace PRF

/-! ### 1. Sharp Boundary Collapses -/

section ConcreteBounds

private theorem eval_hashThenPRFWordIdealRun_zero_map_fst (valid : ℕ → List Bool → Bool)
    (A : OracleDistinguisher) :
    (ProbComp.eval (hashThenPRFWordIdealRun id valid A (0, []))).map Prod.fst =
      ProbComp.eval ((A 0 []).run fun _ => pure []) := by
  let valid0 := valid 0
  let oracle : Unit × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
    fun req s => ProbComp.eval (cachedRandomFunctionOracle valid0 0 req.2 s)
  let oracle' : Unit × List Bool → StateT Unit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
  have hstep : ∀ (q : Unit × List Bool) (s : List (List Bool × List Bool)),
      (∀ e ∈ s, e.2 = []) →
      ∀ a s', (a, s') ∈ (oracle q s).support → a = [] ∧ ∀ e ∈ s', e.2 = [] := by
    intro q s hs a s' hp
    by_cases hv : valid0 q.2 = true
    · simp only [oracle, cachedRandomFunctionOracle, cachedSamplerOracle, hv, ↓reduceIte,
        ProbComp.eval_memoize, RandomOracle.mem_support_memoize_iff] at hp
      rcases hp with ⟨hlook, rfl⟩ | ⟨_, hSample, rfl⟩
      · rcases List.lookup_eq_some_iff.mp hlook with ⟨as, bs, rfl, _⟩
        exact ⟨hs (q.2, a) (by simp), hs⟩
      · have ha : a = [] := by
          simpa only [BitString.eval_sampleList, BitString.uniformList_zero,
            PMF.mem_support_pure_iff] using hSample
        exact ⟨ha, fun e he => (List.mem_cons.mp he).elim (· ▸ ha) (hs e)⟩
    · simp only [oracle, cachedRandomFunctionOracle, cachedSamplerOracle, hv,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.ext_iff] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨rfl, hs⟩
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant oracle oracle'
    (fun _ => PMF.pure ()) (fun s => ∀ e ∈ s, e.2 = [])
    (fun q s hs a s' hp => (hstep q s hs a s' hp).2)
    (fun q s hs => by
      simp only [PMF.pure_map, PMF.pure_bind, oracle']
      exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun p hp => by
        obtain ⟨ha, _⟩ := hstep q s hs p.1 p.2 hp
        simp [ha])
    (A 0 []) [] (fun _ h => by contradiction)
  rw [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState]
  change (ProbOracleComp.runWith oracle (A 0 []) []).map Prod.fst = _
  rw [hsim, PMF.pure_bind,
    ProbOracleComp.runWith_pure_state (fun _ => ([] : List Bool)) (A 0 []) (),
    PMF.map_comp, ProbOracleComp.eval_run_eq_evalWith]
  simp [Function.comp_def, Probability.PMF.map_id']

/-- **Exact zero-level collapse (`n = 0`):** at security parameter `0`, NMAC's real and ideal
games both answer every valid query with `[]`, giving exact `0` advantage for every base length
property `hLen` and arbitrary adversary `A`. -/
theorem advantage_nmac_zero_eq {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A 0))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (0, []))).map Prod.fst) =
      0 := by
  intro valid
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A 0) =
        ProbComp.eval ((A 0 []).run fun _ => pure []) := by
    simp only [hashThenPRFWordRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun hashKey hh => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun prfKey hf => ?_).trans (PMF.bind_const _ _)
    have hhk : hashKey.length = 0 := BitString.length_of_mem_support_uniformList hh
    have hfk : prfKey.length = 0 := BitString.length_of_mem_support_uniformList hf
    apply congrArg (fun oracle => ProbComp.eval ((A 0 []).run oracle))
    funext req
    by_cases hv : valid 0 req.2 = true
    · have hdl : (nmacDigest width F 0 hashKey req.2).length = width prfKey.length := by
        simpa only [hfk] using length_nmacDigest hLen (by simp [hhk]) req.2
      have hfl : (F prfKey (nmacDigest width F 0 hashKey req.2)).length = 0 := by
        simpa only [hfk] using hLen prfKey _ hdl
      simp only [hv, ite_true, hashThenPRF, List.length_eq_zero_iff.mp hfl]
    · simp only [hv, Bool.false_eq_true, ite_false]
  rw [hreal, eval_hashThenPRFWordIdealRun_zero_map_fst, Game.advantage_self]

private theorem advantage_nmac_eq_outer_of_multiQuery_pure_false {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) (n : ℕ) (hFits : n ≤ width n)
    (hZero :
      UHF.multiQueryGame (fun k => pure k) (fun k _ => boundedBlockWordValid width ℓ k)
        (hashThenPRFWordHash id width (nmacDigest width F))
        (fun p => hashThenPRFWordIdealQueries id (boundedBlockWordValid width ℓ) A (p.1, [])) n =
          PMF.pure false) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) =
      Game.advantage (ProbComp.eval (prfRealGame width F outer n))
        (ProbComp.eval (prfIdealGame width id outer n)) := by
  intro valid outer
  have hDigestWidth (key msg : List Bool) (hk : key.length = n) :
      (nmacDigest width F n key msg).length = width n :=
    length_nmacDigest hLen (hk.trans_le hFits) msg
  have hReal := eval_prfRealGame_hashThenPRFWordReduction (keyLen := id) (outLen := id) valid
    (nmacDigest width F) F n (fun key msg hk _ => hDigestWidth key msg hk)
    (fun key hashKey msg hk hh _ => hk ▸ (hLen key _ (hk.symm ▸ hDigestWidth hashKey msg hh)).le) A
  have hIdealAdv := advantage_prfIdealGame_hashThenPRFWordReduction_le (keyLen := id)
    (inLen := width) (outLen := id) valid (nmacDigest width F) n
    (fun key msg hk _ => hDigestWidth key msg hk) A
  rw [hZero] at hIdealAdv
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte] at hIdealAdv
  have hIdealEq :
      ProbComp.eval (prfIdealGame width id outer n) =
        (ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst :=
    Game.advantage_eq_zero_iff.mp (le_antisymm
      (ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_zero] using hIdealAdv)) bot_le)
  rw [← hReal, hIdealEq]

/-- **Single-query boundary collapse (`Q ≤ 1`):** any `1`-query adversary observes at most one
valid query in `hashThenPRFWordIdealQueries`, so no digest collision can occur and NMAC's advantage
equals the outer PRF reduction's advantage without any inner cascade or birthday loss. -/
theorem advantage_nmac_eq_outer_of_queryBounded_one {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) (n : ℕ) (hQ : (A n []).IsQueryBounded 1) (hFits : n ≤ width n) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) =
      Game.advantage (ProbComp.eval (prfRealGame width F outer n))
        (ProbComp.eval (prfIdealGame width id outer n)) := by
  intro valid outer
  refine advantage_nmac_eq_outer_of_multiQuery_pure_false hLen A n hFits ?_
  simp only [UHF.multiQueryGame, Game.withSetup, ProbComp.eval_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ms hms =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun key _ => ?_
  have hlen := length_le_of_mem_support_hashThenPRFWordIdealQueries hQ hms
  exact congrArg PMF.pure (decide_eq_false fun ⟨u, hu, v, hv, hne, _⟩ => by
    cases ms with
    | nil => simp at hu
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at hu hv
        exact hne (hu.trans hv.symm)
      | cons _ _ => simp at hlen)

/-- **Trivial-domain boundary collapse (`ℓ n = 0 ∨ width n = 0`):** when only the empty word `[]`
is valid under `boundedBlockWordValid width ℓ n`, no collision pair exists regardless of query
count and NMAC's advantage equals the outer PRF reduction's advantage. -/
theorem advantage_nmac_eq_outer_of_zero_blocks {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) (n : ℕ) (hZ : ℓ n = 0 ∨ width n = 0) (hFits : n ≤ width n) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) =
      Game.advantage (ProbComp.eval (prfRealGame width F outer n))
        (ProbComp.eval (prfIdealGame width id outer n)) := by
  intro valid outer
  refine advantage_nmac_eq_outer_of_multiQuery_pure_false hLen A n hFits ?_
  refine UHF.multiQueryGame_eq_pure_false_of_subsingleton_valid (fun k => pure k)
    (fun k _ => valid k) (hashThenPRFWordHash id width (nmacDigest width F))
    (fun p => hashThenPRFWordIdealQueries id valid A (p.1, [])) n ?_
  intro _ _ u v hu hv
  have hu' := boundedBlockWordValid_spec.mp hu
  have hv' := boundedBlockWordValid_spec.mp hv
  rcases hZ with hℓ0 | hw0
  · rw [hℓ0, Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hu' hv'
    exact hu'.2.trans hv'.2.symm
  · rw [hw0, Nat.zero_dvd, List.length_eq_zero_iff] at hu' hv'
    exact hu'.1.trans hv'.1.symm

end ConcreteBounds

/-! ### 2. Single-Query Concrete Transfer -/

section ConcreteReductions

/-- **Single-query concrete NMAC transfer (`Q ≤ 1`):** any `1`-query base-PRF bound under
`(fun n q B => q ≤ 1 ∧ Game.WithinQueries n q B, εF)` transfers with zero cascade/birthday loss
to NMAC (non-vacuously witnessed by `List.zipWith xor` at `εF = 0` via
`PRF.advantage_prf_zipWithXor_oneQuery_eq_zero`).

Because `prfRealGame` uses `n`-bit keys and `n`-bit outputs, every `F` with `1 ≤ n ≤ width n` admits
an unbounded `2`-query `Game.WithinQueries` key-enumeration distinguisher with `εF ≥ 1 - 2 ^ (-n)`;
computational reductions for general polynomial `Q` use `PRF.advantage_nmac_le` directly. -/
theorem indistinguishableWithin_nmac_oneQuery {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {εF : ℕ → ℕ → ℝ≥0}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hFits : ∀ n, n ≤ width n)
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame width F B n))
      (fun B n => ProbComp.eval (prfIdealGame width id B n))
      (fun n q B => q ≤ 1 ∧ Game.WithinQueries n q B) εF) :
    let valid := boundedBlockWordValid width ℓ
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst)
      (fun n q A => q ≤ 1 ∧ Game.WithinQueries n q A) εF := by
  intro valid n q A ⟨hq1, hq⟩
  rw [advantage_nmac_eq_outer_of_queryBounded_one hLen A n (hq.mono hq1) (hFits n)]
  exact hF n q _ ⟨hq1, isQueryBounded_hashThenPRFWordReduction id id valid (nmacDigest width F) hq⟩

end ConcreteReductions

/-! ### 3. Necessity, Linearity, and Universal Chaining-State Separations -/

section Separations

/-! #### 3a. Necessity of `n ≤ width n` against `1`-query `IsOraclePPT` adversaries -/

/-- Guard a base PRF family `F` to return `[]` whenever its input does not have length
`width key.length`. This preserves `PseudorandomFunctionOver width outLen` and length preservation
on valid blocks, while exposing the invalid-length `[]` fallback on `nmacDigest` whenever
`width n < n`. -/
@[expose] def widthGuardedFamily (width : ℕ → ℕ)
    (F : List Bool → List Bool → List Bool) (key block : List Bool) : List Bool :=
  prfOracle F (width key.length) key block

private theorem length_widthGuardedFamily {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    (hLen : ∀ key block, block.length = width key.length →
      (F key block).length = outLen key.length) :
    ∀ key block, block.length = width key.length →
      (widthGuardedFamily width F key block).length = outLen key.length := by
  intro key block hb
  simpa only [widthGuardedFamily, prfOracle, hb, ↓reduceIte] using hLen key block hb

/-- `widthGuardedFamily width F` preserves `PseudorandomFunctionOver width outLen` security of
any secure base PRF `F` when `width` is computable in unary polynomial time. -/
theorem pseudorandomFunctionOver_widthGuardedFamily {width outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hF : PseudorandomFunctionOver width outLen F) :
    PseudorandomFunctionOver width outLen (widthGuardedFamily width F) := by
  refine ⟨?_, length_widthGuardedFamily hF.length_eq, fun A hA => ?_⟩
  · have hFpoly := hF.polyTime
    have _ := hWidth
    realize_ppt [widthGuardedFamily]
  · have hEq (n : ℕ) :
        ProbComp.eval (prfRealGame width (widthGuardedFamily width F) A n) =
          ProbComp.eval (prfRealGame width F A n) := by
      simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
      have hk := BitString.length_of_mem_support_uniformList hkey
      congr 2; funext req
      by_cases hq : req.2.length = width n <;> simp [widthGuardedFamily, prfOracle, hq, hk]
    exact negligible_of_le (hF.secure A hA) fun n => by
      dsimp only
      rw [hEq n]

/-- `1`-query uniform strict oracle-PPT distinguisher querying `[]` and checking whether the reply
is shorter than `n`. -/
def nmacLengthDistinguisher : OracleDistinguisher := fun n _ => do
  let reply ← List.take n <$> ProbOracleComp.query ((), [])
  return decide (reply.length < n)

/-- `nmacLengthDistinguisher` makes at most `1` external query. -/
theorem isQueryBounded_nmacLengthDistinguisher (n : ℕ) :
    (nmacLengthDistinguisher n []).IsQueryBounded 1 := by
  unfold nmacLengthDistinguisher
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- `nmacLengthDistinguisher` is uniform strict oracle PPT. -/
theorem isOraclePPT_nmacLengthDistinguisher : IsOraclePPT encBool nmacLengthDistinguisher := by
  unfold nmacLengthDistinguisher
  realize_ppt

/-- Whenever `width n < n` (even if `F` is a secure `PseudorandomFunctionOver width outLen`), NMAC
over `widthGuardedFamily width F` feeds an `n`-bit digest (`≠ width n`) to the outer call, causing
`nmacLengthDistinguisher` to achieve **exact advantage `1`** in `1` query for every `ℓ`. -/
theorem advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {n : ℕ} (hlt : width n < n) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F)
          nmacLengthDistinguisher n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid nmacLengthDistinguisher (n, []))).map
          Prod.fst) =
      1 := by
  intro valid
  have hv0 : valid n [] = true := by simp [valid, boundedBlockWordValid]
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F)
          nmacLengthDistinguisher n) =
        PMF.pure true := by
    simp only [hashThenPRFWordRealGame, nmacLengthDistinguisher, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, hv0, ite_true,
      ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hashKey hhk =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun prfKey hfk => ?_
    have hh := BitString.length_of_mem_support_uniformList hhk
    have hf := BitString.length_of_mem_support_uniformList hfk
    have hdl : (nmacDigest width (widthGuardedFamily width F) n hashKey []).length = n := by
      simp only [nmacDigest, id_eq, cascadeFamily_nil, List.length_append, List.length_replicate,
        hh, Nat.sub_eq_zero_of_le hlt.le, Nat.add_zero]
    have hne : (nmacDigest width (widthGuardedFamily width F) n hashKey []).length ≠
        width prfKey.length := by
      rw [hdl, hf]
      omega
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    simp [hashThenPRF, widthGuardedFamily, prfOracle, hne, h0]
  have hideal :
      (ProbComp.eval (hashThenPRFWordIdealRun id valid nmacLengthDistinguisher (n, []))).map
          Prod.fst =
        PMF.pure false := by
    simp only [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState,
      nmacLengthDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
      cachedRandomFunctionOracle, eval_cachedSamplerOracle, BitString.eval_sampleList,
      cachedDistOracle, hv0, ↓reduceIte, memoize, List.lookup_nil, pmf_norm, Prod.map_apply]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun reply hrep => ?_
    have hr : reply.length = n := BitString.length_of_mem_support_uniformList hrep
    simp [List.take_of_length_le hr.le, hr]
  rw [hreal, hideal]
  exact Game.advantage_pure_of_ne (by decide : true ≠ false)

/-- **Concrete refutation of NMAC when `width n < n`:** even starting from any
secure base PRF `F`, `widthGuardedFamily width F` remains secure while breaking NMAC with advantage
`1` over any arbitrary resource predicate `Within` containing `nmacLengthDistinguisher` whenever
`width n < n` and `ε n r < 1`. -/
theorem not_indistinguishableWithin_nmac_of_width_lt {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hlt : width n < n) (hw : Within n r nmacLengthDistinguisher) (hε : ε n r < 1) :
    let valid := boundedBlockWordValid width ℓ
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (hashThenPRFWordRealGame id valid
        (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F) A m))
      (fun A m => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (m, []))).map Prod.fst)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r nmacLengthDistinguisher hw
    (hε.trans_eq (advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one hlt).symm)

private theorem zeroWord_ne_oneZeroWord (w : ℕ) :
    List.replicate w false ≠ true :: List.replicate (w - 1) false := by
  cases w <;> simp [List.replicate_succ]

/-! #### 3b. Sharp `Q ≤ 1` vs `Q = 2` transition on `List.zipWith xor` -/

/-- **Sharp `1`-query zero-advantage security of NMAC over `List.zipWith xor`:** whenever
`n ≤ width n`, NMAC instantiated with pointwise bitwise key-XOR `List.zipWith xor` has exact `0`
distinguishing advantage against every `1`-query adversary. -/
theorem advantage_nmac_zipWithXor_oneQuery_eq_zero {width ℓ : ℕ → ℕ} {n : ℕ}
    (hFits : n ≤ width n) {A : OracleDistinguisher} (hQ : (A n []).IsQueryBounded 1) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (List.zipWith xor)) (List.zipWith xor) A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) =
      0 := by
  intro valid
  let F' (key block : List Bool) : List Bool :=
    if key.length = n then List.zipWith xor key block else List.replicate key.length false
  have hLen' :
      ∀ key block, block.length = width key.length → (F' key block).length = key.length := by
    intro key block hb
    by_cases hk : key.length = n
    · simp only [F', hk, ↓reduceIte, List.length_zipWith]
      rw [hb, hk]
      exact min_eq_left hFits
    · simp [F', hk]
  have hcas : ∀ (key msg : List Bool), key.length = n →
      cascadeFamily width F' key msg = cascadeFamily width (List.zipWith xor) key msg := by
    intro key msg hk
    rw [cascadeFamily, cascadeFamily, hk]
    dsimp only
    have hfold : ∀ (bs : List (List Bool)) (acc : List Bool),
        (∀ b ∈ bs, b.length = width n) → acc.length = n →
        bs.foldl F' acc = bs.foldl (List.zipWith xor) acc := by
      intro bs
      induction bs with
      | nil => intro acc _ _; rfl
      | cons b bs ih =>
        intro acc hbw ha
        simp only [List.foldl_cons, F', ha, ↓reduceIte]
        refine ih _ (fun c hc => hbw c (List.mem_cons_of_mem _ hc)) ?_
        rw [List.length_zipWith, ha, hbw _ List.mem_cons_self, min_eq_left hFits]
    exact hfold _ key (fun _ hb => BitString.length_of_mem_listRows hb) hk
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (List.zipWith xor)) (List.zipWith xor) A n) =
        ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F') F' A n) := by
    simp only [hashThenPRFWordRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun hk hhk =>
      PMF.bind_congr_on_support _ _ _ fun fk hfk => ?_
    have hh : hk.length = n := BitString.length_of_mem_support_uniformList hhk
    have hf : fk.length = n := BitString.length_of_mem_support_uniformList hfk
    congr 2
    funext req
    by_cases hv : valid n req.2 = true
    · simp only [hv, ite_true, hashThenPRF, nmacDigest, hcas hk req.2 hh, F', hf]
    · simp only [hv, Bool.false_eq_true, ite_false]
  rw [hreal, advantage_nmac_eq_outer_of_queryBounded_one hLen' A n hQ hFits]
  let outer := hashThenPRFWordReduction id id valid (nmacDigest width F') A
  have hOuterEq :
      ProbComp.eval (prfRealGame width F' outer n) =
        ProbComp.eval (prfRealGame width (List.zipWith xor) outer n) := by
    simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun fk hfk => ?_
    have hf : fk.length = n := BitString.length_of_mem_support_uniformList hfk
    congr 2
    funext req
    by_cases hq : req.2.length = width n
    · simp [prfOracle, F', hq, hf]
    · simp [prfOracle, F', hq]
  rw [hOuterEq]
  exact advantage_prf_zipWithXor_oneQuery_eq_zero width hFits
    (isQueryBounded_hashThenPRFWordReduction id id valid (nmacDigest width F') hQ)

/-- `2`-query uniform strict oracle-PPT distinguisher testing linear XOR shift `1 ‖ 0^(n-1)`
between single-block messages `0^(width n)` and `(1 ‖ 0^(width n - 1))`. -/
def nmacXorDistinguisher (width : ℕ → ℕ) : OracleDistinguisher :=
  twoQueryRelationDistinguisher id
    (fun n => List.replicate (width n) false)
    (fun n => true :: List.replicate (width n - 1) false)
    (fun n y => List.zipWith xor y (true :: List.replicate (n - 1) false))

/-- `nmacXorDistinguisher` makes at most `2` oracle queries. -/
theorem isQueryBounded_nmacXorDistinguisher (width : ℕ → ℕ) (n : ℕ) :
    (nmacXorDistinguisher width n []).IsQueryBounded 2 :=
  isQueryBounded_twoQueryRelationDistinguisher _ _ _ _ n []

/-- `nmacXorDistinguisher width` is uniform strict oracle PPT when `width` is computable in unary
polynomial time. -/
theorem isOraclePPT_nmacXorDistinguisher {width : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT encBool (nmacXorDistinguisher width) := by
  have _ := hWidth
  exact isOraclePPT_twoQueryRelationDistinguisher .id' (by realize_ppt) (by realize_ppt)
    (by realize_ppt)

private theorem hashThenPRF_zipWithXor_oneBlock {width : ℕ → ℕ} {n : ℕ}
    (hwPos : 0 < width n) {hk fk m : List Bool}
    (hh : hk.length = n) (hf : fk.length = n) (hm : m.length = width n) :
    List.take n (hashThenPRF (nmacDigest width (List.zipWith xor) n)
        (List.zipWith xor) (hk, fk) m) =
      List.zipWith xor fk ((List.zipWith xor hk m).take n) := by
  have hcas : cascadeFamily width (List.zipWith xor) hk m = List.zipWith xor hk m :=
    cascadeFamily_oneBlock (hh.symm ▸ hwPos) (hh.symm ▸ hm)
  rw [hashThenPRF, List.take_zipWith, List.take_of_length_le hf.le, nmacDigest, hcas]
  by_cases hFits : n ≤ width n
  · rw [List.take_append_of_le_length (by simp [hh, hm, hFits])]
  · simp [show width n - hk.length = 0 by omega]

/-- Exact `2`-query `IsOraclePPT` break of NMAC with `List.zipWith xor`: whenever
`1 ≤ n → 0 < width n` and `1 ≤ ℓ n`, `nmacXorDistinguisher` achieves advantage `1 - 2 ^ (-n)`
(including the degenerate `0 = 1 - 1` boundary at `n = 0`, contrasting with exact `0` advantage
at `1` query). -/
theorem advantage_nmac_zipWithXor_twoQuery_eq {width ℓ : ℕ → ℕ} {n : ℕ}
    (hwPos : 1 ≤ n → 0 < width n) (hℓ : 1 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (List.zipWith xor)) (List.zipWith xor) (nmacXorDistinguisher width) n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacXorDistinguisher width) (n, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  intro valid
  by_cases hn : 1 ≤ n
  · have hw : 0 < width n := hwPos hn
    let m₀ := List.replicate (width n) false
    let m₁ := true :: List.replicate (width n - 1) false
    let delta := true :: List.replicate (n - 1) false
    have hm0len : m₀.length = width n := List.length_replicate
    have hm1len : m₁.length = width n := by simp [m₁, Nat.sub_add_cancel hw]
    have hdelta : delta.length = n := by simp [delta, Nat.sub_add_cancel hn]
    have hv0 : valid n m₀ = true := by
      simp [valid, boundedBlockWordValid_spec, hm0len, Nat.le_mul_of_pos_left _ hℓ]
    have hv1 : valid n m₁ = true := by
      simp [valid, boundedBlockWordValid_spec, hm1len, Nat.le_mul_of_pos_left _ hℓ]
    have hreal :
        ProbComp.eval (hashThenPRFWordRealGame id valid
            (nmacDigest width (List.zipWith xor)) (List.zipWith xor)
            (nmacXorDistinguisher width) n) =
          PMF.pure true := by
      simp only [hashThenPRFWordRealGame, nmacXorDistinguisher, twoQueryRelationDistinguisher,
        id_eq, ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.run_bind,
        ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
        pure_bind, ProbComp.eval_pure]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk hhk =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun fk hfk => ?_
      have hh : hk.length = n := BitString.length_of_mem_support_uniformList hhk
      have hf : fk.length = n := BitString.length_of_mem_support_uniformList hfk
      have heq_list :
          List.take n (hashThenPRF (nmacDigest width (List.zipWith xor) n) (List.zipWith xor)
              (hk, fk) m₁) =
            List.zipWith xor (List.take n (hashThenPRF (nmacDigest width (List.zipWith xor) n)
              (List.zipWith xor) (hk, fk) m₀)) delta := by
        rw [hashThenPRF_zipWithXor_oneBlock hw hh hf hm0len,
          hashThenPRF_zipWithXor_oneBlock hw hh hf hm1len]
        refine List.ext_getElem (by simp [hf, hh, hm0len, hm1len, hdelta]) fun i hi _ => ?_
        rcases i with _ | j <;> simp [m₀, m₁, delta]
      simp [m₀, m₁, delta, hv0, hv1, heq_list]
    have hideal_succ :
        Game.succProbability ((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacXorDistinguisher width) (n, []))).map Prod.fst) = ((2 : ℝ≥0) ^ n)⁻¹ := by
      rw [eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn,
        Game.succProbability_eq_iff_apply_true_eq, nmacXorDistinguisher,
        eval_ideal_twoQueryRelation_true_eq hv0 hv1 (zeroWord_ne_oneZeroWord (width n))
          fun y hy => by simp [hy]; omega]
      push_cast
      rfl
    rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal_succ]
  · have hn0 : n = 0 := by omega
    subst hn0
    have hreal :
        ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width (List.zipWith xor))
            (List.zipWith xor) (nmacXorDistinguisher width) 0) = PMF.pure true := by
      simp [hashThenPRFWordRealGame, nmacXorDistinguisher, twoQueryRelationDistinguisher,
        PMF.bind_const]
    have hideal :
        (ProbComp.eval (hashThenPRFWordIdealRun id valid (nmacXorDistinguisher width) (0, []))).map
            Prod.fst = PMF.pure true := by
      rw [eval_hashThenPRFWordIdealRun_zero_map_fst]
      simp [nmacXorDistinguisher, twoQueryRelationDistinguisher]
    rw [hreal, hideal, Game.advantage_self]
    simp

/-! #### 3c. Universal `O(2 ^ n)`-query chaining-state collision attack (for every `F`) -/

private def nmacCascadeProbeSuffix (w : ℕ) : Fin 3 → List Bool
  | 0 => []
  | 1 => List.replicate w false
  | 2 => true :: List.replicate (w - 1) false

private def nmacCascadeProbeWord (width : ℕ → ℕ) (n : ℕ) (k : Fin (2 ^ n + 1) × Fin 3) :
    List Bool :=
  BitString.lowBits (2 * width n) k.1.val ++ nmacCascadeProbeSuffix (width n) k.2

private def nmacCascadeProbeRow (n : ℕ) (i : Fin (2 ^ n + 1)) :
    ProbOracleComp (fun _ : Fin (2 ^ n + 1) × Fin 3 => List Bool)
      (List Bool × List Bool × List Bool) := do
  let y ← List.take n <$> ProbOracleComp.query (i, 0)
  let y0 ← List.take n <$> ProbOracleComp.query (i, 1)
  let y1 ← List.take n <$> ProbOracleComp.query (i, 2)
  return (y, y0, y1)

private def nmacCascadeProbeProgram (n : ℕ) :
    ProbOracleComp (fun _ : Fin (2 ^ n + 1) × Fin 3 => List Bool) Bool := do
  let triples ← (List.finRange (2 ^ n + 1)).mapM (nmacCascadeProbeRow n)
  return !decide triples.Nodup

/-- Explicit `3 * (2 ^ n + 1)`-query distinguisher checking whether any two of `2 ^ n + 1`
distinct `2`-block prefixes share identical replies on `(m, m ++ 0^w, m ++ (1‖0^(w-1)))`. -/
def nmacCascadeCollisionDistinguisher (width : ℕ → ℕ) : OracleDistinguisher :=
  fun n _ =>
    ProbOracleComp.simulate (fun k => ProbOracleComp.query ((), nmacCascadeProbeWord width n k))
      (nmacCascadeProbeProgram n)

/-- `nmacCascadeCollisionDistinguisher` makes at most `3 * (2 ^ n + 1)` oracle queries. -/
theorem isQueryBounded_nmacCascadeCollisionDistinguisher (width : ℕ → ℕ) (n : ℕ) :
    (nmacCascadeCollisionDistinguisher width n []).IsQueryBounded (3 * (2 ^ n + 1)) := by
  unfold nmacCascadeCollisionDistinguisher nmacCascadeProbeProgram
  refine ProbOracleComp.IsQueryBounded.simulate (fun _ => ProbOracleComp.IsQueryBounded.query _) ?_
  have hstep (i : Fin (2 ^ n + 1)) : (nmacCascadeProbeRow n i).IsQueryBounded 3 :=
    ProbOracleComp.isCostBounded_query_map_bind fun _ =>
      ProbOracleComp.isCostBounded_query_map_bind fun _ =>
        ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
  exact ((OracleComp.IsCostBounded.mapM (n := 3) (inputs := List.finRange (2 ^ n + 1))
    fun i _ => hstep i).bind fun _ => .pure _ 0).mono (by simp [Nat.mul_comm])

private theorem nmacCascadeProbeWord_valid {width ℓ : ℕ → ℕ} {n : ℕ}
    (hwPos : 0 < width n) (hℓ : 3 ≤ ℓ n) (k : Fin (2 ^ n + 1) × Fin 3) :
    boundedBlockWordValid width ℓ n (nmacCascadeProbeWord width n k) = true := by
  rcases k with ⟨i, c⟩
  fin_cases c <;>
    simp only [nmacCascadeProbeWord, nmacCascadeProbeSuffix, boundedBlockWordValid_spec,
      List.length_append, BitString.length_lowBits, List.length_replicate, List.length_cons,
      Nat.sub_add_cancel hwPos]
  · exact ⟨⟨2, Nat.mul_comm _ _⟩, Nat.mul_le_mul_right _ (by omega)⟩
  · exact ⟨dvd_add ⟨2, Nat.mul_comm _ _⟩ (dvd_refl _), by nlinarith⟩
  · exact ⟨dvd_add ⟨2, Nat.mul_comm _ _⟩ (dvd_refl _), by nlinarith⟩

private theorem nmacCascadeProbeWord_inj {width : ℕ → ℕ} {n : ℕ}
    (hwPos : 0 < width n) (hpow : 2 ^ n + 1 ≤ 2 ^ (2 * width n)) :
    Function.Injective (nmacCascadeProbeWord width n) := by
  rintro ⟨i, c⟩ ⟨j, c'⟩ h
  have hij : i = j := Fin.ext (BitString.lowBits_injective_of_lt
    (lt_of_lt_of_le i.isLt hpow) (lt_of_lt_of_le j.isLt hpow) (by
      simpa [nmacCascadeProbeWord] using congrArg (List.take (2 * width n)) h))
  subst hij
  have hsuf := List.append_cancel_left h
  fin_cases c <;> fin_cases c' <;> first
    | rfl | exact False.elim (zeroWord_ne_oneZeroWord (width n) hsuf)
    | exact False.elim (zeroWord_ne_oneZeroWord (width n) hsuf.symm)
    | (have := congrArg List.length hsuf
       simp [nmacCascadeProbeSuffix, Nat.sub_add_cancel hwPos] at this; omega)

private theorem eval_hashThenPRFWordRealGame_nmacCascadeCollision {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (n : ℕ) :
    let valid := boundedBlockWordValid width ℓ
    ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F
      (nmacCascadeCollisionDistinguisher width) n) = PMF.pure true := by
  intro valid
  simp only [hashThenPRFWordRealGame, nmacCascadeCollisionDistinguisher, nmacCascadeProbeProgram,
    nmacCascadeProbeRow, ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_mapM, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, List.mapM_pure, pure_bind,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk hhk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun fk _ => ?_
  have hh : hk.length = n := BitString.length_of_mem_support_uniformList hhk
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (2 ^ n + 1) =>
    BitString.ofList n (cascadeFamily width F hk (BitString.lowBits (2 * width n) k.val))) (by simp)
  have hcas_eq : cascadeFamily width F hk (BitString.lowBits (2 * width n) i.val) =
      cascadeFamily width F hk (BitString.lowBits (2 * width n) j.val) := by
    simpa [BitString.ofFn_ofList (show (cascadeFamily width F hk
      (BitString.lowBits (2 * width n) _)).length = n by rw [length_cascadeFamily hLen, hh])]
      using congrArg List.ofFn hst
  let evalWord (k : Fin (2 ^ n + 1)) (c : Fin 3) := List.take n (if valid n
    (nmacCascadeProbeWord width n (k, c)) = true then
      hashThenPRF (nmacDigest width F n) F (hk, fk) (nmacCascadeProbeWord width n (k, c)) else [])
  have hdiv (k : Fin (2 ^ n + 1)) : width hk.length ∣
      (BitString.lowBits (2 * width n) k.val).length := by
    rw [hh, BitString.length_lowBits]; exact ⟨2, Nat.mul_comm _ _⟩
  have heval_eq (c : Fin 3) : evalWord i c = evalWord j c := by
    have hv : valid n (nmacCascadeProbeWord width n (i, c)) =
        valid n (nmacCascadeProbeWord width n (j, c)) :=
      Bool.eq_iff_iff.mpr (by simp [valid, boundedBlockWordValid_spec, nmacCascadeProbeWord])
    simp only [evalWord, hv, hashThenPRF, nmacDigest]
    rw [show cascadeFamily width F hk (nmacCascadeProbeWord width n (i, c)) =
        cascadeFamily width F hk (nmacCascadeProbeWord width n (j, c)) by
      fin_cases c <;> simp only [nmacCascadeProbeWord, nmacCascadeProbeSuffix, List.append_nil,
        hcas_eq]
      all_goals rw [cascadeFamily_append hLen hk (hdiv i), cascadeFamily_append hLen hk (hdiv j),
        hcas_eq]]
  change PMF.pure (!decide ((List.finRange (2 ^ n + 1)).map fun k =>
    (evalWord k 0, evalWord k 1, evalWord k 2)).Nodup) = PMF.pure true
  simp [show ¬ ((List.finRange (2 ^ n + 1)).map fun k =>
      (evalWord k 0, evalWord k 1, evalWord k 2)).Nodup from fun hnod => hij
    (List.inj_on_of_nodup_map hnod (List.mem_finRange i) (List.mem_finRange j)
      (by simp [heval_eq 0, heval_eq 1, heval_eq 2]))]

private theorem eval_hashThenPRFWordIdealRun_nmacCascadeCollision_le {width ℓ : ℕ → ℕ} {n : ℕ}
    (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    (ProbComp.eval (hashThenPRFWordIdealRun id valid
      (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst true ≤
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  intro valid
  by_cases hn : 1 ≤ n
  · have hwPos : 0 < width n := lt_of_lt_of_le hn hFits
    have hpow : 2 ^ n + 1 ≤ 2 ^ (2 * width n) :=
      (by rw [Nat.two_mul, pow_add]; nlinarith [Nat.le_self_pow (by omega : n ≠ 0) 2] :
        2 ^ n + 1 ≤ 2 ^ (2 * n)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    let keyMap : Fin (2 ^ n + 1) × Fin 3 ↪ List Bool :=
      ⟨nmacCascadeProbeWord width n, nmacCascadeProbeWord_inj hwPos hpow⟩
    have hmem := RandomOracle.interpret_prob_eq_memoize_map keyMap List.ofFn
      (fun _ => PMF.uniformOfFintype (BitString n)) (fun _ => BitString.uniformList n)
      (fun _ => rfl) (nmacCascadeProbeProgram n)
    have horacle : (fun q s => ProbOracleComp.runWith (fun req state => ProbComp.eval
            (cachedRandomFunctionOracle (valid n) (id n) req.2 state))
          (ProbOracleComp.query ((), nmacCascadeProbeWord width n q)) s) =
        (fun k => memoize (fun _ => BitString.uniformList n) (keyMap k)) :=
      funext fun k => funext fun s => by
        have hvk : valid n (nmacCascadeProbeWord width n k) = true :=
          nmacCascadeProbeWord_valid hwPos hℓ k
        simp [ProbOracleComp.runWith_query, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
          cachedDistOracle, hvk, BitString.eval_sampleList, memoize, keyMap]
    rw [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState, nmacCascadeCollisionDistinguisher,
      ProbOracleComp.runWith_simulate]
    change (ProbOracleComp.runWith _ (nmacCascadeProbeProgram n) []).map Prod.fst true ≤ _
    rw [horacle, ProbOracleComp.runWith_eq_run_interpret, ← hmem, PMF.pi_uniformOfFintype,
      PMF.monad_bind_eq_bind]
    simp only [ProbOracleComp.interpret_pure_eq_eval_run, nmacCascadeProbeProgram,
      nmacCascadeProbeRow, ProbOracleComp.run_bind, ProbOracleComp.run_mapM, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind,
      List.take_of_length_le List.length_ofFn.le, List.mapM_pure, pmf_norm]
    simp_rw [← decide_not]
    rw [Probability.PMF.bind_pure_decide_apply_true,
      ← Probability.PMF.uniformOfFintype_map_equiv
        (Equiv.curry (Fin (2 ^ n + 1)) (Fin 3) (BitString n)).symm, PMF.toOuterMeasure_map_apply]
    have hsub : (Equiv.curry (Fin (2 ^ n + 1)) (Fin 3) (BitString n)).symm ⁻¹' {table | ¬
          ((List.finRange (2 ^ n + 1)).map fun x => (List.ofFn (table (x, 0)),
            List.ofFn (table (x, 1)), List.ofFn (table (x, 2)))).Nodup} ⊆
        {g : Fin (2 ^ n + 1) → Fin 3 → BitString n | ¬ Function.Injective g} :=
      fun g hg hinj => hg ((List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr
        fun i _ j _ hij => hinj (funext fun c => by
          fin_cases c <;> simp_all [List.ofFn_injective.eq_iff]))
    refine (MeasureTheory.measure_mono hsub).trans
      ((Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le _ _).trans ?_)
    rw [show Fintype.card (Fin 3 → BitString n) = 2 ^ (3 * n) by simp [BitString]; ring,
      ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness)),
      show ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 ^ (3 * n) : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 * n) by
        rw [Nat.cast_pow, Nat.cast_ofNat, show 3 * n = n + 2 * n by omega, pow_add, ← mul_assoc,
          ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul], Fintype.card_fin]
    exact_mod_cast (show (2 ^ n + 1).choose 2 ≤ 2 ^ (2 * n) from by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_le_of_le_mul (by rw [Nat.two_mul n, pow_add]; nlinarith))
  · exact (PMF.coe_le_one _ true).trans_eq (by rw [show n = 0 by omega]; simp)

/-- **Universal chaining-state collision lower bound:** for every base family `F` satisfying `hLen`,
whenever `n ≤ width n` and `3 ≤ ℓ n`, the `3 * (2 ^ n + 1)`-query distinguisher
`nmacCascadeCollisionDistinguisher width` achieves NMAC advantage at least `1 - 2 ^ (-n)`. -/
theorem advantage_nmac_cascadeCollision_ge {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    1 - ((2 : ℝ≥0) ^ n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F
          (nmacCascadeCollisionDistinguisher width) n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst) := by
  intro valid
  rw [eval_hashThenPRFWordRealGame_nmacCascadeCollision (ℓ := ℓ) hLen n,
    Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
  have hle := ENNReal.toNNReal_mono (by finiteness : ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤)
    (eval_hashThenPRFWordIdealRun_nmacCascadeCollision_le (width := width) (ℓ := ℓ) hFits hℓ)
  ennreal_to_nnreal at hle
  exact tsub_le_tsub_left hle 1

/-- **Universal `O(2 ^ n)`-query pigeonhole chaining-state collision floor:** for every
length-preserving base family `F`, no NMAC game can satisfy `Game.IndistinguishableWithin` over an
arbitrary resource class `Within` containing `nmacCascadeCollisionDistinguisher` with error below
`1 - 2 ^ (-n)` whenever `n ≤ width n` and `3 ≤ ℓ n`. -/
theorem not_indistinguishableWithin_nmac_universal {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n)
    (hw : Within n r (nmacCascadeCollisionDistinguisher width))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    let valid := boundedBlockWordValid width ℓ
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A m))
      (fun A m => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (m, []))).map Prod.fst)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (nmacCascadeCollisionDistinguisher width) hw
    (hε.trans_le (advantage_nmac_cascadeCollision_ge hLen hFits hℓ))

end Separations

end PRF

end Cslib.Crypto
