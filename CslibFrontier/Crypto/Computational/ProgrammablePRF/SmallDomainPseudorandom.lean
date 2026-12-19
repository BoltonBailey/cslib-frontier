/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainEfficiency
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Set.Finite.List

/-!
# Pseudorandomness of the small-domain programmable PRF (Theorem 5.1)

The pseudorandomness part of the proof of Theorem 5.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025] (Appendix B.1) for Figure 2 on GGM (`Cslib.Crypto.GGM.smallDomainPRF`),
one component toward that theorem:
the output at `x` is the parity of the load of bin `x` XORed with the first bit of the padding
PRF at `x`, so it is pseudorandom.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_pseudorandom`: Figure 2 on GGM is
  pseudorandom, one component of Theorem 5.1.

## Proof

The reduction attacks the padding PRF, the GGM tree of the generator, which is pseudorandom by
`PseudorandomGenerator.ggm`. It samples a master key with `gen`, runs the adversary, and answers a
valid point `x` with the parity of bin `x` under that key XORed with the first bit of its own
oracle's reply at `padTo n x`: the oracle takes the place of the padding key. Once
`binBits n ≤ n`, which is assumed to hold eventually, the word `padTo n x` has `n` bits and
determines `x`. Against the real GGM oracle the reduction then runs
the real experiment of Figure 2, with the keys sampled in another order. Against a uniform function
on `n`-bit words its answers are the first bits of the function at distinct points, each XORed
with a bit that the master key fixes, so they form a uniform one-bit function on the valid points:
the eager form of `prfIdealGameOn` (`eval_prfIdealGameOn_eq_eager_of_codec`).

## Deviations from Appendix B.1

* **Hypotheses.** The paper proves pseudorandomness under the hypotheses of Theorem 5.1. The proof
  here does not use `m = ω(n · log λ)`; it needs points of at most `λ` bits for all large `λ`
  (`binBits λ ≤ λ` eventually, which holds when the number of bins is polynomially bounded, as in
  the paper), and polynomially many balls, so that the reduction, which computes the load of a
  bin, is efficient.
* **Padded points.** As in `smallDomainPRF`, the padding PRF is the GGM tree at the padded point
  `padTo n x`, so the reduction is an adversary against the library's GGM pseudorandomness on
  `n`-bit inputs (`PseudorandomGenerator.ggm`).

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1,
  Theorem 5.1; Appendix B.1, proof of Theorem 5.1 (pseudorandomness).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM GGM BitString

section Reduction

variable (generator : List Bool → List Bool) (binBits ballBits : ℕ → ℕ)

/-- The reduction's answer to a request under the master key `msk`: a valid point `x` is answered
by the parity of bin `x` XORed with the first bit of the reply to `padTo n x`, and any other
request by `[]`, without a query. -/
private noncomputable def paddingHandler (n : ℕ) (msk : SmallDomainKey)
    (request : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  if (smallDomainPRF generator binBits ballBits).valid n request.2 then
    (fun head => [binParity generator binBits ballBits n msk.puncturable msk.offset
        (binaryValue request.2) ^^ head.headD false]) <$>
      (List.take 1 <$> ProbOracleComp.query ((), padTo n request.2))
  else pure []

/-- The reduction to the pseudorandomness of the padding PRF: sample a master key with `gen`, run
the adversary and answer it with `paddingHandler`, so that the oracle replaces the padding key. -/
private noncomputable def paddingReduction (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux => do
  let msk ← ProbOracleComp.sample ((smallDomainPRF generator binBits ballBits).gen n)
  ProbOracleComp.simulate (paddingHandler generator binBits ballBits n msk) (adversary n aux)

/-- The answer of `paddingHandler` to `request` when the oracle answers `w` with `oracle w`. -/
private noncomputable def paddingAnswer (n : ℕ) (msk : SmallDomainKey)
    (oracle : List Bool → List Bool) (request : Unit × List Bool) : List Bool :=
  if (smallDomainPRF generator binBits ballBits).valid n request.2 then
    [binParity generator binBits ballBits n msk.puncturable msk.offset (binaryValue request.2) ^^
      (oracle (padTo n request.2)).headD false]
  else []

private theorem run_paddingHandler (n : ℕ) (msk : SmallDomainKey)
    (oracle : List Bool → List Bool) (request : Unit × List Bool) :
    (paddingHandler generator binBits ballBits n msk request).run
        (fun query => pure (oracle query.2)) =
      pure (paddingAnswer generator binBits ballBits n msk oracle request) := by
  by_cases hvalid : (smallDomainPRF generator binBits ballBits).valid n request.2 = true
  · simp only [paddingHandler, paddingAnswer, hvalid, ↓reduceIte, ProbOracleComp.run_map,
      ProbOracleComp.run_query, map_pure, List.headD_eq_head?_getD, List.head?_take, one_ne_zero]
  · simp only [paddingHandler, paddingAnswer, hvalid, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure]

private theorem eval_run_paddingReduction (adversary : OracleDistinguisher) (n : ℕ)
    (oracle : List Bool → List Bool) :
    ProbComp.eval ((paddingReduction generator binBits ballBits adversary n []).run
        fun query => pure (oracle query.2)) =
      (ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n)).bind fun msk =>
        ProbComp.eval ((adversary n []).run fun request =>
          pure (paddingAnswer generator binBits ballBits n msk oracle request)) := by
  simp only [paddingReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate, run_paddingHandler, ProbComp.eval_bind]

/-- The law of key generation of Figure 2. -/
private theorem eval_smallDomainGen (n : ℕ) :
    ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen n) =
      (uniformList n).bind fun puncturable => (uniformList n).bind fun padding =>
        (uniformList (binBits n)).bind fun offset =>
          PMF.pure ⟨puncturable, padding, offset⟩ := by
  simp only [smallDomainPRF, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]

/-- A valid point has `binBits n` bits. -/
private theorem length_of_valid {n : ℕ} {x : List Bool}
    (hx : (smallDomainPRF generator binBits ballBits).valid n x = true) :
    x.length = binBits n := by
  simp only [smallDomainPRF, Bool.and_eq_true, beq_iff_eq] at hx
  exact hx.1

/-! ### The real experiment -/

/-- Against the real GGM oracle, the reduction runs the real experiment of Figure 2 once
`binBits n ≤ n`. -/
private theorem eval_prfRealGame_paddingReduction (adversary : OracleDistinguisher) {n : ℕ}
    (hn : binBits n ≤ n) :
    ProbComp.eval (prfRealGame id (GGM.eval generator)
        (paddingReduction generator binBits ballBits adversary) n) =
      ProbComp.eval ((smallDomainPRF generator binBits ballBits).prfRealGame adversary n) := by
  have hanswer (padding : List Bool) (msk : SmallDomainKey) :
      (fun request => pure (paddingAnswer generator binBits ballBits n msk
        (prfOracle (GGM.eval generator) n padding) request)) =
      (fun request : Unit × List Bool => (pure (if (smallDomainPRF generator binBits ballBits).valid
        n request.2 then (smallDomainPRF generator binBits ballBits).eval n
          ⟨msk.puncturable, padding, msk.offset⟩ request.2 else []) : ProbComp (List Bool))) := by
    funext request
    by_cases hvalid : (smallDomainPRF generator binBits ballBits).valid n request.2 = true
    · have hlength : (padTo n request.2).length = n :=
        length_padTo ((length_of_valid generator binBits ballBits hvalid).trans_le hn)
      simp only [paddingAnswer, hvalid, ↓reduceIte, prfOracle, hlength]
      rfl
    · simp only [paddingAnswer, hvalid, Bool.false_eq_true, ↓reduceIte]
  simp only [prfRealGame, ProgrammablePRF.prfRealGame, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, eval_run_paddingReduction, hanswer, eval_smallDomainGen,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  exact PMF.bind_comm _ _ _

/-! ### The ideal experiment -/

/-- The valid points of `valid` as typed queries with `w`-bit replies. -/
private def validCodec (valid : List Bool → Bool) (w : ℕ) :
    OracleCodec Unit {x : List Bool // valid x = true} fun _ => BitString w where
  encodeQuery x := ((), x.val)
  decodeQuery request := if h : valid request.2 = true then some ⟨request.2, h⟩ else none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ ⟨x, hx⟩
    by_cases h : valid word = true
    · simp only [h, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
      exact eq_comm
    · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, Prod.mk.injEq, true_and]
      rintro rfl
      exact h hx
  encodeReply _ := ⟨List.ofFn, List.ofFn_injective⟩

/-- Reading the first bit of a uniform function on `(m + 1)`-bit words at distinct points `g q`
and XORing it with a fixed bit `c q` gives a uniform one-bit function of `q`. -/
private theorem uniformOfFintype_map_xor_firstBit {Q : Type} [Fintype Q] [DecidableEq Q]
    {m : ℕ} {g : Q → BitString (m + 1)} (hg : Function.Injective g) (c : Q → Bool) :
    (PMF.uniformOfFintype (BitString (m + 1) → BitString (m + 1))).map
        (fun table q (_ : Fin 1) => c q ^^ table (g q) 0) =
      PMF.uniformOfFintype (Q → BitString 1) := by
  classical
  refine Cslib.Probability.PMF.uniformOfFintype_map_of_shift fun d =>
    ⟨Equiv.addRight (Function.extend g (fun q _ => d q 0) 0), fun table => ?_⟩
  funext q j
  rw [Fin.fin_one_eq_zero j]
  simp only [Equiv.coe_addRight, Pi.add_apply, hg.extend_apply, Bool.add_eq_xor, Bool.xor_assoc]

/-- Once `binBits n ≤ n`, padding the valid points to `n` bits is injective. -/
private theorem injective_ofList_padTo {n : ℕ} (hn : binBits n ≤ n) :
    Function.Injective fun x : {x : List Bool // (smallDomainPRF generator binBits ballBits).valid n
      x = true} => BitString.ofList n (padTo n x.val) := by
  intro x y hxy
  have hx := length_of_valid generator binBits ballBits x.property
  have hy := length_of_valid generator binBits ballBits y.property
  have hpad : padTo n x.val = padTo n y.val := by
    rw [← BitString.ofFn_ofList (length_padTo (hx.trans_le hn)),
      ← BitString.ofFn_ofList (length_padTo (hy.trans_le hn))]
    exact congrArg List.ofFn hxy
  exact Subtype.ext (padTo_injective_of_length_eq (hx.trans hy.symm) hpad)

/-- Against a uniform function on `n`-bit words, the reduction runs the ideal experiment on the
valid points once `binBits n ≤ n` and `0 < n`. -/
private theorem eval_prfIdealGame_paddingReduction (adversary : OracleDistinguisher) {n : ℕ}
    (hn : binBits n ≤ n) (hpos : 0 < n) :
    ProbComp.eval (prfIdealGame id id (paddingReduction generator binBits ballBits adversary) n) =
      ProbComp.eval (prfIdealGameOn (smallDomainPRF generator binBits ballBits).valid
        (smallDomainPRF generator binBits ballBits).outLen adversary n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set valid := (smallDomainPRF generator binBits ballBits).valid (m + 1) with hvalid_def
  have hfinite : {x : List Bool | valid x = true}.Finite :=
    (List.finite_length_eq Bool (binBits (m + 1))).subset fun x hx =>
      length_of_valid generator binBits ballBits hx
  let _ : Fintype {x : List Bool // valid x = true} := hfinite.fintype
  have hlength (x : {x : List Bool // valid x = true}) : (padTo (m + 1) x.val).length = m + 1 :=
    length_padTo ((length_of_valid generator binBits ballBits x.property).trans_le hn)
  set g : {x : List Bool // valid x = true} → BitString (m + 1) :=
    fun x => BitString.ofList (m + 1) (padTo (m + 1) x.val) with hg_def
  have hg : Function.Injective g := injective_ofList_padTo generator binBits ballBits hn
  set c : SmallDomainKey → {x : List Bool // valid x = true} → Bool := fun msk x =>
    binParity generator binBits ballBits (m + 1) msk.puncturable msk.offset (binaryValue x.val)
    with hc_def
  set answer : ({x : List Bool // valid x = true} → BitString 1) → PMF Bool := fun table =>
    ProbComp.eval ((adversary (m + 1) []).run ((validCodec valid 1).functionOracle
      fun q => (pure (table q) : ProbComp (BitString 1)))) with hanswer_def
  have horacle (msk : SmallDomainKey) (table : BitString (m + 1) → BitString (m + 1)) :
      (fun request => (pure (paddingAnswer generator binBits ballBits (m + 1) msk
        (randomFunctionOracle (m + 1) table) request) : ProbComp (List Bool))) =
      (validCodec valid 1).functionOracle fun q =>
        (pure fun (_ : Fin 1) => c msk q ^^ table (g q) 0 : ProbComp (BitString 1)) := by
    funext request
    by_cases hvalid : valid request.2 = true
    · have hlen := hlength ⟨request.2, hvalid⟩
      simp only [paddingAnswer, ← hvalid_def, hvalid, ↓reduceIte, OracleCodec.functionOracle,
        validCodec, ↓reduceDIte, map_pure, randomFunctionOracle, hlen, List.ofFn_succ,
        List.headD_cons, hc_def, hg_def]
      rfl
    · simp only [paddingAnswer, ← hvalid_def, hvalid, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.functionOracle, validCodec, ↓reduceDIte]
  have hideal : ProbComp.eval (prfIdealGameOn (smallDomainPRF generator binBits ballBits).valid
      (smallDomainPRF generator binBits ballBits).outLen adversary (m + 1)) =
      (PMF.uniformOfFintype ({x : List Bool // valid x = true} → BitString 1)).bind answer := by
    rw [prfIdealGameOn,
      show (smallDomainPRF generator binBits ballBits).outLen (m + 1) = 1 from rfl,
      eval_prfIdealGameOn_eq_eager_of_codec (validCodec valid 1)
      (fun query => by
        by_cases h : valid query = true
        · simp only [validCodec, h, ↓reduceDIte, Option.isSome_some]
          exact h
        · simp only [validCodec, h]
          exact Bool.eq_false_iff.mpr h)
      (fun _ => rfl)]
    refine congrArg (PMF.bind _) (funext fun table => ?_)
    exact congrArg ProbComp.eval (OracleCodec.run_adapt _ _ _)
  rw [hideal]
  simp only [prfIdealGame, id_eq, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_run_paddingReduction, horacle]
  have hmask (msk : SmallDomainKey) :
      (PMF.uniformOfFintype (BitString (m + 1) → BitString (m + 1))).bind (fun table =>
        answer fun q (_ : Fin 1) => c msk q ^^ table (g q) 0) =
      (PMF.uniformOfFintype ({x : List Bool // valid x = true} → BitString 1)).bind answer := by
    rw [← uniformOfFintype_map_xor_firstBit hg (c msk), PMF.bind_map]
    rfl
  pmf_hoist ProbComp.eval ((smallDomainPRF generator binBits ballBits).gen (m + 1))
  drop_uniform with msk
  exact hmask msk

/-! ### Efficiency -/

private theorem isOraclePPT_paddingReduction
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (paddingReduction generator binBits ballBits adversary) := by
  have _ : ComputableInPolyTime
      (fun p : (ℕ × SmallDomainKey) × List Bool =>
        binParity generator binBits ballBits p.1.1 p.1.2.puncturable p.1.2.offset
          (binaryValue p.2))
      (encProd (encProd encUnary encSmallDomainKey) encBits) encBool :=
    computableInPolyTime_binParity hgenerator hbinBits hballBits hballs (by polytime)
      (by polytime) (by polytime) (by polytime)
  have _ := computableInPolyTime_smallDomainValid (generator := generator) (ballBits := ballBits)
    hbinBits
  have _ := isPPTOn_smallDomainGen (generator := generator) (ballBits := ballBits) hbinBits
  realize_oracle_ppt [paddingReduction, paddingHandler]

end Reduction

/-- **Pseudorandomness of Figure 2 on GGM**, one component of Theorem 5.1 of
[GhoshalZhouShiPeng2025] (Appendix B.1), which `PseudorandomGenerator.smallDomainPRF_secure` (in
`CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainSecurity`) states in full, with the
privacy of `CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomainPrivacy`, and the results
inventory registers as `small-domain-pprf`. Evaluation under a fresh
master key is indistinguishable from a random one-bit function on the valid points. As in the
paper, the proof uses only the pseudorandomness of the padding PRF, here the GGM tree of the
generator (`PseudorandomGenerator.ggm`). The bound on the number of balls makes the reduction
efficient, and `hbinLe` gives `n`-bit padded points; it holds when the number of bins
`2 ^ binBits n` is polynomially bounded (`PolynomiallyBounded.eventually_lt_two_pow`).

Length schedule: points of `binBits n` bits, at most `n` for all large `n`, other than the all-ones
word, one output bit, with polynomially many balls. Error: negligible (`Pseudorandom`), with no `δ`
term. -/
theorem PseudorandomGenerator.smallDomainPRF_pseudorandom
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hbinLe : ∀ᶠ n in Filter.atTop, binBits n ≤ n)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).Pseudorandom := by
  intro adversary hadversary
  refine negligible_of_eventually_le ((hgenerator.ggm hdouble).secure _
    (isOraclePPT_paddingReduction generator binBits ballBits hgenerator.polyTime hbinBits
      hballBits hballs hadversary)) ?_
  filter_upwards [hbinLe, Filter.eventually_gt_atTop 0] with n hn hpos
  rw [eval_prfRealGame_paddingReduction generator binBits ballBits adversary hn,
    eval_prfIdealGame_paddingReduction generator binBits ballBits adversary hn hpos]

end Cslib.Crypto
