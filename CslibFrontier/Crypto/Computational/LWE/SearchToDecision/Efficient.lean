/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex

/-!
# Certified search-to-decision reduction for prime-modulus LWE

Building on the semantic coordinate-shift and secret-rerandomization trial laws in
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision`, this module realizes the computable,
uniform strict-PPT word reduction `reduceSearchToDecisionWord` using approximate modular sampling
(`ProbComp.sampleModNat`), polynomial-time word arithmetic on decoded residue matrices
(`decodeZModRows`, `shiftRerandomizeRows`, `encodeNatRows`), and computable argmax selection
(`argmaxGuess`), proving:

* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceSearchToDecisionWord` and
  `Cslib.Crypto.PrimeLWE.isPPT_reduceSearchToDecisionWord`: uniform strict PPT certificates for
  any unary polynomial-time schedules `n, m, q, N, width` and uniform strict PPT distinguisher.
* `Cslib.Crypto.PrimeLWE.searchToDecisionWord`: concrete finite success lower bound combining
  the Hoeffding bound with the total-variation approximation error
  `N * (m * (n + 1) + n * q * (n + m)) * (q / 2 ^ width)` from approximate `ZMod q` sampling.
* `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE`: an **unregistered average-case
  search-to-decision step** after `[Regev2009]` Lemma 4.2 (p. 31), deriving `PrimeDecisionLWE`
  from a uniform-polynomial-budget family of the novel assumption `PrimeSearchLWE` when `n, m, q`
  are computable in unary polynomial time (#3673, #5293).

## Main definitions

* `Cslib.Crypto.PrimeLWE.unflattenRows`, `Cslib.Crypto.PrimeLWE.shiftRerandomizeRows`,
  `Cslib.Crypto.PrimeLWE.argmaxGuess`: computable residue-matrix transforms and argmax selection.
* `Cslib.Crypto.PrimeLWE.reduceSearchToDecisionWord`: computable search-to-decision reduction
  using `ProbComp.sampleModNat`.
* `Cslib.Crypto.PrimeLWE.searchAmpTrials`, `Cslib.Crypto.PrimeLWE.searchAmpWidth`: canonical
  amplification trial count and sampling bit-width schedules.

## Main results

* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceSearchToDecisionWord`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceSearchToDecisionWord`: uniform strict PPT certificates.
* `Cslib.Crypto.PrimeLWE.searchToDecisionWord`: concrete search success bound with TV error.
* `Cslib.Crypto.PrimeLWE.fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord`:
  amplified concrete `43 / 80` search success bound under inverse-advantage schedules.
* `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE`: unregistered asymptotic average-case
  step after `[Regev2009]` Lemma 4.2 (p. 31) under `PrimeSearchLWE`.

## Source-to-Lean mapping and deviations

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF, `https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 2 (p. 15)
  and Lemma 4.2 (p. 31). `primeDecisionLWE_of_primeSearchLWE` is framed as an unregistered
  average-case step after Lemma 4.2 (no `CslibFrontierResults/` registration is claimed; the
  worst-case search Lemma 4.2 remains open, tracked in #1213):
  1. **Uniform secret and average-case distinguisher:** Regev's Lemma 4.2 takes an all-secret
     distinguisher with gap exponentially close to `1` (obtained from an average-case
     distinguisher via Lemma 4.1 on a non-negligible fraction of good secrets) and concludes a
     worst-case solver; here `PrimeDecisionLWE` and `PrimeSearchLWE` both use a uniform secret
     `s ← Fin (n κ) → ZMod (q κ)`, and Hoeffding amplification turns any non-negligible
     distinguishing advantage (`¬ Negligible`) directly into `> 1 / 4` search success.
  2. **Negligible vs. overwhelming search hardness and sample schedule:** `PrimeSearchLWE` fixes one
     sample count `m κ` and requires every uniform strict PPT `m κ`-sample solver to have
     `Negligible` success instead of failing to reach probability exponentially close to `1` over
     arbitrary polynomial sample counts, making `PrimeSearchLWE` novel to this library (stronger
     than Regev's uniform-PPT §2 definition only when quantified over all unary polynomial-time
     sample schedules `M` in a nondegenerate regime).
  3. **Sample blow-up and parameter regime:** `searchSamples (n κ) (q κ) (N κ) (m κ)` uses
     `(n κ * q κ + 1) * N κ * m κ` samples per run, under unary polynomial-time `n, m, q` with
     `Fact (Nat.Prime (q κ))` (without restricting `q ≤ poly(n)`), assuming `PrimeSearchLWE` over
     all unary polynomial-time sample schedules `M`.
  4. **Approximate sampling width:** Exact `ZMod q` draws are replaced by `ProbComp.sampleModNat`
     with unary polynomial-time bit-width schedule `width κ` so that the total-variation error
     `N * (m * (n + 1) + n * q * (n + m)) * (q / 2 ^ width)` stays `≤ 1 / 16`.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

/-! ### Computable residue-matrix trial transforms and argmax -/

/-- Group a flat list of residues into `m` rows of length `cols`. -/
@[expose]
def unflattenRows (m cols : ℕ) (flat : List ℕ) : List (List ℕ) :=
  (List.range m).map fun i => (flat.drop (i * cols)).take cols

/-- Re-randomize the secret by `s'` and shift column `j` by guess `g` and vector `r` on a block
of `m` rows modulo `q`. -/
@[expose]
def shiftRerandomizeRows (n m q j g : ℕ) (block : List (List ℕ)) (s' r : List ℕ) :
    List (List ℕ) :=
  (List.range m).map fun i =>
    let row := block.getD i []
    let dot := ((List.range n).map fun c => row.getD (c + 1) 0 * s'.getD c 0).sum
    let b' := (row.getD 0 0 + dot + (g + s'.getD j 0) * r.getD i 0) % q
    let a' := (List.range n).map fun c =>
      if c == j then (row.getD (c + 1) 0 + r.getD i 0) % q else row.getD (c + 1) 0 % q
    b' :: a'

/-- Absolute difference between two natural acceptance counts. -/
@[expose] def countDist (a b : ℕ) : ℕ :=
  if a < b then b - a else a - b

/-- Cast of `countDist` to `ℝ` equals the absolute difference. -/
theorem countDist_cast (a b : ℕ) : (countDist a b : ℝ) = |(a : ℝ) - b| := by
  unfold countDist
  split_ifs with h
  · rw [Nat.cast_sub h.le, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.le)), neg_sub]
  · rw [Nat.cast_sub (not_lt.mp h), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (not_lt.mp h)))]

/-- Selection step for `argmaxGuess`. -/
private def argmaxStep (par : List ℕ × ℕ) (best g : ℕ) : ℕ :=
  if countDist (par.fst.getD best 0) par.snd < countDist (par.fst.getD g 0) par.snd then g else best

/-- Computably select an index `g < q` whose acceptance count in `counts` is farthest from `cU`
(returns `0` if `q = 0`). -/
@[expose]
def argmaxGuess (q cU : ℕ) (counts : List ℕ) : ℕ :=
  (List.range q).foldl
    (fun best g =>
      let dBest :=
        if counts.getD best 0 < cU then cU - counts.getD best 0 else counts.getD best 0 - cU
      let dG := if counts.getD g 0 < cU then cU - counts.getD g 0 else counts.getD g 0 - cU
      if dBest < dG then g else best) 0

/-- One uniform comparison trial drawing `m * (n + 1)` approximate residues modulo `q` via
`ProbComp.sampleModNat width q`. -/
@[expose] noncomputable def uniformTrialWord (κ m n q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

/-- One coordinate trial for guess `g` at coordinate `j` on `block`, drawing approximate
re-randomization vector `s'` and column shift `r` via `ProbComp.sampleModNat width q`. -/
private noncomputable def coordTrialWord (κ n m q width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    ProbComp Bool := do
  let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
  adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))

/-- Computable search-to-decision reduction using `ProbComp.sampleModNat width q` and
`argmaxGuess`, operating on decoded matrix rows. -/
private noncomputable def reduceSearchToDecisionRows (κ n m q N width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (rows : List (List ℕ)) : ProbComp (List Bool) := do
  let cU ← OracleComp.countTrue N (uniformTrialWord κ m n q width adversary)
  let guesses ← (List.range n).mapM fun j => do
    let counts ← (List.range q).mapM fun g => do
      let res ← (List.range N).mapM fun t =>
        coordTrialWord κ n m q width adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
      return res.count true
    return argmaxGuess q cU counts
  return encList encIntBin (guesses.map Int.ofNat)

/-- Computable search-to-decision reduction using `ProbComp.sampleModNat width q` and
`argmaxGuess`. -/
noncomputable def reduceSearchToDecisionWord (κ n m q N width : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp (List Bool) :=
  reduceSearchToDecisionRows κ n m q N width adversary (decodeZModRows q word)

/-- `reduceSearchToDecisionWord` depends on `adversary κ` only pointwise on encoded inputs. -/
theorem reduceSearchToDecisionWord_congr {κ n m q N width : ℕ}
    {adv₁ adv₂ : ℕ → List Bool → ProbComp Bool}
    (h : ∀ w, adv₁ κ w = adv₂ κ w) (word : List Bool) :
    reduceSearchToDecisionWord κ n m q N width adv₁ word =
      reduceSearchToDecisionWord κ n m q N width adv₂ word := by
  simp only [reduceSearchToDecisionWord, reduceSearchToDecisionRows,
    uniformTrialWord, coordTrialWord, h]

/-! ### Polynomial-time certificates -/

private theorem foldl_argmax_le (counts : List ℕ) (cU q : ℕ) :
    ∀ (l : List ℕ) (init : ℕ), init ≤ q → (∀ g ∈ l, g ≤ q) →
      l.foldl (argmaxStep (counts, cU)) init ≤ q
  | [], _, hinit, _ => hinit
  | g :: l, init, hinit, hl => by
    apply foldl_argmax_le counts cU q l _ _ (fun x hx => hl x (List.mem_cons_of_mem g hx))
    dsimp only [argmaxStep]
    split_ifs
    · exact hl g (List.mem_cons_self ..)
    · exact hinit

@[local fun_prop]
private theorem poly_argmaxGuess :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => argmaxGuess p.fst.fst p.fst.snd p.snd)
      (encProd (encProd encUnary encUnary) (encList encUnary)) encUnary := by
  change ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (List.range p.fst.fst).foldl (argmaxStep (p.snd, p.fst.snd)) 0)
      (encProd (encProd encUnary encUnary) (encList encUnary)) encUnary
  let encIn := encProd (encProd encUnary encUnary) (encList encUnary)
  refine ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (encP := encProd (encList encUnary) encUnary)
    (par := fun p => (p.snd, p.fst.snd)) (list := fun p => List.range p.fst.fst)
    (init := fun _ => 0) (step := argmaxStep)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop [argmaxStep, countDist]) PolyBounded.self fun p i _ => ?_
  have hle : ((List.range p.fst.fst).take i).foldl (argmaxStep (p.snd, p.fst.snd)) 0 ≤ p.fst.fst :=
    foldl_argmax_le p.snd p.fst.snd p.fst.fst ((List.range p.fst.fst).take i) 0 (Nat.zero_le _)
      fun g hg => (List.mem_range.mp (List.mem_of_mem_take hg)).le
  have hlen : p.fst.fst ≤ (encIn p).length :=
    (by simp [encUnary_apply] : p.fst.fst ≤ (encUnary p.fst.fst).length).trans
      ((length_le_encProd_left encUnary encUnary p.fst).trans
        (length_le_encProd_left (encProd encUnary encUnary) (encList encUnary) p))
  simpa only [encUnary_apply, List.length_replicate] using hle.trans hlen

private theorem computableInPolyTime_unflattenRows {α : Type} {input : α ↪ List Bool}
    {m cols : α → ℕ} {flat : α → List ℕ}
    (hm : ComputableInPolyTime m input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hflat : ComputableInPolyTime flat input (encList encNat)) :
    ComputableInPolyTime (fun a => unflattenRows (m a) (cols a) (flat a))
      input (encList (encList encNat)) := by
  open ComputableInPolyTime in
  have h1 := fst input encUnary
  have hi := snd input encUnary
  exact mapWithInput (unary_range' hm) <|
    listTakeWithInput (listDropWithInput (hflat.comp' h1) (unary_mul' hi (hcols.comp' h1)))
      (hcols.comp' h1)

/-- Secret re-randomization and column-`j` shift of an `m`-row residue block is computable in
polynomial time. -/
theorem computableInPolyTime_shiftRerandomizeRows {α : Type} {input : α ↪ List Bool}
    {n m q j g : α → ℕ} {block : α → List (List ℕ)} {s' r : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hj : ComputableInPolyTime j input encUnary)
    (hg : ComputableInPolyTime g input encNat)
    (hblock : ComputableInPolyTime block input (encList (encList encNat)))
    (hs' : ComputableInPolyTime s' input (encList encNat))
    (hr : ComputableInPolyTime r input (encList encNat)) :
    ComputableInPolyTime
      (fun a => shiftRerandomizeRows (n a) (m a) (q a) (j a) (g a) (block a) (s' a) (r a))
      input (encList (encList encNat)) := by
  open ComputableInPolyTime in
  unfold shiftRerandomizeRows
  refine mapWithInput (unary_range' hm) ?_
  have h1 := fst input encUnary
  have hi := snd input encUnary
  have hJ1 := fst (encProd input encUnary) encUnary
  have h11 := h1.comp' hJ1
  have hrc1 := listGetDWithInput (listGetDWithInput (hblock.comp' h11) (hi.comp' hJ1) [])
    (unary_add' (snd _ _) (const 1)) 0
  refine (cons encNat).comp' ((binary_mod' (binary_add'
    (binary_add' (listGetDWithInput (listGetDWithInput (hblock.comp' h1) hi []) (const 0) 0)
      (binary_sum.comp' (mapWithInput (unary_range' (hn.comp' h1))
        (binary_mul' hrc1 (listGetDWithInput (hs'.comp' h11) (snd _ _) 0)))))
    (binary_mul' (binary_add' (hg.comp' h1) (listGetDWithInput (hs'.comp' h1) (hj.comp' h1) 0))
      (listGetDWithInput (hr.comp' h1) hi 0))) (hq.comp' h1)).prod
    (mapWithInput (unary_range' (hn.comp' h1)) ?_))
  exact ite (beq (snd _ _) (hj.comp' h11))
    (binary_mod' (binary_add' hrc1 (listGetDWithInput (hr.comp' h11) (hi.comp' hJ1) 0))
      (hq.comp' h11))
    (binary_mod' hrc1 (hq.comp' h11))

/-- One uniform comparison trial `uniformTrialWord` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_uniformTrialWord {α : Type} {input : α ↪ List Bool}
    {κ m n q width : α → ℕ} {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      uniformTrialWord (κ a) (m a) (n a) (q a) (width a) adversary := by
  open ComputableInPolyTime in
  unfold uniformTrialWord
  have hp1 := fst input (encList encNat)
  refine ((isPPTOn_sampleModNat hwidth hq).replicate
    (unary_mul' hm (unary_add' hn (const 1)))).bind_with ?_
  exact IsPPTOn.preprocess hadversary
    (prepare := fun p : α × List ℕ =>
      (κ p.1, encodeNatRows (unflattenRows (m p.1) (n p.1 + 1) p.2)))
    ((hκ.comp' hp1).prod <| computableInPolyTime_encodeNatRows <|
      computableInPolyTime_unflattenRows (hm.comp' hp1)
        (unary_add' (hn.comp' hp1) (const 1)) (snd input (encList encNat)))

private theorem isPPTOn_coordTrialWord {α : Type} {input : α ↪ List Bool}
    {κ n m q width j g : α → ℕ} {block : α → List (List ℕ)}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hblock : ComputableInPolyTime block input (encList (encList encNat)))
    (hj : ComputableInPolyTime j input encUnary)
    (hg : ComputableInPolyTime g input encNat)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBool fun a =>
      coordTrialWord (κ a) (n a) (m a) (q a) (width a) adversary (block a) (j a) (g a) := by
  open ComputableInPolyTime in
  unfold coordTrialWord
  have hs1 : ComputableInPolyTime (fun p : α × List ℕ => p.1) (encProd input (encList encNat))
      input := fst input (encList encNat)
  have hr1 := fst (encProd input (encList encNat)) (encList encNat)
  have hra : ComputableInPolyTime (fun p : (α × List ℕ) × List ℕ => p.1.1) _ input := hs1.comp' hr1
  exact ((isPPTOn_sampleModNat hwidth hq).replicate hn).bind_with <|
    ((isPPTOn_sampleModNat (hwidth.comp' hs1) (hq.comp' hs1)).replicate
      (hm.comp' hs1)).bind_with <| IsPPTOn.preprocess hadversary
      (prepare := fun p : (α × List ℕ) × List ℕ => (κ p.1.1, encodeNatRows
        (shiftRerandomizeRows (n p.1.1) (m p.1.1) (q p.1.1) (j p.1.1) (g p.1.1)
          (block p.1.1) p.1.2 p.2)))
      ((hκ.comp' hra).prod <| computableInPolyTime_encodeNatRows <|
        computableInPolyTime_shiftRerandomizeRows (hn.comp' hra) (hm.comp' hra) (hq.comp' hra)
          (hj.comp' hra) (hg.comp' hra) (hblock.comp' hra) ((snd _ _).comp' hr1) (snd _ _))

/-- Uniform strict PPT certificate for `reduceSearchToDecisionWord` over arbitrary unary
polynomial-time parameter schedules. -/
@[program_certificate]
theorem isPPTOn_reduceSearchToDecisionWord {α : Type} {input : α ↪ List Bool}
    {κ n m q N width : α → ℕ} {word : α → List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hadversary : IsPPT encBool adversary) :
    IsPPTOn input encBits fun a =>
      reduceSearchToDecisionWord (κ a) (n a) (m a) (q a) (N a) (width a) adversary (word a) := by
  open ComputableInPolyTime in
  unfold reduceSearchToDecisionWord reduceSearchToDecisionRows
  have hq_bin : ComputableInPolyTime q input encNat := unary_to_binary.comp' hq
  have henc_out : ComputableInPolyTime
      (fun p : (α × ℕ) × List ℕ => encList encIntBin (p.2.map Int.ofNat))
      (encProd (encProd input encUnary) (encList encUnary)) encBits :=
    (mapWithInput (snd (encProd input encUnary) (encList encUnary))
      (intBin_natCast_unary.comp' (snd _ _))).encoding_comp
  refine (IsPPTOn.countTrue (hcount := hN)
    (isPPTOn_uniformTrialWord hκ hm hn hq_bin hwidth hadversary)).bind_with
    (IsPPTOn.bind_with ?_ henc_out.isPPTOn)
  let eA := encProd input encUnary
  let eJ := encProd eA encUnary
  let eG := encProd eJ encUnary
  have hA_a : ComputableInPolyTime (fun p : α × ℕ => p.1) eA input := fst input encUnary
  have hJ_a : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.1.1) eJ input :=
    hA_a.comp' (fst eA encUnary)
  have hG_a : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × ℕ => p.1.1.1) eG input :=
    hJ_a.comp' (fst eJ encUnary)
  have hT_a : ComputableInPolyTime (fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      (encProd eG encUnary) input := hG_a.comp' (fst eG encUnary)
  refine IsPPTOn.mapMWith (element := encUnary) (output := encUnary) ?_
    (unary_range' (hn.comp' hA_a))
  refine IsPPTOn.bind_with (IsPPTOn.mapMWith (element := encUnary) (output := encUnary) ?_
    (unary_range' (hq.comp' hJ_a)))
    (poly_argmaxGuess.comp'
      (((hq.comp' (hJ_a.comp' (fst eJ (encList encUnary)))).prod
        ((snd input encUnary).comp'
          ((fst eA encUnary).comp' (fst eJ (encList encUnary))))).prod
        (snd eJ (encList encUnary)))).isPPTOn
  refine IsPPTOn.bind_with (IsPPTOn.mapMWith (element := encUnary) (output := encBool) ?_
    (unary_range' (hN.comp' hG_a))) (by fun_prop)
  have hj := (snd eA encUnary).comp' ((fst eJ encUnary).comp' (fst eG encUnary))
  have hg := (snd eJ encUnary).comp' (fst eG encUnary)
  exact isPPTOn_coordTrialWord (hκ.comp' hT_a) (hn.comp' hT_a) (hm.comp' hT_a)
    (hq_bin.comp' hT_a) (hwidth.comp' hT_a)
    (listTakeWithInput (listDropWithInput
      (computableInPolyTime_decodeZModRows (hq_bin.comp' hT_a) (hword.comp' hT_a))
      (unary_mul' (unary_add' (unary_mul' (unary_add' (unary_mul' hj (hq.comp' hT_a)) hg)
        (hN.comp' hT_a)) (snd eG encUnary)) (hm.comp' hT_a))) (hm.comp' hT_a))
    hj (unary_to_binary.comp' hg) hadversary

/-- `reduceSearchToDecisionWord` is uniformly strict PPT whenever its dimension, modulus,
repetition, and sampling-width schedules are computable in unary polynomial time and `adversary`
is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_reduceSearchToDecisionWord {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBits fun κ word =>
      reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word :=
  isPPTOn_reduceSearchToDecisionWord (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hadversary

/-! ### Statistical bridge to exact uniform residue sampling -/

/-- Exact uniform residue sampler in `ℕ` (drawing `ZMod q` uniformly and taking `ZMod.val`). -/
@[expose] noncomputable def uniformModNat (q : ℕ) [NeZero q] : ProbComp ℕ :=
  ZMod.val <$> ProbComp.uniform (ZMod q)

/-- Exact uniform residue sampling in `ℕ` is close in total variation to `ProbComp.sampleModNat`. -/
theorem closeTo_uniformModNat_sampleModNat (width q : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (uniformModNat q)) (ProbComp.eval (ProbComp.sampleModNat width q))
      ((q : ℝ≥0∞) / 2 ^ width) := by
  have h := (closeTo_uniform_sampleModNat width q).map ZMod.val
  have hleft : (PMF.uniformOfFintype (ZMod q)).map ZMod.val = ProbComp.eval (uniformModNat q) := by
    simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform]
  have hright : ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
      ZMod.val = ProbComp.eval (ProbComp.sampleModNat width q) := by
    rw [PMF.map_comp, ProbComp.eval_sampleModNat]
    simp only [PMF.map_comp, Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos q))]
  simpa only [hleft, hright] using h

/-- `OracleComp.replicate k (uniformModNat q)` evaluates to uniform `Fin k → ZMod q` mapped by
`ZMod.val`. -/
theorem eval_replicate_uniformModNat (k q : ℕ) [NeZero q] :
    ProbComp.eval (OracleComp.replicate k (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
  ProbComp.eval_replicate_of_uniform k (uniformModNat q) ZMod.val
    (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])

/-- Exact-uniform twin of `uniformTrialWord`. -/
@[expose] noncomputable def uniformTrialExact (κ m n q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) : ProbComp Bool := do
  let flat ← OracleComp.replicate (m * (n + 1)) (uniformModNat q)
  adversary κ (encodeNatRows (unflattenRows m (n + 1) flat))

/-- Exact-uniform twin of `coordTrialWord`. -/
private noncomputable def coordTrialExact (κ n m q : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    ProbComp Bool := do
  let s' ← OracleComp.replicate n (uniformModNat q)
  let r ← OracleComp.replicate m (uniformModNat q)
  adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))

/-- Exact-uniform twin of `reduceSearchToDecisionRows` (with computable `argmaxGuess`). -/
private noncomputable def reduceSearchToDecisionExactRows (κ n m q N : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (rows : List (List ℕ)) : ProbComp (List Bool) := do
  let cU ← OracleComp.countTrue N (uniformTrialExact κ m n q adversary)
  let guesses ← (List.range n).mapM fun j => do
    let counts ← (List.range q).mapM fun g => do
      let res ← (List.range N).mapM fun t =>
        coordTrialExact κ n m q adversary
          ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
      return res.count true
    return argmaxGuess q cU counts
  return encList encIntBin (guesses.map Int.ofNat)

private noncomputable def reduceSearchToDecisionExact (κ n m q N : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) : ProbComp (List Bool) :=
  reduceSearchToDecisionExactRows κ n m q N adversary (decodeZModRows q word)

/-- Total-variation closeness between `uniformTrialExact` and `uniformTrialWord`. -/
theorem closeTo_uniformTrialExact_word (κ m n q width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    CloseTo (ProbComp.eval (uniformTrialExact κ m n q adversary))
      (ProbComp.eval (uniformTrialWord κ m n q width adversary))
      ((m * (n + 1) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  simpa only [uniformTrialExact, uniformTrialWord, ProbComp.eval_bind] using
    ((closeTo_uniformModNat_sampleModNat width q).eval_replicate (m * (n + 1))).bind_left _

/-- Total-variation closeness between `OracleComp.countTrue N` of `uniformTrialExact` and
`uniformTrialWord`. -/
theorem closeTo_countTrue_uniformTrialExact_word (κ m n q N width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    CloseTo
      (ProbComp.eval (OracleComp.countTrue N (uniformTrialExact κ m n q adversary)))
      (ProbComp.eval (OracleComp.countTrue N (uniformTrialWord κ m n q width adversary)))
      ((N * (m * (n + 1)) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold OracleComp.countTrue
  simp only [ProbComp.eval_map]
  refine ((closeTo_uniformTrialExact_word κ m n q width adversary).eval_replicate N).map
    _ |>.mono ?_
  rw [Nat.cast_mul N, mul_assoc]

private theorem closeTo_coordTrialExact_word (κ n m q width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (block : List (List ℕ)) (j g : ℕ) :
    CloseTo (ProbComp.eval (coordTrialExact κ n m q adversary block j g))
      (ProbComp.eval (coordTrialWord κ n m q width adversary block j g))
      (((n + m : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold coordTrialExact coordTrialWord
  simp only [ProbComp.eval_bind]
  have hs' := (closeTo_uniformModNat_sampleModNat width q).eval_replicate n
  have hr := (closeTo_uniformModNat_sampleModNat width q).eval_replicate m
  have hbind := hs'.bind
    (f := fun s' => (ProbComp.eval (OracleComp.replicate m (uniformModNat q))).bind fun r =>
      ProbComp.eval (adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))))
    (g := fun s' => (ProbComp.eval (OracleComp.replicate m (ProbComp.sampleModNat width q))).bind
      fun r =>
      ProbComp.eval (adversary κ (encodeNatRows (shiftRerandomizeRows n m q j g block s' r))))
    fun s' _ => hr.bind_left _
  refine hbind.mono ?_
  rw [Nat.cast_add, add_mul]

private theorem closeTo_reduceSearchToDecisionExact_word (κ n m q N width : ℕ) [NeZero q]
    (adversary : ℕ → List Bool → ProbComp Bool) (word : List Bool) :
    CloseTo (ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary word))
      (ProbComp.eval (reduceSearchToDecisionWord κ n m q N width adversary word))
      (((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  unfold reduceSearchToDecisionExact reduceSearchToDecisionWord
    reduceSearchToDecisionExactRows reduceSearchToDecisionRows
  let rows := decodeZModRows q word
  let stepE (j g t : ℕ) := coordTrialExact κ n m q adversary
    ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
  let stepW (j g t : ℕ) := coordTrialWord κ n m q width adversary
    ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
  have hres (j g : ℕ) : CloseTo
      (ProbComp.eval ((List.range N).mapM (stepE j g) >>= fun res => pure (res.count true)))
      (ProbComp.eval ((List.range N).mapM (stepW j g) >>= fun res => pure (res.count true)))
      ((N * (n + m) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [ProbComp.eval_bind]
    refine ((CloseTo.eval_mapM _ _ _ (fun t => closeTo_coordTrialExact_word κ n m q width adversary
      ((rows.drop (((j * q + g) * N + t) * m)).take m) j g) (List.range N)).bind_left _).mono ?_
    rw [List.length_range, Nat.cast_mul N, mul_assoc]
  have hcounts (cU j : ℕ) : CloseTo
      (ProbComp.eval ((List.range q).mapM (fun g =>
        (List.range N).mapM (stepE j g) >>= fun res => pure (res.count true)) >>=
        fun cs => pure (argmaxGuess q cU cs)))
      (ProbComp.eval ((List.range q).mapM (fun g =>
        (List.range N).mapM (stepW j g) >>= fun res => pure (res.count true)) >>=
        fun cs => pure (argmaxGuess q cU cs)))
      ((q * (N * (n + m)) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [ProbComp.eval_bind]
    refine ((CloseTo.eval_mapM _ _ _ (hres j) (List.range q)).bind_left _).mono ?_
    rw [List.length_range, Nat.cast_mul q, mul_assoc]
  simp only [ProbComp.eval_bind]
  refine ((closeTo_countTrue_uniformTrialExact_word κ m n q N width adversary).bind fun cU _ =>
    ((CloseTo.eval_mapM _ _ _ (hcounts cU) (List.range n)).mono
      (show ((List.range n).length : ℝ≥0∞) * ((q * (N * (n + m)) : ℕ) * ((q : ℝ≥0∞) / 2 ^ width)) ≤
        ((n * (q * (N * (n + m))) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width) by
        rw [List.length_range, Nat.cast_mul n, mul_assoc])).bind_left _).mono ?_
  rw [← add_mul, ← Nat.cast_add]
  refine le_of_eq (congrArg (fun k : ℕ => (k : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) ?_)
  rw [mul_add N (m * (n + 1))]
  congr 1
  ac_rfl

/-! ### Exact equivalence between `reduceSearchToDecisionExact` and estimator trials -/

private def slotEquiv (n q : ℕ) [Fact (Nat.Prime q)] :
    Option (Fin n × ZMod q) ≃ Fin (n * q + 1) where
  toFun
    | none => ⟨n * q, Nat.lt_succ_self _⟩
    | some (j, g) => ⟨j.val * q + g.val, Nat.lt_succ_of_lt <|
        (Nat.add_lt_add_left (ZMod.val_lt g) _).trans_le
          ((Nat.add_one_mul j.val q).symm ▸ Nat.mul_le_mul_right q j.isLt)⟩
  invFun k :=
    if hk : k.val = n * q then none
    else
      have hq : 0 < q := Nat.Prime.pos Fact.out
      some (⟨k.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q n]; omega)⟩,
        ((k.val % q : ℕ) : ZMod q))
  left_inv
    | none => by simp
    | some (j, g) => by
      have hq : 0 < q := Nat.Prime.pos Fact.out
      have hlt : j.val * q + g.val < n * q :=
        (Nat.add_lt_add_left (ZMod.val_lt g) _).trans_le
          ((Nat.add_one_mul j.val q).symm ▸ Nat.mul_le_mul_right q j.isLt)
      have hdiv : (j.val * q + g.val) / q = j.val := by
        rw [Nat.mul_comm j.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt (ZMod.val_lt g), add_zero]
      simp [hlt.ne, hdiv]
  right_inv k := by
    by_cases hk : k.val = n * q
    · ext; simp [hk]
    · have hq : 0 < q := Nat.Prime.pos Fact.out
      ext
      simp only [hk, ↓reduceDIte, ZMod.val_natCast_of_lt (Nat.mod_lt k.val hq)]
      exact Nat.div_add_mod' k.val q

private def blockIndexEquiv (n q N m : ℕ) [Fact (Nat.Prime q)] :
    (Option (Fin n × ZMod q) × Fin N) × Fin m ≃ Fin (searchSamples n q N m) :=
  ((slotEquiv n q).prodCongr (Equiv.refl (Fin N))).prodCongr (Equiv.refl (Fin m)) |>.trans
    { toFun := fun ((s, t), i) =>
        ⟨(s.val * N + t.val) * m + i.val,
          (Nat.add_lt_add_left i.isLt _).trans_le <| (Nat.add_one_mul _ m).symm ▸
            Nat.mul_le_mul_right m ((Nat.add_lt_add_left t.isLt _).trans_le
              ((Nat.add_one_mul s.val N).symm ▸ Nat.mul_le_mul_right N s.isLt))⟩
      invFun := fun idx =>
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero, zero_mul] at idx; exact Fin.elim0 idx
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero] at idx; exact Fin.elim0 idx
        have hlt : idx.val / m < (n * q + 1) * N :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm m]; exact idx.isLt)
        ((⟨(idx.val / m) / N, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm N (n * q + 1)]; exact hlt)⟩,
          ⟨(idx.val / m) % N, Nat.mod_lt _ hposN⟩),
          ⟨idx.val % m, Nat.mod_lt _ hposm⟩)
      left_inv := fun ((s, t), i) => by
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ i)
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ t)
        ext
        · change (((s.val * N + t.val) * m + i.val) / m) / N = s.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_div hposm,
            Nat.div_eq_of_lt i.isLt, add_zero, Nat.mul_comm s.val N, Nat.mul_add_div hposN,
            Nat.div_eq_of_lt t.isLt, add_zero]
        · change (((s.val * N + t.val) * m + i.val) / m) % N = t.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_div hposm,
            Nat.div_eq_of_lt i.isLt, add_zero, Nat.mul_comm s.val N, Nat.mul_add_mod,
            Nat.mod_eq_of_lt t.isLt]
        · change ((s.val * N + t.val) * m + i.val) % m = i.val
          rw [Nat.mul_comm (s.val * N + t.val) m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun idx => by
        have hposm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero] at idx; exact Fin.elim0 idx
        have hposN : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [searchSamples, h, mul_zero, zero_mul] at idx; exact Fin.elim0 idx
        ext
        change ((idx.val / m / N * N + idx.val / m % N) * m + idx.val % m) = idx.val
        rw [Nat.div_add_mod' (idx.val / m) N, Nat.div_add_mod' idx.val m] }

private noncomputable def indexedBlock {n q N m : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q))
    (o : Option (Fin n × ZMod q)) (t : Fin N) : Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  fun i => P (blockIndexEquiv n q N m ((o, t), i))

private theorem sampleLaw_map_indexedBlock {n q N m : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q) :
    (sampleLaw n (searchSamples n q N m) q noise s).map indexedBlock =
      PMF.pi fun _ : Option (Fin n × ZMod q) => PMF.pi fun _ : Fin N =>
        sampleLaw n m q noise s := by
  have hpi (μ : PMF (Fin (n + 1) → ZMod q)) :
      (PMF.pi fun _ : Fin (searchSamples n q N m) => μ).map indexedBlock =
        PMF.pi fun _ : Option (Fin n × ZMod q) => PMF.pi fun _ : Fin N =>
          PMF.pi fun _ : Fin m => μ := by
    change (PMF.pi fun _ : Fin (searchSamples n q N m) => μ).map
        (Function.curry ∘ Function.curry ∘ fun b k => b (blockIndexEquiv n q N m k)) = _
    rw [← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_comp_equiv, PMF.pi_map_curry, PMF.pi_map_curry]
  rw [sampleLaw_eq_pi, hpi, sampleLaw_eq_pi]
  rfl

private theorem encList_encZMod_eq (q : ℕ) [NeZero q] (l : List (ZMod q)) :
    encList (encZMod q) l = encList encIntBin (l.map fun a => (a.val : ℤ)) := by
  rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encIntBin), List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  dsimp only [encZMod, Function.Embedding.coeFn_mk, Function.comp_def]
  rw [ZMod.cast_eq_val]

/-- Decoding `encMatrix rows cols q M` with `decodeZModRows q` recovers `(M i j).val`. -/
theorem decodeZModRows_encMatrix {rows cols q : ℕ} [Fact (Nat.Prime q)]
    (M : Matrix (Fin rows) (Fin cols) (ZMod q)) :
    decodeZModRows q (encMatrix rows cols q M) =
      List.ofFn fun i => List.ofFn fun j => (M i j).val := by
  dsimp only [decodeZModRows, encMatrix, Function.Embedding.coeFn_mk]
  rw [frames_encList, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi' : i < rows := by simpa using hi₂
  simp only [List.getElem_ofFn, Function.comp_def, frames_encList, List.getElem_map]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hj' : j < cols := by simpa using hj₂
  simp only [List.getElem_ofFn, List.getElem_map]
  dsimp only [encZMod, Function.Embedding.coeFn_mk]
  rw [decodeIntBin_encIntBin, ZMod.cast_eq_val]
  norm_cast
  exact Nat.mod_eq_of_lt (ZMod.val_lt (M ⟨i, hi'⟩ ⟨j, hj'⟩))

private theorem slice_decodeZModRows_encMatrix {n q N m : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q))
    (j : Fin n) (g : Fin q) (t : Fin N) :
    (((decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)).drop
        (((j.val * q + g.val) * N + t.val) * m)).take m) =
      List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) =>
        (indexedBlock P (some (j, (g.val : ZMod q))) t i c).val := by
  rw [decodeZModRows_encMatrix]
  let rows := List.ofFn fun idx : Fin (searchSamples n q N m) =>
    List.ofFn fun c : Fin (n + 1) => (P idx c).val
  let base := ((j.val * q + g.val) * N + t.val) * m
  have hslot : (slotEquiv n q (some (j, (g.val : ZMod q)))).val = j.val * q + g.val := by
    simp [slotEquiv, ZMod.val_natCast_of_lt g.isLt]
  have hbound : base + m ≤ rows.length := by
    have h0 : j.val * q + g.val < n * q := (Nat.add_lt_add_left g.isLt _).trans_le
      ((Nat.add_one_mul j.val q).symm ▸ Nat.mul_le_mul_right q j.isLt)
    have h1 : (j.val * q + g.val) * N + t.val < (n * q + 1) * N :=
      (Nat.add_lt_add_left t.isLt _).trans_le
        ((Nat.add_one_mul _ N).symm.le.trans (Nat.mul_le_mul_right N (Nat.lt_succ_of_lt h0)))
    rw [List.length_ofFn, searchSamples]
    dsimp only [base]
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right m h1
  have hlen : (rows.drop base |>.take m).length = m := by
    rw [List.length_take, List.length_drop]
    omega
  refine List.ext_getElem (by simpa [rows, base] using hlen) ?_
  intro i hi₁ hi₂
  have him : i < m := by simpa using hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun c hc₁ hc₂ => ?_
  have hc' : c < n + 1 := by simpa using hc₁
  simp only [List.getElem_ofFn]
  have hbi : (blockIndexEquiv n q N m ((some (j, (g.val : ZMod q)), t), ⟨i, him⟩)).val =
      base + i := by
    simp [blockIndexEquiv, hslot, base]
  exact congrArg (fun k => (P k ⟨c, hc'⟩).val) (Fin.ext hbi.symm)

/-- Unflattening `m * (n + 1)` canonical residues and encoding via `encodeNatRows` equals
`encMatrix m (n + 1) q`. -/
theorem encodeNatRows_unflattenRows {m n q : ℕ} [NeZero q]
    (flat : Fin (m * (n + 1)) → ZMod q) :
    encodeNatRows (unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val)) =
      encMatrix m (n + 1) q (fun i c => flat ⟨i.val * (n + 1) + c.val,
        (Nat.add_lt_add_left c.isLt _).trans_le
          ((Nat.add_one_mul i.val (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) i.isLt)⟩) := by
  refine encodeNatRows_eq_encMatrix _ _ (by simp [unflattenRows]) (fun row hrow => ?_)
    (fun i c => ?_)
  · simp only [unflattenRows, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) :=
      (Nat.add_one_mul i (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) hi
    refine ⟨by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega,
      fun x hx => ?_⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, _, rfl⟩ := hx
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact ZMod.val_lt _
  · have hle : i.val * (n + 1) + (n + 1) ≤ m * (n + 1) :=
      (Nat.add_one_mul i.val (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) i.isLt
    have hrowlt : i.val < (unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val)).length := by
      simp [unflattenRows, i.isLt]
    have hcollt :
        c.val < ((unflattenRows m (n + 1) (List.ofFn fun k => (flat k).val))[i.val]).length := by
      simp only [unflattenRows, List.getElem_map, List.getElem_range, List.length_take,
        List.length_drop, List.length_ofFn]
      omega
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hrowlt, Option.getD_some,
      List.getElem?_eq_getElem hcollt, Option.getD_some]
    simp only [unflattenRows, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, ZMod.natCast_zmod_val]

private theorem shiftRerandomizeRows_dot_cast {n m q : ℕ} [Fact (Nat.Prime q)]
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (s' : Fin n → ZMod q) (i : Fin m) :
    ((((List.range n).map fun c =>
      ((List.ofFn fun i : Fin m => List.ofFn fun c : Fin (n + 1) => (block i c).val).getD
        i.val []).getD (c + 1) 0 *
        (List.ofFn fun c => (s' c).val).getD c 0).sum : ℕ) : ZMod q) =
      Matrix.mulVec (fun (r' : Fin m) (c : Fin n) => block r' c.succ) s' i := by
  rw [List.sum_map_range]
  simp only [Nat.cast_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [List.getD_ofFn_eq_dite, dite_eq_left i.isLt, List.getD_ofFn_eq_dite,
    dite_eq_left (by omega : c.val + 1 < n + 1), List.getD_ofFn_eq_dite, dite_eq_left c.isLt]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl

private theorem shiftRerandomizeRows_row_mem_lt {n m q j g : ℕ} [NeZero q]
    (block : List (List ℕ)) (r₀ s' r : List ℕ)
    (hmem : r₀ ∈ shiftRerandomizeRows n m q j g block s' r) :
    r₀.length = n + 1 ∧ ∀ x ∈ r₀, x < q := by
  simp only [shiftRerandomizeRows, List.mem_map, List.mem_range] at hmem
  obtain ⟨i, _, rfl⟩ := hmem
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
  rcases hx with rfl | ⟨c, _, rfl⟩
  · exact Nat.mod_lt _ (NeZero.pos q)
  · split_ifs <;> exact Nat.mod_lt _ (NeZero.pos q)

private theorem shiftRerandomizeRows_getD_0 {n m q j g : ℕ} (block : List (List ℕ))
    (s' r : List ℕ) {i : ℕ} (hi : i < m) :
    ((shiftRerandomizeRows n m q j g block s' r).getD i []).getD 0 0 =
      ((block.getD i []).getD 0 0 +
        ((List.range n).map fun c => (block.getD i []).getD (c + 1) 0 * s'.getD c 0).sum +
        (g + s'.getD j 0) * r.getD i 0) % q := by
  simp only [shiftRerandomizeRows, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_cons_zero]

private theorem shiftRerandomizeRows_getD_succ {n m q j g : ℕ} (block : List (List ℕ))
    (s' r : List ℕ) {i c : ℕ} (hi : i < m) (hc : c < n) :
    ((shiftRerandomizeRows n m q j g block s' r).getD i []).getD (c + 1) 0 =
      if c == j then ((block.getD i []).getD (c + 1) 0 + r.getD i 0) % q
      else (block.getD i []).getD (c + 1) 0 % q := by
  simp only [shiftRerandomizeRows, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_cons_succ,
    List.getElem?_range hc]

private theorem encodeNatRows_shiftRerandomizeRows {n m q : ℕ} [Fact (Nat.Prime q)]
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (j : Fin n) (g : ZMod q)
    (s' : Fin n → ZMod q) (r : Fin m → ZMod q) :
    encodeNatRows (shiftRerandomizeRows n m q j.val g.val
        (List.ofFn fun i => List.ofFn fun c => (block i c).val)
        (List.ofFn fun c => (s' c).val) (List.ofFn fun i => (r i).val)) =
      encMatrix m (n + 1) q
        (shiftCoordinate (rerandomizeSecret block s') j (g + s' j) r) := by
  refine encodeNatRows_eq_encMatrix _ _ (by simp [shiftRerandomizeRows])
    (fun _ h => shiftRerandomizeRows_row_mem_lt _ _ _ _ h) fun i c => ?_
  refine Fin.cases ?_ (fun c => ?_) c
  · simp only [Fin.val_zero]
    rw [shiftRerandomizeRows_getD_0 _ _ _ i.isLt, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      shiftRerandomizeRows_dot_cast block s' i, List.getD_ofFn_eq_dite, dite_eq_left i.isLt,
      List.getD_ofFn_eq_dite, dite_eq_left (Nat.succ_pos n), List.getD_ofFn_eq_dite,
      dite_eq_left j.isLt, List.getD_ofFn_eq_dite, dite_eq_left i.isLt]
    simp only [ZMod.natCast_zmod_val, shiftCoordinate, rerandomizeSecret, Fin.cons_zero,
      Fin.cons_succ, add_assoc]
    rfl
  · simp only [Fin.val_succ]
    rw [shiftRerandomizeRows_getD_succ _ _ _ i.isLt c.isLt]
    by_cases hcj : c.val = j.val
    · have hfin : c = j := Fin.ext hcj
      simp only [beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add,
        shiftCoordinate, rerandomizeSecret, Fin.cons_succ, hfin]
      rw [List.getD_ofFn_eq_dite, dite_eq_left i.isLt, List.getD_ofFn_eq_dite,
        dite_eq_left (by omega : j.val + 1 < n + 1), List.getD_ofFn_eq_dite, dite_eq_left i.isLt]
      simp only [ZMod.natCast_zmod_val]
      rfl
    · have hfin : c ≠ j := fun h => hcj (congrArg Fin.val h)
      simp only [beq_iff_eq, hcj, ↓reduceIte, ZMod.natCast_mod, shiftCoordinate,
        rerandomizeSecret, Fin.cons_succ, hfin]
      rw [List.getD_ofFn_eq_dite, dite_eq_left i.isLt, List.getD_ofFn_eq_dite,
        dite_eq_left (by omega : c.val + 1 < n + 1)]
      simp only [ZMod.natCast_zmod_val]
      rfl

/-- Re-randomizing encoded matrix rows via `shiftRerandomizeRows` with `j = 0`, `g = 0`, and
empty shift vector `[]` matches `encMatrix` applied to `rerandomizeSecret block s'`. -/
theorem encodeNatRows_shiftRerandomizeRows_nil {n m q : ℕ} [Fact (Nat.Prime q)]
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (s' : Fin n → ZMod q) :
    encodeNatRows (shiftRerandomizeRows n m q 0 0
        (List.ofFn fun i => List.ofFn fun c => (block i c).val)
        (List.ofFn fun c => (s' c).val) []) =
      encMatrix m (n + 1) q (rerandomizeSecret block s') := by
  refine encodeNatRows_eq_encMatrix _ _ (by simp [shiftRerandomizeRows])
    (fun _ h => shiftRerandomizeRows_row_mem_lt _ _ _ _ h) fun i c => ?_
  refine Fin.cases ?_ (fun c => ?_) c
  · simp only [Fin.val_zero]
    rw [shiftRerandomizeRows_getD_0 _ _ _ i.isLt, List.getD_nil, mul_zero, add_zero,
      ZMod.natCast_mod, Nat.cast_add, shiftRerandomizeRows_dot_cast block s' i,
      List.getD_ofFn_eq_dite, dite_eq_left i.isLt,
      List.getD_ofFn_eq_dite, dite_eq_left (Nat.succ_pos n)]
    simp only [ZMod.natCast_zmod_val, rerandomizeSecret, Fin.cons_zero]
    rfl
  · simp only [Fin.val_succ]
    rw [shiftRerandomizeRows_getD_succ _ _ _ i.isLt c.isLt, List.getD_nil, add_zero, ite_self,
      ZMod.natCast_mod, List.getD_ofFn_eq_dite, dite_eq_left i.isLt,
      List.getD_ofFn_eq_dite, dite_eq_left (by omega : c.val + 1 < n + 1)]
    simp only [ZMod.natCast_zmod_val, rerandomizeSecret]
    rfl

/-- `uniformTrialExact` evaluates to `uniformLaw`. -/
theorem eval_uniformTrialExact (κ m n q : ℕ) [Fact (Nat.Prime q)]
    (adversary : ℕ → List Bool → ProbComp Bool) :
    ProbComp.eval (uniformTrialExact κ m n q adversary) =
      uniformLaw (fun M => adversary κ (encMatrix m (n + 1) q M)) := by
  unfold uniformTrialExact uniformLaw
  rw [ProbComp.eval_bind]
  have hrep : ProbComp.eval (OracleComp.replicate (m * (n + 1)) (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin (m * (n + 1)) → ZMod q)).map
        fun flat => List.ofFn fun k => (flat k).val :=
    eval_replicate_uniformModNat (m * (n + 1)) q
  let e : (Fin (m * (n + 1)) → ZMod q) ≃ Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
    { toFun := fun flat i c => flat ⟨i.val * (n + 1) + c.val,
        (Nat.add_lt_add_left c.isLt _).trans_le
          ((Nat.add_one_mul i.val (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) i.isLt)⟩
      invFun := fun M idx =>
        have hlt : idx.val / (n + 1) < m := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm (n + 1) m]; exact idx.isLt)
        M ⟨idx.val / (n + 1), hlt⟩ ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun flat => funext fun idx => by
        simp only [Nat.div_add_mod' idx.val (n + 1), Fin.eta]
      right_inv := fun M => by
        ext i c
        simp [Nat.mul_comm i.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt c.isLt, Nat.mod_eq_of_lt c.isLt] }
  rw [hrep, PMF.bind_map]
  exact PMF.uniformOfFintype_bind_bijective e.bijective fun flat =>
    congrArg (fun w => ProbComp.eval (adversary κ w)) (encodeNatRows_unflattenRows flat)

private theorem eval_coordTrialExact {n m q : ℕ} [Fact (Nat.Prime q)] (κ : ℕ)
    (adversary : ℕ → List Bool → ProbComp Bool)
    (block : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) (j : Fin n) (g : ZMod q) :
    ProbComp.eval (coordTrialExact κ n m q adversary
        (List.ofFn fun i => List.ofFn fun c => (block i c).val) j.val g.val) =
      ProbComp.eval
        (coordinateTrial (fun M => adversary κ (encMatrix m (n + 1) q M)) j g block) := by
  unfold coordTrialExact coordinateTrial lweSelfReduceDistinguisher
  have hs' : ProbComp.eval (OracleComp.replicate n (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform n (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  have hr : ProbComp.eval (OracleComp.replicate m (uniformModNat q)) =
      (PMF.uniformOfFintype (Fin m → ZMod q)).map fun v => List.ofFn fun i => (v i).val :=
    ProbComp.eval_replicate_of_uniform m (uniformModNat q) ZMod.val
      (by simp [uniformModNat, ProbComp.eval_map, ProbComp.eval_uniform])
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, hs', hr, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun s' => congrArg _ (funext fun r => ?_))
  exact congrArg (fun w => ProbComp.eval (adversary κ w))
    (encodeNatRows_shiftRerandomizeRows block j g s' r)

private theorem countDist_le_argmaxGuess (q cU : ℕ) (hq : 0 < q) (counts : List ℕ) :
    (∀ g < q, countDist (counts.getD g 0) cU ≤
        countDist (counts.getD (argmaxGuess q cU counts) 0) cU) ∧
      argmaxGuess q cU counts < q := by
  let rec hfold : ∀ (l : List ℕ) (init : ℕ), init < q → (∀ g ∈ l, g < q) →
      (countDist (counts.getD init 0) cU ≤
          countDist (counts.getD (l.foldl (argmaxStep (counts, cU)) init) 0) cU) ∧
        (∀ g ∈ l, countDist (counts.getD g 0) cU ≤
          countDist (counts.getD (l.foldl (argmaxStep (counts, cU)) init) 0) cU) ∧
        l.foldl (argmaxStep (counts, cU)) init < q
    | [], _, hinit, _ => ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim, hinit⟩
    | x :: xs, init, hinit, hl => by
      have hxs : ∀ g ∈ xs, g < q := fun g hg => hl g (List.mem_cons_of_mem x hg)
      dsimp only [List.foldl_cons, argmaxStep]
      split_ifs with hlt
      · obtain ⟨h1, h2, h3⟩ := hfold xs x (hl x (List.mem_cons_self ..)) hxs
        exact ⟨hlt.le.trans h1, fun g hg => (List.mem_cons.mp hg).elim (· ▸ h1) (h2 g), h3⟩
      · obtain ⟨h1, h2, h3⟩ := hfold xs init hinit hxs
        exact ⟨h1, fun g hg => (List.mem_cons.mp hg).elim (· ▸ (not_lt.mp hlt).trans h1) (h2 g), h3⟩
  obtain ⟨_, hmax, hlt⟩ := hfold (List.range q) 0 hq (fun _ => List.mem_range.mp)
  exact ⟨fun g hg => hmax g (List.mem_range.mpr hg), hlt⟩

private theorem argmaxGuess_eq_of_close {n q N : ℕ} [Fact (Nat.Prime q)]
    (X : Option (Fin n × ZMod q) → Fin N → Bool) (s : Fin n → ZMod q) {pR pU : ℝ}
    (hnone : |(trueCount (X none) : ℝ) - N * pU| < N * |pR - pU| / 4)
    (hsome : ∀ j g, |(trueCount (X (some (j, g))) : ℝ) - N * (if g = s j then pR else pU)| <
      N * |pR - pU| / 4) :
    ∀ j : Fin n,
      argmaxGuess q (trueCount (X none))
        (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) = (s j).val := by
  intro j
  let counts := List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))
  obtain ⟨hmax, hlt⟩ :=
    countDist_le_argmaxGuess q (trueCount (X none)) (Nat.Prime.pos Fact.out) counts
  have hget (g : ℕ) (hg : g < q) : counts.getD g 0 = trueCount (X (some (j, (g : ZMod q)))) := by
    simp [counts, hg]
  let w : ZMod q := (argmaxGuess q (trueCount (X none)) counts : ZMod q)
  suffices w = s j by simpa [w, ZMod.val_natCast_of_lt hlt] using congrArg ZMod.val this
  by_contra hne
  have hc : |(trueCount (X (some (j, s j))) : ℝ) - N * pR| < N * |pR - pU| / 4 := by
    simpa only [↓reduceIte] using hsome j (s j)
  have hw : |(trueCount (X (some (j, w))) : ℝ) - N * pU| < N * |pR - pU| / 4 := by
    simpa only [hne, ↓reduceIte] using hsome j w
  have hle_nat := hmax (s j).val (ZMod.val_lt _)
  rw [hget _ (ZMod.val_lt _), ZMod.natCast_zmod_val, hget _ hlt] at hle_nat
  have hle : |(trueCount (X (some (j, s j))) : ℝ) - trueCount (X none)| ≤
      |(trueCount (X (some (j, w))) : ℝ) - trueCount (X none)| := by
    simpa only [countDist_cast] using
      (by exact_mod_cast hle_nat : (countDist _ _ : ℝ) ≤ countDist _ _)
  have hN : |(N : ℝ) * pR - N * pU| = N * |pR - pU| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have h1 := abs_sub_comm (N * pU) (trueCount (X none) : ℝ) ▸
    abs_sub_le (trueCount (X (some (j, w))) : ℝ) (N * pU) (trueCount (X none))
  have h2 := abs_sub_comm (N * pR) (trueCount (X (some (j, s j))) : ℝ) ▸
    abs_sub_le (N * pR) (trueCount (X (some (j, s j)))) (N * pU)
  linarith [abs_sub_le (trueCount (X (some (j, s j))) : ℝ) (trueCount (X none)) (N * pU)]

/-- Sum of `Bool.toNat` over `Fin N` equals `trueCount`. -/
theorem sum_toNat_eq_trueCount {N : ℕ} (x : Fin N → Bool) :
    (∑ i : Fin N, (x i).toNat) = trueCount x := by
  unfold trueCount
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> rfl

/-- Counting `true` in `List.ofFn x` equals `trueCount x`. -/
theorem list_count_ofFn_true {N : ℕ} (x : Fin N → Bool) :
    (List.ofFn x).count true = trueCount x := by
  simpa only [BitString.weight_eq_sum_toNat, sum_toNat_eq_trueCount] using
    (BitString.count_true_ofFn x).trans (BitString.weight_eq_sum_toNat x)

private theorem encIntBin_map_ofFn_eq_encZModVec {n q : ℕ} [Fact (Nat.Prime q)]
    (gs : Fin n → ℕ) (s : Fin n → ZMod q) :
    (encList encIntBin ((List.ofFn gs).map Int.ofNat) = encZModVec n q s) ↔
      ∀ j : Fin n, gs j = (s j).val := by
  dsimp only [encZModVec, Function.Embedding.coeFn_mk]
  rw [encList_encZMod_eq, EmbeddingLike.apply_eq_iff_eq]
  simp only [List.map_ofFn, Function.comp_def]
  constructor
  · intro h j
    have hj := congrArg (fun l : List ℤ => l.getD j.val 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some] at hj
    exact Int.ofNat.inj hj
  · intro h
    congr 1; funext j
    simp [h j]

private theorem eval_reduceSearchToDecisionExact_block {n m q : ℕ} [Fact (Nat.Prime q)]
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ)
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q)) :
    ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary
        (encMatrix (searchSamples n q N m) (n + 1) q P)) =
      (PMF.pi fun _ : Fin N =>
          uniformLaw fun M => adversary κ (encMatrix m (n + 1) q M)).bind fun xU =>
        (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          ProbComp.eval (coordinateTrial (fun M => adversary κ (encMatrix m (n + 1) q M))
            j (g.val : ZMod q) (indexedBlock P (some (j, (g.val : ZMod q))) t))).bind fun Xc =>
          PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount xU)
              (List.ofFn fun g : Fin q => trueCount (Xc j g))).map Int.ofNat)) := by
  let D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  let rows := decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)
  let tr (j g t : ℕ) := coordTrialExact κ n m q adversary
    ((rows.drop (((j * q + g) * N + t) * m)).take m) j g
  unfold reduceSearchToDecisionExact reduceSearchToDecisionExactRows
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [ProbComp.eval_countTrue, eval_uniformTrialExact]
  simp_rw [sum_toNat_eq_trueCount]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun xU => ?_)
  have htrial (j : Fin n) (g : Fin q) :
      ProbComp.eval ((List.range N).mapM (tr j.val g.val)) =
        (PMF.pi fun t : Fin N => ProbComp.eval
          (coordinateTrial D j (g.val : ZMod q)
            (indexedBlock P (some (j, (g.val : ZMod q))) t))).map
          List.ofFn := by
    rw [ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi]
    refine congrArg (PMF.map List.ofFn) (congrArg PMF.pi (funext fun t => ?_))
    dsimp only [tr, rows]
    rw [slice_decodeZModRows_encMatrix]
    simpa only [ZMod.val_natCast_of_lt g.isLt] using
      eval_coordTrialExact κ adversary (indexedBlock P (some (j, (g.val : ZMod q))) t)
        j (g.val : ZMod q)
  have hcounts (j : Fin n) :
      ProbComp.eval ((List.range q).mapM fun g =>
          (List.range N).mapM (tr j.val g) >>= fun res => pure (res.count true)) =
        (PMF.pi fun g : Fin q => PMF.pi fun t : Fin N => ProbComp.eval
          (coordinateTrial D j (g.val : ZMod q)
            (indexedBlock P (some (j, (g.val : ZMod q))) t))).map
          (fun Xjg => List.ofFn fun g : Fin q => trueCount (Xjg g)) :=
    ProbComp.eval_mapM_range_map q _ _ (fun _ => trueCount) fun g => by
      rw [ProbComp.eval_bind, htrial j g, PMF.bind_map]
      simp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure (list_count_ofFn_true x))
  have hguesses := ProbComp.eval_mapM_range_map n
    (fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
      ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
        (indexedBlock P (some (j, (g.val : ZMod q))) t)))
    (fun j => (List.range q).mapM (fun g =>
        (List.range N).mapM (tr j g) >>= fun res => pure (res.count true)) >>=
      fun cs => pure (argmaxGuess q (trueCount xU) cs))
    (fun _ Xjg => argmaxGuess q (trueCount xU) (List.ofFn fun g : Fin q => trueCount (Xjg g)))
    (fun j => by rw [ProbComp.eval_bind, hcounts j, PMF.bind_map]; rfl)
  change (ProbComp.eval ((List.range n).mapM _)).bind _ = _
  rw [hguesses, PMF.bind_map]
  rfl

private noncomputable def estimatorKernel {n m q : ℕ} [Fact (Nat.Prime q)]
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) (N : ℕ)
    (o : Option (Fin n × ZMod q))
    (B : Fin N → Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : PMF (Fin N → Bool) :=
  match o with
  | none => PMF.pi fun _ : Fin N => uniformLaw D
  | some (j, g) => PMF.pi fun t : Fin N => ProbComp.eval (coordinateTrial D j g (B t))

private theorem pi_option_split_eval {n m q : ℕ} [Fact (Nat.Prime q)]
    (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool) (N : ℕ)
    (B : Option (Fin n × ZMod q) → Fin N → Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :
    (PMF.pi fun _ : Fin N => uniformLaw D).bind (fun xU =>
      (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
        ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
          (B (some (j, (g.val : ZMod q))) t))).bind fun Xc =>
        PMF.pure (encList encIntBin
          ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount xU)
            (List.ofFn fun g : Fin q => trueCount (Xc j g))).map Int.ofNat))) =
      (PMF.pi fun o => estimatorKernel D N o (B o)).bind
        fun X => PMF.pure (encList encIntBin
          ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
            (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
            Int.ofNat)) := by
  let K (o : Option (Fin n × ZMod q)) := estimatorKernel D N o (B o)
  let e : Option (Fin n × Fin q) ≃ Option (Fin n × ZMod q) :=
    { toFun := Option.map fun (j, g) => (j, (g.val : ZMod q)),
      invFun := Option.map fun (j, g) => (j, ⟨g.val, ZMod.val_lt g⟩),
      left_inv := fun x => by
        cases x with | none => rfl | some p => simp [Nat.mod_eq_of_lt p.2.isLt],
      right_inv := fun x => by cases x with | none => rfl | some p => simp }
  rw [show (PMF.pi fun o => K o).bind _ = (PMF.pi fun k : Option (Fin n × Fin q) => K (e k)).bind
      (fun X' => PMF.pure (encList encIntBin ((List.ofFn fun j : Fin n =>
        argmaxGuess q (trueCount (X' none))
          (List.ofFn fun g : Fin q => trueCount (X' (some (j, g))))).map Int.ofNat))) by
      rw [← Probability.PMF.pi_map_piCongrLeft_symm K e, PMF.bind_map]
      rfl,
    Probability.PMF.pi_option_eq_bind (fun k => K (e k)), PMF.bind_bind]
  refine congrArg _ (funext fun xU => ?_)
  have hcurry : PMF.pi (fun j : Fin n => PMF.pi fun g : Fin q =>
      PMF.pi fun t : Fin N => ProbComp.eval (coordinateTrial D j (g.val : ZMod q)
        (B (some (j, (g.val : ZMod q))) t))) =
      (PMF.pi fun a : Fin n × Fin q => K (e (some a))).map Function.curry :=
    (Probability.PMF.pi_map_curry fun a : Fin n × Fin q => K (e (some a))).symm
  rw [PMF.bind_map, hcurry, PMF.bind_map]
  rfl

private theorem eval_reduceSearchToDecisionExact (n m q : ℕ) [Fact (Nat.Prime q)]
    (κ : ℕ) (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ)
    (s : Fin n → ZMod q) :
    (sampleLaw n (searchSamples n q N m) q noise s).bind
        (fun P => ProbComp.eval (reduceSearchToDecisionExact κ n m q N adversary
          (encMatrix (searchSamples n q N m) (n + 1) q P))) =
      (PMF.pi fun o => PMF.pi fun _ : Fin N =>
        estimatorLaw noise (fun M => adversary κ (encMatrix m (n + 1) q M)) s o).bind fun X =>
          PMF.pure (encList encIntBin
            ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
              (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
              Int.ofNat)) := by
  let D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  have hK (o : Option (Fin n × ZMod q)) :
      (PMF.pi fun _ : Fin N => sampleLaw n m q noise s).bind (estimatorKernel D N o) =
        PMF.pi fun _ : Fin N => estimatorLaw noise D s o := by
    rcases o with _ | ⟨j, g⟩
    · exact PMF.bind_const _ _
    · change (PMF.pi fun _ : Fin N => sampleLaw n m q noise s).bind
          (fun B => PMF.pi fun t : Fin N => ProbComp.eval (coordinateTrial D j g (B t))) = _
      rw [← Probability.PMF.pi_bind (fun _ : Fin N => sampleLaw n m q noise s)
        (fun _ M => ProbComp.eval (coordinateTrial D j g M))]
      exact congrArg PMF.pi (funext fun _ => sampleLaw_bind_coordinateTrial noise D s j g)
  rw [show (sampleLaw n (searchSamples n q N m) q noise s).bind _ =
      ((sampleLaw n (searchSamples n q N m) q noise s).map indexedBlock).bind (fun B =>
        (PMF.pi fun o => estimatorKernel D N o (B o)).bind fun X => PMF.pure (encList encIntBin
          ((List.ofFn fun j : Fin n => argmaxGuess q (trueCount (X none))
            (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q)))))).map
            Int.ofNat))) by
    rw [PMF.bind_map]
    exact congrArg _ (funext fun P => (eval_reduceSearchToDecisionExact_block κ adversary N P).trans
      (pi_option_split_eval D N (indexedBlock P))),
    sampleLaw_map_indexedBlock, ← PMF.bind_bind, ← Probability.PMF.pi_bind]
  exact congrArg (fun ν : ∀ o, PMF (Fin N → Bool) => (PMF.pi ν).bind _) (funext hK)

/-- Search LWE game with a fixed secret `s : Fin n → ZMod q`. -/
@[expose] noncomputable def fixedSecretSearchGame (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (s : Fin n → ZMod q)
    (solver : List Bool → ProbComp (List Bool)) : PMF Bool :=
  (sampleLaw n m q noise s).bind fun P =>
    (ProbComp.eval (solver (encMatrix m (n + 1) q P))).map fun w =>
      decide (w = encZModVec n q s)

/-- `searchGame` averages `fixedSecretSearchGame` over a uniform secret `s : Fin n → ZMod q`. -/
theorem searchGame_eq_bind_fixedSecretSearchGame (n m q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (solver : List Bool → ProbComp (List Bool)) :
    searchGame n m q noise solver =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        fixedSecretSearchGame n m q noise s solver := by
  simp only [searchGame, fixedSecretSearchGame, sampleLaw, PMF.map, pmf_norm]

private theorem fixedSecretSearchGame_reduceSearchToDecisionExact_eq {n m q : ℕ}
    [Fact (Nat.Prime q)] (κ : ℕ) (noise : PMF (ZMod q))
    (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ) (s : Fin n → ZMod q) :
    (PMF.pi fun o => PMF.pi fun _ : Fin N =>
      estimatorLaw noise (fun M => adversary κ (encMatrix m (n + 1) q M)) s o).bind (fun X =>
        PMF.pure (decide (∀ j : Fin n,
          argmaxGuess q (trueCount (X none))
            (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) =
            (s j).val))) =
      fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionExact κ n m q N adversary) := by
  have hev := eval_reduceSearchToDecisionExact n m q κ noise adversary N s
  have hev_map := congrArg (PMF.map fun w => decide (w = encZModVec n q s)) hev
  rw [PMF.map_bind, PMF.map_bind] at hev_map
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, encIntBin_map_ofFn_eq_encZModVec]
    at hev_map
  simpa only [fixedSecretSearchGame, sampleLaw, PMF.map, pmf_norm] using hev_map.symm

private theorem searchGame_exact_false_le {n m q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (D : Matrix (Fin m) (Fin (n + 1)) (ZMod q) → ProbComp Bool)
    (N : ℕ) (s : Fin n → ZMod q) :
    ((PMF.pi fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o).map
      fun X => decide (∀ j : Fin n,
        argmaxGuess q (trueCount (X none))
          (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) =
          (s j).val)) false ≤
      ENNReal.ofReal ((n * q + 1) * (2 * Real.exp (-(N * |(realLaw noise D true).toReal -
        (uniformLaw D true).toReal| ^ 2) / 8))) := by
  set pR := (realLaw noise D true).toReal
  set pU := (uniformLaw D true).toReal
  rw [PMF.map_decide_apply_false,
    ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  set μ := PMF.pi fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o
  let E (o : Option (Fin n × ZMod q)) : Set (Option (Fin n × ZMod q) → Fin N → Bool) :=
    {X | N * |pR - pU| / 4 ≤ |(trueCount (X o) : ℝ) - N * (estimatorLaw noise D s o true).toReal|}
  have hpre : {X | ¬ ∀ j : Fin n, argmaxGuess q (trueCount (X none))
      (List.ofFn fun g : Fin q => trueCount (X (some (j, (g.val : ZMod q))))) = (s j).val} ⊆
      ⋃ o ∈ Finset.univ, E o := fun X hX => by
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, not_exists, Set.mem_ofPred_eq,
      not_le, E] at hnot
    exact hX (argmaxGuess_eq_of_close X s (pR := pR) (pU := pU)
      (by simpa [estimatorLaw] using hnot none)
      (fun j g => by by_cases hg : g = s j <;> simpa [estimatorLaw, hg] using hnot (some (j, g))))
  have hE (o : Option (Fin n × ZMod q)) :
      (μ.toOuterMeasure (E o)).toReal ≤ 2 * Real.exp (-(N * |pR - pU| ^ 2) / 8) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith [PMF.toOuterMeasure_toReal_le_one μ (E o)]
    have h := Probability.PMF.iid_bool_count_far_le (N := N) hN (estimatorLaw noise D s o)
      (ε := N * |pR - pU| / 4) (by positivity)
    rw [← Probability.PMF.pi_map_eval
      (fun o => PMF.pi fun _ : Fin N => estimatorLaw noise D s o) o,
      PMF.toOuterMeasure_map_apply] at h
    refine h.trans_eq (congrArg (fun t => 2 * Real.exp t) ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
    ring
  calc (μ.toOuterMeasure _).toReal
      ≤ ∑ o, (μ.toOuterMeasure (E o)).toReal :=
        (PMF.toOuterMeasure_toReal_mono μ hpre).trans
          (Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ E)
    _ ≤ ∑ _o : Option (Fin n × ZMod q), 2 * Real.exp (-(N * |pR - pU| ^ 2) / 8) :=
        Finset.sum_le_sum fun o _ => hE o
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod,
          Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

/-- Convert a `CloseTo` bound of the form `(A : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)` between two
Boolean games into a real bound on their difference in success probability. -/
theorem closeTo_succProb_abs_sub_le {p₁ p₂ : PMF Bool} {A q width : ℕ}
    (h : CloseTo p₁ p₂ ((A : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width))) :
    |(Game.succProbability p₁ : ℝ) - Game.succProbability p₂| ≤
      (A : ℝ) * ((q : ℝ) / 2 ^ width) := by
  let ε : ℝ := (A : ℝ) * ((q : ℝ) / 2 ^ width)
  have hε : 0 ≤ ε := by positivity
  have hENN : ((A : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) = ENNReal.ofReal ε := by
    dsimp only [ε]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    simp [ENNReal.ofReal_pow]
  have hdiff := (hENN ▸ h).abs_toReal_sub_le hε {true}
  rwa [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability, ← Game.coe_succProbability] at hdiff

/-- Fixed-secret finite-budget success bound for the exact-uniform computable-argmax twin
`reduceSearchToDecisionExact`. -/
private theorem fixedSecretSearchGame_reduceSearchToDecisionExact_ge {n m q : ℕ}
    [Fact (Nat.Prime q)] {noise : PMF (ZMod q)} (s : Fin n → ZMod q)
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N : ℕ) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          (adversary κ))
        (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
          (adversary κ)) : ℝ) ^ 2) / 8)) ≤
      Game.succProbability (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionExact κ n m q N adversary)) := by
  set D := fun M : Matrix (Fin m) (Fin (n + 1)) (ZMod q) => adversary κ (encMatrix m (n + 1) q M)
  set B := (n * q + 1) * (2 * Real.exp (-(N * |(realLaw noise D true).toReal -
    (uniformLaw D true).toReal| ^ 2) / 8))
  have hB : 0 ≤ B := by positivity
  set game := fixedSecretSearchGame n (searchSamples n q N m) q noise s
    (reduceSearchToDecisionExact κ n m q N adversary) with hgame
  simp only [Game.coe_advantage, Game.coe_succProbability, distinguishingGame_eq_bind,
    realEnsemble, uniformEnsemble, pmf_norm]
  change 1 - B ≤ (game true).toReal
  have hfalse : game false ≤ ENNReal.ofReal B := by
    rw [hgame, ← fixedSecretSearchGame_reduceSearchToDecisionExact_eq κ noise adversary N s]
    exact searchGame_exact_false_le noise D N s
  linarith [PMF.toReal_false_eq_one_sub game, ENNReal.toReal_le_of_le_ofReal hB hfalse]

/-- Fixed-secret finite-budget search success bound for the computable PPT reduction
`reduceSearchToDecisionWord`. -/
theorem fixedSecretSearchGame_reduceSearchToDecisionWord_ge {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)} (s : Fin n → ZMod q)
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N width : ℕ) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
          (distinguishingGame
            (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            (adversary κ))
          (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
            (adversary κ)) : ℝ) ^ 2) / 8)) -
        ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionWord κ n m q N width adversary)) := by
  have hclose : CloseTo
      (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionExact κ n m q N adversary))
      (fixedSecretSearchGame n (searchSamples n q N m) q noise s
        (reduceSearchToDecisionWord κ n m q N width adversary))
      (((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
    simp only [fixedSecretSearchGame]
    refine CloseTo.bind_right _ fun P _ => ?_
    exact (closeTo_reduceSearchToDecisionExact_word κ n m q N width adversary _).map _
  have hdiff := closeTo_succProb_abs_sub_le hclose
  have hexact := fixedSecretSearchGame_reduceSearchToDecisionExact_ge s κ adversary N (m := m)
    (noise := noise)
  linarith [(abs_le.mp hdiff).right]

/-- Concrete finite-budget search success bound for the computable PPT reduction
`reduceSearchToDecisionWord`, combining the Hoeffding bound for `reduceSearchToDecisionExact` with
the total-variation approximation error from `ProbComp.sampleModNat`. -/
theorem searchToDecisionWord {n m q : ℕ} [Fact (Nat.Prime q)] {noise : PMF (ZMod q)}
    (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool) (N width : ℕ) :
    1 - (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
          (distinguishingGame
            (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            (adversary κ))
          (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
            (adversary κ)) : ℝ) ^ 2) / 8)) -
        ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionWord κ n m q N width adversary)) := by
  let B : ℝ := (n * q + 1) * (2 * Real.exp (-(N * (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ) ^ 2) / 8)) +
    ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)
  have hB : 0 ≤ B := by positivity
  have hfalse : searchGame n (searchSamples n q N m) q noise
      (reduceSearchToDecisionWord κ n m q N width adversary) false ≤ ENNReal.ofReal B := by
    rw [searchGame_eq_bind_fixedSecretSearchGame]
    refine PMF.bind_apply_le_on_support _ fun s _ => ?_
    have hsucc := fixedSecretSearchGame_reduceSearchToDecisionWord_ge s κ adversary N width
      (m := m) (noise := noise)
    rw [Game.coe_succProbability] at hsucc
    rw [ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hB]
    linarith [PMF.toReal_false_eq_one_sub (fixedSecretSearchGame n (searchSamples n q N m) q noise s
      (reduceSearchToDecisionWord κ n m q N width adversary))]
  have hto := ENNReal.toReal_le_of_le_ofReal hB hfalse
  rw [Game.coe_succProbability]
  linarith [PMF.toReal_false_eq_one_sub (searchGame n (searchSamples n q N m) q noise
    (reduceSearchToDecisionWord κ n m q N width adversary))]

/-- Exponential tail bound `Real.exp (-(k + j : ℕ)) ≤ ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k)⁻¹`. -/
theorem exp_neg_nat_add_le_inv_two_pow (k j : ℕ) :
    Real.exp (-((k + j : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
  refine (Real.exp_le_half_pow (k + j) le_rfl).trans_eq ?_
  rw [pow_add, one_div, inv_pow, inv_pow, mul_comm]

/-- Combined exponential-polynomial tail bound
`(a + 1) * (2 * Real.exp (-(a + (k + 4)))) ≤ (1 / 8) * (2 ^ k)⁻¹`. -/
theorem exp_mul_add_le_inv_two_pow (a : ℝ) (k : ℕ) :
    (a + 1) * (2 * Real.exp (-(a + ((k + 4 : ℕ) : ℝ)))) ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  have h1 : (a + 1) * Real.exp (-a) ≤ 1 := by
    have ha := Real.add_one_le_exp a
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos a)).mpr ha
  have h2 := exp_neg_nat_add_le_inv_two_pow k 4
  calc (a + 1) * (2 * Real.exp (-(a + ((k + 4 : ℕ) : ℝ))))
      = ((a + 1) * Real.exp (-a)) * (2 * Real.exp (-((k + 4 : ℕ) : ℝ))) := by
          rw [neg_add, Real.exp_add, ← mul_assoc 2, mul_comm 2 (Real.exp (-a)),
            mul_assoc (Real.exp (-a)), ← mul_assoc (a + 1)]
    _ ≤ 1 * (2 * (((2 : ℝ) ^ 4)⁻¹ * ((2 : ℝ) ^ k)⁻¹)) :=
          mul_le_mul h1 (by gcongr) (by positivity) (by positivity)
    _ = (1 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [one_mul, ← mul_assoc]
          norm_num

/-- Total-variation arithmetic bound `(a : ℝ) * (b / 2 ^ (b + a + k)) ≤ (2 ^ k)⁻¹`. -/
theorem nat_pair_div_two_pow_le (a b k : ℕ) :
    (a : ℝ) * ((b : ℝ) / 2 ^ (b + a + k)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have hprod : (a * b : ℕ) ≤ 2 ^ (b + a) := by
    calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + a) := by rw [← Nat.pow_add, add_comm]
  have hpow : (2 : ℝ) ^ (b + a + k) = (2 : ℝ) ^ (b + a) * (2 : ℝ) ^ k := by rw [pow_add]
  have hden : (a * b : ℝ) ≤ (2 : ℝ) ^ (b + a) := by exact_mod_cast hprod
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (a : ℝ) * b ≤ (2 : ℝ) ^ (b + a) := hden
    _ = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (b + a) * (2 : ℝ) ^ k) := by
        have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
    _ = ((2 : ℝ) ^ k)⁻¹ * 2 ^ (b + a + k) := by rw [hpow]

/-- Total-variation arithmetic bound
`((N * A : ℕ) : ℝ) * (q / 2 ^ (q + N + A + k + 4)) ≤ (1 / 16) * (2 ^ k)⁻¹`. -/
theorem nat_prod_div_two_pow_le (N A q k : ℕ) :
    ((N * A : ℕ) : ℝ) * ((q : ℝ) / 2 ^ (q + N + A + k + 4)) ≤ (1 / 16 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  have hprod : (N * A * q : ℕ) ≤ 2 ^ (q + N + A) := by
    calc N * A * q ≤ 2 ^ N * 2 ^ A * 2 ^ q :=
          Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
            Nat.lt_two_pow_self.le
      _ = 2 ^ (q + N + A) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show N + A + q = q + N + A by omega]
  have hpow : (2 : ℝ) ^ (q + N + A + k + 4) = (2 : ℝ) ^ (q + N + A) * (16 * (2 : ℝ) ^ k) := by
    rw [show q + N + A + k + 4 = (q + N + A) + (4 + k) by omega,
      pow_add _ (q + N + A), pow_add _ 4]
    norm_num
  have hden : (N * A * q : ℝ) ≤ (2 : ℝ) ^ (q + N + A) := by exact_mod_cast hprod
  rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc ((N : ℝ) * A) * q ≤ (2 : ℝ) ^ (q + N + A) := by simpa only [mul_assoc] using hden
    _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (q + N + A) * (16 * (2 : ℝ) ^ k)) := by
        rw [mul_left_comm ((1 / 16 : ℝ) * ((2 : ℝ) ^ k)⁻¹), mul_mul_mul_comm,
          one_div_mul_cancel (by norm_num : (16 : ℝ) ≠ 0),
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), mul_one, mul_one]
    _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ k)⁻¹ * 2 ^ (q + N + A + k + 4) := by rw [hpow]

/-- Any non-negligible `ℝ≥0` function exceeds `(c * (κ + 1) ^ d)⁻¹` for infinitely many `κ`,
with `0 < c`. -/
theorem exists_poly_upper_pos {f : ℕ → ℝ≥0} (hf : ¬ Negligible f) :
    ∃ c d : ℕ, 0 < c ∧ ∃ᶠ κ : ℕ in atTop, ((c * (κ + 1) ^ d : ℕ) : ℝ)⁻¹ < (f κ : ℝ) := by
  rw [negligible_iff_eventually_le_inv_polynomial] at hf
  push Not at hf
  obtain ⟨p, hp, hpos, hfreq⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  have hc_pos : 0 < c := by
    have h0 := hcd 0
    have hp0 := hpos 0
    simp only [zero_add, one_pow, mul_one] at h0
    omega
  refine ⟨c, d, hc_pos, hfreq.mono fun κ hκ => ?_⟩
  have hle : (p κ : ℝ) ≤ (c * (κ + 1) ^ d : ℕ) := by exact_mod_cast hcd κ
  have hp0 : (0 : ℝ) < p κ := Nat.cast_pos.mpr (hpos κ)
  rw [one_div] at hκ
  exact (inv_anti₀ hp0 hle).trans_lt hκ

/-- Canonical amplification trial count `C ^ 2 * (8 * (n * q + κ + 4))` turning distinguishing
advantage at least `C⁻¹` into Hoeffding error at most `2 / 5`. -/
@[expose] def searchAmpTrials (n q κ C : ℕ) : ℕ :=
  C ^ 2 * (8 * (n * q + κ + 4))

/-- Canonical sampling bit width `q + N + (m * (n + 1) + n * q * (n + m)) + κ + 4` keeping
total-variation error from `ProbComp.sampleModNat` at most `1 / 16`. -/
@[expose] def searchAmpWidth (n m q κ N : ℕ) : ℕ :=
  q + N + (m * (n + 1) + n * q * (n + m)) + κ + 4

/-- `searchAmpTrials` is computable in unary polynomial time whenever its inputs are. -/
theorem computableInPolyTime_searchAmpTrials {α : Type} {input : α ↪ List Bool}
    {n q t C : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hC : ComputableInPolyTime C input encUnary) :
    ComputableInPolyTime (fun a => searchAmpTrials (n a) (q a) (t a) (C a))
      input encUnary := by
  open ComputableInPolyTime in
  exact unary_mul' ((unary_pow 2).comp' hC)
    (unary_mul' (const 8) (unary_add' (unary_add' (unary_mul' hn hq) ht) (const 4)))

/-- `searchAmpWidth` is computable in unary polynomial time whenever its inputs are. -/
theorem computableInPolyTime_searchAmpWidth {α : Type} {input : α ↪ List Bool}
    {n m q t N : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun a => searchAmpWidth (n a) (m a) (q a) (t a) (N a))
      input encUnary := by
  open ComputableInPolyTime in
  exact unary_add' (unary_add' (unary_add' (unary_add' hq hN)
    (unary_add' (unary_mul' hm (unary_add' hn (const 1)))
      (unary_mul' (unary_mul' hn hq) (unary_add' hn hm)))) ht) (const 4)

/-- `searchSamples` is computable in unary polynomial time whenever its inputs are. -/
theorem computableInPolyTime_searchSamples {α : Type} {input : α ↪ List Bool}
    {n q N m : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encUnary)
    (hN : ComputableInPolyTime N input encUnary)
    (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun a => searchSamples (n a) (q a) (N a) (m a))
      input encUnary := by
  open ComputableInPolyTime in
  exact unary_mul' (unary_mul' (unary_add' (unary_mul' hn hq) (const 1)) hN) hm

/-- Hoeffding tail bound for `searchAmpTrials`: when `0 < C` and `C⁻¹ ≤ adv`,
`(n * q + 1) * (2 * exp (-(searchAmpTrials n q t C * adv ^ 2) / 8)) ≤ (1 / 8) * 2 ^ (-t)`. -/
theorem searchAmp_hoeffding_le {n q t C : ℕ} {adv : ℝ} (hC : 0 < C) (hinv : (C : ℝ)⁻¹ ≤ adv) :
    (n * q + 1 : ℝ) * (2 * Real.exp (-((searchAmpTrials n q t C : ℝ) * adv ^ 2) / 8)) ≤
      (1 / 8 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
  have hadv_sq : ((n * q + t + 4 : ℕ) : ℝ) ≤ (searchAmpTrials n q t C : ℝ) * adv ^ 2 / 8 := by
    have h1 : 1 ≤ (C : ℝ) * adv := by
      have hinv' : 1 / (C : ℝ) ≤ adv := by rw [one_div]; exact hinv
      have h1' : 1 ≤ adv * C := (div_le_iff₀ (by positivity)).mp hinv'
      linarith
    have h2 : 1 ≤ (C : ℝ) ^ 2 * adv ^ 2 := by
      simpa only [mul_pow, one_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hmul : ((n * q + t + 4 : ℕ) : ℝ) * 8 ≤ (searchAmpTrials n q t C : ℝ) * adv ^ 2 := by
      calc ((n * q + t + 4 : ℕ) : ℝ) * 8
          = 1 * (8 * ((n * q + t + 4 : ℕ) : ℝ)) := by rw [one_mul, mul_comm]
        _ ≤ ((C : ℝ) ^ 2 * adv ^ 2) * (8 * ((n * q + t + 4 : ℕ) : ℝ)) := by gcongr
        _ = (searchAmpTrials n q t C : ℝ) * adv ^ 2 := by
            dsimp only [searchAmpTrials]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_right_comm]
    linarith
  have heq : (n * q : ℝ) + ((t + 4 : ℕ) : ℝ) = ((n * q + t + 4 : ℕ) : ℝ) := by
    rw [Nat.add_assoc (n * q) t 4, Nat.cast_add (n * q), Nat.cast_mul]
  have hle : Real.exp (-((searchAmpTrials n q t C : ℝ) * adv ^ 2) / 8) ≤
      Real.exp (-((n * q : ℝ) + ((t + 4 : ℕ) : ℝ))) :=
    Real.exp_le_exp.mpr (by rw [← heq] at hadv_sq; linarith)
  calc (n * q + 1 : ℝ) * (2 * Real.exp (-((searchAmpTrials n q t C : ℝ) * adv ^ 2) / 8))
      ≤ (n * q + 1 : ℝ) * (2 * Real.exp (-((n * q : ℝ) + ((t + 4 : ℕ) : ℝ)))) := by gcongr
    _ ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := exp_mul_add_le_inv_two_pow (n * q : ℝ) t

/-- Amplified concrete search-to-decision bound: when `0 < C` and `adversary κ` achieves
distinguishing advantage at least `C⁻¹` between `realEnsemble` and `uniformEnsemble`, choosing
`N = searchAmpTrials n q κ C` and `width = searchAmpWidth n m q κ N` gives Hoeffding error at most
`2 / 5` and total-variation error at most `1 / 16`, so `reduceSearchToDecisionWord` succeeds with
probability at least `43 / 80`. -/
theorem fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord {n m q κ C : ℕ}
    [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hC : 0 < C)
    (hinv : (C : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ)) :
    (43 / 80 : ℝ) ≤ Game.succProbability (searchGame n
        (searchSamples n q (searchAmpTrials n q κ C) m) q noise
      (reduceSearchToDecisionWord κ n m q (searchAmpTrials n q κ C)
        (searchAmpWidth n m q κ (searchAmpTrials n q κ C)) adversary)) := by
  let N := searchAmpTrials n q κ C
  let width := searchAmpWidth n m q κ N
  let adv : ℝ := Game.advantage
    (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ))
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      (adversary κ))
  have hinv_le : ((2 : ℝ) ^ κ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hhoeff : (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) ≤ 2 / 5 :=
    (searchAmp_hoeffding_le hC hinv).trans (by linarith)
  have htv' : ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      1 / 16 :=
    (nat_prod_div_two_pow_le N (m * (n + 1) + n * q * (n + m)) q κ).trans (by linarith)
  have hbound : (1 : ℝ) - (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) -
      ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      Game.succProbability (searchGame n (searchSamples n q N m) q noise
        (reduceSearchToDecisionWord κ n m q N width adversary)) :=
    searchToDecisionWord (n := n) (m := m) (q := q) (noise := noise) κ adversary N width
  exact le_trans (by linarith) hbound

/-- Any uniform strict PPT decision distinguisher with non-negligible advantage yields an efficient
uniform strict PPT search adversary violating `PrimeSearchLWE` on a unary polynomial-time
sample schedule. -/
private theorem not_primeSearchLWE_of_nonnegl_advantage (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (adversary : ℕ → List Bool → ProbComp Bool) (hadversary : IsPPT encBool adversary)
    (hnonnegl : ¬ Negligible fun κ => Game.advantage
      (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
      (distinguishingGame (uniformEnsemble n m q κ) (adversary κ))) :
    ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ¬ PrimeSearchLWE n M q noise := by
  obtain ⟨c, d, hc_pos, hfreq⟩ := exists_poly_upper_pos hnonnegl
  let N (κ : ℕ) : ℕ := searchAmpTrials (n κ) (q κ) κ (c * (κ + 1) ^ d)
  let width (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m κ) (q κ) κ (N κ)
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  have hN : ComputableInPolyTime N encUnary encUnary :=
    computableInPolyTime_searchAmpTrials hn hq (by fun_prop) (by fun_prop)
  have hwidth : ComputableInPolyTime width encUnary encUnary :=
    computableInPolyTime_searchAmpWidth hn hm hq (by fun_prop) hN
  have hM : ComputableInPolyTime M encUnary encUnary :=
    computableInPolyTime_searchSamples hn hq hN hm
  refine ⟨M, hM, fun hsearch => ?_⟩
  let red : ℕ → List Bool → ProbComp (List Bool) :=
    fun κ word => reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word
  have hred : IsPPT encBits red := isPPT_reduceSearchToDecisionWord hn hm hq hN hwidth hadversary
  have hev : ∀ᶠ κ : ℕ in atTop,
      (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤ 1 / 4 := by
    filter_upwards [negligible_iff_eventually_le_inv_pow.mp (hsearch red hred) 1,
      eventually_ge_atTop 4] with κ hκ hκ4
    have h1 : (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤
        1 / (κ : ℝ) := by
      simpa only [pow_one, one_div] using (by exact_mod_cast hκ :
        (Game.succProbability (searchGame (n κ) (M κ) (q κ) (noise κ) (red κ)) : ℝ) ≤
          (1 / (κ : ℝ) ^ 1))
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hκ4))
  obtain ⟨κ, hadv, hsucc⟩ := (hfreq.and_eventually hev).exists
  have hquarter := fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord (noise κ)
    adversary (by positivity : 0 < c * (κ + 1) ^ d) hadv.le
  linarith

/-- Average-case search-to-decision step for prime-modulus LWE after `[Regev2009]` Lemma 4.2
(p. 31, May 2, 2009 author PDF), under the novel uniform-secret negligible-success assumption
`PrimeSearchLWE` (worst-case Lemma 4.2 remains open, tracked in #1213; no `CslibFrontierResults/`
registration is claimed).

When `n`, `m`, and `q` (`q` prime) are computable in unary polynomial time and `PrimeSearchLWE`
holds across all unary polynomial-time sample schedules `M`, `PrimeDecisionLWE n m q noise` follows
for uniform secrets `Fin (n κ) → ZMod (q κ)` by Hoeffding amplification over
`searchSamples (n κ) (q κ) (N κ) (m κ)` samples with `ProbComp.sampleModNat` width `width κ`. -/
theorem primeDecisionLWE_of_primeSearchLWE (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hsearch : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      PrimeSearchLWE n M q noise) :
    PrimeDecisionLWE n m q noise := by
  intro adversary hadversary
  by_contra hnonnegl
  obtain ⟨M, hM, hnot⟩ :=
    not_primeSearchLWE_of_nonnegl_advantage n m q noise hn hm hq adversary hadversary hnonnegl
  exact hnot (hsearch M hM)

end Cslib.Crypto.PrimeLWE
