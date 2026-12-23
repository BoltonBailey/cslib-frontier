/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.Sumcheck.Words
public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Interactive.ToIP
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
public import Mathlib.Algebra.Field.ZMod

/-!
# Word-level sumcheck rounds over prime fields

Shared word-level machinery for interactive proofs built from sumcheck rounds and line reductions
over `ZMod p` with a binary modulus `p`, used by the GKR word verifier
(`CslibFrontier.Computability.Interactive.GKR.Verifier`) and the repeated-squaring word verifier
(`CslibFrontier.Computability.Interactive.GKR.MatrixPowerIP`).

* **Residue codecs.** Prover polynomials of degree at most `D` are read as `D + 1` fixed-width
  binary residues (`decodeResidues`, `polyLimit`); field challenges are drawn with
  `coinBits p M` fair coins (`sampleModNat`), and `lineMod` computes points on a line modulo `p`.
* **Native round programs.** `sumcheckStep` reads one degree-`2` round polynomial, sends a sampled
  challenge and advances a `Sumcheck.WordState`; `polyChallengeRound_ppt` and
  `iterate_sumcheckStep_ppt` give strict oracle-polynomial-time bounds, and
  `polyChallengeRound_queryBounds` / `sumcheckStep_queryBounds` give prover-independent query-count
  and verifier-message-length budgets.
* **Exact simulation.** `runWith_sumcheckStage_eq` shows that iterated `sumcheckStep` simulates the
  library's bundled sumcheck rounds through `runWordState`, up to sampler closeness
  (`closeTo_sumcheckSamplers`, `mul_div_coinBits_le`).
* **Honest-prover validity.** `validStrat_bundleRounds` and `suppSub_sumcheckSamplers` certify
  honest sumcheck prover strategies and sampler supports for `runWordState` and
  `acceptProb_wordVerifierWith_honestWordProver`.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState encWordState encWordState_mk_polyTime encWordState_challenges_polyTime
  encWordState_ok_polyTime encWordState_claim_polyTime)
open Polynomial (evalCoeffListMod)
open scoped ENNReal

/-! ### Residue codecs and line points -/

/-- Fair-coin bit width `2 * (log₂ p + 1) + (log₂ (M + 1) + 1)` per modular field sample. -/
def coinBits (p M : ℕ) : ℕ :=
  2 * (Nat.log 2 p + 1) + (Nat.log 2 (M + 1) + 1)

/-- Binary bit width `Nat.log 2 p + 1` of one residue modulo `p`. -/
@[expose] def elemWidth (p : ℕ) : ℕ :=
  Nat.log 2 p + 1

/-- Bit-length limit `(D + 1) * elemWidth p` read from each prover message of degree at most `D`. -/
def polyLimit (p D : ℕ) : ℕ :=
  (D + 1) * elemWidth p

/-- Modular line point `y + t * (w - y) mod p` on `Fin k` coordinates represented as a `k`-element
list of residues below `p`. -/
@[expose] def lineMod (p k : ℕ) (y w : List ℕ) (t : ℕ) : List ℕ :=
  if p = 0 then List.replicate k 0
  else (List.range k).map fun j =>
    (y.getD j 0 + t * subModNat p (w.getD j 0) (y.getD j 0)) % p

/-- Decode a prover bit word as `D + 1` binary residues modulo `p` (`[]` when `p = 0`). -/
def decodeResidues (p D : ℕ) (word : List Bool) : List ℕ :=
  if p = 0 then []
  else (listRows (D + 1) (elemWidth p) word).map fun row => binaryValue row % p

/-- Encode a list of residues `< p` into concatenated `elemWidth p`-bit big-endian words. -/
@[expose] def encodeResidues (p : ℕ) (l : List ℕ) : List Bool :=
  l.flatMap (binaryWord (elemWidth p))

/-- `lineMod p k y w t` has length `k`. -/
theorem length_lineMod (p k : ℕ) (y w : List ℕ) (t : ℕ) :
    (lineMod p k y w t).length = k := by
  unfold lineMod
  split_ifs <;> simp

/-- Every coordinate of `lineMod p k y w t` is a residue below `p`. -/
theorem mem_lineMod_lt {p k : ℕ} (hp : 0 < p) (y w : List ℕ) (t : ℕ) :
    ∀ v ∈ lineMod p k y w t, v < p := fun v hv => by
  simp only [lineMod, hp.ne', ↓reduceIte, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨_, _, rfl⟩
  exact Nat.mod_lt _ hp

/-- `lineMod` computes the point at `t` of the line from `y` to `w` over `ZMod p`. -/
theorem vecOfList_lineMod {p k : ℕ} [Fact p.Prime] (y w : List ℕ) (t : ℕ) :
    vecOfList p k (lineMod p k y w t) =
      GKR.line (vecOfList p k y) (vecOfList p k w) (t : ZMod p) := by
  funext j
  simp only [vecOfList, lineMod, NeZero.ne p, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_subModNat]
  rfl

private theorem length_decodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) (word : List Bool) :
    (decodeResidues p D word).length = D + 1 := by
  simp [decodeResidues, hp.ne']

private theorem listRow_encodeResidues {p : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, a < p) (i : ℕ) :
    listRow (elemWidth p) i (encodeResidues p l) =
      if h : i < l.length then binaryWord (elemWidth p) l[i]
      else List.replicate (elemWidth p) false := by
  induction l generalizing i with
  | nil => simp [listRow, encodeResidues]
  | cons a l ih =>
    have ha : (binaryWord (elemWidth p) a).length = elemWidth p :=
      length_binaryWord ((hl a List.mem_cons_self).trans (Nat.lt_pow_succ_log_self (by decide) p))
    cases i with
    | zero => simp [listRow, encodeResidues, List.append_assoc, List.take_left' ha]
    | succ i =>
      simpa [listRow, encodeResidues, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' ha] using ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) i

/-- Encoding a list of residues below `max p 1` produces `l.length * elemWidth p` bits. -/
theorem length_encodeResidues {p : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < max p 1) :
    (encodeResidues p l).length = l.length * elemWidth p := by
  have hlt (a : ℕ) (ha : a ∈ l) : a < 2 ^ elemWidth p :=
    (hl a ha).trans (max_lt (Nat.lt_pow_succ_log_self (by decide) p)
      (Nat.one_lt_two_pow (by simp [elemWidth])))
  simp only [encodeResidues, List.length_flatMap]
  rw [List.map_congr_left fun a ha => length_binaryWord (hlt a ha), List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- Decoding the truncated `encodeResidues p l` recovers `l` padded with zeros to `D + 1`
entries. -/
theorem decodeResidues_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) {l : List ℕ}
    (hl : ∀ a ∈ l, a < p) (hlen : l.length ≤ D + 1) :
    decodeResidues p D ((encodeResidues p l).take (polyLimit p D)) =
      (List.range (D + 1)).map fun i => l.getD i 0 := by
  rw [List.take_of_length_le (by
      rw [length_encodeResidues fun a ha => (hl a ha).trans_le (le_max_left p 1), polyLimit]
      exact Nat.mul_le_mul_right _ hlen)]
  simp only [decodeResidues, hp.ne', ↓reduceIte, listRows, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, listRow_encodeResidues l hl]
  split_ifs with hi
  · simp [binaryValue_binaryWord, Nat.mod_eq_of_lt (hl _ (List.getElem_mem hi)),
      List.getD_eq_getElem?_getD, hi]
  · have hzero : binaryValue (List.replicate (elemWidth p) false) = 0 := by
      simpa [binaryValue] using binaryValue_replicate_false_append (elemWidth p) []
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi), hzero]

/-- Untruncated `decodeResidues` recovers exact canonical residues `< p` of length `D + 1`. -/
theorem decodeResidues_encodeResidues_eq {p : ℕ} (D : ℕ) {cs : List ℕ}
    (hlen : cs.length = D + 1) (hlt : ∀ c ∈ cs, c < p) :
    decodeResidues p D (encodeResidues p cs) = cs := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (hlt cs[0] (List.getElem_mem (by omega)))
  rw [← List.take_of_length_le (i := polyLimit p D) (l := encodeResidues p cs) (by
        rw [length_encodeResidues fun a ha => (hlt a ha).trans_le (le_max_left p 1),
          polyLimit, hlen]),
    decodeResidues_encodeResidues hp D hlt hlen.le]
  exact List.ext_getElem (by simp [hlen]) fun i _ hi => by simp [List.getD_eq_getElem?_getD, hi]

/-- Decoding the truncated `encodeResidues p cs` preserves the polynomial over `ZMod p`. -/
theorem ofNatCoeffList_decodeResidues_take_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ)
    {cs : List ℕ} (hcs_lt : ∀ c ∈ cs, c < p) (hcs_len : cs.length ≤ D + 1) :
    Polynomial.ofNatCoeffList p (decodeResidues p D ((encodeResidues p cs).take (polyLimit p D))) =
      Polynomial.ofNatCoeffList p cs := by
  rw [decodeResidues_encodeResidues hp D hcs_lt hcs_len]
  ext k
  by_cases hk : k < D + 1
  · simp only [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    cases cs[k]? <;> simp
  · simp [Polynomial.ofNatCoeffList,
      List.getElem?_eq_none (by simp; omega : (List.range (D + 1)).length ≤ k),
      List.getElem?_eq_none (by omega : cs.length ≤ k)]

/-! ### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

/-- The residue bit width `elemWidth p` is polynomial-time computable in unary. -/
lemma elemWidth_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => elemWidth (p x)) encIn encUnary := by
  polytime [elemWidth]

private lemma polyLimit_pt {γ : Type} {encIn : γ ↪ List Bool} {p D : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary) :
    ComputableInPolyTime (fun x => polyLimit (p x) (D x)) encIn encUnary := by
  polytime [polyLimit, elemWidth]

/-- The coin width `coinBits p M` is polynomial-time computable in unary. -/
lemma coinBits_pt {γ : Type} {enc : γ ↪ List Bool} {p M : γ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hM : ComputableInPolyTime M enc encNat) :
    ComputableInPolyTime (fun x => coinBits (p x) (M x)) enc encUnary := by
  realize_ppt [coinBits]

attribute [local fun_prop] computableInPolyTime_subModNat in
/-- `lineMod` is polynomial-time computable. -/
lemma lineMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p k t : γ → ℕ} {y w : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNatList)
    (hw : ComputableInPolyTime w encIn encNatList)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => lineMod (p x) (k x) (y x) (w x) (t x)) encIn encNatList := by
  realize_ppt [lineMod]

/-- `decodeResidues` is polynomial-time computable. -/
lemma decodeResidues_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D : γ → ℕ} {word : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun x => decodeResidues (p x) (D x) (word x)) encIn encNatList := by
  realize_ppt [decodeResidues, elemWidth]

/-- `encodeResidues` is polynomial-time computable. -/
lemma encodeResidues_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hl : ComputableInPolyTime l encIn encNatList) :
    ComputableInPolyTime (fun x => encodeResidues (p x) (l x)) encIn encBits :=
  flatMapToBitsWithInput hl (binaryWord_polyTime (elemWidth_pt (by polytime)) (by polytime))

end PolyTime

/-! ### Native sumcheck rounds -/

/-- One sumcheck round of GKR on binary modulus `p` and coin width `coinWidth`: read the degree-`2`
prover polynomial `g`, draw a challenge `r ← sampleModNat coinWidth p`, send `encNat r`, verify
`g(0) + g(1) ≡ sc.claim (mod p)`, and update the challenge list and claim. -/
@[expose] noncomputable def sumcheckStep (p coinWidth : ℕ) (sc : WordState) :
    FunctionOracleComp Unit WordState := do
  let raw ← List.take (polyLimit p 2) <$> ProbOracleComp.query ((), [])
  let r ← ProbOracleComp.sample (sampleModNat coinWidth p)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
  let rs := decodeResidues p 2 raw
  return sc.advance p rs r

section Runtime

open ComputableInPolyTime

private lemma sampleModNat_support_size_le {coinWidth p r : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleModNat coinWidth p)).support) :
    (encNat r).length ≤ (encNat p).length + coinWidth + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  supp_cases hr [sampleModNat] with ⟨x, hx, rfl⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.mod_zero]
    exact (Nat.size_le.2 ((ProbComp.mem_support_sampleBinaryNat_iff coinWidth x).mp hx)).trans
      (by omega)
  · exact (Nat.size_le_size (Nat.mod_lt _ hp).le).trans (by omega)

/-- The value of `evalCoeffListMod p z l` has at most one more bit than `p`. -/
lemma evalCoeffListMod_size_le {p z : ℕ} {l : List ℕ} :
    (encNat (evalCoeffListMod p z l)).length ≤ (encNat p).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have h := Polynomial.evalCoeffListMod_lt p z l
  exact (Nat.size_le_size (by omega : evalCoeffListMod p z l ≤ p)).trans (Nat.le_succ _)

/-- Shared PPT wrapper for a GKR polynomial-challenge round: query the prover for a
degree-`deg u` polynomial modulo `p u`, sample a field challenge with `cw u` coins, send it,
and run `post`. -/
lemma polyChallengeRound_ppt {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {p deg cw : α → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hdeg : ComputableInPolyTime deg encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    {post : (((α × List Bool) × ℕ) × List Bool) → FunctionOracleComp Unit β}
    (hpost : IsOraclePPTOn (encProd (encProd (encProd encIn encBits) encNat) encBits) encOut post) :
    IsOraclePPTOn encIn encOut (fun u => do
      let raw ← List.take (polyLimit (p u) (deg u)) <$> ProbOracleComp.query ((), [])
      let r ← ProbOracleComp.sample (sampleModNat (cw u) (p u))
      let ack ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
      post (((u, raw), r), ack)) := by
  have hlim := polyLimit_pt hp hdeg
  have hmod : IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  realize_ppt

/-- Shared prover-independent query-count and verifier-message-length budget for a GKR
polynomial-challenge round: querying for a prover polynomial and announcing a sampled challenge
modulo `p > 0` adds `2` queries of bit-length at most `cap` (given `(encNat p).length ≤ cap`). -/
theorem polyChallengeRound_queryBounds {p cw lim n cap : ℕ} {α : Type}
    (hp : 0 < p) (hm : (encNat p).length ≤ cap)
    {cont : List Bool → ℕ → FunctionOracleComp Unit α}
    (hcnt : ∀ raw r, (cont raw r).IsQueryBounded n)
    (hmsg : ∀ raw, ∀ r < p,
      (cont raw r).QueriesSatisfy fun req : Unit × List Bool => req.2.length ≤ cap) :
    let step : FunctionOracleComp Unit α := do
      let raw ← List.take lim <$> ProbOracleComp.query ((), [])
      let r ← ProbOracleComp.sample (sampleModNat cw p)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
      cont raw r
    step.IsQueryBounded (2 + n) ∧
      step.QueriesSatisfy fun req : Unit × List Bool => req.2.length ≤ cap := by
  have hlt {r : ℕ} (hr : r ∈ OracleComp.support
      (ProbOracleComp.sample (sampleModNat cw p) : FunctionOracleComp Unit ℕ)) : r < p :=
    lt_of_mem_support_sampleModNat hp (by rwa [ProbOracleComp.support_sample] at hr)
  refine ⟨by
      rw [show 2 + n = n + 1 + 1 by omega]
      exact ProbOracleComp.isCostBounded_query_map_bind (n := n + 1) fun raw =>
        ProbOracleComp.isCostBounded_sample_bind fun r =>
          ProbOracleComp.isCostBounded_query_map_bind (n := n) fun _ => hcnt raw r,
    OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query (by simp)))
      fun raw => OracleComp.IsCostBounded.bind_on_support (m := 0)
        (ProbOracleComp.QueriesSatisfy.sample _) fun r hr =>
        OracleComp.QueriesSatisfy.bind ((OracleComp.queriesSatisfy_map_iff _ _).mpr
          (ProbOracleComp.QueriesSatisfy.query
            ((length_encNat_mono (hlt hr).le).trans hm)))
          fun _ => hmsg raw r (hlt hr)⟩

/-- One native sumcheck step makes at most `2` external queries, each of bit-length at most `cap`
whenever `(encNat p).length ≤ cap`. -/
theorem sumcheckStep_queryBounds {p cw cap : ℕ} (hp : 0 < p) (hm : (encNat p).length ≤ cap)
    (sc : WordState) :
    (sumcheckStep p cw sc).IsQueryBounded 2 ∧
      (sumcheckStep p cw sc).QueriesSatisfy fun req : Unit × List Bool => req.2.length ≤ cap :=
  polyChallengeRound_queryBounds hp hm (fun _ _ => .pure _ 0) fun _ _ _ => .pure _

private lemma sumcheckStep_ppt :
    IsOraclePPTOn (encProd (encProd encNat encUnary) encWordState) encWordState
      (fun pair : (ℕ × ℕ) × WordState => sumcheckStep pair.1.1 pair.1.2 pair.2) := by
  have hmod : IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  realize_ppt [sumcheckStep, polyLimit, decodeResidues, elemWidth]

/-- Iterating `k` native sumcheck rounds from a state without challenges runs in strict
oracle-polynomial time, for a binary modulus `p`, a unary coin width `cw` and a unary round count
`k`. -/
lemma iterate_sumcheckStep_ppt {α : Type} {encIn : α ↪ List Bool} {p cw k : α → ℕ}
    {init : α → WordState}
    (hp : ComputableInPolyTime p encIn encNat) (hcw : ComputableInPolyTime cw encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encWordState)
    (hnil : ∀ a, (init a).challenges = []) :
    IsOraclePPTOn encIn encWordState
      (fun a => OracleComp.iterate (k a) (sumcheckStep (p a) (cw a)) (init a)) := by
  let scInv (a : α) (j : ℕ) (sc : WordState) : Prop :=
    sc.challenges.length = j ∧
      (∀ v ∈ sc.challenges, (encNat v).length ≤ (encNat (p a)).length + cw a + 1) ∧
      (encNat sc.claim).length ≤ (encNat (p a)).length + (encWordState (init a)).length + 1
  have hpbp := hp.polyBounded_length
  have hpbinit := hinit.polyBounded_length
  exact (IsOraclePPTOn.iterateWith_spec hk hinit
    (sumcheckStep_ppt.preprocess (prepare := fun q : α × WordState => ((p q.1, cw q.1), q.2))
      (by realize_ppt)) scInv
    (fun a => ⟨by simp [hnil a], fun _ hv => by simp [hnil a] at hv,
      (Sumcheck.encWordState_claim_length_le (init a)).trans (by omega)⟩)
    (fun a j sc _ hsc next hnext => by
      supp_cases hnext [sumcheckStep, WordState.advance] with ⟨raw, -, r, hr, _, -, rfl⟩
      refine ⟨by simp [hsc.1], fun v hv => (List.mem_append.mp hv).elim (hsc.2.1 v) fun h =>
        List.mem_singleton.mp h ▸ sampleModNat_support_size_le
          ((Set.ext_iff.mp (ProbOracleComp.support_sample _) _).mp hr),
        evalCoeffListMod_size_le.trans (by omega)⟩)
    (size := fun a =>
      2 * (k a * (2 * ((encNat (p a)).length + cw a + 1) + 1)) +
      2 * ((encNat (p a)).length + (encWordState (init a)).length + 1) + 16)
    (by growth_poly)
    (fun a j sc hj hsc => by
      have hB1 := length_encList_le_mul encNat (hsc.1.le.trans hj) hsc.2.1
      have hB2 := hsc.2.2
      generalize (encWordState (init a)).length = E at hB2 ⊢
      enc_len [Sumcheck.encWordState_apply, Sumcheck.encWordStateFields])).1

end Runtime

/-! ### Exact simulation, sampler closeness, and honest-prover validity -/

section Correctness

/-- Decode a truncated bit word into a univariate polynomial over `ZMod p` of degree at most `D`. -/
noncomputable def decodePoly (p : ℕ) [Fact p.Prime] (D : ℕ) (word : List Bool) :
    Polynomial (ZMod p) :=
  Polynomial.ofCoeffList ((decodeResidues p D word).map Nat.cast)

/-- Encode the coefficients `X^0, …, X^D` of a polynomial over `ZMod p` as fixed-width big-endian
binary residues. -/
noncomputable def encodePoly (p : ℕ) [Fact p.Prime] (D : ℕ) (g : Polynomial (ZMod p)) :
    List Bool :=
  encodeResidues p ((g.coeffsBelow (D + 1)).map ZMod.val)

/-- Word-level prover codec for univariate polynomials of degree at most `D` over `ZMod p`. -/
@[expose] noncomputable def polyProverCodec (p : ℕ) [Fact p.Prime] (D : ℕ) :
    ProverCodec (Polynomial (ZMod p)) :=
  ProverCodec.ofTotal (encodePoly p D) (decodePoly p D) 0 (polyLimit p D)

/-- Challenge codec for single field elements in `ZMod p` represented as binary naturals. -/
@[expose] noncomputable def fieldChallengeCodec (p : ℕ) : ChallengeCodec (ZMod p) where
  encode x := encNat x.val
  decode w := (Decoder.nat.decode w : ZMod p)

/-- The binary codec of field challenges decodes every encoded element back to itself. -/
theorem fieldChallengeCodec_lawful {p : ℕ} [NeZero p] :
    (fieldChallengeCodec p).Lawful := fun x => by
  simp only [fieldChallengeCodec, Decoder.nat.decode_enc, ZMod.natCast_zmod_val]

/-- A decoded prover polynomial has degree at most `D`. -/
theorem natDegree_decodePoly_le {p : ℕ} [Fact p.Prime] (D : ℕ) (word : List Bool) :
    (decodePoly p D word).natDegree ≤ D :=
  (Polynomial.natDegree_ofCoeffList_le _).trans <| by
    rw [List.length_map, length_decodeResidues (Nat.Prime.pos Fact.out)]; omega

/-- Evaluating a decoded prover polynomial at a natural number is `evalCoeffListMod` on the
decoded residues. -/
theorem eval_decodePoly {p : ℕ} [Fact p.Prime] (D : ℕ) (word : List Bool) (z : ℕ) :
    (decodePoly p D word).eval (z : ZMod p) =
      ((evalCoeffListMod p z (decodeResidues p D word) : ℕ) : ZMod p) := by
  rw [decodePoly, Polynomial.natCast_evalCoeffListMod]

/-- Encoding a polynomial of degree at most `D` and decoding the truncated word recovers it. -/
theorem decodePoly_take_encodePoly {p : ℕ} [Fact p.Prime] {D : ℕ}
    {g : Polynomial (ZMod p)} (hdeg : g.natDegree ≤ D) :
    decodePoly p D ((encodePoly p D g).take (polyLimit p D)) = g := by
  have h1 := ofNatCoeffList_decodeResidues_take_encodeResidues (Nat.Prime.pos Fact.out) D
    (cs := (g.coeffsBelow (D + 1)).map ZMod.val)
    (fun a ha => by rcases List.mem_map.mp ha with ⟨c, _, rfl⟩; exact ZMod.val_lt c) (by simp)
  simpa only [encodePoly, decodePoly, Polynomial.ofNatCoeffList, List.map_map, Function.comp_def,
    ZMod.natCast_zmod_val, List.map_id',
    Polynomial.ofCoeffList_coeffsBelow (by omega : g.natDegree < D + 1)] using h1

/-- Word codecs for `k` sumcheck rounds of degree `2` over `ZMod p`. -/
noncomputable def sumcheckCodecs (p : ℕ) [Fact p.Prime] :
    (k : ℕ) → RoundCodecs (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
  | 0 => ()
  | k + 1 => roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ())

/-- Challenge samplers for `k` sumcheck rounds drawing from `Nat.cast <$> sampleModNat ℓ p`. -/
noncomputable def sumcheckSamplersApprox (p ℓ : ℕ) [Fact p.Prime] :
    (k : ℕ) → PerChallenge ProbComp (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
  | 0 => ()
  | k + 1 => PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (Sumcheck.roundSpec (ZMod p))
      (sumcheckSamplersApprox p ℓ k) (Nat.cast <$> sampleModNat ℓ p, ())

private theorem runWordState_bundle {s : Spec} {Θ : Type} {S₁ S₂ : Θ → Type}
    (smpFull : PerChallenge ProbComp s)
    (V : (θ : Θ) → Verifier OracleSpec.empty s (S₁ θ) (S₂ θ))
    (codecs : RoundCodecs s) (smp : PerChallenge ProbComp s) (θ : Θ) (x? : Option (S₁ θ)) :
    runWordState (Verifier.bundle smpFull V) codecs smp (x?.map (Sigma.mk θ)) =
      (Option.map (Sigma.mk θ)) <$> runWordState (V θ) codecs smp x? := by
  simp only [runWordState, Functor.map_map]
  congr 1 with ⟨ok, τ⟩ : 1
  cases ok <;> cases x? <;> simp [Verifier.outputOn_bundle]

/-- The sumcheck claim of round `j` carried by a native round state that has passed all checks. -/
@[expose] def toSumcheckClaim? (p j : ℕ) (sc : WordState) :
    Option (Sumcheck.Claim (ZMod p) j) :=
  if sc.ok then some ⟨vecOfList p j sc.challenges, (sc.claim : ZMod p)⟩ else none

/-- Two sequential programs have the same projected outcome law if their first stages agree up
to `proj` and their continuations agree on every possible first result. -/
theorem runWith_map_bind_eq {α β γ₁ γ₂ δ State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool))
    (p₁ : FunctionOracleComp Unit α) (p₂ : FunctionOracleComp Unit β) (proj : α → β)
    (k₁ : α → FunctionOracleComp Unit γ₁) (k₂ : β → FunctionOracleComp Unit γ₂)
    (out₁ : γ₁ → δ) (out₂ : γ₂ → δ) (s : State)
    (hp : (ProbOracleComp.runWith respond p₁ s).map (Prod.map proj id) =
      ProbOracleComp.runWith respond p₂ s)
    (hk : ∀ a ∈ OracleComp.support p₁, ∀ s',
      (ProbOracleComp.runWith respond (k₁ a) s').map (Prod.map out₁ id) =
        (ProbOracleComp.runWith respond (k₂ (proj a)) s').map (Prod.map out₂ id)) :
    (ProbOracleComp.runWith respond (p₁ >>= k₁) s).map (Prod.map out₁ id) =
      (ProbOracleComp.runWith respond (p₂ >>= k₂) s).map (Prod.map out₂ id) := by
  simp only [ProbOracleComp.runWith_bind, PMF.map_bind, ← hp, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun x hx =>
    hk x.1 (ProbOracleComp.mem_support_of_mem respond hx) x.2

/-- Appending a single residue `r` to a length-`j` list extends `vecOfList` by `Fin.snoc`. -/
theorem vecOfList_append_singleton {p j : ℕ} {xs : List ℕ}
    (hlen : xs.length = j) (r : ℕ) :
    vecOfList p (j + 1) (xs ++ [r]) = Fin.snoc (vecOfList p j xs) (r : ZMod p) := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · simp [vecOfList, List.getD_eq_getElem?_getD, hlen]
  · simp only [vecOfList, Fin.snoc_castSucc, Fin.val_castSucc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show (k' : ℕ) < xs.length by omega)]

/-- The first `k` residues of a point in `ZMod p ^ (k + k)` form its left half. -/
theorem vecOfList_take_castAdd {p k : ℕ} (xs : List ℕ) :
    vecOfList p k (xs.take k) = vecOfList p (k + k) xs ∘ Fin.castAdd k := by
  funext j
  simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]

/-- The residues `k` to `2 * k - 1` of a point in `ZMod p ^ (k + k)` form its right half. -/
theorem vecOfList_drop_natAdd {p k : ℕ} (xs : List ℕ) :
    vecOfList p k ((xs.drop k).take k) = vecOfList p (k + k) xs ∘ Fin.natAdd k := by
  funext j
  simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt,
    List.getElem?_drop, Nat.add_comm]

/-- Splitting `vecOfList p (k + l) (xs ++ ys)` at `k` gives `Fin.append` of the two halves. -/
theorem vecOfList_append {p k l : ℕ} {xs : List ℕ} (hxs : xs.length = k) (ys : List ℕ) :
    vecOfList p (k + l) (xs ++ ys) = Fin.append (vecOfList p k xs) (vecOfList p l ys) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [vecOfList, Fin.append_left, Fin.val_castAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show (j : ℕ) < xs.length by omega)]
  · simp only [vecOfList, Fin.append_right, Fin.val_natAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show xs.length ≤ k + (j : ℕ) by omega), hxs,
      Nat.add_sub_cancel_left]

/-- Every possible output of `sampleModNat cw p` is a residue below `p`. -/
theorem val_natCast_of_mem_sampleModNat {p cw t : ℕ} (hp : 0 < p)
    (ht : t ∈ (ProbComp.eval (sampleModNat cw p)).support) : ((t : ZMod p)).val = t := by
  supp_cases ht [sampleModNat]
  exact ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)

private theorem runWith_sumcheckStep_eq {p coinWidth n j : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (sc : WordState) (hlen : sc.challenges.length = j)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (sumcheckStep p coinWidth sc) s).map
        (Prod.map (toSumcheckClaim? p (j + 1)) id) =
      ProbOracleComp.runWith respond
        (runWordState (Sumcheck.round 2 P j).verifier
          (polyProverCodec p 2, fieldChallengeCodec p, ())
          (Nat.cast <$> sampleModNat coinWidth p, ())
          (toSumcheckClaim? p j sc)) s := by
  simp only [sumcheckStep, runWordState, runWordRounds, runWith_norm, pmf_norm, fieldChallengeCodec]
  congr 1 with ⟨raw, s₁⟩ : 1
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [val_natCast_of_mem_sampleModNat (Nat.Prime.pos Fact.out) hr]
  congr 1 with ⟨_, s₂⟩ : 1
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  cases hold : sc.ok
  · simp [WordState.advance, hold]
  · simp only [↓reduceIte, Option.bind_some]
    let g := decodePoly p 2 (raw.take (polyLimit p 2))
    rw [show (Sumcheck.round 2 P j).verifier.outputOn _ (g, (r : ZMod p), ()) =
        if Sumcheck.accepts 2 (sc.claim : ZMod p) g then
          some ⟨Fin.snoc (vecOfList p j sc.challenges) (r : ZMod p), g.eval (r : ZMod p)⟩
        else none from rfl]
    refine ite_congr (by simpa [hold, g, decodePoly] using
        sc.advance_ok_iff _ r (natDegree_decodePoly_le 2 _))
      (fun _ => by simp [WordState.advance, vecOfList_append_singleton hlen r, g,
        eval_decodePoly]) fun _ => rfl

/-- After `k` native sumcheck rounds from a state without challenges, there are `k` challenges. -/
theorem length_challenges_of_mem_iterate_sumcheckStep {p coinWidth k : ℕ} (sc₀ : WordState)
    (h0 : sc₀.challenges = []) :
    ∀ sc ∈ OracleComp.support (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀),
      sc.challenges.length = k :=
  OracleComp.iterate_invariant (fun j (x : WordState) => x.challenges.length = j)
    (by simp [h0]) fun _ _ _ hj _ hnext => by
      supp_cases hnext [sumcheckStep, WordState.advance]
      simp [hj]

private theorem runWith_sumcheck_iterate {p coinWidth n : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (sc₀ : WordState) (h0 : sc₀.challenges = []) :
    ∀ (k : ℕ) {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool))
      (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀) s).map
          (Prod.map (toSumcheckClaim? p k) id) =
        ProbOracleComp.runWith respond
          (runWordState
            (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
              (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit) (Sumcheck.round 2 P) k).verifier
            (sumcheckCodecs p k) (sumcheckSamplersApprox p coinWidth k)
            (toSumcheckClaim? p 0 sc₀)) s
  | 0, _, respond, s => by
      cases hok : sc₀.ok <;>
        simp only [OracleComp.iterate_zero, runWith_norm, pmf_norm, Reduction.iterate, Reduction.id,
          Verifier.outputOn, iterSpec, sumcheckCodecs, sumcheckSamplersApprox, runWordState,
          runWordRounds, toSumcheckClaim?, hok, ↓reduceIte, Bool.false_eq_true, Option.bind_none,
          Option.bind_some, Subsingleton.elim (vecOfList p 0 sc₀.challenges) Fin.elim0]
      rfl
  | k + 1, _, respond, s => by
      dsimp only [Reduction.iterate, Reduction.append, iterSpec, sumcheckCodecs,
        sumcheckSamplersApprox]
      rw [OracleComp.iterate_succ, runWordState_append]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond _ _ (toSumcheckClaim? p k) _ _ (toSumcheckClaim? p (k + 1)) id s
          (runWith_sumcheck_iterate P sc₀ h0 k respond s) fun sc hsc s' => by
            simpa only [PMF.map_id, Prod.map_id] using
              runWith_sumcheckStep_eq P sc
                (length_challenges_of_mem_iterate_sumcheckStep sc₀ h0 sc hsc) respond s'

/-- Iterated native sumcheck rounds simulate the bundled sumcheck stage
`Sumcheck.bundleRounds 2 P k` on the statement component `θ`. -/
theorem runWith_sumcheckStage_eq {p coinWidth n : ℕ} [Fact p.Prime] {Θ : Type}
    (P : Θ → MvPolynomial (Fin n) (ZMod p)) (θ : Θ) (sc₀ : WordState) (h0 : sc₀.challenges = [])
    (k : ℕ) {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    (ProbOracleComp.runWith respond (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀) s).map
        (Prod.map (fun sc => (toSumcheckClaim? p k sc).map (Sigma.mk θ)) id) =
      ProbOracleComp.runWith respond
        (runWordState (Sumcheck.bundleRounds 2 P k).verifier (sumcheckCodecs p k)
          (sumcheckSamplersApprox p coinWidth k) ((toSumcheckClaim? p 0 sc₀).map (Sigma.mk θ)))
        s := by
  dsimp only [Sumcheck.bundleRounds, Reduction.bundle]
  rw [runWordState_bundle, ProbOracleComp.runWith_map,
    ← runWith_sumcheck_iterate (P θ) sc₀ h0 k respond s, PMF.map_comp]
  congr 1

/-- `coinBits p M` bits suffice so `M * p ^ 2 ≤ 2 ^ coinBits p M`. -/
theorem coinBits_spec (p M : ℕ) : M * p ^ 2 ≤ 2 ^ coinBits p M := by
  have hp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hM : M + 1 < 2 ^ (Nat.log 2 (M + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (M + 1)
  rw [coinBits, pow_add, mul_comm 2, pow_mul, mul_comm M]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hp.le 2) (by omega)

/-- `M` times the per-sample sampling error `p / 2 ^ coinBits p M` is at most `1 / p`. -/
theorem mul_div_coinBits_le {p M : ℕ} (hp : 0 < p) :
    (M : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ≥0∞) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hspec : (M : ℝ) * (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ coinBits p M := by exact_mod_cast coinBits_spec p M
  ennreal_to_real
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpR]
  nlinarith

/-- A field challenge drawn with `cw` fair coins is `p / 2 ^ cw`-close to uniform on `ZMod p`. -/
theorem closeTo_uniform_sampleModNat (p cw : ℕ) [NeZero p] :
    CloseTo (ProbComp.eval (ProbComp.uniform (ZMod p)))
      (ProbComp.eval (Nat.cast <$> sampleModNat cw p)) (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) := by
  rw [ProbComp.eval_uniform, ProbComp.eval_map]
  exact (closeTo_of_dist_le_ofReal (ProbComp.dist_map_natCast_eval_sampleModNat_le cw p)).symm

/-- The fair-coin samplers of `k` sumcheck rounds are close to the uniform samplers, with error
`p / 2 ^ cw` per round. -/
theorem closeTo_sumcheckSamplers {p cw : ℕ} [Fact p.Prime] :
    ∀ k, PerChallenge.CloseTo (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (Sumcheck.samplers (ZMod p) k)
      (sumcheckSamplersApprox p cw k)
      (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
        (fun _ => (ENNReal.ofReal ((p : ℝ) / 2 ^ cw), ())) k)
  | 0 => trivial
  | k + 1 => closeTo_perChallenge_append (closeTo_sumcheckSamplers k)
      ⟨closeTo_uniform_sampleModNat p cw, trivial⟩

/-- The challenge codecs of `k` sumcheck rounds are lawful. -/
theorem challengeCodecsLawful_sumcheck (p : ℕ) [Fact p.Prime] :
    ∀ k, RoundCodecs.ChallengesLawful (sumcheckCodecs p k)
  | 0 => trivial
  | k + 1 => challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p k)
      ⟨fieldChallengeCodec_lawful, trivial⟩

private theorem validStrat_bindLeaf {α β : Type} {Q : α → Prop} :
    ∀ (s : Spec) (c : RoundCodecs s)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α)
      (f : Transcript s → α → ProbOracleComp OracleSpec.empty β),
      ProverStrategy.ValidForCodecs Q s c st →
      ∀ st' ∈ OracleComp.support (ProverStrategy.bindLeaf s st f),
        ProverStrategy.ValidForCodecs (fun _ => True) s c st'
  | [], (), _, _, _, _, _ => trivial
  | .prover _ _ :: s, (c, cs), st, f, h, st', hst' => by
      supp_cases hst' [ProverStrategy.bindLeaf]
      intro m rest hm
      supp_cases hm with ⟨⟨m', st₁⟩, hst1, rest', hrest', rfl, rfl⟩
      exact ⟨(h m st₁ hst1).1, validStrat_bindLeaf s cs st₁ _ (h m st₁ hst1).2 rest hrest'⟩
  | .verifier _ :: s, (_, cs), st, f, h, st', hst' => by
      supp_cases hst' [ProverStrategy.bindLeaf]
      intro ch rest hrest
      supp_cases hrest with ⟨st₁, hst1, hrest'⟩
      exact validStrat_bindLeaf s cs st₁ _ (h ch st₁ hst1) rest hrest'

/-- Every honest prover strategy for `k ≤ n` rounds of sumcheck on a polynomial `P` with
individual degrees at most `2` is valid for the degree-`2` polynomial codecs. -/
private theorem validStrat_sumcheckIterate {p n : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : ∀ v, P.degreeOf v ≤ 2) :
    ∀ k, k ≤ n → ∀ (claim : Sumcheck.Claim (ZMod p) 0) st,
      st ∈ OracleComp.support
        ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
          (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
          (Sumcheck.round 2 P) k).prover claim ()) →
      ProverStrategy.ValidForCodecs (fun _ => True)
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k) (sumcheckCodecs p k) st
  | 0, _, _, _, _ => trivial
  | k + 1, hk, claim, st, hst => by
      supp_cases hst [Reduction.iterate, Reduction.append] with ⟨st₁, hst₁, hst'⟩
      refine validStrat_append _ (sumcheckCodecs p k) _ st₁ _
        (validStrat_sumcheckIterate P hP k (by omega) claim st₁ hst₁)
        (fun _ _ st₂ hst₂ => ?_) st hst'
      supp_cases hst₂ [Sumcheck.round]
      intro g st₃ hg
      supp_cases hg
      exact ⟨congrArg some (decodePoly_take_encodePoly
        (Sumcheck.natDegree_roundPoly_le 2 P hP (by omega) _)), fun _ _ _ => trivial⟩

/-- Every honest prover strategy of the bundled sumcheck stage `Sumcheck.bundleRounds 2 P k`
(`k ≤ n`, individual degrees at most `2`) is valid for the degree-`2` polynomial codecs. -/
theorem validStrat_bundleRounds {p n : ℕ} [Fact p.Prime] {Θ : Type}
    (P : Θ → MvPolynomial (Fin n) (ZMod p)) (hP : ∀ θ v, (P θ).degreeOf v ≤ 2) {k : ℕ}
    (hk : k ≤ n) (x : Σ _ : Θ, Sumcheck.Claim (ZMod p) 0) :
    ∀ st ∈ OracleComp.support ((Sumcheck.bundleRounds 2 P k).prover x ()),
      ProverStrategy.ValidForCodecs (fun _ => True)
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k) (sumcheckCodecs p k) st := by
  intro st hst
  supp_cases hst [Sumcheck.bundleRounds, Reduction.bundle] with ⟨st₀, hst₀, hbl⟩
  exact validStrat_bindLeaf _ _ st₀ _
    (validStrat_sumcheckIterate (P x.1) (hP x.1) k hk x.2 st₀ hst₀) st hbl

/-- The fair-coin sumcheck samplers have support inside that of the uniform samplers. -/
theorem suppSub_sumcheckSamplers {p cw : ℕ} [Fact p.Prime] :
    ∀ k, PerChallenge.SuppSub (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (sumcheckSamplersApprox p cw k) (Sumcheck.samplers (ZMod p) k)
  | 0 => trivial
  | k + 1 => suppSub_perChallenge_append (suppSub_sumcheckSamplers k)
      ⟨fun y _ => by rw [ProbComp.eval_uniform]; exact PMF.mem_support_uniformOfFintype y, trivial⟩

end Correctness

end Cslib.Interactive.GKR
