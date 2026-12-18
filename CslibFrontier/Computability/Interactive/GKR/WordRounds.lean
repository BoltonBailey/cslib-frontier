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
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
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
  `iterate_sumcheckStep_ppt` give strict oracle-polynomial-time bounds.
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
    ∀ v ∈ lineMod p k y w t, v < p := by
  intro v hv
  simp only [lineMod, hp.ne', ↓reduceIte, List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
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
    have hlt : a < 2 ^ elemWidth p :=
      (hl a List.mem_cons_self).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
    have ha := length_binaryWord hlt
    have ih' := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    cases i with
    | zero =>
      simp [listRow, encodeResidues, List.take_append_of_le_length (le_of_eq ha.symm),
        List.take_of_length_le (le_of_eq ha)]
    | succ i =>
      have hi := ih' i
      simp only [listRow, encodeResidues] at hi ⊢
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_append_of_le_length (le_of_eq ha.symm), List.drop_of_length_le (le_of_eq ha),
        List.nil_append, hi]
      simp

/-- Encoding a list of residues below `max p 1` produces `l.length * elemWidth p` bits. -/
theorem length_encodeResidues {p : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < max p 1) :
    (encodeResidues p l).length = l.length * elemWidth p := by
  induction l with
  | nil => simp [encodeResidues]
  | cons a l ih =>
    have ha : a < 2 ^ elemWidth p := by
      have h1 := hl a List.mem_cons_self
      have h2 : p < 2 ^ elemWidth p := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have h3 : 1 < 2 ^ elemWidth p := Nat.one_lt_two_pow (by simp [elemWidth])
      omega
    rw [encodeResidues, List.flatMap_cons, List.length_append, length_binaryWord ha,
      ← encodeResidues, ih fun b hb => hl b (List.mem_cons_of_mem a hb),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Decoding the truncated `encodeResidues p l` recovers `l` padded with zeros to `D + 1`
entries. -/
theorem decodeResidues_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) {l : List ℕ}
    (hl : ∀ a ∈ l, a < p) (hlen : l.length ≤ D + 1) :
    decodeResidues p D ((encodeResidues p l).take (polyLimit p D)) =
      (List.range (D + 1)).map fun i => l.getD i 0 := by
  have hlength : (encodeResidues p l).length ≤ polyLimit p D := by
    rw [length_encodeResidues fun a ha => (hl a ha).trans_le (le_max_left p 1), polyLimit]
    exact Nat.mul_le_mul_right _ hlen
  rw [List.take_of_length_le hlength]
  simp only [decodeResidues, hp.ne', ↓reduceIte, listRows, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, listRow_encodeResidues l hl]
  split_ifs with hi
  · rw [binaryValue_binaryWord, Nat.mod_eq_of_lt (hl _ (List.getElem_mem hi)),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hnone : l[i]? = none := List.getElem?_eq_none (not_lt.1 hi)
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    have hzero : binaryValue (List.replicate (elemWidth p) false) = 0 := by
      rw [← List.append_nil (List.replicate _ _), binaryValue_replicate_false_append]
      rfl
    rw [hzero, Nat.zero_mod]

/-- Untruncated `decodeResidues` recovers exact canonical residues `< p` of length `D + 1`. -/
theorem decodeResidues_encodeResidues_eq {p : ℕ} (D : ℕ) {cs : List ℕ}
    (hlen : cs.length = D + 1) (hlt : ∀ c ∈ cs, c < p) :
    decodeResidues p D (encodeResidues p cs) = cs := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (hlt cs[0] (List.getElem_mem (by omega)))
  have htake : (encodeResidues p cs).length ≤ polyLimit p D := by
    rw [length_encodeResidues fun a ha => (hlt a ha).trans_le (le_max_left p 1), polyLimit, hlen]
  have hdec := decodeResidues_encodeResidues hp D hlt hlen.le
  rw [List.take_of_length_le htake] at hdec
  rw [hdec]
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]

/-- Decoding the truncated `encodeResidues p cs` preserves the polynomial over `ZMod p`. -/
theorem ofNatCoeffList_decodeResidues_take_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ)
    {cs : List ℕ} (hcs_lt : ∀ c ∈ cs, c < p) (hcs_len : cs.length ≤ D + 1) :
    Polynomial.ofNatCoeffList p (decodeResidues p D ((encodeResidues p cs).take (polyLimit p D))) =
      Polynomial.ofNatCoeffList p cs := by
  rw [decodeResidues_encodeResidues hp D hcs_lt hcs_len]
  ext k
  simp only [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  by_cases hk : k < D + 1
  · rw [List.getElem?_range hk]
    cases hget : cs[k]? <;> simp [hget]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp

/-! ### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

private lemma bitsBinaryValue_mod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {p : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => binaryValue (w x) % p x) encIn encNat :=
  binary_mod' (bitsBinaryValue.comp hw) hp

/-- The residue bit width `elemWidth p` is polynomial-time computable in unary. -/
lemma elemWidth_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => elemWidth (p x)) encIn encUnary := by
  unfold elemWidth; polytime

private lemma polyLimit_pt {γ : Type} {encIn : γ ↪ List Bool} {p D : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary) :
    ComputableInPolyTime (fun x => polyLimit (p x) (D x)) encIn encUnary := by
  unfold polyLimit elemWidth; polytime

/-- The coin width `coinBits p M` is polynomial-time computable in unary. -/
lemma coinBits_pt {γ : Type} {enc : γ ↪ List Bool} {p M : γ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hM : ComputableInPolyTime M enc encNat) :
    ComputableInPolyTime (fun x => coinBits (p x) (M x)) enc encUnary := by
  unfold coinBits
  have hpLog : ComputableInPolyTime (fun x => Nat.log 2 (p x)) enc encUnary :=
    binary_log_two.comp hp
  have hMLog : ComputableInPolyTime (fun x => Nat.log 2 (M x + 1)) enc encUnary :=
    binary_log_two.comp (hM.binary_add' (const 1))
  polytime

/-- `lineMod` is polynomial-time computable. -/
lemma lineMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p k t : γ → ℕ} {y w : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNatList)
    (hw : ComputableInPolyTime w encIn encNatList)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => lineMod (p x) (k x) (y x) (w x) (t x)) encIn encNatList := by
  unfold lineMod
  have hp0 : ComputableInPolyTime (fun x => decide (p x = 0)) encIn encBool :=
    decide_eq' hp (const 0)
  have hnil : ComputableInPolyTime (fun x => List.replicate (k x) 0) encIn encNatList :=
    replicate (encA := encNat) (encIn := encIn) hk (const 0)
  have hrng : ComputableInPolyTime (fun x => List.range (k x)) encIn (encList encUnary) :=
    range.comp hk
  have hcoord : ComputableInPolyTime
      (fun q : γ × ℕ =>
        ((y q.1).getD q.2 0 +
          t q.1 * subModNat (p q.1) ((w q.1).getD q.2 0) ((y q.1).getD q.2 0)) % p q.1)
      (encProd encIn encUnary) encNat := by
    have hyj := listGetDWithInput (hy.comp (fst _ _)) (snd _ _) 0
    have hwj := listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0
    have hsub := computableInPolyTime_subModNat (hp.comp (fst _ _)) hwj hyj
    exact binary_mod' (binary_add' hyj (binary_mul' (ht.comp (fst _ _)) hsub)) (hp.comp (fst _ _))
  exact ite_decide hp0 hnil (mapWith hcoord id' hrng)

/-- `decodeResidues` is polynomial-time computable. -/
lemma decodeResidues_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D : γ → ℕ} {word : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun x => decodeResidues (p x) (D x) (word x)) encIn encNatList := by
  unfold decodeResidues
  have hp0 : ComputableInPolyTime (fun x => decide (p x = 0)) encIn encBool :=
    decide_eq' hp (const 0)
  have hrows : ComputableInPolyTime (fun x => listRows (D x + 1) (elemWidth (p x)) (word x))
      encIn (encList encBits) :=
    bitsRowsWithInput (hD.unary_add' (const 1)) (elemWidth_pt hp) hword
  have hmap := mapWith (bitsBinaryValue_mod_pt (snd encIn encBits) (hp.comp (fst encIn encBits)))
    id' hrows
  exact ite_decide hp0 (const []) hmap

/-- `encodeResidues` is polynomial-time computable. -/
lemma encodeResidues_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hl : ComputableInPolyTime l encIn encNatList) :
    ComputableInPolyTime (fun x => encodeResidues (p x) (l x)) encIn encBits := by
  unfold encodeResidues
  exact flatMapToBitsWithInput hl (binaryWord_polyTime (elemWidth_pt (by polytime)) (by polytime))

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
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h' : r ∈ (ProbComp.eval (sampleBinaryNat coinWidth)).support := by
      simpa [sampleModNat, ProbComp.eval_map] using hr
    have hlt := (ProbComp.mem_support_sampleBinaryNat_iff coinWidth r).mp h'
    exact (Nat.size_le.2 hlt).trans (by omega)
  · rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    have hlt : x % p < p := Nat.mod_lt _ hp
    exact (Nat.size_le_size hlt.le).trans (by omega)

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

private lemma sumcheckStep_ppt :
    IsOraclePPTOn (encProd (encProd encNat encUnary) encWordState) encWordState
      (fun pair : (ℕ × ℕ) × WordState => sumcheckStep pair.1.1 pair.1.2 pair.2) := by
  unfold sumcheckStep
  let encIn := encProd (encProd encNat encUnary) encWordState
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × WordState => x.1.1) encIn encNat := by
    fun_prop
  have hcw : ComputableInPolyTime (fun x : (ℕ × ℕ) × WordState => x.1.2) encIn encUnary := by
    fun_prop
  have hsc : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × WordState => x.2) encIn encWordState := by
    fun_prop
  have hPost : ComputableInPolyTime
      (fun u : ((((ℕ × ℕ) × WordState) × List Bool) × ℕ) × List Bool =>
        let x := u.1.1.1
        let raw := u.1.1.2
        let r := u.1.2
        x.2.advance x.1.1 (decodeResidues x.1.1 2 raw) r)
      (encProd (encProd (encProd encIn encBits) encNat) encBits) encWordState := by
    let encAll := encProd (encProd (encProd encIn encBits) encNat) encBits
    have hx : ComputableInPolyTime (fun u => u.1.1.1) encAll encIn := by fun_prop
    have hp' := hp.comp hx
    have hsc' := hsc.comp hx
    have hraw : ComputableInPolyTime (fun u => u.1.1.2) encAll encBits := by fun_prop
    have hr : ComputableInPolyTime (fun u => u.1.2) encAll encNat := by fun_prop
    exact WordState.computableInPolyTime_advance hsc' hp' (decodeResidues_pt hp' (const 2) hraw) hr
  have hRes := polyChallengeRound_ppt hp (const 2) hcw (hPost.isOraclePPTOn (Operation := Unit))
  exact hRes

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
  have hStep : IsOraclePPTOn (encProd encIn encWordState) encWordState
      (fun q => sumcheckStep (p q.1) (cw q.1) q.2) :=
    sumcheckStep_ppt.preprocess
      (((hp.comp (fst encIn encWordState)).prod (hcw.comp (fst encIn encWordState))).prod
        (snd encIn encWordState))
  let scInv (a : α) (j : ℕ) (sc : WordState) : Prop :=
    sc.challenges.length = j ∧
      (∀ v ∈ sc.challenges, (encNat v).length ≤ (encNat (p a)).length + cw a + 1) ∧
      (encNat sc.claim).length ≤ (encNat (p a)).length + (encWordState (init a)).length + 1
  have hMod : PolyBounded (fun a => (encIn a).length) (fun a => (encNat (p a)).length) :=
    hp.polyBounded_length
  have hInit : PolyBounded (fun a => (encIn a).length)
      (fun a => (encWordState (init a)).length) :=
    hinit.polyBounded_length
  exact (IsOraclePPTOn.iterateWith_spec hk hinit hStep scInv
    (fun a => ⟨by simp [hnil a], fun v hv => by simp [hnil a] at hv, by
      have := Sumcheck.encWordState_claim_length_le (init a)
      omega⟩)
    (fun a j sc hj hsc next hnext => by
      simp only [sumcheckStep, WordState.advance] at hnext
      supp_cases hnext with ⟨raw, -, r, hr, _, -, rfl⟩
      refine ⟨by simp [hsc.1], fun v hv => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hsc.2.1 v hv
        · exact sampleModNat_support_size_le
            ((Set.ext_iff.mp (ProbOracleComp.support_sample _) _).mp hr)
      · exact (evalCoeffListMod_size_le).trans (by omega))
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
    (fieldChallengeCodec p).Lawful := by
  intro x
  change ((Decoder.nat.decode (encNat x.val) : ℕ) : ZMod p) = x
  rw [Decoder.nat.decode_enc, ZMod.natCast_zmod_val]

/-- A decoded prover polynomial has degree at most `D`. -/
theorem natDegree_decodePoly_le {p : ℕ} [Fact p.Prime] (D : ℕ) (word : List Bool) :
    (decodePoly p D word).natDegree ≤ D := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
  rw [List.length_map, length_decodeResidues hp]
  omega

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
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hl : ∀ a ∈ (g.coeffsBelow (D + 1)).map ZMod.val, a < p := by
    rintro a ha
    rw [List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    exact ZMod.val_lt c
  have hlen : ((g.coeffsBelow (D + 1)).map ZMod.val).length ≤ D + 1 := by
    simp
  rw [encodePoly, decodePoly, decodeResidues_encodeResidues hp D hl hlen, List.map_map]
  have hmap : ((List.range (D + 1)).map
      (Nat.cast ∘ fun i => ((g.coeffsBelow (D + 1)).map ZMod.val).getD i 0)) =
      g.coeffsBelow (D + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi'' : i < D + 1 := by simpa using hi
    simp only [Function.comp_apply, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_map, Polynomial.coeffsBelow,
      List.getElem?_range hi'', Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]
  rw [hmap]
  exact Polynomial.ofCoeffList_coeffsBelow (by omega)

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
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind]
  have hleft :
      ((ProbOracleComp.runWith respond p₁ s).bind fun x =>
          PMF.map (Prod.map out₁ id) (ProbOracleComp.runWith respond (k₁ x.1) x.2)) =
        (ProbOracleComp.runWith respond p₁ s).bind fun x =>
          PMF.map (Prod.map out₂ id) (ProbOracleComp.runWith respond (k₂ (proj x.1)) x.2) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    exact hk x.1 (ProbOracleComp.mem_support_of_mem respond hx) x.2
  rw [hleft, ← hp, PMF.bind_map]
  rfl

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

private theorem sumcheck_round_outputOn {p n j : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Sumcheck.Claim (ZMod p) j) (g : Polynomial (ZMod p))
    (z : ZMod p) :
    (Sumcheck.round 2 P j).verifier.outputOn x (g, z, ()) =
      if Sumcheck.accepts 2 x.value g then some ⟨Fin.snoc x.challenges z, g.eval z⟩ else none :=
  rfl

private theorem reduction_id_outputOn {S W : Type} (x : S) :
    (Reduction.id (oP := OracleSpec.empty) (oV := OracleSpec.empty) (S := S)
      (W := W)).verifier.outputOn x () = some x :=
  rfl

/-- Every possible output of `sampleModNat cw p` is a residue below `p`. -/
theorem val_natCast_of_mem_sampleModNat {p cw t : ℕ} (hp : 0 < p)
    (ht : t ∈ (ProbComp.eval (sampleModNat cw p)).support) : ((t : ZMod p)).val = t := by
  rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  obtain ⟨x, _, rfl⟩ := ht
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
  have hp : 0 < p := Nat.Prime.pos Fact.out
  simp only [sumcheckStep, runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_pure,
    Function.comp_def, Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [val_natCast_of_mem_sampleModNat hp hr]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  let word := raw.take (polyLimit p 2)
  have hdeg := natDegree_decodePoly_le 2 word (p := p)
  have hok : (sc.advance p (decodeResidues p 2 word) r).ok = true ↔
      sc.ok = true ∧ Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) :=
    sc.advance_ok_iff (decodeResidues p 2 word) r hdeg
  change (if (sc.advance p (decodeResidues p 2 word) r).ok then _ else _) = _
  rw [if_congr hok rfl rfl]
  by_cases hold : sc.ok <;> simp only [hold, Bool.false_eq_true, ↓reduceIte, false_and,
    true_and, Option.bind_none, Option.bind_some]
  rw [sumcheck_round_outputOn]
  change (if Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) then some _ else none) =
    (if Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) then some _ else none)
  split_ifs
  · simp [WordState.advance, vecOfList_append_singleton hlen r,
      (eval_decodePoly 2 _ r).symm]
  · rfl

/-- After `k` native sumcheck rounds from a state without challenges, there are `k` challenges. -/
theorem length_challenges_of_mem_iterate_sumcheckStep {p coinWidth k : ℕ} (sc₀ : WordState)
    (h0 : sc₀.challenges = []) :
    ∀ sc ∈ OracleComp.support (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀),
      sc.challenges.length = k := by
  intro sc hsc
  refine OracleComp.iterate_invariant (fun j x => x.challenges.length = j)
    (by simp [h0]) (fun j st _ hj next hnext => ?_) sc hsc
  simp only [sumcheckStep, WordState.advance] at hnext
  supp_cases hnext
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
  | 0, State, respond, s => by
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, Reduction.iterate, iterSpec, sumcheckCodecs, sumcheckSamplersApprox,
        runWordState, runWordRounds, ProbOracleComp.runWith_map]
      have hel : vecOfList p 0 sc₀.challenges = Fin.elim0 := funext fun j => j.elim0
      by_cases hok : sc₀.ok
      · simp [toSumcheckClaim?, reduction_id_outputOn, hok, hel]
      · simp [toSumcheckClaim?, hok]
  | k + 1, State, respond, s => by
      rw [OracleComp.iterate_succ]
      change (ProbOracleComp.runWith respond
        (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀ >>= sumcheckStep p coinWidth) s).map
        (Prod.map (toSumcheckClaim? p (k + 1)) id) = _
      have hlen := length_challenges_of_mem_iterate_sumcheckStep (p := p)
        (coinWidth := coinWidth) (k := k) sc₀ h0
      have hV :
          (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) (k + 1)).verifier =
          (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) k).verifier.append (Sumcheck.round 2 P k).verifier := rfl
      rw [hV, sumcheckCodecs, sumcheckSamplersApprox]
      change _ = ProbOracleComp.runWith respond
        (runWordState
          ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) k).verifier.append (Sumcheck.round 2 P k).verifier)
          (roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
            (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ()))
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
            (Sumcheck.roundSpec (ZMod p)) (sumcheckSamplersApprox p coinWidth k)
            (Nat.cast <$> sampleModNat coinWidth p, ()))
          (toSumcheckClaim? p 0 sc₀)) s
      rw [runWordState_append]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond
          (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀)
          (runWordState
            (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
              (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
              (Sumcheck.round 2 P) k).verifier
            (sumcheckCodecs p k) (sumcheckSamplersApprox p coinWidth k)
            (toSumcheckClaim? p 0 sc₀))
          (toSumcheckClaim? p k)
          (fun sc => sumcheckStep p coinWidth sc)
          (runWordState (Sumcheck.round 2 P k).verifier
            (polyProverCodec p 2, fieldChallengeCodec p, ())
            (Nat.cast <$> sampleModNat coinWidth p, ()))
          (toSumcheckClaim? p (k + 1)) id s
          (runWith_sumcheck_iterate P sc₀ h0 k respond s)
          fun sc hsc s' => by
            simpa only [PMF.map_id, Prod.map_id] using
              runWith_sumcheckStep_eq P sc (hlen sc hsc) respond s'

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
  have hV : (Sumcheck.bundleRounds 2 P k).verifier =
      Verifier.bundle (Sumcheck.samplers (ZMod p) k)
        fun θ' => (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
          (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
          (Sumcheck.round 2 (P θ')) k).verifier := rfl
  rw [hV, runWordState_bundle, ProbOracleComp.runWith_map,
    ← runWith_sumcheck_iterate (P θ) sc₀ h0 k respond s, PMF.map_comp]
  congr 1

/-- `coinBits p M` bits suffice so `M * p ^ 2 ≤ 2 ^ coinBits p M`. -/
theorem coinBits_spec (p M : ℕ) : M * p ^ 2 ≤ 2 ^ coinBits p M := by
  have hp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hM : M + 1 < 2 ^ (Nat.log 2 (M + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (M + 1)
  have hp2 : p ^ 2 ≤ 2 ^ (2 * (Nat.log 2 p + 1)) := by
    calc p ^ 2 = p * p := by ring
      _ ≤ 2 ^ (Nat.log 2 p + 1) * 2 ^ (Nat.log 2 p + 1) := Nat.mul_le_mul hp.le hp.le
      _ = 2 ^ (2 * (Nat.log 2 p + 1)) := by rw [← Nat.pow_add, two_mul]
  calc M * p ^ 2
      ≤ 2 ^ (Nat.log 2 (M + 1) + 1) * 2 ^ (2 * (Nat.log 2 p + 1)) :=
        Nat.mul_le_mul (by omega) hp2
    _ = 2 ^ coinBits p M := by
        rw [mul_comm, ← Nat.pow_add]
        rfl

/-- `M` times the per-sample sampling error `p / 2 ^ coinBits p M` is at most `1 / p`. -/
theorem mul_div_coinBits_le {p M : ℕ} (hp : 0 < p) :
    (M : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ≥0∞) := by
  have hreal : (M : ℝ) * ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ) := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hpowR : (0 : ℝ) < (2 : ℝ) ^ coinBits p M := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hpowR hpR]
    have hbound : (M : ℝ) * (p : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ coinBits p M := by
      have hN := coinBits_spec p M
      exact_mod_cast (show M * p * p ≤ 2 ^ coinBits p M by simpa [pow_two, mul_assoc] using hN)
    linarith
  have hENN := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hp),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hENN
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact hENN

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
      simp only [ProverStrategy.bindLeaf] at hst'
      supp_cases hst'
      intro m rest hm
      supp_cases hm with ⟨⟨m', st₁⟩, hst1, rest', hrest', hEq⟩
      rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨hdec, hv⟩ := h m st₁ hst1
      exact ⟨hdec, validStrat_bindLeaf s cs st₁ _ hv rest hrest'⟩
  | .verifier _ :: s, (_, cs), st, f, h, st', hst' => by
      simp only [ProverStrategy.bindLeaf, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hst'
      subst hst'
      intro ch rest hrest
      simp only [OracleComp.mem_supportWith_bind_iff] at hrest
      obtain ⟨st₁, hst1, hrest'⟩ := hrest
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
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k) (sumcheckCodecs p k) st := by
  intro k hk
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro claim st hst
    change st ∈ OracleComp.support
      (((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
        (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
        (Sumcheck.round 2 P) k).prover claim ()) >>= fun st₁ =>
        ProverStrategy.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
          (Sumcheck.roundSpec (ZMod p)) st₁ fun ⟨claim', _⟩ =>
          (Sumcheck.round 2 P k).prover claim' ()) at hst
    obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
    refine validStrat_append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ())
      st₁ _ (ih (by omega) claim st₁ hst₁) ?_ st hst'
    intro ⟨claim', _⟩ _ st₂ hst₂
    simp only [Sumcheck.round, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst₂
    subst hst₂
    intro g st₃ hg
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hg
    rcases hg with ⟨rfl, rfl⟩
    refine ⟨?_, fun _ _ _ => trivial⟩
    simp only [polyProverCodec, ProverCodec.ofTotal]
    congr 1
    exact decodePoly_take_encodePoly (Sumcheck.natDegree_roundPoly_le 2 P hP (by omega) _)

/-- Every honest prover strategy of the bundled sumcheck stage `Sumcheck.bundleRounds 2 P k`
(`k ≤ n`, individual degrees at most `2`) is valid for the degree-`2` polynomial codecs. -/
theorem validStrat_bundleRounds {p n : ℕ} [Fact p.Prime] {Θ : Type}
    (P : Θ → MvPolynomial (Fin n) (ZMod p)) (hP : ∀ θ v, (P θ).degreeOf v ≤ 2) {k : ℕ}
    (hk : k ≤ n) (x : Σ _ : Θ, Sumcheck.Claim (ZMod p) 0) :
    ∀ st ∈ OracleComp.support ((Sumcheck.bundleRounds 2 P k).prover x ()),
      ProverStrategy.ValidForCodecs (fun _ => True)
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k) (sumcheckCodecs p k) st := by
  intro st hst
  simp only [Sumcheck.bundleRounds, Reduction.bundle, OracleComp.mem_supportWith_bind_iff] at hst
  obtain ⟨st₀, hst₀, hbl⟩ := hst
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
