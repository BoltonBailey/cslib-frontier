/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.BitString.AffineHash.Word

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Cai's `NP^O` oracle language and adaptive `WordQueryComp` algorithm

Constructs the `NP^O` oracle language (`Cslib.Complexity.CaiProgram.caiOracle`), the prefix
self-reduction and adaptive round-loop `WordQueryComp` program underlying Cai's theorem
`S₂P ⊆ ZPP^NP` ([Cai][Cai2007]), its polynomial-time oracle computability certificate
(`Cslib.Complexity.CaiProgram.computableInPolyTimeWithOracle_caiFn`), and the abstract per-round
and final-step specifications (`Cslib.Complexity.CaiProgram.caiStateAt_succ_spec`,
`Cslib.Complexity.CaiProgram.caiFn_spec`) consumed by the probabilistic analysis in
`CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Inclusion`.

## Main definitions

* `Cslib.Complexity.CaiProgram.caiOracle`: the unified `NP^O` query language deciding prefix-pinned
  hashed YES survivability and NO counterexample existence.
* `Cslib.Complexity.CaiProgram.caiCoinPoly`: the polynomial coin budget for Cai's algorithm.
* `Cslib.Complexity.CaiProgram.CaiRoundState`, `Cslib.Complexity.CaiProgram.caiStateAt`,
  `Cslib.Complexity.CaiProgram.caiFn`: round state, deterministic trace, and total zero-error
  evaluation function of Cai's algorithm against `caiOracle`.

## Main results

* `Cslib.Complexity.CaiProgram.caiOracle_mem_NPWithOracle`: `caiOracle V_raw ∈ NP^O` for any
  polynomial-time `O`-oracle verifier `V_raw`.
* `Cslib.Complexity.CaiProgram.computableInPolyTimeWithOracle_caiFn`: `caiFn` is computable in
  polynomial time with oracle `caiOracle V_raw`.
* `Cslib.Complexity.CaiProgram.caiStateAt_succ_spec`, `Cslib.Complexity.CaiProgram.caiFn_spec`:
  abstract semantic transition and output specifications for Cai's algorithm.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity.CaiProgram

open Probability Turing.MultiTapeTM BitString LinearHash

variable {α : Type}

/-! ### Round width parameters and coin-length polynomial -/

/-- Number of independent affine hash trials per round of Cai's algorithm. -/
@[expose] def caiTrials (m mZ : ℕ) : ℕ := 16 * (m + mZ + 4)

/-- Bit-width stride reserved for each affine hash seed in a round (`(m + 1) * m + (m + 1)`). -/
@[expose] def caiStride (m : ℕ) : ℕ := (m + 1) * m + (m + 1)

/-- Total coin bits consumed per round of Cai's algorithm. -/
abbrev caiRoundBits (m mZ : ℕ) : ℕ := caiTrials m mZ * caiStride m

/-- Coin-length polynomial `(p + 1) * caiRoundBits p q` for Cai's adaptive algorithm. -/
noncomputable def caiCoinPoly (p q : Polynomial ℕ) : Polynomial ℕ :=
  (p + 1) * ((Polynomial.C 16 * (p + q + Polynomial.C 4)) * ((p + 1) * p + (p + 1)))

/-- Evaluation formula for `caiCoinPoly`. -/
theorem caiCoinPoly_eval (p q : Polynomial ℕ) (n : ℕ) :
    (caiCoinPoly p q).eval n = (p.eval n + 1) * caiRoundBits (p.eval n) (q.eval n) := by
  simp only [caiCoinPoly, caiRoundBits, caiTrials, caiStride, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C]

/-! ### Oracle language `caiOracle` in `NP^O` -/

/-- Query submitted by Cai's algorithm to the `NP^O` oracle:
- when `isZ = false`, checks `∃ y` of length `lenY` extending `prefixBits` with
  `hashZero hashDim lenY hashSeed y = true` and `V_raw (instWord, y ++ z) = true` for all
  `z ∈ sideList`;
- when `isZ = true`, checks `∃ z` of length `lenZ` extending `prefixBits` with
  `V_raw (instWord, y ++ z) = false` for all `y ∈ sideList`. -/
private structure CaiOracleQuery where
  isZ : Bool
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  hashDim : ℕ
  hashSeed : List Bool
  sideList : List (List Bool)
  prefixBits : List Bool
  deriving DecidableEq

private dec_structure encCaiOracleQuery caiQueryDecoder : CaiOracleQuery where
  isZ : Decoder.bool, instWord : Decoder.bits, lenY : Decoder.unary, lenZ : Decoder.unary,
  hashDim : Decoder.unary, hashSeed : Decoder.bits, sideList : (Decoder.list Decoder.bits),
  prefixBits : Decoder.bits

/-- Target witness length of a `CaiOracleQuery`: `lenZ` for NO queries, `lenY` for YES queries. -/
private def CaiOracleQuery.targetLen (q : CaiOracleQuery) : ℕ :=
  if q.isZ then q.lenZ else q.lenY

/-- Parameter bundle passed to `List.map` when encoding signed verifier queries. -/
private structure CaiSideCtx where
  isZ : Bool
  instWord : List Bool
  cand : List Bool

private enc_structure encCaiSideCtx : CaiSideCtx where
  isZ : encBool, instWord : encBits, cand : encBits

/-- Witness predicate checked uniformly for both YES (`isZ = false`) and NO (`isZ = true`) oracle
queries. -/
private def CaiOracleQuery.validCand (V_raw : List Bool × List Bool → Bool)
    (q : CaiOracleQuery) (c : List Bool) : Prop :=
  c.length = q.targetLen ∧ q.prefixBits <+: c ∧
    (q.isZ = true ∨ hashZero q.hashDim q.lenY q.hashSeed c = true) ∧
    ∀ u ∈ q.sideList, V_raw (q.instWord, if q.isZ then u ++ c else c ++ u) = !q.isZ

private def caiQueryHolds (V_raw : List Bool × List Bool → Bool) (q : CaiOracleQuery) : Prop :=
  ∃ c : List Bool, q.validCand V_raw c

/-- The unified `NP^O` oracle language used by Cai's algorithm to check prefix-pinned hashed YES
survivability and NO counterexample existence. -/
def caiOracle (V_raw : List Bool × List Bool → Bool) : Set (List Bool) :=
  encCaiOracleQuery '' {q : CaiOracleQuery | caiQueryHolds V_raw q}

private def caiBadWord (ctx : CaiSideCtx) (u : List Bool) : List Bool :=
  [ctx.isZ] ++
    encProd encBits encBits (ctx.instWord, if ctx.isZ then u ++ ctx.cand else ctx.cand ++ u)

private def caiOracleLocalOk (x : List Bool × List Bool) : Bool :=
  let q := caiQueryDecoder.decode x.1
  let cand := x.2.take q.targetLen
  (encCaiOracleQuery q == x.1) && decide (q.prefixBits.length ≤ cand.length) &&
    (cand.take q.prefixBits.length == q.prefixBits) &&
    (q.isZ || hashZero q.hashDim q.lenY q.hashSeed cand)

private def caiOracleBadWords (x : List Bool × List Bool) : List (List Bool) :=
  let q := caiQueryDecoder.decode x.1
  q.sideList.map (caiBadWord ⟨q.isZ, q.instWord, x.2.take q.targetLen⟩)

open Classical in
private noncomputable def caiOracleRawVer (signedG : Set (List Bool))
    (x : List Bool × List Bool) : Bool :=
  caiOracleLocalOk x && !((caiOracleBadWords x).any fun w => decide (w ∈ signedG))

private theorem computableInPolyTimeWithOracle_caiOracleRawVer (signedG : Set (List Bool)) :
    ComputableInPolyTimeWithOracle signedG (caiOracleRawVer signedG)
      (encProd encBits encBits) encBool := by
  have _ := caiQueryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
      hashZero p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool :=
    computableInPolyTime_hashZero (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have _ : ComputableInPolyTime (fun q : CaiOracleQuery => encCaiOracleQuery q)
      encCaiOracleQuery encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hlocal : ComputableInPolyTime caiOracleLocalOk (encProd encBits encBits) encBool := by
    realize_ppt [caiOracleLocalOk, CaiOracleQuery.targetLen]
  have hbadList : ComputableInPolyTime caiOracleBadWords
      (encProd encBits encBits) (encList encBits) := by
    realize_ppt [caiOracleBadWords, caiBadWord, CaiOracleQuery.targetLen]
  have hany := (computableInPolyTimeWithOracle_any_mem signedG).preprocess hbadList
  have hmapped := hany.map_with (g := fun x b => caiOracleLocalOk x && !b) (by realize_ppt)
  exact (show _ = caiOracleRawVer signedG from funext fun _ => rfl) ▸ hmapped

private theorem targetLen_le_length_encCaiOracleQuery (q : CaiOracleQuery) :
    q.targetLen ≤ (encCaiOracleQuery q).length := by
  have hY := encCaiOracleQuery_lenY_length_le q
  have hZ := encCaiOracleQuery_lenZ_length_le q
  unfold CaiOracleQuery.targetLen
  split_ifs <;> enc_len at hY hZ ⊢

private theorem caiOracle_verifier_spec {g : List Bool → Bool} {signedG : Set (List Bool)}
    (hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b)
    (w : List Bool) :
    w ∈ caiOracle (fun p => g (encProd encBits encBits p)) ↔
      ∃ cert : List Bool, cert.length = w.length ∧ caiOracleRawVer signedG (w, cert) = true := by
  classical
  constructor
  · rintro ⟨q, ⟨c, hcLen, hcPref, hcHash, hcAll⟩, rfl⟩
    have hle := targetLen_le_length_encCaiOracleQuery q
    have htake : (c ++ List.replicate ((encCaiOracleQuery q).length - q.targetLen) false).take
        q.targetLen = c := by
      rw [← hcLen, List.take_left]
    refine ⟨c ++ List.replicate ((encCaiOracleQuery q).length - q.targetLen) false, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, hcLen]
      exact Nat.add_sub_of_le hle
    · obtain ⟨t, rfl⟩ := hcPref
      dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords]
      simp only [caiQueryDecoder.decode_enc, htake, List.take_left, Bool.and_eq_true,
        beq_self_eq_true, decide_eq_true_eq, List.length_append, Nat.le_add_right, true_and,
        Bool.or_eq_true, hcHash, Bool.not_eq_true', List.any_eq_false, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro u hu
      simp only [caiBadWord, hcons_signedG, hcAll u hu, Bool.not_ne_self, not_false_eq_true]
  · rintro ⟨cert, hcertLen, hver⟩
    dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords] at hver
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hver
    rcases hver with ⟨⟨⟨⟨hqEnc, -⟩, hpTake⟩, hhz⟩, hnoBad⟩
    set q := caiQueryDecoder.decode w
    have hle : q.targetLen ≤ w.length := hqEnc ▸ targetLen_le_length_encCaiOracleQuery q
    refine ⟨q, ⟨cert.take q.targetLen,
      by rw [List.length_take, hcertLen, Nat.min_eq_left hle],
      hpTake ▸ List.take_prefix _ _, hhz, fun u hu => ?_⟩, hqEnc⟩
    have hnb := hnoBad u hu
    simp only [caiBadWord, hcons_signedG] at hnb
    exact Bool.eq_not_iff.mpr hnb

/-- For any polynomial-time `O`-oracle verifier `g` on encoded pairs, `caiOracle` lies in `NP^O`. -/
theorem caiOracle_mem_NPWithOracle {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ComputableInPolyTimeWithOracle O g encBits encBool) :
    caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle O encBits := by
  let signedG : Set (List Bool) :=
    {w | (!w.isEmpty && (g w.tail == w.headD false)) = true}
  have hsignedG : signedG ∈ PWithOracle O encBits :=
    ⟨_, (hg.preprocess (ComputableInPolyTime.tail (encA := encBool) (encL := encBits))).map_with
      (g := fun w b => !w.isEmpty && (b == w.headD false)) (by realize_ppt),
      fun _ => Iff.rfl⟩
  have hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b := by
    intro b u
    simp only [signedG, Set.mem_ofPred_eq, List.singleton_append, List.isEmpty_cons,
      Bool.not_false, List.tail_cons, List.headD_cons, Bool.true_and, beq_iff_eq]
  have hNP_signed :
      caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle signedG encBits :=
    mem_NPWithOracle.2 ⟨Polynomial.X, caiOracleRawVer signedG,
      computableInPolyTimeWithOracle_caiOracleRawVer signedG, fun w => by
        simpa only [encBits_apply, Polynomial.eval_X] using caiOracle_verifier_spec hcons_signedG w⟩
  exact NPWithOracle_subset_of_mem_PWithOracle hsignedG encBits hNP_signed

/-! ### Deterministic oracle interpretation helpers (`evalCai`) -/

private noncomputable def evalCai (V_raw : List Bool × List Bool → Bool) {γ : Type}
    (prog : WordQueryComp Unit γ) : γ :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw)) prog

@[local simp] private theorem evalCai_pure (V_raw : List Bool × List Bool → Bool) {γ : Type}
    (x : γ) : evalCai V_raw (pure x) = x := rfl

@[local simp] private theorem evalCai_bind (V_raw : List Bool × List Bool → Bool) {γ δ : Type}
    (p : WordQueryComp Unit γ) (f : γ → WordQueryComp Unit δ) :
    evalCai V_raw (p >>= f) = evalCai V_raw (f (evalCai V_raw p)) := by
  change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw)) (p >>= f)).run = _
  rw [OracleComp.interpret_bind]
  rfl

@[local simp] private theorem evalCai_map (V_raw : List Bool × List Bool → Bool) {γ δ : Type}
    (f : γ → δ) (p : WordQueryComp Unit γ) :
    evalCai V_raw (f <$> p) = f (evalCai V_raw p) := by
  change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw)) (f <$> p)).run = _
  rw [OracleComp.interpret_map]
  rfl

@[local simp] private theorem evalCai_iterate_zero (V_raw : List Bool × List Bool → Bool)
    {γ : Type} (step : γ → WordQueryComp Unit γ) (init : γ) :
    evalCai V_raw (OracleComp.iterate 0 step init) = init := rfl

private theorem evalCai_iterate_succ (V_raw : List Bool × List Bool → Bool)
    {γ : Type} (n : ℕ) (step : γ → WordQueryComp Unit γ) (init : γ) :
    evalCai V_raw (OracleComp.iterate (n + 1) step init) =
      evalCai V_raw (step (evalCai V_raw (OracleComp.iterate n step init))) := by
  unfold evalCai
  rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
    ← OracleComp.interpret_id_iterate]

open Classical in
@[local simp] private theorem evalCai_queryBit (V_raw : List Bool × List Bool → Bool)
    (q : CaiOracleQuery) :
    evalCai V_raw (queryBit (encCaiOracleQuery q)) = decide (caiQueryHolds V_raw q) := by
  unfold evalCai
  rw [interpret_queryBit, caiOracle, encCaiOracleQuery.injective.mem_set_image]
  rfl

/-! ### Prefix witness extraction via oracle self-reduction -/

private def extractStepProgram (q₀ : CaiOracleQuery) (pref : List Bool) :
    WordQueryComp Unit (List Bool) :=
  (fun b => pref ++ [b]) <$> queryBit (encCaiOracleQuery { q₀ with prefixBits := pref ++ [true] })

private def extractBitsProgram (q₀ : CaiOracleQuery) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate q₀.targetLen (extractStepProgram q₀) []

private theorem isOraclePPTOn_caiQueryBit :
    IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
  isOraclePPTOn_queryBit .id'

private theorem isOraclePPTOn_extractStepProgram :
    IsOraclePPTOn (encProd encCaiOracleQuery encBits) encBits
      (fun pair : CaiOracleQuery × List Bool =>
        OracleComp.interpret ProbOracleComp.query (extractStepProgram pair.1 pair.2)) := by
  have _ := isOraclePPTOn_caiQueryBit
  simp only [extractStepProgram, OracleComp.interpret_map]
  realize_ppt

private theorem isOraclePPTOn_extractBitsProgram :
    IsOraclePPTOn encCaiOracleQuery encBits
        (fun q₀ => OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) ∧
      ∀ q₀ w, w ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) →
        w.length = q₀.targetLen := by
  have hcount : ComputableInPolyTime CaiOracleQuery.targetLen encCaiOracleQuery encUnary := by
    fun_prop [CaiOracleQuery.targetLen]
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiOracleQuery)
    (stateEncoding := encBits) (count := CaiOracleQuery.targetLen) (initial := fun _ => [])
    (step := fun q₀ pref =>
      OracleComp.interpret ProbOracleComp.query (extractStepProgram q₀ pref))
    hcount (ComputableInPolyTime.const []) isOraclePPTOn_extractStepProgram
    (fun _ i pref => pref.length = i) (fun _ => rfl)
    (fun _ _ _ _ hinv _ hnext => by
      supp_cases hnext [extractStepProgram, OracleComp.interpret_map]
      simp only [List.length_append, List.length_singleton, hinv])
    PolyBounded.self
    (fun q₀ _ _ hi hinv => by
      simpa only [encBits_apply, hinv] using hi.trans (targetLen_le_length_encCaiOracleQuery q₀))
  exact ⟨by simpa only [extractBitsProgram, OracleComp.interpret_iterate] using hit.1,
    fun q₀ w hw => hit.2 q₀ w (by simpa only [extractBitsProgram, OracleComp.interpret_iterate]
      using hw)⟩

private theorem prefix_append_bool_of_lt {pref w : List Bool}
    (hpw : pref <+: w) (hlt : pref.length < w.length) :
    pref ++ [true] <+: w ∨ pref ++ [false] <+: w := by
  obtain ⟨t, ht⟩ := hpw
  rcases t with _ | ⟨hd, tl⟩
  · rw [List.append_nil] at ht
    rw [ht] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  · have happ : pref ++ [hd] <+: w := ⟨tl, by
      rw [← ht]
      simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
    cases hd
    · exact Or.inr happ
    · exact Or.inl happ

open Classical in
private theorem evalCai_extractBitsProgram {V_raw : List Bool × List Bool → Bool}
    {q₀ : CaiOracleQuery} (hq₀ : caiQueryHolds V_raw { q₀ with prefixBits := [] }) :
    { q₀ with prefixBits := [] }.validCand V_raw (evalCai V_raw (extractBitsProgram q₀)) := by
  have hind : ∀ i ≤ q₀.targetLen,
      let pref := evalCai V_raw (OracleComp.iterate i (extractStepProgram q₀) [])
      pref.length = i ∧ caiQueryHolds V_raw { q₀ with prefixBits := pref } := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, hq₀⟩
    | succ i ih =>
      obtain ⟨hlen, ⟨c, hcLen, hcPref, hcHash, hcAll⟩⟩ := ih (Nat.le_of_succ_le hi)
      dsimp only at hlen hcPref
      dsimp only [CaiOracleQuery.targetLen] at hcLen hi
      simp only [evalCai_iterate_succ, extractStepProgram, evalCai_map, evalCai_queryBit,
        List.length_append, List.length_singleton, hlen, true_and]
      by_cases htrue : caiQueryHolds V_raw
          { q₀ with prefixBits := evalCai V_raw (OracleComp.iterate i (extractStepProgram q₀) []) ++
              [true] }
      · simpa only [decide_eq_true htrue] using htrue
      · rw [decide_eq_false htrue]
        rcases prefix_append_bool_of_lt hcPref (by omega) with hpt | hpf
        · exact absurd ⟨c, hcLen, hpt, hcHash, hcAll⟩ htrue
        · exact ⟨c, hcLen, hpf, hcHash, hcAll⟩
  obtain ⟨hwLen, ⟨c, hcLen, ⟨tail, ht⟩, hcHash, hcAll⟩⟩ := hind q₀.targetLen le_rfl
  dsimp only at hwLen ht
  change c.length = q₀.targetLen at hcLen
  have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by
    have htl := congrArg List.length ht
    rw [List.length_append, hwLen, hcLen] at htl
    omega)
  have hcw : c = evalCai V_raw (extractBitsProgram q₀) := by
    simpa only [hnil, List.append_nil, extractBitsProgram] using ht.symm
  exact ⟨hcw ▸ hcLen, List.nil_prefix, hcw ▸ hcHash, hcw ▸ hcAll⟩

/-! ### Inner loop building the hashed trial sample list `T_t` -/

private structure CaiTrialInput where
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  hashDim : ℕ
  seedStride : ℕ
  numTrials : ℕ
  sideList : List (List Bool)
  roundCoins : List Bool
  deriving DecidableEq

private enc_structure encCaiTrialInput : CaiTrialInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary, hashDim : encUnary,
  seedStride : encUnary, numTrials : encUnary, sideList : (encList encBits),
  roundCoins : encBits

private structure CaiTrialState where
  trialIdx : ℕ
  found : List (List Bool)
  deriving DecidableEq

private enc_structure encCaiTrialState : CaiTrialState where
  trialIdx : encUnary, found : (encList encBits)

private def trialSeed (inp : CaiTrialInput) (i : ℕ) : List Bool :=
  (BitString.listBlock inp.seedStride inp.roundCoins i).take (inp.hashDim * inp.lenY + inp.hashDim)

private def trialSeedQuery (inp : CaiTrialInput) (i : ℕ) : CaiOracleQuery :=
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, inp.hashDim, trialSeed inp i, inp.sideList, []⟩

private def IsUniqueTrialHit (V_raw : List Bool × List Bool → Bool) (inp : CaiTrialInput)
    (i : ℕ) (y₀ : List Bool) : Prop :=
  y₀.length = inp.lenY ∧ hashZero inp.hashDim inp.lenY (trialSeed inp i) y₀ = true ∧
    (∀ z ∈ inp.sideList, V_raw (inp.instWord, y₀ ++ z) = true) ∧
    ∀ y : List Bool, y.length = inp.lenY →
      hashZero inp.hashDim inp.lenY (trialSeed inp i) y = true →
      (∀ z ∈ inp.sideList, V_raw (inp.instWord, y ++ z) = true) → y = y₀

private def caiTrialStepProgram (inp : CaiTrialInput) (st : CaiTrialState) :
    WordQueryComp Unit CaiTrialState := do
  let q := trialSeedQuery inp st.trialIdx
  let hit ← queryBit (encCaiOracleQuery q)
  if hit then
    (fun y => ⟨st.trialIdx + 1, st.found ++ [y]⟩) <$> extractBitsProgram q
  else
    pure ⟨st.trialIdx + 1, st.found⟩

private def buildTrialListProgram (inp : CaiTrialInput) : WordQueryComp Unit CaiTrialState :=
  OracleComp.iterate inp.numTrials (caiTrialStepProgram inp) ⟨0, []⟩

private theorem isOraclePPTOn_caiTrialStepProgram :
    IsOraclePPTOn (encProd encCaiTrialInput encCaiTrialState) encCaiTrialState
      (fun pair : CaiTrialInput × CaiTrialState =>
        OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram pair.1 pair.2)) := by
  have _ := isOraclePPTOn_caiQueryBit
  have _ := isOraclePPTOn_extractBitsProgram.1
  simp only [caiTrialStepProgram, OracleComp.interpret_bind,
    apply_ite (OracleComp.interpret ProbOracleComp.query),
    OracleComp.interpret_map, OracleComp.interpret_pure]
  realize_ppt [trialSeedQuery, trialSeed, BitString.listBlock]

private theorem isOraclePPTOn_buildTrialListProgram :
    IsOraclePPTOn encCaiTrialInput encCaiTrialState
        (fun inp => OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) ∧
      ∀ inp st, st ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) →
        st.trialIdx = inp.numTrials ∧ st.found.length ≤ inp.numTrials ∧
          ∀ y ∈ st.found, y.length = inp.lenY := by
  have hcount : ComputableInPolyTime (fun inp : CaiTrialInput => inp.numTrials)
      encCaiTrialInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiTrialInput => CaiTrialState.mk 0 [])
      encCaiTrialInput encCaiTrialState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiTrialInput inp).length)
      (fun inp => 2 * (encCaiTrialInput inp).length + 10 +
        (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiTrialInput)
    (stateEncoding := encCaiTrialState) (count := fun inp => inp.numTrials)
    (initial := fun _ => ⟨0, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram inp st))
    hcount hinit isOraclePPTOn_caiTrialStepProgram
    (fun inp i st => st.trialIdx = i ∧ st.found.length ≤ i ∧ ∀ y ∈ st.found, y.length = inp.lenY)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hy => nomatch hy⟩)
    (fun inp i st _ ⟨hidx, hlen, hy⟩ _ hnext => by
      supp_cases hnext [caiTrialStepProgram, OracleComp.interpret_bind] with ⟨b, -, hb⟩
      cases b
      · supp_cases hb [Bool.false_eq_true, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], by simpa only using hlen.trans (Nat.le_succ i), hy⟩
      · supp_cases hb [OracleComp.interpret_map] with ⟨y, hySup, rfl⟩
        have hyLen : y.length = inp.lenY := by
          simpa only [CaiOracleQuery.targetLen, trialSeedQuery, Bool.false_eq_true, ↓reduceIte]
            using isOraclePPTOn_extractBitsProgram.2 (trialSeedQuery inp st.trialIdx) y hySup
        refine ⟨by simp only [hidx],
          by
            simp only [List.length_append, List.length_singleton]
            omega,
          fun w hw => (List.mem_append.mp hw).elim (hy w) fun hw' => by
            rw [List.mem_singleton.mp hw']
            exact hyLen⟩)
    hsize
    (fun inp i st hi ⟨hidx, hlen, hy⟩ => by
      have hnum_le := encCaiTrialInput_numTrials_length_le inp
      have hlenY_le := encCaiTrialInput_lenY_length_le inp
      have hfound_len : (encList encBits st.found).length ≤
          (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1) :=
        (length_encList_le encBits st.found (b := inp.lenY) fun y hy' => by
          simp only [encBits_apply, hy y hy', le_rfl]).trans
          (Nat.mul_le_mul (hlen.trans (hi.trans (by enc_len at hnum_le ⊢)))
            (by enc_len at hlenY_le ⊢))
      enc_len [encCaiTrialState_apply, encCaiTrialStateFields, hidx] at hnum_le ⊢)
  exact ⟨by simpa only [buildTrialListProgram, OracleComp.interpret_iterate] using hit.1,
    fun inp st hst => hit.2 inp st
      (by simpa only [buildTrialListProgram, OracleComp.interpret_iterate] using hst)⟩

open Classical in
private theorem evalCai_buildTrialListProgram_spec {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) :
    let found := (evalCai V_raw (buildTrialListProgram inp)).found
    (∀ y ∈ found, y.length = inp.lenY) ∧
      ∀ i < inp.numTrials, ∀ y₀ : List Bool, IsUniqueTrialHit V_raw inp i y₀ → y₀ ∈ found := by
  let stAt (j : ℕ) : CaiTrialState :=
    evalCai V_raw (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)
  have hind : ∀ j : ℕ, (stAt j).trialIdx = j ∧ (∀ y ∈ (stAt j).found, y.length = inp.lenY) ∧
      ∀ i < j, ∀ y₀ : List Bool, IsUniqueTrialHit V_raw inp i y₀ → y₀ ∈ (stAt j).found := by
    intro j
    induction j with
    | zero =>
      simp only [stAt, evalCai_iterate_zero]
      exact ⟨trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | succ j ih =>
      rcases ih with ⟨hidx, hlen, hcap⟩
      have hstep : stAt (j + 1) =
          if caiQueryHolds V_raw (trialSeedQuery inp j) then
            ⟨j + 1, (stAt j).found ++ [evalCai V_raw (extractBitsProgram (trialSeedQuery inp j))]⟩
          else ⟨j + 1, (stAt j).found⟩ := by
        change evalCai V_raw (OracleComp.iterate (j + 1) (caiTrialStepProgram inp) ⟨0, []⟩) = _
        rw [evalCai_iterate_succ]
        change evalCai V_raw (caiTrialStepProgram inp (stAt j)) = _
        dsimp only [caiTrialStepProgram]
        rw [hidx, evalCai_bind, evalCai_queryBit]
        by_cases h : caiQueryHolds V_raw (trialSeedQuery inp j)
        · simp only [h, decide_true, ↓reduceIte, evalCai_map]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, evalCai_pure]
      rw [hstep]
      split_ifs with hq
      · rcases evalCai_extractBitsProgram (V_raw := V_raw) (q₀ := trialSeedQuery inp j)
          (by simpa only [trialSeedQuery] using hq) with ⟨hyLen, -, hyHash, hyAll⟩
        simp only [CaiOracleQuery.targetLen, trialSeedQuery, Bool.false_eq_true, ↓reduceIte,
          false_or, Bool.not_false] at hyLen hyHash hyAll
        refine ⟨rfl, fun y hy => (List.mem_append.mp hy).elim (hlen y) fun hy' => by
            rw [List.mem_singleton.mp hy']
            exact hyLen,
          fun i hi y₀ hy₀ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact List.mem_append_left _ (hcap i hi y₀ hy₀)
        · exact List.mem_append_right _
            (List.mem_singleton.mpr (hy₀.2.2.2 _ hyLen hyHash hyAll).symm)
      · refine ⟨rfl, hlen, fun i hi y₀ hy₀ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hcap i hi y₀ hy₀
        · refine absurd ⟨y₀, ?_⟩ hq
          simp only [CaiOracleQuery.validCand, CaiOracleQuery.targetLen, trialSeedQuery,
            Bool.false_eq_true, ↓reduceIte, false_or, Bool.not_false]
          exact ⟨hy₀.1, List.nil_prefix, hy₀.2.1, hy₀.2.2.1⟩
  exact (hind inp.numTrials).2

/-! ### Outer round loop and complete Cai program -/

private structure CaiRoundInput where
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  numTrials : ℕ
  seedStride : ℕ
  coins : List Bool
  deriving DecidableEq

private enc_structure encCaiRoundInput : CaiRoundInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary,
  numTrials : encUnary, seedStride : encUnary, coins : encBits

/-- State carried across rounds of Cai's adaptive zero-error algorithm. -/
structure CaiRoundState where
  /-- Number of rounds executed so far. -/
  roundIdx : ℕ
  /-- Definitive decision (`some b`) once halted, or `none` while still searching. -/
  result : Option Bool
  /-- Counterexamples `z` accumulated from earlier rounds. -/
  sideZ : List (List Bool)
  deriving DecidableEq

private enc_structure encCaiRoundState : CaiRoundState where
  roundIdx : encUnary, result : (encOption encBool), sideZ : (encList encBits)

private def caiQueryY (inp : CaiRoundInput) (sideZ : List (List Bool)) : CaiOracleQuery :=
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideZ, []⟩

private def caiQueryZ (inp : CaiRoundInput) (sideY : List (List Bool)) : CaiOracleQuery :=
  ⟨true, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideY, []⟩

private def caiRoundTrialInput (inp : CaiRoundInput) (st : CaiRoundState) : CaiTrialInput :=
  let roundCoins := BitString.listBlock (inp.numTrials * inp.seedStride) inp.coins st.roundIdx
  ⟨inp.instWord, inp.lenY, inp.lenZ, inp.lenY - st.roundIdx + 1,
    inp.seedStride, inp.numTrials, st.sideZ, roundCoins⟩

private def caiRoundStepProgram (inp : CaiRoundInput) (st : CaiRoundState) :
    WordQueryComp Unit CaiRoundState := do
  if st.result.isSome then
    pure ⟨st.roundIdx + 1, st.result, st.sideZ⟩
  else
    let hasY ← queryBit (encCaiOracleQuery (caiQueryY inp st.sideZ))
    if !hasY then
      pure ⟨st.roundIdx + 1, some false, st.sideZ⟩
    else
      let trialSt ← buildTrialListProgram (caiRoundTrialInput inp st)
      let qZ := caiQueryZ inp trialSt.found
      let hasZ ← queryBit (encCaiOracleQuery qZ)
      if !hasZ then
        pure ⟨st.roundIdx + 1, some true, st.sideZ⟩
      else
        (fun z => ⟨st.roundIdx + 1, none, st.sideZ ++ [z]⟩) <$> extractBitsProgram qZ

private theorem isOraclePPTOn_caiRoundStepProgram :
    IsOraclePPTOn (encProd encCaiRoundInput encCaiRoundState) encCaiRoundState
      (fun pair : CaiRoundInput × CaiRoundState =>
        OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram pair.1 pair.2)) := by
  have _ := isOraclePPTOn_caiQueryBit
  have _ := isOraclePPTOn_extractBitsProgram.1
  have _ := isOraclePPTOn_buildTrialListProgram.1
  simp only [caiRoundStepProgram, apply_ite (OracleComp.interpret ProbOracleComp.query),
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure]
  realize_ppt [caiQueryY, caiQueryZ, caiRoundTrialInput, BitString.listBlock]

private theorem isOraclePPTOn_caiRoundLoop :
    IsOraclePPTOn encCaiRoundInput encCaiRoundState
        (fun inp => OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) ∧
      ∀ inp st, st ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) →
        st.roundIdx = inp.lenY + 1 ∧ st.sideZ.length ≤ inp.lenY + 1 ∧
          ∀ z ∈ st.sideZ, z.length = inp.lenZ := by
  have hcount : ComputableInPolyTime (fun inp : CaiRoundInput => inp.lenY + 1)
      encCaiRoundInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiRoundInput => CaiRoundState.mk 0 none [])
      encCaiRoundInput encCaiRoundState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiRoundInput inp).length)
      (fun inp => 2 * (encCaiRoundInput inp).length + 12 +
        ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiRoundInput)
    (stateEncoding := encCaiRoundState) (count := fun inp => inp.lenY + 1)
    (initial := fun _ => ⟨0, none, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram inp st))
    hcount hinit isOraclePPTOn_caiRoundStepProgram
    (fun inp i st => st.roundIdx = i ∧ st.sideZ.length ≤ i ∧ ∀ z ∈ st.sideZ, z.length = inp.lenZ)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hz => nomatch hz⟩)
    (fun inp i st _ ⟨hidx, hlen, hz⟩ _ hnext => by
      dsimp only [caiRoundStepProgram] at hnext
      by_cases hres : st.result.isSome
      · supp_cases hnext [ite_eq_left hres, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], hlen.trans (Nat.le_succ i), hz⟩
      · supp_cases hnext [ite_eq_right hres, OracleComp.interpret_bind] with ⟨hasY, -, hnext₁⟩
        by_cases hY : !hasY
        · supp_cases hnext₁ [ite_eq_left hY, OracleComp.interpret_pure]
          exact ⟨by simp only [hidx], hlen.trans (Nat.le_succ i), hz⟩
        · supp_cases hnext₁ [ite_eq_right hY, OracleComp.interpret_bind] with
            ⟨trialSt, -, hasZ, -, hnext₃⟩
          by_cases hZ : !hasZ
          · supp_cases hnext₃ [ite_eq_left hZ, OracleComp.interpret_pure]
            exact ⟨by simp only [hidx], hlen.trans (Nat.le_succ i), hz⟩
          · supp_cases hnext₃ [ite_eq_right hZ, OracleComp.interpret_map] with ⟨z, hzSup, rfl⟩
            have hzLen : z.length = inp.lenZ := by
              simpa only [CaiOracleQuery.targetLen, caiQueryZ, ↓reduceIte] using
                isOraclePPTOn_extractBitsProgram.2 (caiQueryZ inp trialSt.found) z hzSup
            refine ⟨by simp only [hidx],
              by
                simp only [List.length_append, List.length_singleton]
                omega,
              fun w hw => (List.mem_append.mp hw).elim (hz w) fun hw' => by
                rw [List.mem_singleton.mp hw']
                exact hzLen⟩)
    hsize
    (fun inp i st hi ⟨hidx, hlen, hz⟩ => by
      have hlenY_le := encCaiRoundInput_lenY_length_le inp
      have hlenZ_le := encCaiRoundInput_lenZ_length_le inp
      have hres_le := length_encOption_encBool_le st.result
      have hside_le : (encList encBits st.sideZ).length ≤
          ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1) :=
        (length_encList_le encBits st.sideZ (b := inp.lenZ) fun z hz' => by
          simp only [encBits_apply, hz z hz', le_rfl]).trans
          (Nat.mul_le_mul (hlen.trans (hi.trans (by enc_len at hlenY_le ⊢)))
            (by enc_len at hlenZ_le ⊢))
      enc_len [encCaiRoundState_apply, encCaiRoundStateFields, hidx] at hlenY_le ⊢)
  exact ⟨by simpa only [OracleComp.interpret_iterate] using hit.1,
    fun inp st hst => hit.2 inp st (by simpa only [OracleComp.interpret_iterate] using hst)⟩

private def caiRoundInputOf (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : CaiRoundInput :=
  let m := p.eval (enc x.1).length
  let mZ := q.eval (enc x.1).length
  ⟨enc x.1, m, mZ, caiTrials m mZ, caiStride m, x.2⟩

private def caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : WordQueryComp Unit (Option Bool) := do
  let inp := caiRoundInputOf enc p q x
  let finalSt ← OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩
  if finalSt.result.isSome then
    pure finalSt.result
  else
    (fun hasY => if !hasY then some false else none) <$>
      queryBit (encCaiOracleQuery (caiQueryY inp finalSt.sideZ))

private theorem isOraclePPTOn_caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ) :
    IsOraclePPTOn (encProd enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (caiProgram enc p q x)) := by
  have _ := isOraclePPTOn_caiQueryBit
  have _ := isOraclePPTOn_caiRoundLoop.1
  have _ : ComputableInPolyTime (caiRoundInputOf enc p q) (encProd enc encBits)
      encCaiRoundInput := by
    realize_ppt [caiRoundInputOf, caiTrials, caiStride]
  simp only [caiProgram, OracleComp.interpret_bind,
    apply_ite (OracleComp.interpret ProbOracleComp.query),
    OracleComp.interpret_map, OracleComp.interpret_pure]
  realize_ppt [caiQueryY]

/-- Deterministic output of Cai's algorithm against the `NP^O` oracle `caiOracle V_raw`. -/
noncomputable def caiFn (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (x : α × List Bool) : Option Bool :=
  evalCai V_raw (caiProgram enc p q x)

/-- `caiFn` is computable in polynomial time with oracle `caiOracle V_raw`. -/
theorem computableInPolyTimeWithOracle_caiFn (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) :
    ComputableInPolyTimeWithOracle (caiOracle V_raw) (caiFn enc p q V_raw)
      (encProd enc encBits) (encOption encBool) :=
  ⟨caiProgram enc p q, (isOraclePPTOn_caiProgram enc p q).isOraclePolyTimeOn, fun _ => rfl⟩

/-! ### Round state trace and abstract transition specifications -/

/-- State of Cai's adaptive algorithm after `t` rounds on input `a` and coin stream `coins`. -/
noncomputable def caiStateAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    CaiRoundState :=
  evalCai V_raw
    (OracleComp.iterate t (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))) ⟨0, none, []⟩)

/-- Initial state before round `0`. -/
@[simp] theorem caiStateAt_zero (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    caiStateAt enc p q V_raw a 0 coins = ⟨0, none, []⟩ :=
  evalCai_iterate_zero _ _ _

private theorem caiStateAt_succ (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    caiStateAt enc p q V_raw a (t + 1) coins =
      evalCai V_raw (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))
        (caiStateAt enc p q V_raw a t coins)) :=
  evalCai_iterate_succ V_raw t _ _

private theorem caiRoundStepProgram_congr_coins {inp₁ inp₂ : CaiRoundInput}
    (h1 : inp₁.instWord = inp₂.instWord) (h2 : inp₁.lenY = inp₂.lenY)
    (h3 : inp₁.lenZ = inp₂.lenZ) (h4 : inp₁.numTrials = inp₂.numTrials)
    (h5 : inp₁.seedStride = inp₂.seedStride) (st : CaiRoundState)
    (hcoins :
      BitString.listBlock (inp₁.numTrials * inp₁.seedStride) inp₁.coins st.roundIdx =
        BitString.listBlock (inp₂.numTrials * inp₂.seedStride) inp₂.coins st.roundIdx) :
    caiRoundStepProgram inp₁ st = caiRoundStepProgram inp₂ st := by
  rcases inp₁ with ⟨iw₁, ly₁, lz₁, nt₁, ss₁, c₁⟩
  rcases inp₂ with ⟨iw₂, ly₂, lz₂, nt₂, ss₂, c₂⟩
  dsimp only at h1 h2 h3 h4 h5 hcoins
  subst h1 h2 h3 h4 h5
  simp only [caiRoundStepProgram, caiQueryY, caiQueryZ, caiRoundTrialInput, hcoins]

private theorem caiStateAt_roundIdx (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    (caiStateAt enc p q V_raw a t coins).roundIdx = t := by
  induction t with
  | zero => rfl
  | succ k ihk =>
    rw [caiStateAt_succ]
    dsimp only [caiRoundStepProgram]
    split_ifs
    · simp only [evalCai_pure, ihk]
    · simp only [evalCai_bind]
      split_ifs
      · simp only [evalCai_pure, ihk]
      · simp only [evalCai_bind]
        split_ifs <;> simp only [evalCai_pure, evalCai_map, ihk]

private theorem caiStateAt_take_eq (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins₁ coins₂ : List Bool) (t : ℕ)
    (htake : coins₁.take (t * caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length)) =
      coins₂.take (t * caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length))) :
    ∀ j ≤ t, caiStateAt enc p q V_raw a j coins₁ = caiStateAt enc p q V_raw a j coins₂ := by
  intro j hj
  induction j with
  | zero => simp only [caiStateAt_zero]
  | succ j ih =>
    rw [caiStateAt_succ, caiStateAt_succ, ih (Nat.le_of_succ_le hj)]
    set R := caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length)
    have hle : R ≤ t * R - j * R := by
      have : (j + 1) * R ≤ t * R := Nat.mul_le_mul_right R hj
      rw [Nat.add_mul] at this
      omega
    have hblk (cs : List Bool) : BitString.listBlock R cs j =
        ((cs.take (t * R)).drop (j * R)).take R := by
      rw [BitString.listBlock, List.drop_take, List.take_take, Nat.min_eq_left hle]
    have hblock :
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₁)).numTrials *
            (caiRoundInputOf enc p q (a, coins₁)).seedStride)
          coins₁ (caiStateAt enc p q V_raw a j coins₂).roundIdx =
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₂)).numTrials *
            (caiRoundInputOf enc p q (a, coins₂)).seedStride)
          coins₂ (caiStateAt enc p q V_raw a j coins₂).roundIdx := by
      rw [caiStateAt_roundIdx]
      change BitString.listBlock R coins₁ j = BitString.listBlock R coins₂ j
      rw [hblk coins₁, hblk coins₂, htake]
    have hstepEq := caiRoundStepProgram_congr_coins (inp₁ := caiRoundInputOf enc p q (a, coins₁))
      (inp₂ := caiRoundInputOf enc p q (a, coins₂)) rfl rfl rfl rfl rfl
      (caiStateAt enc p q V_raw a j coins₂) hblock
    rw [hstepEq]

/-- The state after `t` rounds depends only on the first `t * caiRoundBits m mZ` coin bits. -/
theorem caiStateAt_append_left (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (u rest : List Bool)
    (hlen : t * caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length) ≤ u.length) :
    caiStateAt enc p q V_raw a t (u ++ rest) = caiStateAt enc p q V_raw a t u :=
  caiStateAt_take_eq enc p q V_raw a (u ++ rest) u t (List.take_append_of_le_length hlen) t le_rfl

private theorem caiQueryY_holds_iff (inp : CaiRoundInput) (V_raw : List Bool × List Bool → Bool)
    (sideZ : List (List Bool)) :
    caiQueryHolds V_raw (caiQueryY inp sideZ) ↔
      ∃ y : List Bool, y.length = inp.lenY ∧ ∀ z ∈ sideZ, V_raw (inp.instWord, y ++ z) = true := by
  simp only [caiQueryHolds, CaiOracleQuery.validCand, CaiOracleQuery.targetLen, caiQueryY,
    Bool.false_eq_true, ↓reduceIte, false_or, Bool.not_false, List.nil_prefix, true_and]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have hzero : hashZero 0 inp.lenY [] y = true := by
    rw [hashZero_eq_true_iff]
    ext i
    exact Fin.elim0 i
  simp only [hzero, true_and]

private theorem caiQueryZ_holds_iff (inp : CaiRoundInput) (V_raw : List Bool × List Bool → Bool)
    (sideY : List (List Bool)) :
    caiQueryHolds V_raw (caiQueryZ inp sideY) ↔
      ∃ z : List Bool, z.length = inp.lenZ ∧ ∀ y ∈ sideY, V_raw (inp.instWord, y ++ z) = false := by
  simp only [caiQueryHolds, CaiOracleQuery.validCand, CaiOracleQuery.targetLen, caiQueryZ,
    ↓reduceIte, true_or, Bool.not_true, List.nil_prefix, true_and]

open Classical in
/-- Single-round semantic transition specification for `caiStateAt`: at round `t`, either `st` has
already halted, or `Q_Y(st.sideZ)` fails (halting with `some false`), or there exists a trial list
`T` of `m`-bit strings capturing every uniquely hash-isolated surviving witness across all
`caiTrials m mZ` trials of round `t`'s coin block such that either `Q_Z(T)` fails (halting with
`some true`) or the step appends a `mZ`-bit counterexample killing all of `T`. -/
theorem caiStateAt_succ_spec (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    let m := p.eval (enc a).length
    let mZ := q.eval (enc a).length
    let st := caiStateAt enc p q V_raw a t coins
    let st' := caiStateAt enc p q V_raw a (t + 1) coins
    if st.result.isSome then
      st'.result = st.result ∧ st'.sideZ = st.sideZ
    else
      (¬ (∃ y : List Bool, y.length = m ∧ ∀ z ∈ st.sideZ, V_raw (enc a, y ++ z) = true) ∧
        st'.result = some false ∧ st'.sideZ = st.sideZ) ∨
      ∃ T : List (List Bool),
        (∀ y ∈ T, y.length = m) ∧
        (∀ i < caiTrials m mZ, ∀ y₀ : List Bool, y₀.length = m →
          let seed := (BitString.listBlock (caiStride m)
            (BitString.listBlock (caiRoundBits m mZ) coins t) i).take
              ((m - t + 1) * m + (m - t + 1))
          hashZero (m - t + 1) m seed y₀ = true →
          (∀ z ∈ st.sideZ, V_raw (enc a, y₀ ++ z) = true) →
          (∀ y : List Bool, y.length = m → hashZero (m - t + 1) m seed y = true →
            (∀ z ∈ st.sideZ, V_raw (enc a, y ++ z) = true) → y = y₀) →
          y₀ ∈ T) ∧
        ((¬ (∃ z : List Bool, z.length = mZ ∧ ∀ y ∈ T, V_raw (enc a, y ++ z) = false) ∧
            st'.result = some true ∧ st'.sideZ = st.sideZ) ∨
          ∃ z : List Bool, z.length = mZ ∧ (∀ y ∈ T, V_raw (enc a, y ++ z) = false) ∧
            st'.result = none ∧ st'.sideZ = st.sideZ ++ [z]) := by
  dsimp only
  rw [caiStateAt_succ]
  set inp := caiRoundInputOf enc p q (a, coins)
  set st := caiStateAt enc p q V_raw a t coins
  dsimp only [caiRoundStepProgram]
  by_cases hres : st.result.isSome
  · simp only [ite_eq_left hres, evalCai_pure, and_self]
  · simp only [ite_eq_right hres, evalCai_bind, evalCai_queryBit]
    by_cases hY : caiQueryHolds V_raw (caiQueryY inp st.sideZ)
    · simp only [hY, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalCai_bind,
        evalCai_queryBit]
      have hidx : st.roundIdx = t := caiStateAt_roundIdx enc p q V_raw a t coins
      set trialInp := caiRoundTrialInput inp st
      set trialSt := evalCai V_raw (buildTrialListProgram trialInp)
      have hTspec := evalCai_buildTrialListProgram_spec (V_raw := V_raw) trialInp
      refine Or.inr ⟨trialSt.found, hTspec.1, fun i hi y₀ hy₀Len hy₀Hash hy₀All huniq => ?_, ?_⟩
      · exact hTspec.2 i hi y₀ ⟨hy₀Len,
          (by simpa only [trialSeed, trialInp, caiRoundTrialInput, inp, caiRoundInputOf,
            caiRoundBits, hidx] using hy₀Hash),
          hy₀All,
          fun y hyLen hyHash hyAll => huniq y hyLen
            (by simpa only [trialSeed, trialInp, caiRoundTrialInput, inp, caiRoundInputOf,
              caiRoundBits, hidx] using hyHash)
            hyAll⟩
      · by_cases hZ : caiQueryHolds V_raw (caiQueryZ inp trialSt.found)
        · simp only [hZ, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalCai_map]
          have hextr := evalCai_extractBitsProgram (V_raw := V_raw)
            (q₀ := caiQueryZ inp trialSt.found) (by simpa only [caiQueryZ] using hZ)
          rcases hextr with ⟨hzLen, -, -, hzAll⟩
          simp only [CaiOracleQuery.targetLen, caiQueryZ, ↓reduceIte, Bool.not_true] at hzLen hzAll
          exact Or.inr ⟨_, hzLen, hzAll, trivial, rfl⟩
        · simp only [hZ, decide_false, Bool.not_false, ↓reduceIte, evalCai_pure]
          exact Or.inl ⟨(caiQueryZ_holds_iff inp V_raw trialSt.found).not.mp hZ, trivial, trivial⟩
    · simp only [hY, decide_false, Bool.not_false, ↓reduceIte, evalCai_pure]
      exact Or.inl ⟨(caiQueryY_holds_iff inp V_raw st.sideZ).not.mp hY, trivial, trivial⟩

open Classical in
/-- Output specification for `caiFn`: returns `finalSt.result` if the `m + 1`-round loop halted,
and otherwise outputs `none` if some `m`-bit `y` survives `finalSt.sideZ` and `some false` if none
does. -/
theorem caiFn_spec (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    let m := p.eval (enc a).length
    let st := caiStateAt enc p q V_raw a (m + 1) coins
    caiFn enc p q V_raw (a, coins) =
      if st.result.isSome then st.result
      else if ∃ y : List Bool, y.length = m ∧ ∀ z ∈ st.sideZ, V_raw (enc a, y ++ z) = true then
        none
      else some false := by
  dsimp only
  set st := caiStateAt enc p q V_raw a (p.eval (enc a).length + 1) coins
  rw [caiFn, caiProgram, evalCai_bind]
  change evalCai V_raw (if st.result.isSome then pure st.result else
      (fun hasY => if !hasY then some false else none) <$>
        queryBit (encCaiOracleQuery (caiQueryY (caiRoundInputOf enc p q (a, coins)) st.sideZ))) = _
  by_cases hres : st.result.isSome
  · simp only [ite_eq_left hres, evalCai_pure]
  · simp only [ite_eq_right hres, evalCai_map, evalCai_queryBit, caiQueryY_holds_iff,
      caiRoundInputOf]
    by_cases hY : ∃ y : List Bool, y.length = p.eval (enc a).length ∧
        ∀ z ∈ st.sideZ, V_raw (enc a, y ++ z) = true
    · simp only [hY, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hY, decide_false, Bool.not_false, ↓reduceIte]

end Cslib.Complexity.CaiProgram
