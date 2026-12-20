/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction
import CslibFrontier.Computability.Complexity.Classes.IP.AdviceProver
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.ClaimVerifier
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Interpolation
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The checker of the anchored language

The checker of the structured language of [MurrayWilliams2018], in the style of [Santhanam2009] and
[TrevisanVadhan2007], for the anchored language `Cslib.Complexity.QBFProtocol.anchoredLanguage`.
This is the property of Theorem 2.2 that Theorem 3.1 uses of the same-length checker: it is
polynomial-time, accepts a word of the language with the code of any circuit for the language at
its length, with perfect completeness, and it is sound on every word outside the language, against
every code (not on the words of the language). The checker decodes the word `y` as a valid anchored
instance, reads the value of the instance from the circuit, and checks it by running the machine
verifier of [Shamir1992] and [Shen1992] on the claim, against the prover that answers every message
by values read from the circuit. The machine of the verifier reads a number of coins that depends
on the value read from the circuit; it is bounded by a polynomial in the length of the word, and
the checker reads the first of a fixed polynomial number of coins. `PSPACE` membership, which
Theorem 2.2 also states, is not proved (open under #889).

## Main results

* `Cslib.Complexity.QBFProtocol.exists_checker_anchoredLanguage`: a polynomial-time checker for the
  anchored language with a polynomial number of coins, with perfect completeness and soundness
  error at most `1 / 3`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorems 2.2 and 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
* [L. Trevisan, S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

public section

namespace Cslib.Complexity.QBFProtocol

open Cslib.Logic.PL Turing.MultiTapeTM Machine
open Cslib.Circuits.Boolean (evalCircuitWord computableInPolyTime_evalCircuitWord)

/-! ### The words of messages -/

/-- The number of tokens of the formulas of a message of the machine. -/
private def msgLen (q : List Bool) : ℕ := (frames (undelimit q)).length

/-- The decoder of the points of the messages of the machine. -/
private def ptDecoder : Decoder encPt := Decoder.list (Decoder.pair Decoder.nat Decoder.unary)

/-- The values of the point of a message of the machine, in the order of its variables. -/
private def msgPt (q : List Bool) : List ℕ := (ptDecoder.decode (dropDelimited q)).map Prod.snd

/-! ### The reply of the oracle prover -/

/-- The values of the reply to a query about a binary connective at the block `s`, `l`: the values
of the two arguments, read from the circuit. -/
private def binVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  [queryValue ev c k ψ (s + 1) (leftLen ψ s) pt,
    queryValue ev c k ψ (s + 1 + leftLen ψ s) (l - 1 - leftLen ψ s) pt]

/-- The values of the reply to a query about an operator at the block `s`, `l`: the coefficients
of the polynomial of degree at most `D` that takes at `0, …, D` the values of the body at the
point with the variable of the operator set to them, read from the circuit. -/
private def opVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  interpMod (modulus ψ) (loopInput ψ).degree
    ((List.range ((loopInput ψ).degree + 1)).map fun z =>
      queryValue ev c k ψ (s + 1) (l - 1)
        (ValueInstance.setPoint ⟨loopInput ψ, pt, 0⟩ (headTok ψ s).2 z))

/-- The values of the reply to a query about a node of the given kind. -/
private def replyValsOf (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : ArithQBF.Kind → List ℕ
  | .and | .or => binVals ev c k ψ s l pt
  | .ex | .all | .lin => opVals ev c k ψ s l pt
  | _ => []

/-- **The values of the reply of the oracle prover** to a query about the block `s`, `l` of the
tokens of the arithmetization at the point `pt`: for a binary connective the values of its two
arguments, for an operator the coefficients of the interpolating polynomial of the body, read
from the circuit code `c` with the evaluator `ev` at the input length `k`, and none for the other
nodes. -/
private def replyVals (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : List ℕ :=
  replyValsOf ev c k ψ s l pt (headTok ψ s).1

/-- The reply of the oracle prover for the instance `I`, to the message `p.2`, with the advice
`p.1`. -/
private noncomputable def oracleBody (p : List Bool × List Bool) (I : AnchoredInstance) :
    List Bool :=
  encodeReply (modulus I.formula)
    (replyVals evalCircuitWord (dropDelimited p.1) (undelimit p.1).length I.formula
      (I.start + I.len - msgLen p.2)
    (firstLen ((loopInput I.formula).tokens.drop (I.start + I.len - msgLen p.2))) (msgPt p.2))

/-- **The oracle prover.** Given the word `y` and the code `w` of the circuit as the advice
`encProd encBits encBits (y, w)`, and a message of the machine, it reads the instance of `y`,
locates the block of the message at the end of the block of the instance, and replies with the
values that the circuit gives for that block at the point of the message. -/
private noncomputable def oracleReply (adv q : List Bool) : List Bool :=
  withInstance (stripWord (undelimit adv)).tail [] (oracleBody (adv, q))

/-! ### The claim -/

/-- **The claim of the machine for an anchored instance** with the value `v`: the parameters of the
machine on `ψ` with the tokens of the block, and the claim that the value is `v` at the point. -/
private def claimOf (ψ : QBF ℕ) (s l : ℕ) (pt : List ℕ) (v : ℕ) : ClaimInput :=
  ⟨{ loopInput ψ with tokens := ((loopInput ψ).tokens.drop s).take l },
    ⟨(loopInput ψ).xs.map fun x => (x, lookupPt ((loopInput ψ).xs.zip pt) x % modulus ψ), v⟩⟩

/-! ### The checker -/

/-- The arguments of the checker: the word of an instance, the code of a circuit and the coins. -/
private structure ChkArgs where
  /-- The word of the arguments of the checker. -/
  word : List Bool
  /-- The circuit code of the arguments of the checker. -/
  code : List Bool
  /-- The coins of the arguments of the checker. -/
  coins : List Bool

/-- The encoding of the arguments of the checker: `(word, code, coins)` in field order as
`encProd encBits (encProd encBits encBits)`. -/
private enc_structure encChkArgs : ChkArgs where
  word : encBits,
  code : encBits,
  coins : encBits

/-- The input of the verdict: the checker arguments and the decoded anchored instance. -/
private structure ChkIn where
  /-- The word, circuit code, and coins. -/
  args : ChkArgs
  /-- The decoded anchored instance. -/
  inst : AnchoredInstance

/-- The encoding of the input of the verdict: `(args, inst)` in field order as
`encProd encChkArgs encAnchoredUnary`. -/
private enc_structure encChkIn : ChkIn where
  args : encChkArgs,
  inst : encAnchoredUnary

section Checker

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

/-- The oracle prover as a function of the advice, the history and the message; it ignores the
history. -/
private noncomputable def oracleG : List Bool × (Interaction.History × List Bool) → List Bool
  | (adv, _, q) => oracleReply adv q

/-- The cap on the length of the replies: a polynomial in the length of the input of the
machine, above every honest reply. -/
private noncomputable def replyCap : Polynomial ℕ := (Polynomial.X + 1) ^ 2

/-- **The run of the machine against the oracle prover** on the input `x` with the coins `r`:
whether it accepts. -/
private noncomputable def runAccepts (adv x r : List Bool) : Bool :=
  decide ((Interaction.directRunState M
    (fun h q => (oracleG (adv, (h, q))).take (replyCap.eval x.length)) x r).config.tapes.output =
      [true])

/-- The value of the instance read from the circuit. -/
private noncomputable def readValue (x : ChkArgs) (I : AnchoredInstance) : ℕ :=
  queryValue evalCircuitWord x.code x.word.length I.formula I.start I.len I.point

/-- The number of coins of the run for the instance `I`: `cc * (n + 1) ^ d` for the length `n` of
the word of the claim of its value read from the circuit. -/
private noncomputable def coinCount (x : ChkArgs) (I : AnchoredInstance) : ℕ :=
  cc * ((encClaimInput (claimOf I.formula I.start I.len I.point (readValue x I))).length + 1) ^ d

/-- The checks of the checker that do not involve the coins: the instance is valid, its word is
the one after the leading `true`s, and the bit of the value read from the circuit is set. -/
private noncomputable def chkGuard (x : ChkArgs) (I : AnchoredInstance) : Bool :=
  validB I && decide (encAnchored I = (stripWord x.word).tail) && (readValue x I).testBit I.bit

/-- The verdict of the checker on the instance `I` of the word `x.word`, with the circuit code
`x.code` and the coins `x.coins`. -/
private noncomputable def chkOnInstance (x : ChkArgs) (I : AnchoredInstance) : Bool :=
  chkGuard x I &&
    runAccepts M (encProd encBits encBits (x.word, x.code))
      (encClaimInput (claimOf I.formula I.start I.len I.point (readValue x I)))
      (x.coins.take (coinCount cc d x I))

/-- **The checker** on a word `y`, the code `w` of a circuit and the coins `ρ`. A word of `true`s
is accepted. Otherwise the word after them must be that of a valid instance whose bit is set in
the value read from the circuit, and the machine verifier, run on the claim of that value against
the prover that answers by values read from the circuit, must accept on the first coins. -/
private noncomputable def chk (x : ChkArgs) : Bool :=
  if (stripWord x.word).headD true then true
  else withInstance (stripWord x.word).tail false (chkOnInstance M cc d x)

end Checker

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The word after the leading `true`s is computable in polynomial time. -/
private theorem computableInPolyTime_stripWord {y : γ → List Bool}
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun x => stripWord (y x)) encIn encBits :=
  ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.dropWhileWithInput (xs := y)
    (pred := fun _ b => decide (b = true)) (ComputableInPolyTime.bitsToList.comp hy) (by polytime))

/-- The claim of an instance is computable in polynomial time. -/
private theorem computableInPolyTime_claimOf {ψ : γ → QBF ℕ} {s l v : γ → ℕ}
    {pt : γ → List ℕ} (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => claimOf (ψ x) (s x) (l x) (pt x) (v x)) encIn
      encClaimInput := by
  have hli := computableInPolyTime_loopInput hψ
  have hlu := computableInPolyTime_lookupPt
    (by polytime : ComputableInPolyTime (fun p : γ × ℕ => (loopInput (ψ p.1)).xs.zip (pt p.1))
      (encProd encIn encNat) encPt) (.snd _ _)
  have hmod := computableInPolyTime_modulus (hψ.comp (.fst encIn encNat))
  polytime [claimOf]

private abbrev OracleIn : Type := (List Bool × List Bool) × AnchoredInstance

private abbrev encOracleIn : OracleIn ↪ List Bool :=
  encProd (encProd encBits encBits) encAnchoredUnary

private abbrev oracleStart (p : OracleIn) : ℕ := p.2.start + p.2.len - msgLen p.1.2

private abbrev oracleLen (p : OracleIn) : ℕ :=
  firstLen ((loopInput p.2.formula).tokens.drop (oracleStart p))

/-- The oracle prover is computable in polynomial time. -/
private theorem computableInPolyTime_oracleReply :
    ComputableInPolyTime (fun p : List Bool × List Bool => oracleReply p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hψ : ComputableInPolyTime (fun p : OracleIn => p.2.formula) encOracleIn encQBF := by polytime
  have hfr := computableInPolyTime_frames
  have hml : ComputableInPolyTime (fun p : OracleIn => msgLen p.1.2) encOracleIn encUnary := by
    polytime [msgLen]
  have hs : ComputableInPolyTime oracleStart encOracleIn encUnary := by polytime
  have hl : ComputableInPolyTime oracleLen encOracleIn encUnary :=
    computableInPolyTime_firstLen.comp (by polytime)
  have hpt : ComputableInPolyTime (fun p : OracleIn => msgPt p.1.2)
      encOracleIn (encList encUnary) :=
    ((ComputableInPolyTime.map (.snd encNat encUnary)).comp
      (ptDecoder.computableInPolyTime.comp ComputableInPolyTime.dropDelimited)).comp (by polytime)
  have hrv : ComputableInPolyTime (fun p : OracleIn =>
      replyVals evalCircuitWord (dropDelimited p.1.1) (undelimit p.1.1).length p.2.formula
        (oracleStart p) (oracleLen p) (msgPt p.1.2)) encOracleIn (encList encUnary) := by
    unfold replyVals
    refine ComputableInPolyTime.finite_cases (branch := fun (kk : ArithQBF.Kind) (p : OracleIn) =>
      replyValsOf evalCircuitWord (dropDelimited p.1.1) (undelimit p.1.1).length p.2.formula
        (oracleStart p) (oracleLen p) (msgPt p.1.2) kk) (by polytime) fun kk => ?_
    cases kk with
    | and | or =>
      dsimp only [replyValsOf, binVals]
      refine (computableInPolyTime_queryValue computableInPolyTime_evalCircuitWord (by polytime)
        (by polytime) hψ (by polytime) (by polytime) hpt).cons'
        ((computableInPolyTime_queryValue computableInPolyTime_evalCircuitWord (by polytime)
          (by polytime) hψ (by polytime) (by polytime) hpt).cons' (.const []))
    | ex | all | lin =>
      dsimp only [replyValsOf, opVals]
      have hψ1 := hψ.comp (.fst encOracleIn encUnary)
      have hs1 := hs.comp (.fst encOracleIn encUnary)
      have hl1 := hl.comp (.fst encOracleIn encUnary)
      have hpt1 := hpt.comp (.fst encOracleIn encUnary)
      refine computableInPolyTime_interpMod (computableInPolyTime_modulus hψ)
        (encParams_degree_polyTime (encLoopInput_toParams_polyTime
          (computableInPolyTime_loopInput hψ)))
        (ComputableInPolyTime.mapWithInput (by polytime)
          (computableInPolyTime_queryValue computableInPolyTime_evalCircuitWord (by polytime)
            (by polytime) hψ1 (by polytime) (by polytime)
            (computableInPolyTime_setPoint
              (J := fun q : OracleIn × ℕ => ⟨loopInput q.1.2.formula, msgPt q.1.1.2, 0⟩)
              (by polytime) (by polytime) (by polytime) (by polytime))))
    | _ => exact .const []
  exact computableInPolyTime_withInstance (f := fun p I => oracleBody p I)
    (ComputableInPolyTime.bitsTail.comp
      (computableInPolyTime_stripWord (y := fun p : List Bool × List Bool => undelimit p.1)
        (by polytime))) (.const [])
    (ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary) hrv
      (Cslib.Complexity.binaryWord_polyTime
        (computableInPolyTime_width ((computableInPolyTime_modulus hψ).comp (.fst _ _)))
        (by polytime)))

section Checker

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

open scoped Interaction in
/-- **The checker is computable in polynomial time.** -/
private theorem computableInPolyTime_chk :
    ComputableInPolyTime (chk M cc d) encChkArgs encBool := by
  have horG : ComputableInPolyTime oracleG
      (encProd encBits (encProd Interaction.encHistory encBits)) encBits :=
    ComputableInPolyTime.comp
      (g := fun z : List Bool × (Interaction.History × List Bool) => (z.1, z.2.2))
      computableInPolyTime_oracleReply (by polytime)
  have hdir := Interaction.computableInPolyTime_directRunState M horG replyCap
  have hrun : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      runAccepts M p.2.2 p.1 p.2.1) (encProd encBits (encProd encBits encBits)) encBool := by
    polytime [runAccepts]
  have hI : ComputableInPolyTime (fun p : ChkIn => p.inst) encChkIn encAnchoredUnary := by polytime
  have hrv : ComputableInPolyTime (fun p : ChkIn => readValue p.args p.inst) encChkIn encUnary :=
    computableInPolyTime_queryValue computableInPolyTime_evalCircuitWord (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hcw : ComputableInPolyTime (fun p : ChkIn =>
      encClaimInput (claimOf p.inst.formula p.inst.start p.inst.len p.inst.point
        (readValue p.args p.inst))) encChkIn encBits :=
    ComputableInPolyTime.encoding_comp
      (computableInPolyTime_claimOf (by polytime) (by polytime) (by polytime) (by polytime) hrv)
  have hcc : ComputableInPolyTime (fun p : ChkIn => coinCount cc d p.args p.inst)
      encChkIn encUnary := by polytime [coinCount]
  have hadv := ComputableInPolyTime.encoding_comp
    (f := fun p : ChkIn => (p.args.word, p.args.code)) (output := encProd encBits encBits)
    (by polytime)
  have htb := ComputableInPolyTime.unary_testBit' hrv
    (by polytime : ComputableInPolyTime (fun p : ChkIn => p.inst.bit) encChkIn encUnary)
  have hea := computableInPolyTime_encAnchored hI
  have hvb := computableInPolyTime_validB hI
  have hswIn := computableInPolyTime_stripWord (y := fun p : ChkIn => p.args.word) (by polytime)
  have hinst : ComputableInPolyTime (fun p : ChkIn => chkOnInstance M cc d p.args p.inst)
      encChkIn encBool := by polytime [chkOnInstance, chkGuard]
  have hsw := computableInPolyTime_stripWord (y := fun x : ChkArgs => x.word) (by polytime)
  have hwi := computableInPolyTime_withInstance (f := fun x I => chkOnInstance M cc d x I)
    (ComputableInPolyTime.bitsTail.comp hsw) (.const false)
    ((hinst.comp (encChkIn_mk_polyTime (.fst _ _) (.snd _ _))).of_enc_eq fun _ => rfl)
  polytime [chk]

end Checker

end PolyTime

/-! ### Semantics: reading the values from a correct circuit -/

section Semantics

open Cslib.Circuits Cslib.Circuits.Boolean

/-- The values of the point `r` on the variables `xs`, in order, as the point of an instance. -/
private def ptOf {p : ℕ} (xs : List ℕ) (r : ℕ → ZMod p) : List ℕ := xs.map fun x => (r x).val

/-- The values of the point `ptOf xs r` are below the modulus of the formula. -/
private theorem ptOf_lt (ψ : QBF ℕ) (xs : List ℕ) (r : ℕ → ZMod (loopInput ψ).modulus) :
    ∀ v ∈ ptOf xs r, v < modulus ψ := fun _ hv =>
  let ⟨_, _, h⟩ := List.mem_map.1 hv
  h ▸ modulus_loopInput ψ ▸ ZMod.val_lt _

/-- The assignment of the instance with the point `ptOf xs r` is `r` on the variables of `xs`. -/
private theorem pointFun_ptOf {ψ : QBF ℕ} {s l b : ℕ} {r : ℕ → ZMod (loopInput ψ).modulus} {w : ℕ}
    (hw : w ∈ (loopInput ψ).xs) :
    (⟨ψ, s, l, ptOf (loopInput ψ).xs r, b⟩ : AnchoredInstance).toValue.pointFun w = r w := by
  change ((lookupPt ((loopInput ψ).xs.zip (ptOf (loopInput ψ).xs r)) w : ℕ) :
    ZMod (loopInput ψ).modulus) = r w
  rw [ptOf, ← List.map_prod_left_eq_zip, show ((loopInput ψ).xs.map fun x => (x, (r x).val)) =
    canonPt (loopInput ψ).xs r from rfl, lookupPt_canonPt r hw, ZMod.natCast_zmod_val]

/-- Setting the variable `v` of `xs` to `z < p` in the point `ptOf xs r` of a value instance. -/
private theorem setPoint_ptOf {p : ℕ} (J : ValueInstance) (r : ℕ → ZMod p)
    (hJ : J.point = ptOf J.input.xs r) (v z : ℕ) (hz : z < p) :
    J.setPoint v z = ptOf J.input.xs (Function.update r v (z : ZMod p)) := by
  rw [ValueInstance.setPoint, hJ, ptOf, ← List.map_prod_left_eq_zip, List.map_map]
  exact List.map_congr_left fun x _ => by
    by_cases h : x = v <;> simp [h, ZMod.val_natCast, Nat.mod_eq_of_lt hz]

/-- The value of a block read from a correct circuit is the true value. -/
private theorem queryValue_eq_value {ev : List Bool → Bool} {c : List Bool} {k : ℕ}
    {ψ : QBF ℕ} {s l : ℕ} {pt : List ℕ} {e : ArithQBF ℕ}
    (hD : ∀ w : List Bool, w.length = k → (ev (c ++ w) = true ↔ w ∈ anchoredLanguage))
    (hf : (⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).IsFor e) (hc : ψ.Closed)
    (hlen : pt.length = (loopInput ψ).xs.length) (hlt : ∀ v ∈ pt, v < modulus ψ)
    (hk : anchoredLength ψ l < k) :
    queryValue ev c k ψ s l pt = ((⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).toValue.value e).val :=
  have hf' (j : ℕ) : (⟨ψ, s, l, pt, j⟩ : AnchoredInstance).IsFor e := hf
  queryValue_eq hD hf (fun _ hj => (hf' _).valid hc hlen hlt hj) fun _ hj => by
    rwa [length_encAnchored ((hf' _).valid hc hlen hlt hj)]

/-- **The setting of a correct circuit**: a valid instance for `e` whose word is shorter than the
length `k` of the inputs of a circuit with the code `c` that decides the anchored language. -/
private structure Setting (c : List Bool) (k : ℕ) (I : AnchoredInstance) (e : ArithQBF ℕ) :
    Prop where
  /-- The instance is valid. -/
  valid : I.Valid
  /-- The block of the instance is that of `e`. -/
  isFor : I.IsFor e
  /-- The circuit decides the anchored language on the words of length `k`. -/
  circuit : ∀ w : List Bool, w.length = k →
    (evalCircuitWord (c ++ w) = true ↔ w ∈ anchoredLanguage)
  /-- The word of the instance is shorter than `k`. -/
  small : (encAnchored I).length < k

/-- In the setting of a correct circuit, the value of a block is the true value. -/
private theorem Setting.value_eq {c : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting c k I e) {s' l' : ℕ} {e' : ArithQBF ℕ}
    (r : ℕ → ZMod I.toValue.input.modulus)
    (hf : (⟨I.formula, s', l', ptOf (loopInput I.formula).xs r, 0⟩ : AnchoredInstance).IsFor e')
    (hl : l' ≤ I.len) (hvars : ∀ w ∈ e'.vars, w ∈ (loopInput I.formula).xs) :
    queryValue evalCircuitWord c k I.formula s' l' (ptOf (loopInput I.formula).xs r) =
      (e'.eval r).val := by
  have hk : anchoredLength I.formula l' < k := by
    have := length_encAnchored hS.valid ▸ hS.small
    unfold anchoredLength at this ⊢
    omega
  rw [queryValue_eq_value hS.circuit hf hS.valid.closed (List.length_map ..) (ptOf_lt _ _ _) hk,
    ValueInstance.value]
  exact congrArg ZMod.val (ArithQBF.eval_congr e' fun _ hw => pointFun_ptOf (hvars _ hw))

/-- Reading the instance of the word of an instance. -/
private theorem withInstance_encAnchored {δ : Type} (I : AnchoredInstance) (d : δ)
    (f : AnchoredInstance → δ) : withInstance (encAnchored I) d f = f I := by
  rw [withInstance, show encAnchored I = encRaw I.rawOf from rfl, rawDecoder.decode_enc,
    Option.elim_some, AnchoredInstance.rawOf_toInstance]

/-- **A block that is that of a formula is a valid instance of the value language**: for a closed
formula `ψ`, the instance of the block that begins with the tokens of `e'`, with the length of
`e'` and any point `ptOf xs r`, is valid for `e'`. -/
private theorem validFor_ptOf {ψ : QBF ℕ} (hc : ψ.Closed) {s : ℕ} {e' : ArithQBF ℕ}
    {rest : List (ArithQBF.Kind × ℕ)} (hd : (loopInput ψ).tokens.drop s = e'.tokens ++ rest)
    (r : ℕ → ZMod (loopInput ψ).modulus) :
    (⟨ψ, s, e'.tokens.length, ptOf (loopInput ψ).xs r, 0⟩ : AnchoredInstance).toValue.ValidFor
      e' := by
  have hf : (⟨ψ, s, e'.tokens.length, ptOf (loopInput ψ).xs r, 0⟩ : AnchoredInstance).IsFor e' :=
    ⟨rest, hd, rfl⟩
  have hv := hf.valid hc (List.length_map ..) (ptOf_lt ψ _ r) (prime_modulus ψ).1.pos
  obtain ⟨_, hs, hf''⟩ := hv.exists_isFor
  exact hv.validFor (hf''.unique hf ▸ hs) hf

/-- The claim of an instance is the claim of the machine of its value, at its point. -/
private theorem claimOf_eq (I : AnchoredInstance) (v : ℕ) :
    claimOf I.formula I.start I.len I.point v =
      ⟨I.toValue.input, ⟨canonPt I.toValue.input.xs I.toValue.pointFun, v⟩⟩ :=
  congrArg₂ ClaimInput.mk rfl (congrArg (Claim.mk · v) (List.map_congr_left fun x _ => by
    change (x, lookupPt ((loopInput I.formula).xs.zip I.point) x % modulus I.formula) =
      (x, ((lookupPt ((loopInput I.formula).xs.zip I.point) x : ℕ) :
        ZMod I.toValue.input.modulus).val)
    rw [ZMod.val_natCast]
    exact congrArg (x, ·) (congrArg _ (modulus_loopInput I.formula).symm)))

end Semantics

/-! ### Semantics: the oracle prover agrees with the honest prover -/

section Agreement

open Cslib.Circuits Cslib.Circuits.Boolean

/-- **A reply that encodes the residues of the honest reply agrees with it.** The list `vals` of
residues below the modulus has at most `D + 1` entries and casts to the honest reply to a query
about `e` at `r`: encoded as a reply and read back by the machine, it agrees with the honest
reply. -/
private theorem agreesAt_decodeTyped_encodeReply (J : LoopInput) [NeZero J.modulus]
    {e : ArithQBF ℕ} {r : ℕ → ZMod J.modulus} {vals : List ℕ} {B : ℕ}
    (hB : replyLimit J.modulus J.degree ≤ B) (hlt : ∀ a ∈ vals, a < J.modulus)
    (hlen : vals.length ≤ J.degree + 1)
    (hvals : vals.map (Nat.cast : ℕ → ZMod J.modulus) = honestReplyAt J.degree e r) :
    AgreesAt J.degree (decodeTyped J ((encodeReply J.modulus vals).take B)) e r := by
  have hv : vals = (honestReplyAt J.degree e r).map ZMod.val := by
    rw [← hvals, List.map_map]
    exact (List.map_congr_left fun a ha => by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a ha)]).symm.trans (List.map_id _) |>.symm
  subst hv
  have hlen' : (honestReplyAt J.degree e r).length ≤ J.degree + 1 := by simpa using hlen
  rw [decodeTyped, List.take_take, Nat.min_eq_left hB, decodeReply_encodeReply hlt hlen]
  cases e with
  | bin o e₁ e₂ => exact ⟨getD_decoded _ _ hlen' 0, getD_decoded _ _ hlen' 1⟩
  | op o v e =>
    refine (List.take_of_length_le (by simp)).trans (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    rw [← List.getD_eq_getElem _ _ h₁, getD_decoded _ _ hlen' i, honestReplyAt,
      List.getD_eq_getElem _ _ h₂]
  | _ => trivial

/-- **One step of the agreement, for a binary connective.** In the setting of a correct circuit,
the reply that encodes the values read from the circuit for the block of a binary connective at the
point `r`, read back by the machine, agrees with the honest reply: it gives the values of the two
arguments. -/
private theorem agreesAt_bin {w : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w k I e) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    {o : ArithQBF.Connective} {e₁ e₂ : ArithQBF ℕ} {s : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hd : (loopInput I.formula).tokens.drop s = (ArithQBF.bin o e₁ e₂).tokens ++ rest)
    (hle : (ArithQBF.bin o e₁ e₂).tokens.length ≤ I.len)
    (r : ℕ → ZMod I.toValue.input.modulus) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((encodeReply I.toValue.input.modulus (replyVals evalCircuitWord w k I.formula s
        (ArithQBF.bin o e₁ e₂).tokens.length (ptOf (loopInput I.formula).xs r))).take B))
      (ArithQBF.bin o e₁ e₂) r := by
  have hV := validFor_ptOf hS.valid.closed hd r
  have : NeZero I.toValue.input.modulus := ⟨hV.prime.ne_zero⟩
  let l := (ArithQBF.bin o e₁ e₂).tokens.length
  have hIf : (⟨I.formula, s, l, [], 0⟩ : AnchoredInstance).IsFor (.bin o e₁ e₂) := ⟨rest, hd, rfl⟩
  have hlen : l = e₁.tokens.length + e₂.tokens.length + 1 := by simp [l, tokens_bin]
  rw [replyVals, hIf.headTok_eq (tokens_bin o e₁ e₂),
    show replyValsOf evalCircuitWord w k I.formula s l
        (ptOf (loopInput I.formula).xs r) (connKind o) =
      binVals evalCircuitWord w k I.formula s l
        (ptOf (loopInput I.formula).xs r) by cases o <;> rfl,
    binVals, hIf.leftLen_eq,
    show l - 1 - e₁.tokens.length = e₂.tokens.length by omega,
    hS.value_eq (s' := s + 1) (l' := e₁.tokens.length) r (hIf.bin_left _ 0) (by omega)
      (fun x hx => hV.vars_mem x ((IsChild.bin_left o e₁ e₂).vars_subset x hx)),
    hS.value_eq (s' := s + 1 + e₁.tokens.length) (l' := e₂.tokens.length) r
      (hIf.bin_right _ 0) (by omega)
      (fun x hx => hV.vars_mem x ((IsChild.bin_right o e₁ e₂).vars_subset x hx))]
  exact agreesAt_decodeTyped_encodeReply I.toValue.input hB
    (List.forall_mem_cons.2 ⟨ZMod.val_lt _, List.forall_mem_singleton.2 (ZMod.val_lt _)⟩)
    (Nat.succ_le_succ (one_le_degree _)) (by simp [honestReplyAt])

/-- **One step of the agreement, for an operator.** In the setting of a correct circuit, the reply
that encodes the values read from the circuit for the block of an operator at the point `r`, read
back by the machine, agrees with the honest reply: it gives the coefficients of the polynomial of
its body in the variable of the operator. -/
private theorem agreesAt_op {w : List Bool} {k : ℕ} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w k I e) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    {o : ArithQBF.Operator} {v : ℕ} {e₁ : ArithQBF ℕ} {s : ℕ} {rest : List (ArithQBF.Kind × ℕ)}
    (hd : (loopInput I.formula).tokens.drop s = (ArithQBF.op o v e₁).tokens ++ rest)
    (hle : (ArithQBF.op o v e₁).tokens.length ≤ I.len)
    (r : ℕ → ZMod I.toValue.input.modulus) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((encodeReply I.toValue.input.modulus (replyVals evalCircuitWord w k I.formula s
        (ArithQBF.op o v e₁).tokens.length (ptOf (loopInput I.formula).xs r))).take B))
      (ArithQBF.op o v e₁) r := by
  have hV := validFor_ptOf hS.valid.closed hd r
  have : Fact I.toValue.input.modulus.Prime := ⟨hV.prime⟩
  have : NeZero I.toValue.input.modulus := ⟨hV.prime.ne_zero⟩
  let l := (ArithQBF.op o v e₁).tokens.length
  have hIf : (⟨I.formula, s, l, [], 0⟩ : AnchoredInstance).IsFor (.op o v e₁) := ⟨rest, hd, rfl⟩
  have hh : headTok I.formula s = (opKind o, v) := hIf.headTok_eq (tokens_op o v e₁)
  rw [replyVals, hh,
    show replyValsOf evalCircuitWord w k I.formula s l
        (ptOf (loopInput I.formula).xs r) (opKind o) =
      opVals evalCircuitWord w k I.formula s l (ptOf (loopInput I.formula).xs r) by cases o <;> rfl,
    opVals, hh, (modulus_loopInput _).symm,
    List.map_congr_left (g := fun i : ℕ =>
      ((e₁.restrict r v).eval (i : ZMod I.toValue.input.modulus)).val) fun z hz => by
        rw [setPoint_ptOf ⟨loopInput I.formula, ptOf (loopInput I.formula).xs r, 0⟩ r rfl v z
            (Nat.lt_of_lt_of_le (List.mem_range.1 hz) hV.degree_lt),
          hS.value_eq (s' := s + 1) (l' := l - 1) _ (hIf.op _ 0) (by omega)
            (fun x hx => hV.vars_mem x ((IsChild.op o v e₁).vars_subset x hx)),
          ArithQBF.eval_restrict]]
  have hDmax : ArithQBF.maxRoundDegree (.op o v e₁) ≤ I.toValue.input.degree := hV.degree_ge
  exact agreesAt_decodeTyped_encodeReply I.toValue.input hB
    (fun _ ha => lt_of_mem_interpMod hV.prime.pos ha) (length_interpMod _ _ _).le
    (map_natCast_interpMod (p := I.toValue.input.modulus) hV.degree_lt
      ((e₁.natDegree_restrict_le r v).trans (max_le_iff.1 hDmax).1))

/-- **The oracle prover agrees with the honest prover on the queries of the verifier.** In the
setting of a correct circuit with code `w`, the reply of the oracle prover to the message of a
query whose tokens are a suffix of the tokens of the block agrees with the honest reply. -/
private theorem agrees_oracle {y w : List Bool} {I : AnchoredInstance} {e : ArithQBF ℕ}
    (hS : Setting w y.length I e) (hstrip : stripWord y = false :: encAnchored I) {B : ℕ}
    (hB : replyLimit I.toValue.input.modulus I.toValue.input.degree ≤ B)
    (q : QueryAt (ZMod I.toValue.input.modulus)) (hq : q.formula.tokens ++ q.rest <:+ e.tokens) :
    AgreesAt I.toValue.input.degree (decodeTyped I.toValue.input
      ((oracleReply (encProd encBits encBits (y, w)) (queryMessage I.toValue.input q)).take B))
      q.formula q.point := by
  rcases q, hq, hS.isFor with ⟨⟨e', rest', r'⟩, ⟨pre, hpre⟩, ⟨rest₀, hd₀, hl₀⟩⟩
  have hlen : pre.length + (e'.tokens ++ rest').length = I.len := by
    simpa only [List.length_append] using (congrArg List.length hpre).trans hl₀.symm
  have hd : (loopInput I.formula).tokens.drop (I.start + I.len - (e'.tokens ++ rest').length) =
      e'.tokens ++ (rest' ++ rest₀) := by
    rw [show I.start + I.len - (e'.tokens ++ rest').length = I.start + pre.length by omega,
      ← List.drop_drop, hd₀, ← hpre, List.append_assoc, List.drop_left, List.append_assoc]
  simp only [oracleReply, oracleBody, msgLen, msgPt, queryMessage, undelimit_encProd,
    dropDelimited_encProd, encBits_apply, hstrip, List.tail_cons, withInstance_encAnchored,
    frames_encList, List.length_map, ptDecoder.decode_enc, canonPt, List.map_map,
    Function.comp_def, hd, firstLen_tokens_append, (modulus_loopInput _).symm]
  cases e' with
  | bin o e₁ e₂ => exact agreesAt_bin hS hB hd (by simp only [List.length_append] at hlen; omega) r'
  | op o v e₁ => exact agreesAt_op hS hB hd (by simp only [List.length_append] at hlen; omega) r'
  | _ => trivial

end Agreement

/-! ### Completeness and soundness of the checker -/

section Checking

open Cslib.Circuits Cslib.Circuits.Boolean

/-- What remains after the leading `true`s of a word is empty or begins with `false`. -/
private theorem stripWord_eq_nil_or : ∀ y : List Bool,
    stripWord y = [] ∨ ∃ u, stripWord y = false :: u
  | [] => .inl rfl
  | false :: t => .inr ⟨t, rfl⟩
  | true :: t => stripWord_eq_nil_or t

/-- The modulus less one is at most the length of the encoded input of the machine. -/
private theorem modulusPred_le_encClaimInput (J : ClaimInput) :
    J.input.modulusPred ≤ (encClaimInput J).length :=
  le_trans (by enc_len [encLoopInput_apply, encLoopInputFields, encParams_apply, encParamsFields])
    (encClaimInput_input_length_le J)

/-- **The cap on the replies is above every honest reply.** -/
private theorem replyLimit_le (J : ClaimInput) :
    replyLimit J.input.modulus J.input.degree ≤ replyCap.eval (encClaimInput J).length := by
  have h1 : J.input.degree ≤ (encClaimInput J).length :=
    le_trans (by enc_len [encLoopInput_apply, encLoopInputFields, encParams_apply, encParamsFields])
      (encClaimInput_input_length_le J)
  have hw : width J.input.modulus ≤ J.input.modulus := Nat.succ_le_of_lt
    ((Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero _)).2 Nat.lt_two_pow_self)
  rw [replyLimit, replyCap, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, pow_two]
  exact Nat.mul_le_mul (Nat.succ_le_succ h1)
    (hw.trans (Nat.succ_le_succ (modulusPred_le_encClaimInput J)))

/-- The machine `M` with the clock `cc * (n + 1) ^ d` realizes the claim verifier: for every claim
it computes, as a program that makes oracle calls, the same distribution as the claim verifier. -/
private def Realizes {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (cc d : ℕ) : Prop :=
  ∀ (J : ClaimInput) (S : Type) (oracle : Unit × List Bool → StateT S PMF (List Bool)) (s : S),
    ProbOracleComp.runWith oracle (encBool <$> claimVerifier J) s =
      ProbOracleComp.runWith oracle
        (M.runOracle (cc * ((encClaimInput J).length + 1) ^ d) (encClaimInput J)) s

/-- **The oracle prover** of the advice `adv` on the input `x`: the prover that answers every
message by `oracleReply`, cut to `replyCap` bits. -/
private noncomputable def oracleProver (adv x : List Bool) : Prover Unit :=
  Prover.ofHistoryFun fun h q => (oracleG (adv, (h, q))).take (replyCap.eval x.length)

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

omit [Finite Control] in
/-- **Acceptance against the oracle prover is a count of coin strings.** -/
private theorem acceptProb_oracleProver (hM : Realizes M cc d) (J : ClaimInput) (adv : List Bool) :
    acceptProb (claimVerifier J) (oracleProver adv (encClaimInput J)) =
      ((Finset.univ.filter fun r : Fin (cc * ((encClaimInput J).length + 1) ^ d) → Bool =>
        runAccepts M adv (encClaimInput J) (List.ofFn r) = true).card : ENNReal) /
        (2 ^ (cc * ((encClaimInput J).length + 1) ^ d) : ℕ) := by
  rw [oracleProver, Interaction.acceptProb_ofHistoryFun M (fun S oracle s => hM J S oracle s)]
  simp only [runAccepts, Interaction.directRun, decide_eq_true_eq]
  rfl

omit [Finite Control] in
/-- **A run against the oracle prover on a claim that the verifier accepts with certainty accepts
on every coin string** of the length of the clock. -/
private theorem runAccepts_of_acceptProb_eq_one (hM : Realizes M cc d) {J : ClaimInput}
    {adv : List Bool}
    (h : acceptProb (claimVerifier J) (oracleProver adv (encClaimInput J)) = 1) {ρ : List Bool}
    (hρ : ρ.length = cc * ((encClaimInput J).length + 1) ^ d) :
    runAccepts M adv (encClaimInput J) ρ = true := by
  rw [acceptProb_oracleProver M cc d hM] at h
  have hcard := Nat.cast_inj.1 ((ENNReal.div_eq_one_iff
    (Nat.cast_ne_zero.2 (by positivity)) (ENNReal.natCast_ne_top _)).1 h)
  have hall := Finset.card_filter_eq_iff.1 (hcard.trans (by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))
  rw [← BitString.ofFn_ofList hρ]
  exact hall _ (Finset.mem_univ _)

/-- **Soundness against every prover** of the oracle verifier, on a false claim. -/
private theorem accept_le {I : AnchoredInstance} {e : ArithQBF ℕ} (hI : I.Valid) (hf : I.IsFor e)
    (hsub : IsSub e (arithOf I.formula)) {v : ℕ} (hv : v < modulus I.formula)
    (hne : v ≠ (I.toValue.value e).val) (P : Prover Unit) :
    acceptProb (claimVerifier (claimOf I.formula I.start I.len I.point v)) P ≤ 1 / 3 := by
  have hV := hI.validFor hsub hf
  have hcval : ((v : ZMod I.toValue.input.modulus)).val = v := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (modulus_loopInput I.formula ▸ hv)]
  rw [claimOf_eq, ← hcval]
  exact acceptProb_claimVerifier_le I.toValue.input hV.prime e hV.tokens_eq
    (by have := hV.ops_le; omega) hV.degree_ge hV.vars_mem I.toValue.pointFun
    (v : ZMod I.toValue.input.modulus)
    (fun h => hne (hcval ▸ congrArg ZMod.val h.symm)) P

/-- The verifier accepts a true claim read from a correct circuit with probability one. -/
private theorem acceptProb_oracleProver_eq_one {y w : List Bool} {I : AnchoredInstance}
    {e : ArithQBF ℕ}
    (hS : Setting w y.length I e) (hsub : IsSub e (arithOf I.formula))
    (hstrip : stripWord y = false :: encAnchored I) :
    acceptProb (claimVerifier (claimOf I.formula I.start I.len I.point
      (I.toValue.value e).val))
      (oracleProver (encProd encBits encBits (y, w)) (encClaimInput (claimOf I.formula I.start
        I.len I.point (I.toValue.value e).val))) = 1 := by
  have hV := hS.valid.validFor hsub hS.isFor
  have hB := replyLimit_le (claimOf I.formula I.start I.len I.point (I.toValue.value e).val)
  rw [claimOf_eq] at hB ⊢
  exact acceptProb_claimVerifier_eq_one_of_suffix I.toValue.input e hV.tokens_eq hV.degree_ge
    hV.vars_mem I.toValue.pointFun (I.toValue.value e) rfl
    (fun m => (oracleReply (encProd encBits encBits (y, w)) m).take _)
    (fun q hq => agrees_oracle hS hstrip hB q hq)

end Checking

/-! ### The main theorems about the checker -/

section Final

open Cslib.Circuits Cslib.Circuits.Boolean

variable {k : ℕ} {Control : Type} [Finite Control] (M : Turing.MultiTapePTM k Bool Control Unit)
  (cc d : ℕ)

/-- The number of coins `t` of a run of the checker on `y` and the circuit code `w`: none, or the
number of coins of the run on the claim of the valid instance that `y` encodes. -/
private def IsCoinCount (y w : List Bool) (t : ℕ) : Prop :=
  t = 0 ∨ ∃ I : AnchoredInstance, I.Valid ∧ encAnchored I = (stripWord y).tail ∧
    t = coinCount cc d ⟨y, w, []⟩ I

omit [Finite Control] in
/-- **Soundness of the checker.** On a word outside the anchored language and any code `w`, there
are a number of coins `t` and a verdict `P` on `t` coins such that the checker, on every longer
coin string, answers `P` of its first `t` coins, and `P` accepts at most a third of the coin
strings of length `t`. -/
private theorem chk_sound (hM : Realizes M cc d) {y : List Bool} (hy : y ∉ anchoredLanguage)
    (w : List Bool) :
    ∃ (t : ℕ) (P : List Bool → Bool), IsCoinCount cc d y w t ∧
      (∀ ρ : List Bool, t ≤ ρ.length → chk M cc d ⟨y, w, ρ⟩ = P (ρ.take t)) ∧
      3 * (Finset.univ.filter fun r : Fin t → Bool => P (List.ofFn r) = true).card ≤ 2 ^ t := by
  rcases stripWord_eq_nil_or y with hs | ⟨u, hs⟩
  · exact absurd (Or.inl hs) hy
  · have hu : u ∉ anchoredBase := fun hu => hy (Or.inr ⟨u, hu, hs⟩)
    cases hdec : rawDecoder.decode u with
    | none =>
      exact ⟨0, fun _ => false, Or.inl rfl, fun _ _ => by simp [chk, hs, withInstance, hdec],
        by simp⟩
    | some r =>
      have hchk (ρ) : chk M cc d ⟨y, w, ρ⟩ = chkOnInstance M cc d ⟨y, w, ρ⟩ r.toInstance := by
        simp [chk, hs, withInstance, hdec]
      generalize r.toInstance = I at hchk
      by_cases hfirst : chkGuard ⟨y, w, []⟩ I = true
      · obtain ⟨⟨hvalid, henc⟩, hbit⟩ : (validB I = true ∧ encAnchored I = (stripWord y).tail) ∧
            (readValue ⟨y, w, []⟩ I).testBit I.bit = true := by
          simpa only [chkGuard, Bool.and_eq_true, decide_eq_true_eq] using hfirst
        have hI : I.Valid := validB_iff.1 hvalid
        have henc' : encAnchored I = u := by simpa [hs] using henc
        obtain ⟨e, hsub, hf⟩ := hI.exists_isFor
        let v := readValue ⟨y, w, []⟩ I
        let J := claimOf I.formula I.start I.len I.point v
        have hne : v ≠ (I.toValue.value e).val := fun hv =>
          hu (henc' ▸ (encAnchored_mem_anchoredBase hI).2
            ((AnchoredInstance.BitSet_iff hf).2 (hv ▸ hbit)))
        have hle := accept_le hI hf hsub (v := v) (queryValue_lt ..) hne
          (oracleProver (encProd encBits encBits (y, w)) (encClaimInput J))
        rw [acceptProb_oracleProver M cc d hM,
          show (1 / 3 : ENNReal) = ((1 : ℕ) : ENNReal) / ((3 : ℕ) : ENNReal) by norm_num,
          ENNReal.natCast_div_le_natCast_div_iff (by positivity) (by norm_num)] at hle
        exact ⟨cc * ((encClaimInput J).length + 1) ^ d,
          fun r => runAccepts M (encProd encBits encBits (y, w)) (encClaimInput J) r,
          Or.inr ⟨I, hI, henc, rfl⟩,
          fun ρ _ => by
            rw [hchk, chkOnInstance, show chkGuard ⟨y, w, ρ⟩ I = true from hfirst, Bool.true_and]
            rfl,
          by simpa only [one_mul, Nat.mul_comm _ 3] using hle⟩
      · exact ⟨0, fun _ => false, Or.inl rfl,
          fun ρ _ => by
            rw [hchk, chkOnInstance,
              show chkGuard ⟨y, w, ρ⟩ I = false from Bool.eq_false_iff.2 hfirst, Bool.false_and],
          by simp⟩

omit [Finite Control] in
/-- **Perfect completeness of the checker.** On a word of the anchored language and the code of
a circuit that decides the anchored language at its length, there is a number of coins `t` such
that the checker accepts on every coin string of at least `t` coins. -/
private theorem chk_complete (hM : Realizes M cc d) {y : List Bool} (hy : y ∈ anchoredLanguage)
    {C : Circuit signature y.length 1}
    (hC : C.Computes interpretation (single (anchoredLanguage.slice y.length))) :
    ∃ t, IsCoinCount cc d y (evalPrefix C) t ∧
      ∀ ρ : List Bool, t ≤ ρ.length → chk M cc d ⟨y, evalPrefix C, ρ⟩ = true := by
  rcases (hy : stripWord y = [] ∨ ∃ u ∈ anchoredBase, stripWord y = false :: u) with
    hs | ⟨u, ⟨I, hI, hIu, hbit⟩, hs⟩
  · exact ⟨0, Or.inl rfl, fun _ _ => by simp [chk, hs]⟩
  · obtain ⟨e, hsub, hf⟩ := hI.exists_isFor
    have hsmall : (encAnchored I).length < y.length := Nat.lt_of_succ_le (by
      have hle : (stripWord y).length ≤ y.length := List.length_dropWhile_le _ y
      simpa only [hs, List.length_cons, ← hIu] using hle)
    have hD (w : List Bool) (hw : w.length = y.length) := eval_evalPrefix_iff C hC hw
    have hv (ρ : List Bool) : readValue ⟨y, evalPrefix C, ρ⟩ I = (I.toValue.value e).val :=
      queryValue_eq_value hD hf hI.closed hI.point_length hI.point_lt
        (length_encAnchored hI ▸ hsmall)
    have hfirst (ρ : List Bool) : chkGuard ⟨y, evalPrefix C, ρ⟩ I = true := by
      simp [chkGuard, validB_iff.2 hI, hs, hIu, hv, (AnchoredInstance.BitSet_iff hf).1 hbit]
    have hone := acceptProb_oracleProver_eq_one ⟨hI, hf, hD, hsmall⟩ hsub (hIu ▸ hs)
    refine ⟨coinCount cc d ⟨y, evalPrefix C, []⟩ I, Or.inr ⟨I, hI, hs ▸ hIu, rfl⟩, fun ρ hρ => ?_⟩
    simp only [chk, hs, List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, ← hIu,
      withInstance_encAnchored, chkOnInstance, hfirst, Bool.true_and, hv]
    exact runAccepts_of_acceptProb_eq_one M cc d hM hone (by
      rw [List.length_take, show coinCount cc d ⟨y, evalPrefix C, ρ⟩ I =
        coinCount cc d ⟨y, evalPrefix C, []⟩ I from rfl, Nat.min_eq_left hρ, coinCount, hv])

/-- The claim of the zero value on the instance of a word, or a fixed claim: its length bounds the
number of coins. -/
private noncomputable def claimZero (y : List Bool) : ClaimInput :=
  withInstance (stripWord y).tail (claimOf QBF.top 0 0 [] 0) fun I =>
    claimOf I.formula I.start I.len I.point 0

/-- The claim of the zero value is computable in polynomial time. -/
private theorem computableInPolyTime_claimZero :
    ComputableInPolyTime claimZero encBits encClaimInput :=
  computableInPolyTime_withInstance (f := fun _ I => claimOf I.formula I.start I.len I.point 0)
    (ComputableInPolyTime.bitsTail.comp (computableInPolyTime_stripWord .id')) (.const _)
    (computableInPolyTime_claimOf (by polytime) (by polytime) (by polytime)
      (by polytime) (.const 0))

/-- **The number of coins is polynomial in the length of the word.** -/
private theorem exists_coin_bound :
    ∃ q : Polynomial ℕ,
      ∀ (y w : List Bool) (t : ℕ), IsCoinCount cc d y w t → t ≤ q.eval y.length := by
  obtain ⟨P, hP⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le
    computableInPolyTime_claimZero (Polynomial.C cc * (2 * Polynomial.X + 1) ^ d)
  refine ⟨P, fun y w t ht => ?_⟩
  rcases ht with rfl | ⟨I, hI, hIu, rfl⟩
  · exact Nat.zero_le _
  · let J0 := claimOf I.formula I.start I.len I.point 0
    have h0 := hP y
    rw [show claimZero y = J0 by rw [claimZero, ← hIu, withInstance_encAnchored]] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at h0
    have hv : readValue ⟨y, w, []⟩ I < modulus I.formula := queryValue_lt ..
    have hmod : modulus I.formula = J0.input.modulusPred + 1 := (modulus_loopInput I.formula).symm
    have hm := modulusPred_le_encClaimInput J0
    have hval : (encClaimInput (claimOf I.formula I.start I.len I.point
        (readValue ⟨y, w, []⟩ I))).length =
        (encClaimInput J0).length + readValue ⟨y, w, []⟩ I := by
      enc_len [J0, claimOf, encClaimInput_apply, encClaimInputFields,
        encClaim_apply, encClaimFields]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h0

end Final

/-! ### A checker with a fixed number of coins -/

open Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- **A same-length checker for the anchored language**: the checker property of the language of
[MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses, in circuit form. There are a
polynomial `q` and a polynomial-time `chk`, reading a word `y`, a word `w` in place of a circuit
code and `q.eval |y|` coins, such that: if `y` is in the anchored language and `w` is the code of a
De Morgan circuit that decides the anchored language at the length of `y`, then `chk` accepts on
every coin string; and if `y` is not in the language, then for every `w` it accepts on at most a
third of the coin strings. `PSPACE` membership, which Theorem 2.2 also states, is not proved
(open under #889). -/
theorem exists_checker_anchoredLanguage :
    ∃ (q : Polynomial ℕ) (chk : List Bool × List Bool × List Bool → Bool),
      ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool ∧
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : BitString (q.eval y.length), chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : BitString (q.eval y.length) | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) := by
  obtain ⟨k, Control, hfin, M, cc, d, hreal⟩ := isOraclePPTOn_claimVerifier.exists_halting_polyClock
  have hM : Realizes M cc d := fun J S oracle s => by
    simpa only [ProbOracleComp.runWith_map] using (hreal J S oracle s).1
  obtain ⟨q, hq⟩ := exists_coin_bound cc d
  refine ⟨q, fun p => chk M cc d ⟨p.1, p.2.1, p.2.2⟩,
    (computableInPolyTime_chk M cc d).comp (by polytime), fun y C hC hy ρ => ?_, fun y hy w => ?_⟩
  · obtain ⟨t, hok, hall⟩ := chk_complete M cc d hM hy hC
    exact hall _ ((List.length_ofFn (f := ρ)).symm ▸ hq y _ t hok)
  · obtain ⟨t, P, hok, hchk, hcard⟩ := chk_sound M cc d hM hy w
    have htN : t ≤ q.eval y.length := hq y w t hok
    rw [show #{ρ : BitString (q.eval y.length) | chk M cc d ⟨y, w, List.ofFn ρ⟩ = true} =
        #{ρ : BitString (q.eval y.length) | P ((List.ofFn ρ).take t) = true} from
        congrArg Finset.card (Finset.filter_congr fun ρ _ => by
          rw [hchk _ ((List.length_ofFn (f := ρ)).symm ▸ htN)]),
      Cslib.BitString.card_filter_take htN (fun l => P l = true), ← Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left _ hcard).trans_eq (by rw [← pow_add, Nat.sub_add_cancel htN])

end Cslib.Complexity.QBFProtocol
