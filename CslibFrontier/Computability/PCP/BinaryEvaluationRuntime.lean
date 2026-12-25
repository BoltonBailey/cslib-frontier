/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.BitString
public import Mathlib.LinearAlgebra.Lagrange
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.CharP.Two

/-!
# Encoded binary vanishing-code product check

For a fixed random tape, read the input and quotient at the same binary evaluation point
and check the product with the nodal factors. The reply reads are capped at the modulus
degree, and reduction fills missing coefficients of short replies with zeros. This is the
product-test phase of the verifier tracked in #8457. A randomized composition supplies both
this check and a quotient verifier with prefixes of one sampled tape.

## Main definitions

* `Cslib.PCP.BinaryEvaluationInput`: the supplied modulus, prefix width, vanishing points,
  and tape.
* `Cslib.PCP.BinaryEvaluationInput.productCheck`: the encoded fixed-tape product test.
* `Cslib.PCP.BinaryEvaluationInput.rootFactor`: the reply-independent product at the tape's point.
* `Cslib.PCP.binaryVanishingRandomCheck`: the quotient and product checks on one tape.

## Main results

* `Cslib.PCP.BinaryEvaluationInput.isOraclePPTOn_productCheck`: the strict oracle running-time
  bound includes the address and the product computation.
* `Cslib.PCP.BinaryEvaluationInput.run_productCheck`: with fixed replies the program tests
  the nodal-product equation modulo the supplied polynomial at the decoded point.
* `Cslib.PCP.isOraclePPTOn_binaryVanishingRandomCheck`: strict oracle time for the composition.
* `Cslib.PCP.run_binaryVanishingRandomCheck`: the resulting check against fixed replies.
-/

public section

namespace Cslib.PCP

open Turing.MultiTapeTM Probability ComputableInPolyTime Polynomial
open scoped Polynomial

/-- Word inputs to binary evaluation, with the leading one of the modulus implicit. -/
structure BinaryEvaluationInput where
  /-- Lower coefficients of the monic modulus in increasing degree order. -/
  modulusTail : List Bool
  /-- Number of usable tape bits. -/
  width : ℕ
  /-- The points of the vanishing set, as raw coefficient words. -/
  roots : List (List Bool)
  /-- The fixed random tape whose prefix selects the evaluation point. -/
  tape : List Bool

namespace BinaryEvaluationInput

/-- The lower-coefficient word, unary width and root list are field-framed in that order.
The list also frames each root word. The final tape is raw and unframed. -/
enc_structure enc : BinaryEvaluationInput where
  modulusTail : encBits, width : encUnary, roots : (encList encBits), tape : encBits

private def residue (p : BinaryEvaluationInput) (bits : List Bool) : List Bool :=
  modBits (p.modulusTail ++ [true]) bits

@[local fun_prop] private theorem polyTime_residue :
    ComputableInPolyTime (fun p : BinaryEvaluationInput × List Bool => residue p.1 p.2)
      (encProd enc encBits) encBits := by
  unfold residue
  fun_prop

/-- The degree-width address of the point selected by the tape prefix. -/
def address (p : BinaryEvaluationInput) : List Bool := p.residue (p.tape.take p.width)

/-- The point address has one bit per coefficient below the leading term of the modulus. -/
theorem length_address (p : BinaryEvaluationInput) : p.address.length = p.modulusTail.length :=
  length_modBits _ _

/-- Reducing the tape prefix to its address takes polynomial time. -/
@[fun_prop] theorem computableInPolyTime_address : ComputableInPolyTime address enc encBits :=
  polyTime_residue.comp (show ComputableInPolyTime (fun p => (p, p.tape.take p.width))
    enc (encProd enc encBits) from by fun_prop)

/-- The word address has the same residue as the point selected by the tape. -/
theorem mk_polyOfBits_address (p : BinaryEvaluationInput) :
    let g := polyOfBits (p.modulusTail ++ [true])
    AdjoinRoot.mk g (polyOfBits p.address) =
      (decodeBinaryEvaluationPoint g p.width p.tape : AdjoinRoot g) :=
  mk_polyOfBits_modBits _ _

/-- The fixed-width request address decodes to the point selected by the tape prefix. -/
theorem fieldOfBits_address (p : BinaryEvaluationInput) :
    let g := polyOfBits (p.modulusTail ++ [true])
    BinaryField.fieldOfBits (BinaryField.modulusBasis p.modulusTail) p.address =
      (decodeBinaryEvaluationPoint g p.width p.tape : AdjoinRoot g) :=
  (BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ p.length_address.le).trans
    p.mk_polyOfBits_address

/-- Encoding the decoded point in the modulus basis gives the fixed-width address. -/
theorem fieldBits_decodePoint (p : BinaryEvaluationInput) :
    let g := polyOfBits (p.modulusTail ++ [true])
    BinaryField.fieldBits (BinaryField.modulusBasis p.modulusTail)
      (decodeBinaryEvaluationPoint g p.width p.tape : AdjoinRoot g) = p.address := by
  dsimp only
  rw [← p.fieldOfBits_address]
  exact BinaryField.fieldBits_fieldOfBits_of_length _ p.length_address

/-- Read the input and quotient symbols at the field address selected by the tape prefix.
The first call uses `wordChannel` and the second uses `quotientChannel`. Each reply is
read up to the degree of the supplied monic modulus. -/
private def readSymbols {Op : Type} (wordChannel quotientChannel : Op)
    (input : BinaryEvaluationInput) : FunctionOracleComp Op (List Bool × List Bool) := do
  let point := input.address
  let limit := input.modulusTail.length
  let word ← List.take limit <$> ProbOracleComp.query (wordChannel, point)
  let quotient ← List.take limit <$> ProbOracleComp.query (quotientChannel, point)
  return (word, quotient)

/-- The fixed-tape oracle-read phase is strict oracle PPT. Only a degree-length prefix
of each reply is read, even when the oracle returns a longer word. -/
private theorem isOraclePPTOn_readSymbols {Op : Type} [DecidableEq Op] [Finite Op]
    (wordChannel quotientChannel : Op) :
    IsOraclePPTOn enc (encProd encBits encBits) (readSymbols wordChannel quotientChannel) := by
  realize_ppt [readSymbols]

private def productStep (p : BinaryEvaluationInput) (acc root : List Bool) : List Bool :=
  modMulBits (p.modulusTail ++ [true]) acc (p.address.zipWith xor (p.residue root))

private theorem length_productStep (p : BinaryEvaluationInput) {acc : List Bool}
    (hacc : acc.length = p.modulusTail.length) (root : List Bool) :
    (productStep p acc root).length = p.modulusTail.length :=
  (modMulBits_spec p.modulusTail acc _ hacc).2.1

/-- Compute the product of the point-minus-root factors once for the supplied tape.
The empty root list gives the residue of one. -/
def rootFactor (p : BinaryEvaluationInput) : List Bool :=
  p.roots.foldl (productStep p) (p.residue [true])

/-- The vanishing factor has the field width. -/
theorem length_rootFactor (p : BinaryEvaluationInput) :
    p.rootFactor.length = p.modulusTail.length := by
  unfold rootFactor
  apply List.foldlRecOn (motive := fun word : List Bool => word.length = p.modulusTail.length)
  · exact length_modBits _ _
  · intros
    apply length_productStep
    assumption

/-- Computing the factor takes polynomial time in the supplied tape and root list. -/
@[local fun_prop] theorem computableInPolyTime_rootFactor :
    ComputableInPolyTime rootFactor enc encBits := by
  unfold rootFactor
  have hinit : ComputableInPolyTime (fun p : BinaryEvaluationInput => p.residue [true])
      enc encBits :=
    polyTime_residue.comp (ComputableInPolyTime.id'.prod (const [true]))
  have hstep : ComputableInPolyTime
      (fun t : (BinaryEvaluationInput × List Bool) × List Bool => productStep t.1.1 t.1.2 t.2)
      (encProd (encProd enc encBits) encBits) encBits := by
    unfold productStep
    fun_prop
  refine foldlWith_inv .id' (by fun_prop) hinit hstep
    (fun p acc => acc.length = p.modulusTail.length)
    (fun _ => length_modBits _ _) (fun p _ root _ hacc => length_productStep p hacc root)
    (size := fun p => (enc p).length) PolyBounded.self ?_
  intro p acc hacc
  have h := enc_modulusTail_length_le p
  enc_len [hacc] at h ⊢

/-- Test the product using a precomputed value of the vanishing polynomial. -/
def productDecisionWithFactor (tail factor word quotient : List Bool) : Bool :=
  modBits (tail ++ [true]) word == modMulBits (tail ++ [true]) factor quotient

/-- The prepared product test takes polynomial time in the four supplied words. -/
@[fun_prop]
theorem computableInPolyTime_productDecisionWithFactor {I : Type} {input : I ↪ List Bool}
    {tail factor word quotient : I → List Bool}
    (htail : ComputableInPolyTime tail input encBits)
    (hfactor : ComputableInPolyTime factor input encBits)
    (hword : ComputableInPolyTime word input encBits)
    (hquotient : ComputableInPolyTime quotient input encBits) :
    ComputableInPolyTime (fun x => productDecisionWithFactor (tail x) (factor x) (word x)
      (quotient x)) input encBool := by
  realize_ppt [productDecisionWithFactor]

/-- Compare the two supplied words using the vanishing polynomial at the tape's point.
The oracle reader supplies words already truncated to the modulus width. -/
def productDecision (p : BinaryEvaluationInput) (word quotient : List Bool) : Bool :=
  productDecisionWithFactor p.modulusTail p.rootFactor word quotient

/-- After computing the factor from the tape, a product decision uses one modular
multiplication of the quotient reply and one modular reduction of the comparison reply. -/
theorem productDecision_eq_rootFactor (p : BinaryEvaluationInput) (word quotient : List Bool) :
    p.productDecision word quotient =
      productDecisionWithFactor p.modulusTail p.rootFactor word quotient := by
  rw [productDecision]

/-- Read the input and quotient symbols at the sampled point. Accept when the input symbol
equals the quotient symbol multiplied by the product of all point-minus-root factors. -/
def productCheck {Op : Type} (wordChannel quotientChannel : Op)
    (p : BinaryEvaluationInput) : FunctionOracleComp Op Bool :=
  (fun (word, quotient) => p.productDecision word quotient) <$>
    readSymbols wordChannel quotientChannel p

/-- For a fixed tape, the encoded product check is strict multitape oracle polynomial time,
including address computation and all field arithmetic. -/
theorem isOraclePPTOn_productCheck {Op : Type} [DecidableEq Op] [Finite Op]
    (wordChannel quotientChannel : Op) :
    IsOraclePPTOn enc encBool (productCheck wordChannel quotientChannel) := by
  have _ := isOraclePPTOn_readSymbols wordChannel quotientChannel
  realize_ppt [productCheck, productDecision, productDecisionWithFactor]

/-- With fixed replies, the product check runs the Boolean comparison on the two reply
prefixes. The law holds for arbitrary modulus, root and reply words. -/
theorem run_productCheck_eq_pure {Op : Type} (wordChannel quotientChannel : Op)
    (p : BinaryEvaluationInput) (reply : Op × List Bool → List Bool) :
    (p.productCheck wordChannel quotientChannel).run (fun q => pure (reply q)) =
      pure (p.productDecision ((reply (wordChannel, p.address)).take p.modulusTail.length)
        ((reply (quotientChannel, p.address)).take p.modulusTail.length)) := by
  simp only [productCheck, readSymbols, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind]

/-- With fixed replies, the encoded check tests the nodal-product equation in the quotient
by the supplied monic modulus. For an irreducible modulus this is the field equation of the
vanishing-code verifier. The roots must be distinct in the quotient, and the request address
represents the point selected by the uniform decoder. -/
theorem run_productCheck {Op : Type} (wordChannel quotientChannel : Op)
    (p : BinaryEvaluationInput)
    (reply : Op × List Bool → List Bool)
    (hroots : (p.roots.map
      (AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) ∘ polyOfBits)).Nodup) :
    let g := polyOfBits (p.modulusTail ++ [true])
    let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.width p.tape
    let request := modBits (p.modulusTail ++ [true]) (p.tape.take p.width)
    let value (op : Op) := AdjoinRoot.mk g (polyOfBits ((reply (op, request)).take
      p.modulusTail.length))
    let roots := p.roots.map (AdjoinRoot.mk g ∘ polyOfBits)
    (productCheck wordChannel quotientChannel p).run (fun call => pure (reply call)) =
      pure (decide (value wordChannel = (Lagrange.nodal roots.toFinset id).eval point *
        value quotientChannel)) := by
  dsimp only
  let g := polyOfBits (p.modulusTail ++ [true])
  let n := p.modulusTail.length
  let value := AdjoinRoot.mk g ∘ polyOfBits
  let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.width p.tape
  have hresidue (bits : List Bool) : value (p.residue bits) = value bits :=
    mk_polyOfBits_modBits _ _
  have hpoint : value p.address = point := p.mk_polyOfBits_address
  have hfactor (root : List Bool) :
      value (p.address.zipWith xor (p.residue root)) = point - value root := by
    have hlen : p.address.length = (p.residue root).length :=
      p.length_address.trans (length_modBits _ _).symm
    change AdjoinRoot.mk g (polyOfBits _) = _
    rw [polyOfBits_zipWith_xor hlen, ← CharTwo.sub_eq_add, map_sub]
    exact congrArg₂ (· - ·) hpoint (hresidue root)
  have hfold (roots : List (List Bool)) (acc : List Bool) (hacc : acc.length = n) :
      let result := roots.foldl (productStep p) acc
      result.length = n ∧
        value result = ((roots.map fun root => point - value root).prod) * value acc := by
    induction roots generalizing acc with
    | nil => simp [hacc]
    | cons root roots ih =>
      obtain ⟨hlen, hp⟩ := ih _ (length_productStep p hacc root)
      refine ⟨hlen, ?_⟩
      rw [List.foldl_cons, hp, List.map_cons, List.prod_cons]
      have hstep : value (productStep p acc root) = value acc * (point - value root) := by
        have hm := (modMulBits_spec p.modulusTail acc
          (p.address.zipWith xor (p.residue root)) hacc).2.2
        rw [map_mul] at hm
        exact hm.trans (congrArg (value acc * ·) (hfactor root))
      rw [hstep]
      ac_rfl
  have hnodal :
      (Lagrange.nodal (p.roots.map value).toFinset id).eval point =
        (p.roots.map fun root => point - value root).prod := by
    rw [Lagrange.eval_nodal, List.prod_toFinset _ hroots, List.map_map]
    rfl
  let word := (reply (wordChannel, p.address)).take n
  let quot := (reply (quotientChannel, p.address)).take n
  obtain ⟨hwidth, hfactorProd⟩ := hfold p.roots (p.residue [true]) (length_modBits _ _)
  change p.rootFactor.length = n at hwidth
  change value p.rootFactor = _ at hfactorProd
  have hone : value (p.residue [true]) = 1 := by
    rw [hresidue]
    change AdjoinRoot.mk g (polyOfBits [true]) = 1
    simp [polyOfBits_cons, polyOfBits_nil]
  rw [hone, mul_one, ← hnodal] at hfactorProd
  let result := modMulBits (p.modulusTail ++ [true]) p.rootFactor quot
  obtain ⟨_, hlen, hprod⟩ := modMulBits_spec p.modulusTail p.rootFactor quot hwidth
  change value result = AdjoinRoot.mk g (polyOfBits p.rootFactor * polyOfBits quot) at hprod
  rw [map_mul] at hprod
  change value result = value p.rootFactor * value quot at hprod
  rw [run_productCheck_eq_pure, productDecision_eq_rootFactor, productDecisionWithFactor]
  change pure (p.residue word == result) =
    pure (decide (value word = (Lagrange.nodal (p.roots.map value).toFinset id).eval point *
      value quot))
  apply congrArg pure
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← hfactorProd, ← hprod, ← hresidue word]
  have hword : (p.residue word).length = n := length_modBits _ _
  simpa only [value, Function.comp_apply, g,
    BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ hword.le,
    BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ hlen.le] using
    (BinaryField.fieldOfBits_eq_iff_of_length (BinaryField.modulusBasis p.modulusTail)
      hword hlen).symm

end BinaryEvaluationInput

/-- Gate the fixed-tape product test on the outcome of the quotient verifier. -/
def BinaryEvaluationInput.checkVanishing {Op : Type} (p : BinaryEvaluationInput)
    (wordChannel quotientChannel : Op) (quotient : FunctionOracleComp Op Bool) :
    FunctionOracleComp Op Bool := do
  if ← quotient then
    p.productCheck wordChannel quotientChannel
  else
    return false

/-- The vanishing check adds at most two word queries to the supplied quotient check's
budget. It draws no additional private coins. -/
theorem BinaryEvaluationInput.isCostBounded_checkVanishing {Op : Type}
    (coinCost : ℕ → ℕ) (queryCost : ℕ) (p : BinaryEvaluationInput)
    (wordChannel quotientChannel : Op) {quotient : FunctionOracleComp Op Bool} {budget : ℕ}
    (hquotient : OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      quotient budget) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (p.checkVanishing wordChannel quotientChannel quotient) (budget + 2 * queryCost) := by
  refine hquotient.bind fun answer => ?_
  cases answer
  · exact .pure _ _
  · change OracleComp.IsCostBounded _ (p.productCheck wordChannel quotientChannel) _
    simp only [productCheck, OracleComp.isCostBounded_map_iff]
    unfold readSymbols
    have hread (channel : Op) :
        OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
          (List.take p.modulusTail.length <$>
            ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (channel, p.address))
          queryCost := by
      simp only [OracleComp.isCostBounded_map_iff, ProbOracleComp.query]
      exact OracleComp.IsCostBounded.query (Sum.inr (channel, p.address))
    rw [two_mul]
    exact (hread wordChannel).bind fun word =>
      ((hread quotientChannel).bind fun quotientWord =>
        OracleComp.IsCostBounded.pure (word, quotientWord) 0).mono (by omega)

/-- Any calls beyond those of the quotient verifier read the two symbols at the fixed point. -/
theorem BinaryEvaluationInput.queriesSatisfy_checkVanishing {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    {quotient : FunctionOracleComp Op Bool} {allowed : Op × List Bool → Prop}
    (hquotient : quotient.QueriesSatisfy allowed)
    (hword : allowed (wordChannel, p.address)) (hpoint : allowed (quotientChannel, p.address)) :
    (p.checkVanishing wordChannel quotientChannel quotient).QueriesSatisfy allowed := by
  refine hquotient.bind fun answer => ?_
  cases answer
  · exact OracleComp.QueriesSatisfy.pure _
  · change (p.productCheck wordChannel quotientChannel).QueriesSatisfy allowed
    simp only [productCheck, OracleComp.queriesSatisfy_map_iff]
    unfold readSymbols
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hword))
      fun _ => OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hpoint))
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- Strict oracle time composes the quotient verifier with the product test on acceptance. -/
theorem BinaryEvaluationInput.isOraclePPTOn_checkVanishing {Op α : Type}
    [DecidableEq Op] [Finite Op] (wordChannel quotientChannel : Op) {encIn : α ↪ List Bool}
    {input : α → BinaryEvaluationInput} {quotient : α → FunctionOracleComp Op Bool}
    (hinput : ComputableInPolyTime input encIn BinaryEvaluationInput.enc)
    (hquotient : IsOraclePPTOn encIn encBool quotient) :
    IsOraclePPTOn encIn encBool
      (fun a => (input a).checkVanishing wordChannel quotientChannel (quotient a)) := by
  have _ := BinaryEvaluationInput.isOraclePPTOn_productCheck wordChannel quotientChannel
  realize_ppt [BinaryEvaluationInput.checkVanishing]

/-- When the quotient check returns a fixed verdict, the vanishing check combines it
with the product decision computed from the two reply prefixes. -/
theorem BinaryEvaluationInput.run_checkVanishing_eq_pure {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    (quotient : FunctionOracleComp Op Bool) (reply : Op × List Bool → List Bool)
    (acceptsQuotient : Bool) (hquotient : quotient.run (fun q => pure (reply q)) =
      pure acceptsQuotient) :
    (p.checkVanishing wordChannel quotientChannel quotient).run (fun q => pure (reply q)) =
      pure (acceptsQuotient &&
        p.productDecision ((reply (wordChannel, p.address)).take p.modulusTail.length)
          ((reply (quotientChannel, p.address)).take p.modulusTail.length)) := by
  simp only [checkVanishing, ProbOracleComp.run_bind, hquotient, pure_bind]
  cases acceptsQuotient
  · rfl
  · exact p.run_productCheck_eq_pure wordChannel quotientChannel reply

/-- Truncating replies at the modulus width preserves the vanishing check whenever it
preserves the supplied quotient verifier. -/
theorem BinaryEvaluationInput.run_checkVanishing_take {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    (quotient : FunctionOracleComp Op Bool) (reply : Op × List Bool → List Bool)
    (hquotient : quotient.run (fun q => pure ((reply q).take p.modulusTail.length)) =
      quotient.run (fun q => pure (reply q))) :
    (p.checkVanishing wordChannel quotientChannel quotient).run
      (fun q => pure ((reply q).take p.modulusTail.length)) =
    (p.checkVanishing wordChannel quotientChannel quotient).run (fun q => pure (reply q)) := by
  simp only [checkVanishing, ProbOracleComp.run_bind, hquotient]
  congr 1
  funext accepts
  cases accepts
  · rfl
  · simp only [ite_true, run_productCheck_eq_pure, List.take_take, min_self]

/-- For fixed replies the quotient verifier gates the decoded nodal-product equation. -/
theorem BinaryEvaluationInput.run_checkVanishing {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    (quotient : FunctionOracleComp Op Bool) (reply : Op × List Bool → List Bool)
    (hroots : (p.roots.map
      (AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) ∘ polyOfBits)).Nodup) :
    let g := polyOfBits (p.modulusTail ++ [true])
    let roots := (p.roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.width p.tape
    let value (op : Op) := AdjoinRoot.mk g
      (polyOfBits ((reply (op, p.address)).take p.modulusTail.length))
    let oracle := fun q => pure (reply q)
    (p.checkVanishing wordChannel quotientChannel quotient).run oracle = do
      let accepted ← quotient.run oracle
      return accepted && decide (value wordChannel =
        (Lagrange.nodal roots id).eval point * value quotientChannel) := by
  simp only [checkVanishing, ProbOracleComp.run_bind]
  congr 1
  funext accepted
  cases accepted
  · simp
  · simp only [Bool.true_and, ↓reduceIte,
      p.run_productCheck wordChannel quotientChannel reply hroots]
    exact congrArg pure (decide_eq_decide.mpr Iff.rfl)

section RandomCheck

open scoped BinaryEvaluationInput

variable {Op α : Type} (wordChannel quotientChannel : Op)
  (modulusTail : α → List Bool) (roots : α → List (List Bool))
  (quotientWidth pointWidth : α → ℕ)
  (checkQuotient : α × List Bool → FunctionOracleComp Op Bool)

/-- Use one tape for the supplied quotient verifier and the encoded nodal-product check.
The two checks use their respective prefixes. On quotient rejection the program returns
immediately, before any product queries. -/
noncomputable def binaryVanishingRandomCheck (a : α) : FunctionOracleComp Op Bool := do
  let tape ← ProbOracleComp.sample (BitString.sampleList (max (quotientWidth a) (pointWidth a)))
  let p : BinaryEvaluationInput := ⟨modulusTail a, pointWidth a, roots a, tape⟩
  p.checkVanishing wordChannel quotientChannel (checkQuotient (a, tape.take (quotientWidth a)))

/-- Strict multitape oracle polynomial time composes the supplied quotient verifier with
the sampled tape and the encoded product check. The two widths are computed in unary. -/
theorem isOraclePPTOn_binaryVanishingRandomCheck [DecidableEq Op] [Finite Op]
    {enc : α ↪ List Bool}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (hroots : ComputableInPolyTime roots enc (encList encBits))
    (hquotientWidth : ComputableInPolyTime quotientWidth enc encUnary)
    (hpointWidth : ComputableInPolyTime pointWidth enc encUnary)
    (hquotient : IsOraclePPTOn (encProd enc encBits) encBool checkQuotient) :
    IsOraclePPTOn enc encBool
      (binaryVanishingRandomCheck wordChannel quotientChannel modulusTail roots quotientWidth
        pointWidth checkQuotient) := by
  have _ := BinaryEvaluationInput.isOraclePPTOn_productCheck wordChannel quotientChannel
  realize_ppt [binaryVanishingRandomCheck, BinaryEvaluationInput.checkVanishing]

/-- For fixed oracle replies, the run samples the shared tape, then uses the quotient
verifier's result to gate the quotient-ring equation at the decoded point. -/
theorem run_binaryVanishingRandomCheck (a : α) (reply : Op × List Bool → List Bool)
    (hroots : ((roots a).map
      (AdjoinRoot.mk (polyOfBits (modulusTail a ++ [true])) ∘ polyOfBits)).Nodup) :
    let g := polyOfBits (modulusTail a ++ [true])
    let H := ((roots a).map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let oracle := fun q => pure (reply q)
    (binaryVanishingRandomCheck wordChannel quotientChannel modulusTail roots quotientWidth
      pointWidth checkQuotient a).run oracle = do
        let tape ← BitString.sampleList (max (quotientWidth a) (pointWidth a))
        let accepted ← (checkQuotient (a, tape.take (quotientWidth a))).run oracle
        let point : AdjoinRoot g := decodeBinaryEvaluationPoint g (pointWidth a) tape
        let request := modBits (modulusTail a ++ [true]) (tape.take (pointWidth a))
        let value (op : Op) := AdjoinRoot.mk g (polyOfBits
          ((reply (op, request)).take (modulusTail a).length))
        return accepted && decide (value wordChannel =
          (Lagrange.nodal H id).eval point * value quotientChannel) := by
  simp only [binaryVanishingRandomCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  congr 1
  funext tape
  exact BinaryEvaluationInput.run_checkVanishing ⟨modulusTail a, pointWidth a, roots a, tape⟩
    wordChannel quotientChannel (checkQuotient (a, tape.take (quotientWidth a))) reply hroots

end RandomCheck

end Cslib.PCP
