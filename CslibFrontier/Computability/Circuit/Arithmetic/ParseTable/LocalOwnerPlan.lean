/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactLocalDecode
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerVerdict
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipeCount
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RelayPortAccepts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketScalars
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeVerdictPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Tactic.PolyTime

/-!
# The owner plan of a local job, and the compact local verdict

The owner verdict of a local job (`Recipe.ownerVerdict`) runs one request per owner: an
`Recipe.OwnerTemplate` whose word is a literal lead followed by the owner's old output. This file
computes the leads from public data of polynomial size:

* a record `Recipe.BucketConsts` of public constants: the dimensions `h, low, k, w`, the clock
  length `t`, the advice length and the bits of the fixed initial row;
* one seed `Recipe.OwnerSeed` per owner, in owner order: a cursor and a lane base as raw bits;
* the shift bits, and the literal bits of the advice slice of each owner.

The lane of an owner is `laneBase ⊕ shift`, the bitwise exclusive or `List.zipWith xor`. A
cursor-zero owner sends a bucket lead `zeroLead c ℓ lits` at this lane `ℓ`, for a lead function
`zeroLead` that the plan takes as a parameter. Any other owner sends the relay lead
`Recipe.relayLeadC`, which depends only on its cursor: the framed unary width `2 * w + 16`, the
framed binary clock `55 * inputPortSize + 58` and the initial registers of the physical relay
layout. It is the relay lead `Recipe.relayLead` at the row bus `115` of #8623
(`Recipe.relayLeadC_eq_relayLead`), written as expressions in six scalars so that it is computed
in polynomial time from the constants and a binary cursor. Its word is the relay request
`RelayScan.requestEncoding` of these three parts, as for `Recipe.relayLead`.

The compact local verdict decodes a recipe from a compact head
(`Recipe.decodeCompactRecipe`), builds the owner plan of its old outputs, checks it with the
root-clock owner verdict (`Recipe.ownerVerdictRoot`) and verifies the claims with
`Recipe.recipeVerdict`. Each step is polynomial-time when the bucket lead is, so the verdict is.

## Main definitions

* `Recipe.BucketConsts`, `Recipe.eBucketConsts`: the public constants and their encoding.
* `Recipe.relayLeadC`: the relay lead of a cursor.
* `Recipe.OwnerSeed`, `Recipe.eOwnerSeed`: the seed of an owner and its encoding.
* `Recipe.ownerLeads`: the tagged lead of each owner.
* `Recipe.portPlan`, `Recipe.ownerPlan`: the templates of tagged leads on the old outputs of a
  recipe, and those of the owner leads.

## Main results

* `Recipe.relayLeadC_eq_relayLead`: the relay lead of a cursor is `Recipe.relayLead`.
* `Recipe.ownerPlan_polyTime`: the owner plan is polynomial-time when the bucket lead is.
* `Recipe.computableInPolyTime_compactLocalVerdict`: the compact local verdict is
  polynomial-time when the bucket lead is.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal
open Cslib.WordRAM.RegisterTrace.Compiler

/-! ### The public constants -/

/-- The public constants of the owner leads. -/
structure BucketConsts where
  /-- The butterfly height. -/
  h : ℕ
  /-- The bucket exponent: each bucket has `2 ^ low` rows. -/
  low : ℕ
  /-- The register count of a row. -/
  k : ℕ
  /-- The word width. -/
  w : ℕ
  /-- The clock length. -/
  t : ℕ
  /-- The length of the public advice. -/
  adviceLength : ℕ
  /-- The bits of the fixed initial row. -/
  fixedRow : List Bool
  deriving DecidableEq, Repr

/-- Encoding of the bucket constants: `h, low, k, w` in unary, the clock and advice lengths in
binary, then the fixed row as raw bits. The relay lead needs `low` and `w` in unary, for its
`2 ^ low` rows and its unary width `2 * w + 16`. The fields `h, k` (unary), `t`, the advice length
and the fixed row are carried for the cursor-zero lead `zeroLead` of the owner plan, which reads
the same encoding: the bucket lead of #8623 holds `2 ^ (h + low)` and `2 ^ k` as values. -/
enc_structure eBucketConsts : BucketConsts where
  h : encUnary, low : encUnary, k : encUnary, w : encUnary, t : encNat,
  adviceLength : encNat, fixedRow : encBits

/-! ### The relay lead -/

/-- The six scalars of the relay at a cursor: `h, low, k, w`, the cursor and `2 ^ low`. -/
private def relayBank (c : BucketConsts) (cursor : ℕ) : Fin 6 → ℕ :=
  ![c.h, c.low, c.k, c.w, cursor, 2 ^ c.low]

/-- The 25 initial registers of the relay at a cursor, over the bank `relayBank`: the physical
relay layout (`RelayScan.physical`) at base `relayBase = 26`, with row stride
`tickWidth 115 k w + memoryWidth h low w`. The row bus is fixed at `115`, the one #8623 uses;
`Recipe.relayLead` takes it as an argument `r`. -/
private def relayHeadE : Fin 25 → BucketExpr 6 :=
  let vH : BucketExpr 6 := .var 0
  let vLow : BucketExpr 6 := .var 1
  let vK : BucketExpr 6 := .var 2
  let vW : BucketExpr 6 := .var 3
  let vCursor : BucketExpr 6 := .var 4
  let vRows : BucketExpr 6 := .var 5
  let probeE := ((vW + 1) + vW) + 1
  let tickE := ((115 + 2) * vK + (vW + 1)) + (probeE + 3)
  let memoryE := (vW + 1 + (vH + vLow)) + ((vW + 1 + (vW + vW)) + 1)
  let cellsE := ((vH + vLow) * (vH + vLow) + 1) * vRows
  let strideE := tickE + memoryE
  let portE := (cellsE + vH) * strideE
  ![0, strideE, vRows, vH + vLow, cellsE, vCursor, vLow, 0, 0, 0, 0, 0,
    .ifZero vCursor (vH - 1) (vCursor - 1), 0, portE, 26 + 0 * portE, 26 + 1 * portE,
    26 + (2 + 0) * portE, 26 + (2 + 1) * portE, 1, 1, 0, 0, 0, 0]

/-- The relay clock `55 * inputPortSize + 58`, where the port size is register `14`. -/
private def relayTicksE : BucketExpr 6 := 55 * relayHeadE 14 + 58

open Butterfly in
/-- **The relay lead at a cursor**: the relay request (`RelayScan.requestEncoding`) of the unary
width `2 * w + 16`, the binary clock and the listed initial registers. -/
@[no_expose] noncomputable def relayLeadC (c : BucketConsts) (cursor : ℕ) : List Bool :=
  RelayScan.requestEncoding (2 * c.w + 16, relayTicksE.eval (relayBank c cursor),
    List.ofFn fun j => (relayHeadE j).eval (relayBank c cursor))

open Butterfly in
/-- **The relay lead of a cursor is the relay lead** `Recipe.relayLead` of its position, at the row
bus `115` and with private width `2 * w + 16`. -/
theorem relayLeadC_eq_relayLead (c : BucketConsts) (pos : Position c.h) :
    relayLeadC c pos.1.val = relayLead c.h c.low 115 c.k c.w pos (2 * c.w + 16) := by
  unfold relayLead relayLeadC
  refine congrArg RelayScan.requestEncoding
    (Prod.ext rfl (Prod.ext rfl (congrArg List.ofFn (funext fun j => ?_))))
  fin_cases j
  all_goals first | rfl | exact (val_finRotate_symm pos.1).symm

/-! ### The owner plan -/

/-- The seed of an owner: its cursor and the base of its lane. -/
structure OwnerSeed where
  /-- The cursor of the owner; cursor zero marks a bucket owner. -/
  cursor : ℕ
  /-- The lane base as raw bits, least significant bit first. The lane of the owner is its bitwise
  exclusive or with the shift. -/
  laneBase : List Bool
  deriving DecidableEq, Repr

/-- Encoding of an owner seed: the cursor in binary, then the lane base as raw bits. -/
enc_structure eOwnerSeed : OwnerSeed where
  cursor : encNat, laneBase : encBits

/-- **The lead of an owner** with seed `seed` and literal bits `lits`, at the shift `shift`: at
cursor zero the bucket lead `zeroLead c ℓ lits` at the lane `ℓ = laneBase ⊕ shift` (bitwise, up
to the shorter length), read as a binary number least significant bit first; elsewhere the relay
lead of the cursor. -/
noncomputable def ownerLead (zeroLead : BucketConsts → ℕ → List Bool → List Bool)
    (c : BucketConsts) (shift : List Bool) (seed : OwnerSeed) (lits : List Bool) :
    Bool × List Bool :=
  if seed.cursor = 0 then
    (false, zeroLead c (BitString.lsbValue (List.zipWith xor seed.laneBase shift)) lits)
  else (true, relayLeadC c seed.cursor)

/-- **The leads of the owners**, in owner order: owner `i` has seed `seeds[i]` and literal bits
`lits[i]` (empty when missing), and cursor-zero owners send bucket leads `zeroLead`. -/
noncomputable def ownerLeads (zeroLead : BucketConsts → ℕ → List Bool → List Bool)
    (c : BucketConsts) (seeds : List OwnerSeed) (shift : List Bool)
    (lits : List (List Bool)) : List (Bool × List Bool) :=
  seeds.zipIdx.map fun p => ownerLead zeroLead c shift p.1 (lits.getD p.2 [])

/-- The bucket template of an owner: the literal lead, then its old output bit by bit. -/
def portBucketTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨false, lead, reads, [false], [true]⟩

/-- The relay template of an owner: the literal lead, then its old output, each bit expanded to
the framed binary word of `0` or `1`. -/
def portRelayTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨true, lead, reads, delimit (encNat 0), delimit (encNat 1)⟩

/-- The template of a tagged lead on an old output: the relay template for a true tag and the
bucket template for a false tag. -/
def portTemplate (lead : Bool × List Bool) (reads : List Src) : OwnerTemplate :=
  if lead.1 then portRelayTemplate lead.2 reads else portBucketTemplate lead.2 reads

/-- The plan of a recipe for a list of tagged leads: owner `i` reads its old output
`R.oldOut[i]` after lead `i`. Missing leads are empty bucket leads. -/
def portPlan (leads : List (Bool × List Bool)) (R : LocalRecipe) : List OwnerTemplate :=
  List.ofFn fun i : Fin R.oldOut.length => portTemplate (leads.getD i (false, [])) R.oldOut[i]

/-- **The owner plan** of a recipe: the port plan of the owner leads, with bucket leads
`zeroLead`. -/
noncomputable def ownerPlan (zeroLead : BucketConsts → ℕ → List Bool → List Bool)
    (c : BucketConsts) (R : LocalRecipe) (seeds : List OwnerSeed) (shift : List Bool)
    (lits : List (List Bool)) : List OwnerTemplate :=
  portPlan (ownerLeads zeroLead c seeds shift lits) R

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The relay lead is polynomial-time on computed constants and a computed binary cursor. -/
private theorem relayLeadC_polyTime {c : γ → BucketConsts} {cursor : γ → ℕ}
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hcursor : ComputableInPolyTime cursor encIn encNat) :
    ComputableInPolyTime (fun a => relayLeadC (c a) (cursor a)) encIn encBits := by
  have hb (i : Fin 6) :
      ComputableInPolyTime (fun a => relayBank (c a) (cursor a) i) encIn encNat := by
    fin_cases i <;> polytime [relayBank]
  have hhead : ComputableInPolyTime
      (fun a => List.ofFn fun j => (relayHeadE j).eval (relayBank (c a) (cursor a))) encIn
      (encList encNat) :=
    ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (relayHeadE j)
  have := BucketExpr.eval_polyTime hb relayTicksE
  polytime [relayLeadC]

/-- The lead of an owner is polynomial-time on computed constants, shift, seed and literal
bits, when the bucket lead is polynomial-time. -/
private theorem ownerLead_polyTime {zeroLead : BucketConsts → ℕ → List Bool → List Bool}
    {c : γ → BucketConsts} {shift : γ → List Bool} {seed : γ → OwnerSeed}
    {lits : γ → List Bool}
    (hzero : ComputableInPolyTime (fun p : BucketConsts × ℕ × List Bool =>
      zeroLead p.1 p.2.1 p.2.2) (encProd eBucketConsts (encProd encNat encBits)) encBits)
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hseed : ComputableInPolyTime seed encIn eOwnerSeed)
    (hlits : ComputableInPolyTime lits encIn encBits) :
    ComputableInPolyTime (fun a => ownerLead zeroLead (c a) (shift a) (seed a) (lits a)) encIn
      (encProd encBool encBits) := by
  have hcursor : ComputableInPolyTime (fun a => (seed a).cursor) encIn encNat := by polytime
  have hlane : ComputableInPolyTime (fun a => (seed a).laneBase) encIn encBits := by polytime
  have h0 := hzero.comp
    (hc.prod ((bitsLsbValue (bitsZipWithInput xor hlane hshift)).prod hlits))
  have h1 := relayLeadC_polyTime hc hcursor
  polytime [ownerLead]

attribute [local fun_prop] ownerLead_polyTime

/-- The template of a computed tagged lead on computed reads is polynomial-time. -/
private theorem portTemplate_polyTime {lead : γ → Bool × List Bool} {reads : γ → List Src}
    (hlead : ComputableInPolyTime lead encIn (encProd encBool encBits))
    (hreads : ComputableInPolyTime reads encIn (encList eSrc)) :
    ComputableInPolyTime (fun a => portTemplate (lead a) (reads a)) encIn eOwnerTemplate := by
  polytime [portTemplate, portRelayTemplate, portBucketTemplate]

attribute [local fun_prop] portTemplate_polyTime

/-- The port plan of computed leads on computed old outputs is polynomial-time. -/
private theorem portPlan_polyTime {leads : γ → List (Bool × List Bool)} {R : γ → LocalRecipe}
    (hleads : ComputableInPolyTime leads encIn (encList (encProd encBool encBits)))
    (hout : ComputableInPolyTime (fun a => (R a).oldOut) encIn eSrcLists) :
    ComputableInPolyTime (fun a => portPlan (leads a) (R a)) encIn (encList eOwnerTemplate) := by
  have hmap : ∀ a, portPlan (leads a) (R a) =
      (R a).oldOut.zipIdx.map fun p => portTemplate ((leads a).getD p.2 (false, [])) p.1 :=
    fun a => List.ext_getElem (by simp [portPlan]) fun i hi hi' => by simp [portPlan]
  simp only [hmap]
  polytime

/-- **The owner plan is polynomial-time** on computed constants, old outputs of the recipe,
seeds, shift and literal bits, when the bucket lead `zeroLead` is polynomial-time on its
constants, binary lane and literal bits. The recipe enters only through its old outputs
`R.oldOut`. -/
theorem ownerPlan_polyTime {zeroLead : BucketConsts → ℕ → List Bool → List Bool}
    {c : γ → BucketConsts} {R : γ → LocalRecipe}
    {seeds : γ → List OwnerSeed} {shift : γ → List Bool} {lits : γ → List (List Bool)}
    (hzero : ComputableInPolyTime (fun p : BucketConsts × ℕ × List Bool =>
      zeroLead p.1 p.2.1 p.2.2) (encProd eBucketConsts (encProd encNat encBits)) encBits)
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hout : ComputableInPolyTime (fun a => (R a).oldOut) encIn eSrcLists)
    (hseeds : ComputableInPolyTime seeds encIn (encList eOwnerSeed))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => ownerPlan zeroLead (c a) (R a) (seeds a) (shift a) (lits a)) encIn
      (encList eOwnerTemplate) :=
  portPlan_polyTime (by polytime [ownerLeads]) hout

/-! ### The compact local verdict -/

/-- **The compact local verdict is polynomial-time.** Let the unary fuel `root`, the binary
clock `clockBin` and witness cap `capBin`, the compact head and its halo bits, the binary claims,
the received bits, the bucket constants, the seeds, the shift, the literal bits and the guess be
computed in polynomial time, and let the bucket lead `zeroLead` be polynomial-time on its
constants, binary lane and literal bits. The verdict decodes the recipe `R` of the compact head
and its halo bits, builds the owner plan of `R` from `zeroLead`, the constants, seeds, shift and
literal bits, and accepts when `Recipe.recipeVerdict` accepts with the root-clock owner verdict
of that plan and the cap `min (root ^ 10) capBin`. It is polynomial-time. -/
theorem computableInPolyTime_compactLocalVerdict (cat : CompactCatalog) (bucket relay : Desc)
    {zeroLead : BucketConsts → ℕ → List Bool → List Bool}
    {root clockBin capBin : γ → ℕ} {head : γ → CompactHead}
    {halo recv shift word : γ → List Bool} {claims : γ → List ℕ} {c : γ → BucketConsts}
    {seeds : γ → List OwnerSeed} {lits : γ → List (List Bool)}
    (hzero : ComputableInPolyTime (fun p : BucketConsts × ℕ × List Bool =>
      zeroLead p.1 p.2.1 p.2.2) (encProd eBucketConsts (encProd encNat encBits)) encBits)
    (hroot : ComputableInPolyTime root encIn encUnary)
    (hclock : ComputableInPolyTime clockBin encIn encNat)
    (hcap : ComputableInPolyTime capBin encIn encNat)
    (hhead : ComputableInPolyTime head encIn eCompactHead)
    (hhalo : ComputableInPolyTime halo encIn encBits)
    (hclaims : ComputableInPolyTime claims encIn (encList encNat))
    (hrecv : ComputableInPolyTime recv encIn encBits)
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hseeds : ComputableInPolyTime seeds encIn (encList eOwnerSeed))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits))
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime
      (fun x =>
        let R := decodeCompactRecipe cat (root x) (head x) (halo x)
        recipeVerdict R
          (ownerVerdictRoot bucket relay (clockBin x) (root x)
            (ownerPlan zeroLead (c x) R (seeds x) (shift x) (lits x)))
          (min (root x ^ 10) (capBin x)) (claims x) (recv x) (word x))
      encIn encBool := by
  have hR := (computableInPolyTime_decodeCompactRecipe cat).comp (hroot.prod (hhead.prod hhalo))
  have := LocalRecipe.hidden_polyTime hR
  exact recipeVerdict_polyTime hR (by polytime) hclaims hrecv hword
    (ownerVerdictRoot_polyTime bucket relay hclock hroot
      (ownerPlan_polyTime hzero hc (LocalRecipe.oldOut_polyTime hR) hseeds hshift hlits)
      (by polytime))

end PolyTime

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
