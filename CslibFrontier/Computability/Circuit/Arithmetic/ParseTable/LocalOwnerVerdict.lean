/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSourcePolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# The owner verdict of a local job

A local job checks its old factors by running two fixed machines, a bucket verifier and a relay
verifier, given by their descriptions `bucket relay : Desc`. Each check is a tagged request: the
tag selects the machine and the word is its input. `requestAccepts` runs the selected machine for a
given number of steps and accepts when the run outputs the encoding of `1`.

The request words are built from the local environment. A request is a literal word followed by
an expansion of bits read from the environment, each read bit replaced by one of two fixed words.
An `OwnerTemplate` records this shape, and `ownerVerdict` accepts when every request of a list of
templates accepts with `clock ^ 20` steps. It is polynomial-time in the unary clock, the templates
and the environment.

Passing the clock in unary would make the job as long as the clock. Instead a job passes the
clock in binary together with a small unary fuel `root`, and `ownerVerdictRoot` runs at clock
`min (root ^ 40) clock`. This agrees with `ownerVerdict` whenever `clock ≤ root ^ 40` and is
polynomial-time in the binary clock and the unary fuel. The fuel `clockRoot m = ⌈m ^ (1 / 40)⌉₊`
satisfies `m ≤ clockRoot m ^ 40`.

## Main definitions

* `Recipe.requestAccepts`: run the verifier a tagged request selects and check its output.
* `Recipe.OwnerTemplate`, `Recipe.OwnerTemplate.request`: a request with a literal lead and
  expanded source bits, and its word in an environment.
* `Recipe.ownerVerdict`: every request of a list of templates accepts.
* `Recipe.ownerVerdictRoot`: the owner verdict at the clock `min (root ^ 40) clock`.
* `Recipe.clockRoot`: the unary fuel `⌈m ^ (1 / 40)⌉₊` of a clock `m`.

## Main results

* `Recipe.ownerVerdictRoot_polyTime`: the root-clock verdict is polynomial-time in the binary
  clock and the unary fuel.
* `Recipe.ownerVerdictRoot_eq`: the root-clock verdict agrees with `ownerVerdict` below
  `root ^ 40`.
* `Recipe.requestAccepts_desc_of_halted`: on the description of a halted machine, a request
  accepts exactly when the machine's output is the encoding of `1`.
* `Recipe.le_clockRoot_pow`, `Recipe.clockRoot_le`, `Recipe.le_clockRoot_pow_ten`: the size of
  the fuel.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal

/-! ### Dispatching tagged requests -/

/-- A request to the dispatcher: a tag selecting the bucket verifier (`false`) or the relay
verifier (`true`), and the input word. -/
abbrev TaggedRequest := Bool × List Bool

/-- A request accepts when the verifier its tag selects, run for `clock` steps on its word, has
halted with the encoding of `1`. -/
def requestAccepts (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest) : Bool :=
  decide (runWord (if request.1 then relay else bucket) request.2 clock = some (encNat 1))

private theorem computableInPolyTime_requestAccepts (bucket relay : Desc) :
    ComputableInPolyTime (fun p : ℕ × TaggedRequest => requestAccepts bucket relay p.1 p.2)
      (encProd encUnary (encProd encBool encBits)) encBool := by
  polytime [requestAccepts]

/-- On the description of a finite binary machine that has halted within `clock` steps, a request
accepts exactly when the machine's output is the encoding of `1`. -/
theorem requestAccepts_desc_of_halted {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    (tm : MultiTapeTM tapes Bool Q) (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest)
    (tag : (if request.1 then relay else bucket) = desc e eBit tm)
    (halt : (tm.runFrom (tm.initCfg request.2) clock).Halted) :
    requestAccepts bucket relay clock request =
      decide ((tm.runFrom (tm.initCfg request.2) clock).output = encNat 1) := by
  rw [requestAccepts, tag, runWord_desc_of_halted e tm halt le_rfl]
  simp only [Option.some.injEq]

/-! ### Owner templates -/

/-- A request to the dispatcher: the tag selecting the bucket (`false`) or relay (`true`)
verifier, a literal lead, and source bits that are each expanded to the word `one` or `zero`. -/
structure OwnerTemplate where
  /-- The dispatcher tag: `false` for the bucket verifier, `true` for the relay verifier. -/
  tag : Bool
  /-- The literal start of the request word. -/
  lead : List Bool
  /-- The source bits expanded after the lead. -/
  reads : List Src
  /-- The word written for a false source bit. -/
  zero : List Bool
  /-- The word written for a true source bit. -/
  one : List Bool
  deriving DecidableEq, Repr

/-- Expand a word bit by bit into the words `one` and `zero` of a template. -/
def OwnerTemplate.expand (o : OwnerTemplate) (bits : List Bool) : List Bool :=
  bits.flatMap fun b => if b then o.one else o.zero

/-- Expanding with the words `[false]` and `[true]` returns the word. -/
theorem OwnerTemplate.expand_singletons (lead : List Bool) (reads : List Src) (tag : Bool)
    (bits : List Bool) :
    OwnerTemplate.expand ⟨tag, lead, reads, [false], [true]⟩ bits = bits := by
  unfold OwnerTemplate.expand
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [ih]

/-- The request of a template in an environment: the lead followed by the expanded sources. -/
def OwnerTemplate.request (o : OwnerTemplate) (env : Env) : TaggedRequest :=
  (o.tag, o.lead ++ o.expand (Src.readAll env o.reads))

/-- The owner verdict: every request of the templates accepts with `clock ^ 20` steps. -/
def ownerVerdict (bucket relay : Desc) (clock : ℕ) (plan : List OwnerTemplate) (env : Env) :
    Bool :=
  (plan.map (·.request env)).all (requestAccepts bucket relay (clock ^ 20))

/-- Encoding of an owner template: its tag bit, then its lead, sources and the two expansion words
as framed words, the source indices in unary. -/
enc_structure eOwnerTemplate : OwnerTemplate where
  tag : encBool, lead : encBits, reads : (encList eSrc), zero : encBits, one : encBits

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem OwnerTemplate.request_polyTime {o : γ → OwnerTemplate} {env : γ → Env}
    (ho : ComputableInPolyTime o encIn eOwnerTemplate)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (o x).request (env x)) encIn (encProd encBool encBits) := by
  unfold OwnerTemplate.request OwnerTemplate.expand
  have hread : ComputableInPolyTime (fun x => Src.readAll (env x) (o x).reads) encIn encBits :=
    Src.readAll_polyTime henv (eOwnerTemplate_reads_polyTime ho)
  have ho' := ho.comp (fst encIn encBool)
  have hbit : ComputableInPolyTime (fun p : γ × Bool => if p.2 then (o p.1).one else (o p.1).zero)
      (encProd encIn encBool) encBits :=
    ite' (snd encIn encBool) (eOwnerTemplate_one_polyTime ho')
      (eOwnerTemplate_zero_polyTime ho')
  have hexp := (bits_encList_polyTime encBool).2.comp
    (flatMapWithInput (f := fun x b => if b then (o x).one else (o x).zero)
      ((bits_encList_polyTime encBool).1.comp hread) ((bits_encList_polyTime encBool).1.comp hbit))
  exact (eOwnerTemplate_tag_polyTime ho).prod (bitsAppend (eOwnerTemplate_lead_polyTime ho) hexp)

/-- The owner verdict is polynomial-time in the unary clock, the templates and the environment. -/
private theorem computableInPolyTime_ownerVerdict (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p : (ℕ × List OwnerTemplate) × Env => ownerVerdict bucket relay p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList eOwnerTemplate)) encEnv) encBool := by
  let enc := encProd (encProd encUnary (encList eOwnerTemplate)) encEnv
  have hclock : ComputableInPolyTime (fun p : (ℕ × List OwnerTemplate) × Env => p.1.1 ^ 20) enc
      encUnary := (unary_pow 20).comp (fst _ _).fst'
  have hplan : ComputableInPolyTime
      (fun p : (ℕ × List OwnerTemplate) × Env => p.1.2.map (·.request p.2))
      enc (encList (encProd encBool encBits)) :=
    mapWithInput (fst _ _).snd' (OwnerTemplate.request_polyTime (snd enc eOwnerTemplate)
      ((snd _ _).comp (fst enc eOwnerTemplate)))
  exact allWith (computableInPolyTime_requestAccepts bucket relay) hclock hplan

end PolyTime

/-! ### Root-encoded clocks -/

/-- The owner verdict at clock `min (root ^ 40) clock`. -/
def ownerVerdictRoot (bucket relay : Desc) (clock root : ℕ) (plan : List OwnerTemplate)
    (env : Env) : Bool :=
  ownerVerdict bucket relay (min (root ^ 40) clock) plan env

/-- When `clock ≤ root ^ 40`, `ownerVerdictRoot` is `ownerVerdict`. -/
theorem ownerVerdictRoot_eq (bucket relay : Desc) {clock root : ℕ} (h : clock ≤ root ^ 40)
    (plan : List OwnerTemplate) (env : Env) :
    ownerVerdictRoot bucket relay clock root plan env =
      ownerVerdict bucket relay clock plan env := by
  rw [ownerVerdictRoot, min_eq_right h]

/-- **The root-clock owner verdict is polynomial-time** in a computed binary clock, unary fuel,
list of templates and environment. -/
theorem ownerVerdictRoot_polyTime (bucket relay : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {clock root : γ → ℕ} {plan : γ → List OwnerTemplate} {env : γ → Env}
    (hclock : ComputableInPolyTime clock encIn encNat)
    (hroot : ComputableInPolyTime root encIn encUnary)
    (hplan : ComputableInPolyTime plan encIn (encList eOwnerTemplate))
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime
      (fun x => ownerVerdictRoot bucket relay (clock x) (root x) (plan x) (env x))
      encIn encBool :=
  ((computableInPolyTime_ownerVerdict bucket relay).comp
    (((binary_min_unary' ((unary_pow 40).comp hroot) hclock).prod hplan).prod henv) :)

/-- The unary fuel of a clock `m`: `⌈m ^ (1 / 40)⌉₊`. -/
noncomputable def clockRoot (m : ℕ) : ℕ :=
  ⌈(m : ℝ) ^ (1 / 40 : ℝ)⌉₊

/-- `(m : ℝ) ^ e ≤ (clockRoot m) ^ k` whenever `e = k / 40`. -/
private theorem rpow_le_clockRoot_pow (m k : ℕ) (e : ℝ) (he : 1 / 40 * k = e) :
    (m : ℝ) ^ e ≤ (clockRoot m : ℝ) ^ k := by
  rw [← he, Real.rpow_mul_natCast (Nat.cast_nonneg m)]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k

/-- `m ≤ (clockRoot m) ^ 40` for every natural `m`. -/
theorem le_clockRoot_pow (m : ℕ) : m ≤ clockRoot m ^ 40 := by
  exact_mod_cast (Real.rpow_one (m : ℝ)).symm.trans_le (rpow_le_clockRoot_pow m 40 1 (by norm_num))

/-- `(clockRoot m : ℝ) ≤ m ^ (1 / 40) + 1` for every natural `m`. -/
theorem clockRoot_le (m : ℕ) : (clockRoot m : ℝ) ≤ (m : ℝ) ^ (1 / 40 : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- Any `cap ≤ m ^ (1 / 4)` is at most `(clockRoot m) ^ 10`. -/
theorem le_clockRoot_pow_ten {m cap : ℕ} (h : (cap : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    cap ≤ clockRoot m ^ 10 := by
  exact_mod_cast h.trans (rpow_le_clockRoot_pow m 10 _ (by norm_num))

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

end
