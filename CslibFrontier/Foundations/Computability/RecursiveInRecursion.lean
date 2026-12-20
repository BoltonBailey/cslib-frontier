/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/RecursiveIn.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInCode
import CslibFrontier.Foundations.Computability.RecursiveInJoin
import CslibFrontier.Foundations.Computability.RecursiveInSmn
import CslibFrontier.Foundations.Computability.RecursiveInUniversalPartial
import CslibFrontier.Foundations.Data.PFun

/-!
# The relativized recursion theorem, uniform in the oracle

Kleene's recursion theorem for oracle codes `Nat.RecursiveIn.Code`: for every computable map
`f` on codes there is a code `c` such that `f c` and `c` compute the same function relative to
**every** oracle `g`, partial oracles included (`Code.fixed_point`). The map `f` is computable
without an oracle, and the fixed point is chosen before the oracle, so one fixed point serves all
oracles. The parameterized form (`Code.fixed_point₂`) gives, for every oracle code `cf`, a code
`c` that computes relative to every `g` what `cf` computes on its own index paired with the input.

The proofs follow Mathlib's `Nat.Partrec.Code.fixed_point` and `Nat.Partrec.Code.fixed_point₂`.
Where Mathlib uses that `Nat.Partrec.Code.eval` is partial recursive, these proofs use one oracle
code that evaluates every oracle code relative to every partial oracle
(`Code.exists_universal_partial`), and Mathlib's `curry` is replaced by the oracle-uniform
`Code.curry`.

## Main results

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.fixed_point`: the relativized recursion theorem, uniform
  in the oracle.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.fixed_point₂`: its parameterized form.

## Relation to the unrelativized recursion theorem

Moschovakis states the theorem as follows [Moschovakis2010] (p. 190): for a recursive partial
function `f(e, x⃗)` there is a number `z̃` with `{z̃}(x⃗) = f(z̃, x⃗)`, relative to universal
functions and `S`-functions that Kleene takes from his enumeration theorem. He reports (p. 189)
that Kleene stated and proved it in §2 of [Kleene1938]. `Code.fixed_point₂` is this form with
`f` computed by an oracle code `cf`, and `Code.fixed_point` is the form for a computable map on
codes. Both extend the source in two ways.

* *Semantics.* Codes are evaluated relative to a partial oracle `g` in the library's sequential
  oracle-code semantics `Code.eval g`, in which a query where `g` is undefined diverges. The
  universal code used in the proof is `Code.exists_universal_partial`.
* *Quantifier order.* The fixed point `c` is chosen before the oracle: one `c` works for every
  partial oracle `g`. In `Code.fixed_point` the map `f` is computable in the ordinary sense
  (`Computable f`, no oracle); in `Code.fixed_point₂` the code `cf` is evaluated relative to the
  same `g` as `c`.

## References

* [Y. N. Moschovakis, *Kleene's amazing second recursion theorem*][Moschovakis2010], pp. 189–190
  (checked): the statement and proof of the (second) recursion theorem, and its attribution to
  §2 of [Kleene1938].
* [S. C. Kleene, *On notation for ordinal numbers*][Kleene1938], §2, p. 153 (checked): the last
  two sentences of §2 state and prove the theorem — for any partial recursive `ψ(z, 𝔵)` there is
  a number `f` which defines `ψ(f, 𝔵)` recursively; take `e` defining `ψ(S¹ₙ(y, y), 𝔵)` and
  `f = S¹ₙ(e, e)`.
-/

public section

open Encodable Denumerable
open _root_.Nat.RecursiveIn (Code)
open _root_.Nat.RecursiveIn.Code

namespace Cslib.ForMathlib.Nat.RecursiveIn.Code

/-- **The relativized recursion theorem, uniform in the oracle.** For every computable map `f`
on oracle codes there is a code `c` such that `f c` and `c` compute the same function relative to
every oracle `g`, including partial ones. The fixed point does not depend on the oracle. This is
the oracle analogue of Mathlib's `Nat.Partrec.Code.fixed_point` and the relativized form of
Kleene's recursion theorem [Kleene1938]. -/
theorem fixed_point {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, ∀ g : ℕ →. ℕ, eval g (f c) = eval g c := by
  obtain ⟨u, hu⟩ := exists_universal_partial
  -- On `⟨x, y⟩`, run the code that code `x` outputs on input `x`, at `y`.
  let cg : Code := comp u (pair (comp u (pair left left)) right)
  have eg : ∀ g x y, eval g cg (Nat.pair x y) =
      (eval g (ofNat Code x) x).bind fun b => eval g (ofNat Code b) y := by
    intro g x y
    simp [cg, eval, Seq.seq, hu, Part.bind_pfun, PFun.coe_val, Part.bind_some_eq_map, Part.bind_map,
      Part.bind_some]
  let F : ℕ → Code := fun x => f (curry cg x)
  have hF : Computable fun x => encode (F x) :=
    Computable.encode.comp
      (hf.comp (primrec₂_curry.comp (_root_.Primrec.const cg) _root_.Primrec.id).to_comp)
  obtain ⟨cF, eF⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨curry cg (encode (ofPartrec cF)), fun g => funext fun n => ?_⟩
  rw [eval_curry, eg, ofNat_encode, eval_ofPartrec, eF]
  simp [F]

/-- **The parameterized relativized recursion theorem.** For every oracle code `cf` there is a
code `c` that computes, relative to every oracle `g`, what `cf` computes on its own index paired
with the input: `Φ^g_c(n) ≃ Φ^g_{cf}(⟨c, n⟩)`. The fixed point does not depend on the oracle. This
is the oracle analogue of Mathlib's `Nat.Partrec.Code.fixed_point₂`, with the uniform family of
partial functions given by the code `cf`. -/
theorem fixed_point₂ (cf : Code) :
    ∃ c : Code, ∀ (g : ℕ →. ℕ) (n : ℕ), eval g c n = eval g cf (Nat.pair (encode c) n) :=
  (fixed_point (f := fun c => curry cf (encode c))
    (primrec₂_curry.comp (_root_.Primrec.const cf) _root_.Primrec.encode).to_comp).imp
    fun c hc g n => by rw [← hc g, eval_curry]

end Cslib.ForMathlib.Nat.RecursiveIn.Code
