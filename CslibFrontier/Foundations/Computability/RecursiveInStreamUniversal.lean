/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Stream.Defs
public import CslibFrontier.Foundations.Computability.RecursiveInStream
import CslibFrontier.Foundations.Computability.RecursiveInUniversalPartial

/-!
# A universal type-2 machine on Baire space

One oracle code `u` runs every oracle code on Baire space. The index of the code to run is the
first entry of the input stream: the input `Stream'.cons e x` has entry `0` equal to the index `e`
and entry `n + 1` equal to entry `n` of `x`. Relative to every oracle `p`, total or partial, the
code `u` run on `Stream'.cons e x` computes what the code `ofNat Code e` computes relative to `p`
on `x` (`Nat.RecursiveIn.Code.exists_universal_stream`).

The code `u` reads the index `e` from entry `0` of the input through the right half of the join
`p ⊕ z`. It builds the oracle `p ⊕ tail z` from `p ⊕ z` by substitution
(`Nat.RecursiveIn.Code.eval_subst`) and runs the universal code for partial oracles
(`Nat.RecursiveIn.Code.exists_universal_partial`) on `Nat.pair e n` relative to `p ⊕ tail z`.

## Main definitions

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.universalStream`: the partial map that sends an input
  stream to the output of the code that its first entry indexes, run on the rest of the stream.

## Main results

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.exists_universal_stream`: a universal code on Baire space.
* `Cslib.ForMathlib.Nat.RecursiveIn.streamComputableIn_universalStream`: the universal map is
  computable relative to every oracle.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.exists_eq_universalStream_cons`: every map
  computable relative to `p` is the universal map with a fixed index prefixed to the input.

## Implementation notes

Oracles are partial functions `ℕ →. ℕ`, as in `RecursiveInStream.lean`, and every result here
holds for every such oracle. The input stream `z` is total, so the oracle `p ⊕ tail z` handed to
the universal code is partial exactly where `p` is.

## References

* [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable
  Analysis*][BrattkaGherardiPauly2018], Section 2 (p. 5), as background only: the source notes
  that the standard representation of the continuous partial maps on Baire space satisfies natural
  versions of the utm- and smn-theorems and defers the details to [Weihrauch2000]. It states no
  theorem that this file formalizes. The universal code here is an analogue of the utm-theorem for
  oracle codes, with the index carried by the first input entry instead of a tupled name.
* [K. Weihrauch, *Computable Analysis: An Introduction*][Weihrauch2000]: background on type-2
  machines; no locator verified.
-/

public section

open Encodable Denumerable
open _root_.Nat.RecursiveIn (Code)
open _root_.Nat.RecursiveIn.Code
open scoped Cslib.ForMathlib.Partrec Computability

namespace Cslib.ForMathlib.Nat.RecursiveIn

namespace Code

/-- The *universal map* relative to the oracle `p`: it sends an input stream `z` to the output of
the code with index `z 0`, run relative to `p` on the rest of the stream `fun n => z (n + 1)`. -/
def universalStream (p : ℕ →. ℕ) : (ℕ → ℕ) →. (ℕ → ℕ) := fun z =>
  evalStream p (ofNat Code (z 0)) fun n => z (n + 1)

/-- The universal map on an input with the index `e` prefixed: the code `ofNat Code e` run on the
rest. -/
@[simp]
theorem universalStream_cons (p : ℕ →. ℕ) (e : ℕ) (x : ℕ → ℕ) :
    universalStream p (Stream'.cons e x) = evalStream p (ofNat Code e) x := by
  unfold universalStream
  rfl

/-- The code that reads entry `n + 1` of the input at `n`: relative to `p ⊕ z` it computes the
tail of `z`. -/
private noncomputable def tailCode : Code := comp joinRight succ

/-- The code that reads entry `0` of the input at every argument. -/
private noncomputable def headCode : Code := comp joinRight zero

private theorem eval_tailCode (p : ℕ →. ℕ) (z : ℕ → ℕ) :
    eval (p ⊕ (z : ℕ →. ℕ)) tailCode =
      ((fun n => z (n + 1) : ℕ → ℕ) : ℕ →. ℕ) := by
  funext n
  simp only [tailCode, eval, eval_joinRight]
  exact Part.bind_some _ _

private theorem eval_headCode (p : ℕ →. ℕ) (z : ℕ → ℕ) (n : ℕ) :
    eval (p ⊕ (z : ℕ →. ℕ)) headCode n = Part.some (z 0) := by
  simp only [headCode, eval, eval_joinRight, pure, PFun.pure]
  exact Part.bind_some _ _

/-- **A universal code on Baire space.** One code `u` computes, relative to every oracle `p` and
on the input `Stream'.cons e x`, the map that the code `ofNat Code e` computes relative to `p` on
`x`. -/
theorem exists_universal_stream :
    ∃ u : Code, ∀ (p : ℕ →. ℕ) (e : ℕ) (x : ℕ → ℕ),
      evalStream p u (Stream'.cons e x) = evalStream p (ofNat Code e) x := by
  obtain ⟨u₀, hu₀⟩ := exists_universal_partial
  refine ⟨comp (subst u₀ (join joinLeft tailCode)) (pair headCode (pair left right)),
    fun p e x => ?_⟩
  have key (z : ℕ → ℕ) : eval (p ⊕ (z : ℕ →. ℕ))
      (comp (subst u₀ (join joinLeft tailCode)) (pair headCode (pair left right))) =
      eval (p ⊕ ((fun n => z (n + 1) : ℕ → ℕ) : ℕ →. ℕ)) (ofNat Code (z 0)) := by
    funext n
    simp only [eval, eval_subst, eval_join, eval_joinLeft, eval_tailCode, eval_headCode]
    have h : (Nat.pair <$> Part.some (z 0) <*>
        (Nat.pair <$> ((fun n => (Nat.unpair n).1 : ℕ → ℕ) : ℕ →. ℕ) n <*>
          ((fun n => (Nat.unpair n).2 : ℕ → ℕ) : ℕ →. ℕ) n)) = Part.some (Nat.pair (z 0) n) := by
      simp [Seq.seq, Nat.pair_unpair]
    rw [h]
    exact (Part.bind_some (Nat.pair (z 0) n) _).trans (hu₀ _ _ _)
  refine Part.ext fun y => ?_
  exact mem_evalStream.trans <|
    (Eq.congr_left (key (Stream'.cons e x))).trans mem_evalStream.symm

end Code

/-- **The universal map is computable.** Relative to every oracle `p`, the map that runs the code
indexed by the first entry of the input on the rest of the input is itself computable, by the
universal code of `Nat.RecursiveIn.Code.exists_universal_stream`. -/
theorem streamComputableIn_universalStream (p : ℕ →. ℕ) :
    StreamComputableIn p (Code.universalStream p) := by
  obtain ⟨u, hu⟩ := Code.exists_universal_stream
  refine ⟨u, fun z y hy => Code.mem_evalStream.1 ?_⟩
  have hz : Stream'.cons (z 0) (fun n => z (n + 1)) = z := funext fun n => by cases n <;> rfl
  rw [← hz, hu]
  exact hy

/-- **Every computable map factors through the universal map.** A map `F` computable relative to
`p` agrees, on its domain, with the universal map applied to the input prefixed by one fixed
index. -/
theorem StreamComputableIn.exists_eq_universalStream_cons {p : ℕ →. ℕ}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : StreamComputableIn p F) :
    ∃ e : ℕ, ∀ x ∈ F.Dom, F x = Code.universalStream p (Stream'.cons e x) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨encode c, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hx
  have hy' : y ∈ Code.evalStream p c x := hc.mem_evalStream hy
  rw [Code.universalStream_cons, ofNat_encode]
  refine Part.ext fun z => ⟨hc.mem_evalStream, fun hz => ?_⟩
  exact (Part.mem_unique hz hy').symm ▸ hy

end Cslib.ForMathlib.Nat.RecursiveIn
