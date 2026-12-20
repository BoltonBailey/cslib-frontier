/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Randomness-efficient error amplification for `BPP`, `PromiseBPP`, and `RP`

Naive independent-trial error reduction
(`CslibFrontier.Computability.Complexity.Classes.BPP.Amplification` and
`CslibFrontier.Computability.Complexity.Classes.RP`) amplifies error to `2 ^ (-q(n))` using
`12 * q(n) * p(n)` or `q(n) * p(n)` random bits, incurring a multiplicative blowup in the base
randomness `p(n)`. Following Ajtai, Komlós, and Szemerédi [AjtaiKomlosSzemeredi1987] for one-sided
expander-walk hitting (`RP`/`PromiseRP`) and Cohen and Wigderson [CohenWigderson1989], Impagliazzo
and Zuckerman [ImpagliazzoZuckerman1989], and Gillman [Gillman1998] for two-sided expander-walk
Chernoff amplification (`BPP`/`PromiseBPP`) (see also [AroraBarak09] and
[HooryLinialWigderson2006]), this module replaces independent blocks with a random walk on the
explicit `16`-regular lazy shear-translation expander
`(Cslib.RotationMap.shearTranslation (2 ^ h)).lazy` on `ZMod (2 ^ h) × ZMod (2 ^ h)`, reducing the
randomness requirement to an **additive** `p(n) + O(q(n))` bits.

## Zero-bias binary walk layout

Given `m = p(n)` base coin bits, let `h = (m + 1) / 2` so `m ≤ 2 * h ≤ m + 1`.
* Each vertex `(x, y) ∈ ZMod (2 ^ h) × ZMod (2 ^ h)` encodes as `2 * h` bits via little-endian
  `h`-bit words (`Cslib.BitString.lowBits h x.val ++ Cslib.BitString.lowBits h y.val`), and taking
  the `m`-bit prefix maps vertices onto `BitString m` either `1`-to-`1` (`m` even) or `2`-to-`1`
  (`m` odd), preserving acceptance density identically with zero modulo bias.
* Each of the `16 = 2 ^ 4` neighbors of `(shearTranslation (2 ^ h)).lazy` is indexed bijectively by
  `4` random bits (`Cslib.RotationMap.lazyShearEdgeEquiv`), and each step on
  `ZMod (2 ^ h) × ZMod (2 ^ h)` is computed via division-free modular addition, subtraction,
  increment, and decrement (`Cslib.Complexity.shearStepNat`), certified in polynomial time on
  native `MultiTapeTM`.
* A `t`-step walk consumes `2 * h + 4 * t ≤ p(n) + 1 + 4 * t` random bits and evaluates the base
  verifier on all `t + 1` visited vertices in one bounded-state fold
  (`Cslib.Complexity.expanderWalkAcceptCount`).

## Main definitions

* `Cslib.Complexity.expanderRpStepFactor`, `Cslib.Complexity.expanderBppStepFactor`: explicit walk
  step factors derived from `spectralExpansion_lazy_shearTranslation_le` (`λ ≤ 1 - 1 / 8192`).
* `Cslib.Complexity.shearStepNat`: division-free bit-level transition on `ZMod M × ZMod M`.
* `Cslib.Complexity.expanderWalkAcceptCount`: number of accepting vertices along the `t`-step walk.
* `Cslib.Complexity.expanderWalkAny`: one-sided disjunction along the expander walk.
* `Cslib.Complexity.expanderWalkMajority`: strict majority vote along the expander walk.

## Main results

* `Cslib.Complexity.shearStepNat_eq`: exact step agreement with `(shearTranslation (2 ^ h)).lazy`.
* `Cslib.Complexity.computableInPolyTime_expanderWalkAcceptCount`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkAny`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkMajority`: native `MultiTapeTM` polynomial-time
  certificates.
* `Cslib.Complexity.PromiseProblem.SolvesWithOneSidedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseRP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_RP_iff_exists_additiveRandomness`: AKS / Impagliazzo–Zuckerman
  additive-randomness one-sided error reduction for `PromiseRP` and `RP`.
* `Cslib.Complexity.BoundedErrorAt.expanderWalk`,
  `Cslib.Complexity.PromiseProblem.SolvesWithBoundedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseBPP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_BPP_iff_exists_additiveRandomness`: Cohen–Wigderson /
  Impagliazzo–Zuckerman / Gillman additive-randomness error reduction for `PromiseBPP` and `BPP`.

## References

* [M. Ajtai, J. Komlós, E. Szemerédi, *Deterministic Simulation in LOGSPACE*,
  STOC 1987][AjtaiKomlosSzemeredi1987]
* [A. Cohen, A. Wigderson, *Dispersers, Deterministic Amplification, and Weak Random Sources*,
  FOCS 1989][CohenWigderson1989]
* [R. Impagliazzo, D. Zuckerman, *How to Recycle Random Bits*, FOCS 1989][ImpagliazzoZuckerman1989]
* [D. Gillman, *A Chernoff Bound for Random Walks on Expander Graphs*,
  SIAM J. Comput. 1998][Gillman1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.RotationMap Turing.MultiTapeTM

/-- Walk steps per unit of one-sided error exponent: with lazy shear-translation spectral gap
`1 - λ ≥ 1 / 8192` and yes-density `≥ 1 / 2`, taking `16384 * q(n)` walk steps makes the hitting
failure probability at most `(1 - 1 / 16384) ^ (16384 * q(n)) ≤ exp (-q(n)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderRpStepFactor : ℕ := 16384

/-- Walk steps per unit of `q(n) + 1` for two-sided error reduction: with `1 - λ ≥ 1 / 8192`,
deviation `δ = 1 / 8 < 1 / 6`, and denominator `36` in the expander Chernoff bound
(`Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_dens_gt_le`), taking
`8192 * 64 * 36 * (q(n) + 1)` walk steps gives error at most
`2 * exp (-(q(n) + 1)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderBppStepFactor : ℕ := 18874368

/-! ### Division-free transition on `ZMod (2 ^ h) × ZMod (2 ^ h)` -/

/-- Division-free single step of `(shearTranslation M).lazy` on canonical representatives
`(x, y) ∈ {0, …, M - 1}²`, reading the `4`-bit edge label from `e` (defaulting missing bits to
`false`). -/
@[expose] def shearStepNat (M : ℕ) (v : ℕ × ℕ) (e : List Bool) : ℕ × ℕ :=
  let (x, y) := v
  let b₀ := e.getD 0 false
  let b₁ := e.getD 1 false
  let b₂ := e.getD 2 false
  let b₃ := e.getD 3 false
  if b₀ then (x, y)
  else if !b₂ then
    if !b₃ then
      if !b₁ then (if x + y < M then x + y else x + y - M, y)
      else (if x < y then x + M - y else x - y, y)
    else
      if !b₁ then (x, if y + x < M then y + x else y + x - M)
      else (x, if y < x then y + M - x else y - x)
  else
    if !b₃ then
      if !b₁ then (if x + 1 < M then x + 1 else 0, y)
      else (if 0 < x then x - 1 else M - 1, y)
    else
      if !b₁ then (x, if y + 1 < M then y + 1 else 0)
      else (x, if 0 < y then y - 1 else M - 1)

private theorem shearStepNat_lt {M : ℕ} (hM : 0 < M) {v : ℕ × ℕ} (hv₁ : v.1 < M) (hv₂ : v.2 < M)
    (e : List Bool) :
    (shearStepNat M v e).1 < M ∧ (shearStepNat M v e).2 < M := by
  rcases v with ⟨x, y⟩
  unfold shearStepNat
  grind

/-- `shearStepNat` computes the exact canonical coordinates of a single neighbor step in
`(shearTranslation n).lazy` under the `4`-bit label encoding `lazyShearEdgeEquiv`. -/
theorem shearStepNat_eq (n : ℕ) [NeZero n] (v : ZMod n × ZMod n) (u : BitString 4) :
    shearStepNat n (v.1.val, v.2.val) (List.ofFn u) =
      (((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).1.val,
        ((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).2.val) := by
  rcases v with ⟨x, y⟩
  have hpos : 0 < n := NeZero.pos n
  have hEq {r c d : ℕ} (hr : r < n) (h : r + d = c ∨ r + d + n = c ∨ r + d = c + n) :
      r = ((c : ZMod n) - d).val := by
    refine (ZMod.val_natCast_of_lt hr).symm.trans (congrArg ZMod.val (eq_sub_iff_add_eq.2 ?_))
    rcases h with h | h | h <;> simpa using congrArg (Nat.cast (R := ZMod n)) h
  have hadd (a b : ZMod n) : (if a.val + b.val < n then a.val + b.val else a.val + b.val - n) =
      (a + b).val := by
    simpa using hEq (c := a.val + b.val) (d := 0)
      (by grind [a.val_lt, b.val_lt]) (by grind [a.val_lt, b.val_lt])
  have hsub (a b : ZMod n) : (if a.val < b.val then a.val + n - b.val else a.val - b.val) =
      (a - b).val := by
    simpa using hEq (c := a.val) (d := b.val)
      (by grind [a.val_lt, b.val_lt]) (by grind [a.val_lt, b.val_lt])
  have hinc (a : ZMod n) : (if a.val + 1 < n then a.val + 1 else 0) = (a + 1).val := by
    simpa using hEq (c := a.val + 1) (d := 0) (by grind [a.val_lt]) (by grind [a.val_lt])
  have hdec (a : ZMod n) : (if 0 < a.val then a.val - 1 else n - 1) = (a - 1).val := by
    simpa only [ZMod.natCast_zmod_val, Nat.cast_one] using
      hEq (c := a.val) (d := 1) (by grind [a.val_lt]) (by grind [a.val_lt])
  dsimp only [shearStepNat, lazyShearEdgeEquiv, Equiv.coe_fn_mk]
  rw [show (List.ofFn u).getD 0 false = u 0 by simp, show (List.ofFn u).getD 1 false = u 1 by simp,
    show (List.ofFn u).getD 2 false = u 2 by simp, show (List.ofFn u).getD 3 false = u 3 by simp]
  cases u 0
  · rcases Bool.eq_false_or_eq_true (u 2) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (u 3) with h3 | h3 <;>
      rcases Bool.eq_false_or_eq_true (u 1) with h1 | h1 <;>
      simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        neighbor_lazy_inl, shearTranslation, neighbor_ofPerms_true, neighbor_ofPerms_false,
        shearTranslationMove, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons, Equiv.addRight_symm,
        Equiv.coe_addRight, shearFst_symm, shearFst_apply, shearSnd_symm, shearSnd_apply,
        Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero, neg_mul, one_mul, ← sub_eq_add_neg,
        hadd, hsub, hinc, hdec]
  · simp only [↓reduceIte, neighbor_lazy_inr]

/-! ### Bit-level vertex projection and expander-walk verifiers -/

private def vertexToCoins (m h : ℕ) (v : ℕ × ℕ) : List Bool :=
  (BitString.lowBits h v.1 ++ BitString.lowBits h v.2).take m

private def walkStep {α : Type} (V : α × List Bool → Bool) (par : (α × ℕ) × (ℕ × ℕ))
    (state : (ℕ × ℕ) × ℕ) (edge : List Bool) : (ℕ × ℕ) × ℕ :=
  let ((a, m), (h, M)) := par
  let (v, cnt) := state
  let v' := shearStepNat M v edge
  (v', cnt + (V (a, vertexToCoins m h v')).toNat)

/-- Number of accepting vertices along the `t(n)`-step lazy shear-translation walk of `V` on
`x = (a, r)`, where `n = (enc a).length`, `m = p(n)`, and `h = (m + 1) / 2`. The start vertex is
decoded from the first `2 * h` bits of `r` and the `t(n)` `4`-bit edge labels from `r.drop (2 * h)`;
all `t(n) + 1` visited vertices are evaluated by `V` on their `m`-bit projections. -/
def expanderWalkAcceptCount {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : ℕ :=
  let (a, r) := x
  let n := (enc a).length
  let m := p.eval n
  let h := (m + 1) / 2
  let M := 2 ^ h
  let v₀ := (BitString.binaryValue (BitString.listRow h 0 r).reverse,
    BitString.binaryValue (BitString.listRow h 1 r).reverse)
  let c₀ := (V (a, (BitString.lowBits h v₀.1 ++ BitString.lowBits h v₀.2).take m)).toNat
  let edges := BitString.listRows (t.eval n) 4 (r.drop (2 * h))
  let step := fun (state : (ℕ × ℕ) × ℕ) (edge : List Bool) =>
    let (v, cnt) := state
    let v' := shearStepNat M v edge
    (v', cnt + (V (a, (BitString.lowBits h v'.1 ++ BitString.lowBits h v'.2).take m)).toNat)
  (edges.foldl step (v₀, c₀)).2

/-- Disjunction of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkAny {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (0 < expanderWalkAcceptCount enc t p V x)

/-- Strict majority of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkMajority {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (t.eval (enc x.1).length + 1 < 2 * expanderWalkAcceptCount enc t p V x)

/-! ### Polynomial-time certificates on native `MultiTapeTM` -/

@[fun_prop]
private theorem computableInPolyTime_shearStepNat {β : Type} {encIn : β ↪ List Bool}
    {fM : β → ℕ} {fv : β → ℕ × ℕ} {fe : β → List Bool}
    (hM : ComputableInPolyTime fM encIn encNat)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat))
    (he : ComputableInPolyTime fe encIn encBits) :
    ComputableInPolyTime (fun b => shearStepNat (fM b) (fv b) (fe b)) encIn
      (encProd encNat encNat) := by
  polytime [shearStepNat]

@[fun_prop]
private theorem computableInPolyTime_vertexToCoins {β : Type} {encIn : β ↪ List Bool}
    {fm fh : β → ℕ} {fv : β → ℕ × ℕ} (hm : ComputableInPolyTime fm encIn encUnary)
    (hh : ComputableInPolyTime fh encIn encUnary)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun b => vertexToCoins (fm b) (fh b) (fv b)) encIn encBits := by
  polytime [vertexToCoins]

private theorem foldl_walkStep_invariant {α : Type} (V : α × List Bool → Bool) (a : α)
    (m h : ℕ) (edges : List (List Bool)) (v : ℕ × ℕ) (c : ℕ)
    (hv₁ : v.1 < 2 ^ h) (hv₂ : v.2 < 2 ^ h) :
    let (v', c') := edges.foldl (walkStep V ((a, m), (h, 2 ^ h))) (v, c)
    v'.1 < 2 ^ h ∧ v'.2 < 2 ^ h ∧ c' ≤ c + edges.length := by
  induction edges generalizing v c with
  | nil => exact ⟨hv₁, hv₂, le_rfl⟩
  | cons edge rest ih =>
    have hstep := shearStepNat_lt (Nat.two_pow_pos h) hv₁ hv₂ edge
    obtain ⟨hv1', hv2', hc'⟩ := ih (shearStepNat (2 ^ h) v edge)
      (c + (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge))).toNat) hstep.1 hstep.2
    have hbit := Bool.toNat_le (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge)))
    simp only [List.foldl_cons, walkStep, List.length_cons]
    exact ⟨hv1', hv2', by omega⟩

/-- Counting accepting vertices along an expander walk of polynomial length takes polynomial time
whenever the base verifier `V` does. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAcceptCount {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAcceptCount enc t p V) (encProd enc encBits) encUnary := by
  let encS := encProd (encProd encNat encNat) encUnary
  let mFn (x : α × List Bool) := p.eval (enc x.1).length
  let hFn (x : α × List Bool) := (mFn x + 1) / 2
  let tFn (x : α × List Bool) := t.eval (enc x.1).length
  let v0Fn (x : α × List Bool) :=
    (BitString.binaryValue (BitString.listRow (hFn x) 0 x.2).reverse,
      BitString.binaryValue (BitString.listRow (hFn x) 1 x.2).reverse)
  let edgesFn (x : α × List Bool) := BitString.listRows (tFn x) 4 (x.2.drop (2 * hFn x))
  have hfold := ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits)
    (encB := encS) (encP := encProd (encProd enc encUnary) (encProd encUnary encNat))
    (par := fun x : α × List Bool => ((x.1, mFn x), (hFn x, 2 ^ hFn x))) (list := edgesFn)
    (init := fun x => (v0Fn x, (V (x.1, vertexToCoins (mFn x) (hFn x) (v0Fn x))).toNat))
    (step := walkStep V) (by polytime) (by polytime) (by polytime) (by polytime [walkStep])
    (show ComputableInPolyTime (fun x => 6 * hFn x + tFn x + 4) (encProd enc encBits) encUnary by
      polytime).polyBounded fun x i _ => by
      have hinv := foldl_walkStep_invariant V x.1 (mFn x) (hFn x) ((edgesFn x).take i) (v0Fn x)
        (V (x.1, vertexToCoins (mFn x) (hFn x) (v0Fn x))).toNat
        (by simpa using BitString.binaryValue_lt_two_pow (BitString.listRow (hFn x) 0 x.2).reverse)
        (by simpa using BitString.binaryValue_lt_two_pow (BitString.listRow (hFn x) 1 x.2).reverse)
      rcases hst : ((edgesFn x).take i).foldl _ _ with ⟨⟨vx, vy⟩, vc⟩
      simp only [hst] at hinv
      have := length_encNat_le_of_lt_two_pow hinv.1
      have := length_encNat_le_of_lt_two_pow hinv.2.1
      have := Bool.toNat_le (V (x.1, vertexToCoins (mFn x) (hFn x) (v0Fn x)))
      have : ((edgesFn x).take i).length ≤ tFn x := by simp [edgesFn]
      simp only [encS, length_encProd, encUnary_apply, List.length_replicate]
      omega
  exact hfold.snd'.of_enc_eq fun ⟨_, _⟩ => rfl

/-- Disjunction of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAny {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAny enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkAny]

/-- Strict majority of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkMajority {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkMajority enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkMajority]

/-! ### Exact equivalence between bit tapes and expander walks -/

private abbrev LazyShearEdge := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)

private def zmodEquivFin (h : ℕ) : ZMod (2 ^ h) ≃ Fin (2 ^ h) where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun k := (k.val : ZMod (2 ^ h))
  left_inv a := ZMod.natCast_zmod_val a
  right_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)

private def zmodEquivBitString (h : ℕ) : ZMod (2 ^ h) ≃ BitString h :=
  (zmodEquivFin h).trans (BitString.equivFin h).symm

private def vertexEquivBitString (h : ℕ) : (ZMod (2 ^ h) × ZMod (2 ^ h)) ≃ BitString (h + h) :=
  ((zmodEquivBitString h).prodCongr (zmodEquivBitString h)).trans (Fin.appendEquiv h h)

private theorem ofFn_vertexEquivBitString (h : ℕ) (v : ZMod (2 ^ h) × ZMod (2 ^ h)) :
    List.ofFn (vertexEquivBitString h v) =
      BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val := by
  change List.ofFn (Fin.append (zmodEquivBitString h v.1) (zmodEquivBitString h v.2)) = _
  simp only [List.ofFn_fin_append, zmodEquivBitString, zmodEquivFin, Equiv.trans_apply,
    Equiv.coe_fn_mk, ← BitString.lowBits_eq_ofFn_equivFin_symm]

private def walkTapeEquiv (h t : ℕ) :
    BitString (2 * h + 4 * t) ≃ (ZMod (2 ^ h) × ZMod (2 ^ h)) × (Fin t → LazyShearEdge) :=
  (Equiv.arrowCongr (finCongr (by omega : 2 * h + 4 * t = (h + h) + t * 4))
      (Equiv.refl Bool)).trans
    ((Fin.appendEquiv (h + h) (t * 4)).symm.trans
      ((vertexEquivBitString h).symm.prodCongr
        (BitString.blocksEquiv.trans
          (Equiv.arrowCongr (Equiv.refl (Fin t)) lazyShearEdgeEquiv))))

private theorem ofFn_walkTapeEquiv_symm (h t : ℕ)
    (v : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) :
    List.ofFn ((walkTapeEquiv h t).symm (v, edges)) =
      (BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val) ++
        (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).flatten := by
  rw [← ofFn_vertexEquivBitString, ← BitString.ofFn_blocksEquiv_symm, ← List.ofFn_fin_append]
  exact (List.ofFn_congr (by omega : (h + h) + t * 4 = 2 * h + 4 * t)
    (Fin.append (vertexEquivBitString h v)
      (BitString.blocksEquiv.symm fun i => lazyShearEdgeEquiv.symm (edges i)))).symm

private theorem foldl_walkStep_eq {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ) :
    ∀ (t : ℕ) (v₀ : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) (c₀ : ℕ),
      (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).foldl
          (walkStep V ((a, m), (h, 2 ^ h))) ((v₀.1.val, v₀.2.val), c₀) =
        ((((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).1.val,
          ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).2.val),
         c₀ + ((Finset.range t).filter fun i =>
           V (a, vertexToCoins m h
             (((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).1.val,
              ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).2.val)) = true).card)
  | 0, _, _, _ => by simp
  | t + 1, v₀, edges, c₀ => by
    let G := (shearTranslation (2 ^ h)).lazy
    let v₁ := G.neighbor v₀ (edges 0)
    have hstep0 : shearStepNat (2 ^ h) (v₀.1.val, v₀.2.val)
        (List.ofFn (lazyShearEdgeEquiv.symm (edges 0))) = (v₁.1.val, v₁.2.val) := by
      simpa only [Equiv.apply_symm_apply] using
        shearStepNat_eq (2 ^ h) v₀ (lazyShearEdgeEquiv.symm (edges 0))
    have htail (k) : G.walkAt (v₀, edges) (k + 1) = G.walkAt (v₁, Fin.tail edges) k := by
      simpa only [Fin.cons_self_tail] using G.walkAt_cons_succ v₀ (edges 0) (Fin.tail edges) k
    rw [List.ofFn_succ, List.foldl_cons]
    simp only [walkStep, hstep0]
    rw [show (fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i.succ))) =
      fun i => List.ofFn (lazyShearEdgeEquiv.symm (Fin.tail edges i)) from rfl,
      foldl_walkStep_eq V a m h t v₁ (Fin.tail edges)]
    refine Prod.ext (by simp only [G, htail]) ?_
    simp only [Finset.card_filter, Finset.sum_range_succ', htail, walkAt_zero, G]
    rw [show ∀ b : Bool, b.toNat = if b = true then 1 else 0 from fun b => by cases b <;> rfl,
      Nat.add_assoc]
    exact congrArg (c₀ + ·) (Nat.add_comm _ _)

private theorem expanderWalkAcceptCount_append {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (pWalk : (ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge))
    (suffix : List Bool) :
    expanderWalkAcceptCount enc t p V
        (a, List.ofFn ((walkTapeEquiv ((p.eval (enc a).length + 1) / 2)
          (t.eval (enc a).length)).symm pWalk) ++ suffix) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true) pWalk := by
  rcases pWalk with ⟨v₀, edges⟩
  let m := p.eval (enc a).length
  let h := (m + 1) / 2
  let tVal := t.eval (enc a).length
  let edgeLists := List.ofFn fun i : Fin tVal => List.ofFn (lazyShearEdgeEquiv.symm (edges i))
  rw [ofFn_walkTapeEquiv_symm, List.append_assoc]
  dsimp only [expanderWalkAcceptCount]
  rw [show BitString.listRow h 0 _ = BitString.lowBits h v₀.1.val by
        simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, List.append_assoc, h, m,
          List.take_left' (BitString.length_lowBits _ _)],
      show BitString.listRow h 1 _ = BitString.lowBits h v₀.2.val by
        simp only [BitString.listRow, Nat.one_mul, List.append_assoc, h, m,
          List.drop_left' (BitString.length_lowBits _ _),
          List.take_left' (BitString.length_lowBits _ _)],
      ← BitString.lsbValue_eq_binaryValue_reverse, BitString.lsbValue_lowBits v₀.1.val_lt,
      ← BitString.lsbValue_eq_binaryValue_reverse, BitString.lsbValue_lowBits v₀.2.val_lt,
      List.drop_left' (by
        rw [List.length_append, BitString.length_lowBits, BitString.length_lowBits, Nat.two_mul]),
      show BitString.listRows tVal 4 (edgeLists.flatten ++ suffix) = edgeLists from
        List.ext_getElem (by simp [edgeLists]) fun i _ hi₂ => by
          simpa only [BitString.listRows, List.getElem_map, List.getElem_range, List.flatMap_id,
            id_eq] using BitString.listRow_flatMap_append id edgeLists
            (fun _ hl => (List.mem_ofFn.1 hl).elim fun _ he => he ▸ List.length_ofFn)
            suffix i (by simpa [edgeLists] using hi₂)]
  change (edgeLists.foldl (walkStep V ((a, m), (h, 2 ^ h))) _).2 = _
  rw [foldl_walkStep_eq]
  simp only [visitCount, Finset.card_filter, Finset.sum_range_succ', walkAt_zero, mem_filter,
    mem_univ, true_and]
  rw [show ∀ b : Bool, b.toNat = if b = true then 1 else 0 from fun b => by cases b <;> rfl]
  exact Nat.add_comm _ _

private theorem expanderWalkAcceptCount_ofFn {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (r : BitString (2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length)) :
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true)
        (walkTapeEquiv ((p.eval (enc a).length + 1) / 2) (t.eval (enc a).length) r) := by
  simpa only [Equiv.symm_apply_apply, List.append_nil] using
    expanderWalkAcceptCount_append t p V a
      (walkTapeEquiv ((p.eval (enc a).length + 1) / 2) (t.eval (enc a).length) r) []

private theorem expanderWalkAcceptCount_ofFn_ge {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α) {K : ℕ}
    (hK : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤ K)
    (r : BitString K) :
    let h := (p.eval (enc a).length + 1) / 2
    let tVal := t.eval (enc a).length
    let L := 2 * h + 4 * tVal
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ h)).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) h (v.1.val, v.2.val)) = true)
        (walkTapeEquiv h tVal (BitString.ofList L ((List.ofFn r).take L))) := by
  intro h tVal L
  have hr₀ : List.ofFn (BitString.ofList L ((List.ofFn r).take L)) = (List.ofFn r).take L :=
    BitString.ofFn_ofList (by
      simpa only [List.length_take, List.length_ofFn] using Nat.min_eq_left hK)
  have h1 := expanderWalkAcceptCount_append t p V a
    (walkTapeEquiv h tVal (BitString.ofList L ((List.ofFn r).take L))) ((List.ofFn r).drop L)
  rwa [Equiv.symm_apply_apply, hr₀, List.take_append_drop] at h1

private theorem dens_vertex_good {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ)
    (hm : m ≤ h + h) (b : Bool) :
    let B : Finset (ZMod (2 ^ h) × ZMod (2 ^ h)) :=
      Finset.univ.filter fun v => V (a, vertexToCoins m h (v.1.val, v.2.val)) = b
    (dens B : ℝ) =
      ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = b).card : ℝ) /
        (2 ^ m : ℝ) := by
  intro B
  rw [dens_eq_card_div_card,
    Finset.card_equiv (vertexEquivBitString h)
      (t := Finset.univ.filter fun u : BitString (h + h) => V (a, (List.ofFn u).take m) = b)
      fun v => by
        dsimp only [B]
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ofFn_vertexEquivBitString, vertexToCoins],
    BitString.card_filter_take hm (fun w => V (a, w) = b), Fintype.card_prod, ZMod.card, ← pow_add,
    show 2 ^ (h + h) = 2 ^ (h + h - m) * 2 ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

/-- Shared lazy shear-translation walk tail wrapper for `PromiseRP` (`d = 0`) and `PromiseBPP`
(`d = 1`) amplification: lifts a walk-space bad event `S` with exponential tail
`dens S ≤ 2 ^ d * exp (-(q(|enc a|) + d))` directly to `ErrorExponentAt enc q P W a b`. -/
private theorem expanderWalk_errorExponentAt_of_tail {α : Type} {enc : α ↪ List Bool}
    {q t p P : Polynomial ℕ} {V W : α × List Bool → Bool} {a : α} {b : Bool}
    (d : ℕ) (pred : ℕ → Bool)
    (hW : ∀ r, W (a, r) = pred (expanderWalkAcceptCount enc t p V (a, r)))
    (hP : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤
      P.eval (enc a).length)
    (S : Finset ((ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge)))
    (hsub :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      ∀ pWalk, pred (G.visitCount A pWalk) = !b → pWalk ∈ S)
    (htail :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      (1 / 8192 : ℝ) ≤ 1 - G.spectralExpansion →
      (dens S : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-((q.eval (enc a).length + d : ℕ) : ℝ))) :
    ErrorExponentAt enc q P W a b := by
  let m := p.eval (enc a).length
  let h := (m + 1) / 2
  let tVal := t.eval (enc a).length
  let L := 2 * h + 4 * tVal
  let K := P.eval (enc a).length
  have hdensA := dens_vertex_good V a m h (by omega) true
  have hnatS : 2 ^ q.eval (enc a).length * S.card ≤ 2 ^ L := by
    have h1 := mul_le_mul_of_nonneg_left
      (htail hdensA (by linarith [spectralExpansion_lazy_shearTranslation_le (2 ^ h)]))
      (by positivity : (0 : ℝ) ≤ 2 ^ q.eval (enc a).length)
    rw [← mul_assoc, ← pow_add] at h1
    have hdens := h1.trans <| (mul_le_mul_of_nonneg_right (Real.two_pow_le_exp _)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [dens_eq_card_div_card,
      (Fintype.card_congr (walkTapeEquiv h tVal).symm).trans BitString.card]
      at hdens
    push_cast at hdens
    rw [← mul_div_assoc, div_le_one (by positivity)] at hdens
    exact_mod_cast hdens
  have hleS :
      (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card ≤ S.card := by
    rw [Finset.card_equiv (walkTapeEquiv h tVal)
      (t := Finset.univ.filter fun pWalk =>
        W (a, List.ofFn ((walkTapeEquiv h tVal).symm pWalk)) = !b)
      fun r => by simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]]
    refine Finset.card_le_card fun pWalk hp => hsub hdensA pWalk ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    rwa [hW, expanderWalkAcceptCount_ofFn, Equiv.apply_symm_apply] at hp
  unfold ErrorExponentAt
  rw [show (Finset.univ.filter fun r : BitString K => W (a, List.ofFn r) = !b).card =
      2 ^ (K - L) * (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card by
        rw [← BitString.card_filter_take hP (fun w => W (a, w) = !b)]
        exact congrArg Finset.card (Finset.filter_congr fun r _ => by
          rw [hW, hW, expanderWalkAcceptCount_ofFn_ge t p V a hP r,
            ← BitString.ofFn_ofList (n := L) (word := (List.ofFn r).take L)
              (by simpa only [List.length_take, List.length_ofFn] using Nat.min_eq_left hP),
            expanderWalkAcceptCount_ofFn, BitString.ofList_ofFn]),
    ← Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hleS).trans hnatS)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hP])

private abbrev goodVertexSet {α : Type} (V : α × List Bool → Bool) (a : α) (m hBit : ℕ) :
    Finset (ZMod (2 ^ hBit) × ZMod (2 ^ hBit)) :=
  Finset.univ.filter fun v => V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true

private theorem expanderWalk_tapeLen_le (p q : Polynomial ℕ) (k n : ℕ) :
    2 * ((p.eval n + 1) / 2) + 4 * (Polynomial.C k * q).eval n ≤
      (p + 1 + Polynomial.C (4 * k) * q).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    ← mul_assoc]
  omega

/-! ### Additive-randomness expander-walk amplification for `PromiseRP` and `RP` -/

/-- **Randomness-efficient one-sided error amplification** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989], [HooryLinialWigderson2006]): walking for
`expanderRpStepFactor * q(n)` steps on `(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy` reduces
the one-sided error of `V` to at most `2 ^ (-q(n))` using only `p(n) + 1 + 65536 * q(n)` random
bits (additive in `q(n)` rather than multiplicative `q(n) * p(n)`). -/
theorem PromiseProblem.SolvesWithOneSidedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithOneSidedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithOneSidedErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderRpStepFactor) * q)
      (expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V) := by
  let tPoly := Polynomial.C expanderRpStepFactor * q
  intro a
  let n := (enc a).length
  let m := p.eval n
  let hBit := (m + 1) / 2
  let tVal := tPoly.eval n
  have hP := expanderWalk_tapeLen_le p q expanderRpStepFactor n
  let A := goodVertexSet V a m hBit
  let G := (shearTranslation (2 ^ hBit)).lazy
  refine ⟨fun ha => expanderWalk_errorExponentAt_of_tail 0 (fun c => decide (0 < c))
    (fun _ => rfl) hP
    (Finset.univ.filter fun pWalk => ∀ i ≤ tVal, G.walkAt pWalk i ∉ A)
    (fun _ pWalk hp => ?_) (fun hdensA hgap => ?_), fun ha r => ?_⟩
  · rw [Bool.not_true, decide_eq_false_iff_not, not_lt, Nat.le_zero, visitCount,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun i hi => hp (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  · have hdens_half : (1 / 2 : ℝ) ≤ (dens A : ℝ) :=
      hdensA ▸ (div_le_div_iff₀ (by norm_num) (by positivity)).2 (by
        have : 2 ^ m ≤ 2 * #{r : BitString m | V (a, List.ofFn r) = true} := (h a).1 ha
        cast_linarith)
    have hdens_le : (dens A : ℝ) ≤ 1 := by exact_mod_cast dens_le_one (s := A)
    have hbase : 0 ≤ 1 - (1 - G.spectralExpansion) * (dens A : ℝ) := by
      nlinarith [G.spectralExpansion_nonneg]
    have htReal : (tVal : ℝ) = 16384 * q.eval n := by
      simp only [tVal, tPoly, expanderRpStepFactor, Polynomial.eval_mul, Polynomial.eval_C,
        Nat.cast_mul, Nat.cast_ofNat]
    have hstep : (1 / 16384 : ℝ) ≤ (1 - G.spectralExpansion) * (dens A : ℝ) := by nlinarith
    simpa only [pow_zero, one_mul, add_zero] using
      (G.dens_filter_forall_walkAt_notMem_le A tVal).trans
      ((mul_le_mul (by linarith [NNRat.cast_nonneg (α := ℝ) (dens A)])
        (Real.one_sub_pow_le_exp (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) tVal]))
        (pow_nonneg hbase _) zero_le_one).trans_eq (one_mul _))
  · have hAempty : A = ∅ := Finset.filter_eq_empty_iff.2 fun v _ => by
      have hfalse := (h a).2 ha (BitString.ofList m (vertexToCoins m hBit (v.1.val, v.2.val)))
      rw [BitString.ofFn_ofList (by
        simp only [vertexToCoins, List.length_take, List.length_append, BitString.length_lowBits,
          m, hBit, n]
        omega)] at hfalse
      simp [hfalse]
    change decide (0 < expanderWalkAcceptCount enc tPoly p V (a, List.ofFn r)) = false
    rw [expanderWalkAcceptCount_ofFn_ge tPoly p V a hP r]
    change decide (0 < G.visitCount A _) = false
    rw [hAempty, visitCount_empty]
    rfl

/-- **Additive-randomness characterization of `PromiseRP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a promise problem lies in `PromiseRP` if and only if there exist a
base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `Q` is solved in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseRP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseRP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V :=
  ⟨fun ⟨p, V, hV, h⟩ => ⟨p + 1, 4 * expanderRpStepFactor, fun q =>
      ⟨expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V,
        computableInPolyTime_expanderWalkAny hV _ _, h.expanderWalk q⟩⟩,
   fun ⟨p, C, h⟩ => by
      obtain ⟨V, hV, h1⟩ := h 1
      exact ⟨p + Polynomial.C C * 1, V, hV, h1.solvesWithOneSidedError fun _ => by simp⟩⟩

/-- **Additive-randomness characterization of `RP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a decision problem lies in `RP` if and only if there exist a base
randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_RP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ RP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseRP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

/-! ### Additive-randomness expander-walk amplification for `PromiseBPP` and `BPP` -/

/-- **Per-instance randomness-efficient bounded-error amplification** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998], [HooryLinialWigderson2006]): taking the strict majority
over `expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk reduces
error from `1 / 3` to at most `2 ^ (-q(n))` using only
`p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem BoundedErrorAt.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : BoundedErrorAt enc p V a b) (q : Polynomial ℕ) :
    ErrorExponentAt enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) a b := by
  let tPoly := Polynomial.C expanderBppStepFactor * (q + 1)
  let n := (enc a).length
  let hBit := (p.eval n + 1) / 2
  let tVal := tPoly.eval n
  let G := (shearTranslation (2 ^ hBit)).lazy
  let B := goodVertexSet V a (p.eval n) hBit
  refine expanderWalk_errorExponentAt_of_tail 1 (fun c => decide (tVal + 1 < 2 * c))
    (fun _ => rfl) (expanderWalk_tapeLen_le p (q + 1) expanderBppStepFactor n)
    (Finset.univ.filter fun pWalk =>
      (1 / 8 : ℝ) < |(G.visitCount B pWalk : ℝ) / ((tVal : ℝ) + 1) - (dens B : ℝ)|)
    (fun hdensB pWalk hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) (fun _ hgap => ?_)
  · cases b
    · rw [Bool.not_false, decide_eq_true_iff] at hp
      have havg : (1 / 2 : ℝ) < (G.visitCount B pWalk : ℝ) / ((tVal : ℝ) + 1) :=
        (div_lt_div_iff₀ (by norm_num) (by positivity)).2 (by cast_linarith)
      have hd_le : (dens B : ℝ) ≤ 1 / 3 :=
        hdensB ▸ (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by
          have : 3 * #{r : BitString (p.eval n) | V (a, List.ofFn r) = true} ≤ _ :=
            boundedErrorAt_false_iff.1 h
          cast_linarith)
      exact lt_abs.2 (Or.inl (by linarith))
    · rw [Bool.not_true, decide_eq_false_iff_not, not_lt] at hp
      have havg : (G.visitCount B pWalk : ℝ) / ((tVal : ℝ) + 1) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by cast_linarith)
      have hd_ge : (2 / 3 : ℝ) ≤ (dens B : ℝ) :=
        hdensB ▸ (div_le_div_iff₀ (by norm_num) (by positivity)).2 (by
          have : 2 * 2 ^ p.eval n ≤ 3 * #{r : BitString (p.eval n) | V (a, List.ofFn r) = true} :=
            boundedErrorAt_true_iff.1 h
          cast_linarith)
      exact lt_abs.2 (Or.inr (by linarith))
  · have htReal : (18874368 : ℝ) * ((q.eval n + 1 : ℕ) : ℝ) ≤ (tVal : ℝ) + 1 := by
      simp only [tVal, tPoly, expanderBppStepFactor, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_one]
      cast_linarith
    simpa only [pow_one] using
      (G.dens_filter_abs_visitCount_div_sub_dens_gt_le B (δ := (1 / 8 : ℝ))
        (by norm_num) tVal).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))

/-- **Randomness-efficient bounded-error amplification for promise problems**
([CohenWigderson1989], [ImpagliazzoZuckerman1989], [Gillman1998]): strict majority over
`expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk achieves
`2 ^ (-q(n))` error using only `p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem PromiseProblem.SolvesWithBoundedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithBoundedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) :=
  fun a => ⟨fun ha => ((h a).1 ha).expanderWalk q, fun ha => ((h a).2 ha).expanderWalk q⟩

/-- **Additive-randomness characterization of `PromiseBPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a promise problem lies in `PromiseBPP` if and only if
there exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for
every error-exponent polynomial `q`, `Q` is solved in polynomial time with error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseBPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseBPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithErrorExponent enc q (p + Polynomial.C C * q) V :=
  ⟨fun ⟨p, V, hV, h⟩ => ⟨p + 1 + Polynomial.C (4 * expanderBppStepFactor),
      4 * expanderBppStepFactor, fun q =>
      ⟨expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V,
        computableInPolyTime_expanderWalkMajority hV _ _,
        (show p + 1 + Polynomial.C (4 * expanderBppStepFactor) +
          Polynomial.C (4 * expanderBppStepFactor) * q =
            p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1) by ring) ▸
          h.expanderWalk q⟩⟩,
   fun ⟨p, C, h⟩ => let ⟨V, hV, h2⟩ := h 2
      ⟨p + Polynomial.C C * 2, V, hV, h2.solvesWithBoundedError fun _ => by simp⟩⟩

/-- **Additive-randomness characterization of `BPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a decision problem lies in `BPP` if and only if there
exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with error at most `2 ^ (-q(n))`
using only `p(n) + C * q(n)` random bits. -/
theorem mem_BPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseBPP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

end Cslib.Complexity
