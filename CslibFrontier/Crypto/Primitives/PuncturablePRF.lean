/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GGM.Circuit
public import CslibFrontier.Crypto.Game
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Fin.VecNotation

/-!
# GGM Puncturable Pseudorandom Functions

This module constructs a puncturable pseudorandom function (PPRF) from a length-doubling
pseudorandom generator `G : PRG.Generator (BitString κ) (BitString (2 * κ))` by extending the
fixed-width Goldreich–Goldwasser–Micali tree (`Cslib.Crypto.GGM.evalBits`, [GGM1986]) with
co-path puncturing (Sahai–Waters 2014; Boneh–Waters 2013; Kiayias–Papadopoulos–Triandopoulos–
Zacharias 2013).

## Main definitions

* `Cslib.Crypto.PuncturedKey`: a punctured key at `x* : BitString n` storing the `n` off-path
  co-path sibling seeds along the root-to-`x*` path, together with its `puncturedPoint` field.
* `Cslib.Crypto.ggmPuncture`: computes `PuncturedKey κ n` for root seed `seed` and `x*` (with the
  `@[simp]` equation `Cslib.Crypto.puncturedPoint_ggmPuncture`).
* `Cslib.Crypto.ggmEvalPunc`: evaluates a punctured key on `x : BitString n`, returning `none` at
  `x = x*` and `some (GGM.evalBits G seed x)` for every `x ≠ x*` by resuming `GGM.evalBits` from
  the sibling seed at the first bit where `x` diverges from `x*`.
* `Cslib.Crypto.ggmPunctureImpl`, `Cslib.Crypto.ggmEvalPuncImpl`: materialized `Vector`-backed
  compiler implementations of `ggmPuncture` and `ggmEvalPunc`.
* `Cslib.Crypto.pprfRealDist`, `Cslib.Crypto.pprfIdealDist`: the real and ideal selective
  single-point challenge distributions at a fixed punctured point `x*`.
* `Cslib.Crypto.packPPRF`: packs `(k, y) : PuncturedKey κ n × BitString κ` into
  `BitString (n * κ + κ)` for concrete circuit distinguishers, omitting the fixed `x*`.

## Main results

* `Cslib.Crypto.ggmEvalPunc_puncturedPoint`, `Cslib.Crypto.ggmEvalPunc_of_ne`,
  `Cslib.Crypto.ggmEvalPunc_eq_none_iff`: exact punctured correctness at and away from `x*`.
* `Cslib.Crypto.ggmPuncture_eq_ggmPunctureImpl`, `Cslib.Crypto.ggmEvalPunc_eq_ggmEvalPuncImpl`:
  `@[csimp]` compiler replacements of `ggmPuncture` and `ggmEvalPunc` by their materialized
  `Vector` implementations, leaving logical definitions and kernel reduction unchanged.
* `Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure`: selective single-point PPRF
  privacy against deterministic De Morgan circuits (`IsCircuitTest`) with loss `(2 * n) * ε`.

## Scope

`ggmPPRF_selective_privacy_of_circuit_secure` is the security statement of this module. It proves
**selective** single-point PPRF privacy against nonuniform concrete circuits: the punctured point
`x* : BitString n` is fixed before the deterministic De Morgan circuit distinguisher `D` (of size
at most `t` on `packPPRF`, which omits the fixed `x*` because `D` is nonuniform), and `G` is
assumed to resist circuits of size `t + (n + 1) * κ * (n * C + 1)`.

The hybrid argument (`pprfHybridWith`, `ggmPPRF_real_vs_sim_le`, `ggmPPRF_privacy_le`) and hop
reduction behind it are internal (`private`). Each adjacent hybrid pair corresponds to one PRG test
drawing the remaining uniform seeds itself; for a deterministic circuit distinguisher this is a
uniform mixture of deterministic circuit tests whose size is bounded from `D`.

There is no uniform or adaptive statement: no PPRF game over `WordInterface` and no strict-PPT
certificate for a word-level reduction (#5293).
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_prod)
open scoped NNReal

/-- A GGM punctured PRF key at `puncturedPoint : BitString n`, consisting of the punctured input
and the `n` co-path sibling seeds of width `κ` along the path from the root to `puncturedPoint`. -/
@[ext] structure PuncturedKey (κ n : ℕ) where
  /-- The punctured input `x*` at which `ggmEvalPunc` refuses evaluation (`none`). -/
  puncturedPoint : BitString n
  /-- Off-path sibling seeds at depths `0, ..., n - 1` along `puncturedPoint`. -/
  copath : Fin n → BitString κ
  deriving DecidableEq

/-- Puncture a length-doubling GGM tree (`GGM.evalBits`) at `xStar : BitString n` from root
`seed : BitString κ`, recording at each depth the off-path sibling seed `!(xStar i)`. -/
@[expose] def ggmPuncture {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {n : ℕ} → BitString κ → BitString n → PuncturedKey κ n
  | 0, _, xStar => ⟨xStar, Fin.elim0⟩
  | _ + 1, seed, xStar =>
      let sib := BitString.block (G seed) (finTwoEquiv.symm (!(xStar 0)))
      let next := BitString.block (G seed) (finTwoEquiv.symm (xStar 0))
      let sub := ggmPuncture G next (Fin.tail xStar)
      ⟨xStar, Fin.cons sib sub.copath⟩

/-- Evaluate a punctured GGM key `pk` at input `x : BitString n`: returns `none` if
`x = pk.puncturedPoint`, and otherwise follows the sibling seed at the first differing bit using
`GGM.evalBits`. -/
@[expose] def ggmEvalPunc {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {n : ℕ} → PuncturedKey κ n → BitString n → Option (BitString κ)
  | 0, _, _ => none
  | _ + 1, pk, x =>
      if x 0 = pk.puncturedPoint 0 then
        ggmEvalPunc G ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ (Fin.tail x)
      else
        some (GGM.evalBits G (pk.copath 0) (Fin.tail x))

@[simp] theorem puncturedPoint_ggmPuncture {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (seed : BitString κ) (xStar : BitString n) :
    (ggmPuncture G seed xStar).puncturedPoint = xStar := by
  cases n <;> rfl

/-- Evaluating a punctured key at its own punctured point always returns `none`. -/
@[simp] theorem ggmEvalPunc_puncturedPoint {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (pk : PuncturedKey κ n) :
    ggmEvalPunc G pk pk.puncturedPoint = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ggmEvalPunc, ↓reduceIte]
    exact ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩

/-- Evaluating a punctured key returns `none` if and only if the query equals the punctured
point `pk.puncturedPoint`. -/
theorem ggmEvalPunc_eq_none_iff {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ n) (x : BitString n) :
    ggmEvalPunc G pk x = none ↔ x = pk.puncturedPoint := by
  induction n with
  | zero =>
    simp only [ggmEvalPunc, true_iff]
    exact Subsingleton.elim _ _
  | succ n ih =>
    constructor
    · intro h
      simp only [ggmEvalPunc] at h
      split_ifs at h with h0
      have htail := (ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ (Fin.tail x)).mp h
      exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i
    · rintro rfl
      exact ggmEvalPunc_puncturedPoint G pk

private theorem tail_ne_of_head_eq {n : ℕ} {x y : BitString (n + 1)}
    (hne : x ≠ y) (h0 : x 0 = y 0) : Fin.tail x ≠ Fin.tail y := by
  intro htail
  apply hne
  exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

/-- **Punctured correctness away from `x*`**: for every `x ≠ x*`, evaluating the punctured key
`ggmPuncture G seed x*` at `x` returns `some (GGM.evalBits G seed x)`. -/
theorem ggmEvalPunc_of_ne {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (seed : BitString κ) {xStar x : BitString n} (hne : x ≠ xStar) :
    ggmEvalPunc G (ggmPuncture G seed xStar) x = some (GGM.evalBits G seed x) := by
  induction n generalizing seed with
  | zero => exact absurd (Subsingleton.elim x xStar) hne
  | succ n ih =>
    simp only [ggmEvalPunc, ggmPuncture]
    by_cases h0 : x 0 = xStar 0
    · have hsub :
          ({ puncturedPoint := Fin.tail xStar,
              copath := (ggmPuncture G (BitString.block (G seed) (finTwoEquiv.symm (xStar 0)))
                (Fin.tail xStar)).copath } : PuncturedKey κ n) =
            ggmPuncture G (BitString.block (G seed) (finTwoEquiv.symm (xStar 0)))
              (Fin.tail xStar) :=
        PuncturedKey.ext (puncturedPoint_ggmPuncture _ _ _).symm rfl
      simp only [h0, ↓reduceIte, Fin.tail_cons, GGM.evalBits_succ, hsub]
      exact ih (BitString.block (G seed) (finTwoEquiv.symm (xStar 0)))
        (tail_ne_of_head_eq hne h0)
    · have hnot : (x 0 = xStar 0) = False := eq_false h0
      have hflip : Bool.not (xStar 0) = x 0 := by
        cases hx : x 0 <;> cases hxs : xStar 0 <;> simp_all
      simp only [hnot, ↓reduceIte, Fin.cons_zero, GGM.evalBits_succ, hflip]

/-! ### Materialized compiler implementations -/

/-- Materialize the `κ`-bit half of `out : BitString (2 * κ)` selected by `b` into a `Vector`. -/
private def ggmBlockVec {κ : ℕ} (out : BitString (2 * κ)) (b : Bool) : Vector Bool κ :=
  Vector.ofFn fun j : Fin κ =>
    out ⟨if b then j.val + κ else j.val, by cases b <;> dsimp <;> omega⟩

private theorem ggmBlockVec_get {κ : ℕ} (out : BitString (2 * κ)) (b : Bool) :
    (fun j : Fin κ => (ggmBlockVec out b)[j.val]) =
      BitString.block out (finTwoEquiv.symm b) := by
  funext j
  simp only [ggmBlockVec, Vector.getElem_ofFn, BitString.block_apply]
  cases b <;> exact congrArg out (Fin.ext (by simp [finProdFinEquiv, finTwoEquiv]))

/-- Tail-recursive co-path builder materializing each level's seed and sibling into a `Vector`. -/
private def ggmPunctureLoop {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (xStar : Vector Bool n) :
    (m i : ℕ) → i + m = n → Vector Bool κ → Vector (Vector Bool κ) i →
      Vector (Vector Bool κ) n
  | 0, _, hi, _, acc => acc.cast hi
  | m + 1, i, hi, cur, acc =>
      let bit := xStar[i]'(by omega)
      let out := G.toFun fun j => cur[j.val]
      let sib := ggmBlockVec out (!bit)
      let next := ggmBlockVec out bit
      ggmPunctureLoop G xStar m (i + 1) (by omega) next (acc.push sib)

private theorem ggmPunctureLoop_get {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (xStar : Vector Bool n) :
    ∀ (m i : ℕ) (hi : i + m = n) (cur : Vector Bool κ) (acc : Vector (Vector Bool κ) i)
      (j : Fin n),
      (fun l : Fin κ => (ggmPunctureLoop G xStar m i hi cur acc)[j.val][l.val]) =
        if hj : j.val < i then
          fun l : Fin κ => acc[j.val][l.val]
        else
          (ggmPuncture G (fun l => cur[l.val])
            (fun r : Fin m => xStar[i + r.val]'(by omega))).copath ⟨j.val - i, by omega⟩
  | 0, i, hi, _, acc, j => by
      have hj : j.val < i := by omega
      simp only [ggmPunctureLoop, hj, ↓reduceDIte, Vector.getElem_cast]
  | m + 1, i, hi, cur, acc, j => by
      dsimp only [ggmPunctureLoop]
      rw [ggmPunctureLoop_get G xStar m (i + 1) (by omega)]
      by_cases hlt : j.val < i
      · have hlt' : j.val < i + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Vector.getElem_push_lt hlt]
      · by_cases heq : j.val = i
        · have hlt' : j.val < i + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hpush :
              (acc.push (ggmBlockVec (G.toFun fun l => cur[l.val]) (!xStar[i])))[j.val] =
                ggmBlockVec (G.toFun fun l => cur[l.val]) (!xStar[i]) := by
            subst heq
            exact Vector.getElem_push_eq
          simp only [hpush, ggmBlockVec_get]
          have hidx : (⟨j.val - i, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hidx]
          simp only [ggmPuncture, Fin.cons_zero, Fin.val_zero, Nat.add_zero]
          rfl
        · have hge' : ¬ j.val < i + 1 := by omega
          simp only [hlt, hge', ↓reduceDIte]
          have hidx : (⟨j.val - i, by omega⟩ : Fin (m + 1)) =
              (⟨j.val - (i + 1), by omega⟩ : Fin m).succ := Fin.ext (by dsimp [Fin.succ]; omega)
          rw [hidx]
          simp only [ggmPuncture, Fin.cons_succ, Fin.val_zero, Nat.add_zero]
          rw [ggmBlockVec_get]
          congr 2
          funext r
          simp only [Fin.tail, Fin.val_succ]
          congr 1
          omega

/-- Materialized compiler implementation of `ggmPuncture`, computing each level's seed and co-path
sibling once into a `Vector` table instead of nested `BitString.block` and `Fin.cons` closures. -/
def ggmPunctureImpl {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    {n : ℕ} (seed : BitString κ) (xStar : BitString n) : PuncturedKey κ n :=
  let xStarVec := Vector.ofFn xStar
  let copathVec := ggmPunctureLoop G xStarVec n 0 (Nat.zero_add n)
    (Vector.ofFn seed) ⟨Array.emptyWithCapacity n, rfl⟩
  ⟨fun i => xStarVec[i.val], fun i l => copathVec[i.val][l.val]⟩

/-- Compiled code replaces `ggmPuncture` with `ggmPunctureImpl`, avoiding exponential closure
nesting across recursion levels and `Fin.cons` co-path lookups. -/
@[csimp] theorem ggmPuncture_eq_ggmPunctureImpl : @ggmPuncture = @ggmPunctureImpl := by
  funext κ G n seed xStar
  refine PuncturedKey.ext ?_ (funext fun j => ?_)
  · exact (puncturedPoint_ggmPuncture G seed xStar).trans
      (funext fun i => (Vector.getElem_ofFn (f := xStar) (i := i.val) i.isLt).symm)
  · dsimp only [ggmPunctureImpl]
    rw [ggmPunctureLoop_get]
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    have hseed : (fun l : Fin κ => (Vector.ofFn seed)[l.val]) = seed :=
      funext fun l => Vector.getElem_ofFn (f := seed) l.isLt
    have hx : (fun r : Fin n => (Vector.ofFn xStar)[0 + r.val]'(by omega)) = xStar := by
      funext r
      simp
    rw [hseed, hx]

/-- Tail-recursive materialized GGM tree evaluation from a starting level `i` to the leaf. -/
private def ggmEvalBitsLoop {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (x : BitString n) :
    (m i : ℕ) → i + m = n → Vector Bool κ → Vector Bool κ
  | 0, _, _, cur => cur
  | m + 1, i, hi, cur =>
      let bit := x ⟨i, by omega⟩
      let out := G.toFun fun j => cur[j.val]
      ggmEvalBitsLoop G x m (i + 1) (by omega) (ggmBlockVec out bit)

private theorem ggmEvalBitsLoop_get {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (x : BitString n) :
    ∀ (m i : ℕ) (hi : i + m = n) (cur : Vector Bool κ),
      (fun l : Fin κ => (ggmEvalBitsLoop G x m i hi cur)[l.val]) =
        GGM.evalBits G (fun l => cur[l.val]) (fun r : Fin m => x ⟨i + r.val, by omega⟩)
  | 0, _, _, _ => rfl
  | m + 1, i, hi, cur => by
      rw [ggmEvalBitsLoop, ggmEvalBitsLoop_get G x m (i + 1) (by omega),
        ggmBlockVec_get, GGM.evalBits_succ]
      refine congrArg₂ (GGM.evalBits G) ?_
        (funext fun r => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega)))
      exact congrArg (BitString.block (G fun l => cur[l.val]))
        (congrArg finTwoEquiv.symm (congrArg x (Fin.ext (Nat.add_zero i).symm)))

/-- Tail-recursive scan for the first bit where `x` diverges from `pk.puncturedPoint`, followed
by materialized subtree evaluation from the corresponding co-path sibling seed. -/
private def ggmEvalPuncLoop {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ n) (x : BitString n) :
    (m i : ℕ) → i + m = n → Option (BitString κ)
  | 0, _, _ => none
  | m + 1, i, hi =>
      if x ⟨i, by omega⟩ = pk.puncturedPoint ⟨i, by omega⟩ then
        ggmEvalPuncLoop G pk x m (i + 1) (by omega)
      else
        let leaf := ggmEvalBitsLoop G x m (i + 1) (by omega)
          (Vector.ofFn (pk.copath ⟨i, by omega⟩))
        some fun l => leaf[l.val]

private theorem ggmEvalPuncLoop_eq {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ n) (x : BitString n) :
    ∀ (m i : ℕ) (hi : i + m = n),
      ggmEvalPuncLoop G pk x m i hi =
        ggmEvalPunc G
          ⟨fun r : Fin m => pk.puncturedPoint ⟨i + r.val, by omega⟩,
           fun r : Fin m => pk.copath ⟨i + r.val, by omega⟩⟩
          (fun r : Fin m => x ⟨i + r.val, by omega⟩)
  | 0, _, _ => rfl
  | m + 1, i, hi => by
      by_cases h0 : x ⟨i, by omega⟩ = pk.puncturedPoint ⟨i, by omega⟩
      · simp only [ggmEvalPuncLoop, ggmEvalPunc, Fin.val_zero, Nat.add_zero, h0, ↓reduceIte]
        rw [ggmEvalPuncLoop_eq G pk x m (i + 1) (by omega)]
        congr 1
        · exact PuncturedKey.ext
            (funext fun r => congrArg pk.puncturedPoint (Fin.ext (by dsimp [Fin.tail]; omega)))
            (funext fun r => congrArg pk.copath (Fin.ext (by dsimp [Fin.tail]; omega)))
        · exact funext fun r => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega))
      · simp only [ggmEvalPuncLoop, ggmEvalPunc, Fin.val_zero, Nat.add_zero, h0, ↓reduceIte]
        rw [ggmEvalBitsLoop_get]
        congr 1
        refine congrArg₂ (GGM.evalBits G)
          (funext fun l => Vector.getElem_ofFn (f := pk.copath ⟨i, by omega⟩) l.isLt) ?_
        exact funext fun r => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega))

/-- Materialized compiler implementation of `ggmEvalPunc`, scanning directly by index and
materializing each intermediate subtree seed into a `Vector`. -/
def ggmEvalPuncImpl {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    {n : ℕ} (pk : PuncturedKey κ n) (x : BitString n) : Option (BitString κ) :=
  ggmEvalPuncLoop G pk x n 0 (Nat.zero_add n)

/-- Compiled code replaces `ggmEvalPunc` with `ggmEvalPuncImpl`, avoiding nested `Fin.tail`
closures and unmemoized `BitString.block` evaluations along the remaining subtree path. -/
@[csimp] theorem ggmEvalPunc_eq_ggmEvalPuncImpl : @ggmEvalPunc = @ggmEvalPuncImpl := by
  funext κ G n pk x
  rw [ggmEvalPuncImpl, ggmEvalPuncLoop_eq]
  congr 1
  · exact PuncturedKey.ext
      (funext fun r => congrArg pk.puncturedPoint (Fin.ext (Nat.zero_add r.val).symm))
      (funext fun r => congrArg pk.copath (Fin.ext (Nat.zero_add r.val).symm))
  · exact funext fun r => congrArg x (Fin.ext (Nat.zero_add r.val).symm)

/-! ### Explicit `n`-hop PRG hybrid security reduction -/

/-- Real PPRF challenge distribution: `(ggmPuncture G k x*, GGM.evalBits G k x*)` for uniform
`k ← BitString κ`. -/
@[expose] noncomputable def pprfRealDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (PuncturedKey κ n × BitString κ) :=
  (uniformOfFintype (BitString κ)).map fun k =>
    (ggmPuncture G k xStar, GGM.evalBits G k xStar)

/-- Ideal PPRF challenge distribution: `(ggmPuncture G k x*, y_rand)` with independent uniform
root key `k` and challenge output `y_rand`. -/
@[expose] noncomputable def pprfIdealDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (PuncturedKey κ n × BitString κ) :=
  (uniformOfFintype (BitString κ)).bind fun k =>
    (uniformOfFintype (BitString κ)).map fun yRand => (ggmPuncture G k xStar, yRand)

/-- Fully simulated uniform PPRF distribution: `n` independent uniform co-path sibling seeds at
`xStar` together with an independent uniform challenge output `yRand`. -/
private noncomputable def pprfSimDist {κ n : ℕ} (xStar : BitString n) :
    PMF (PuncturedKey κ n × BitString κ) :=
  (uniformOfFintype (Fin n → BitString κ)).bind fun cp =>
    (uniformOfFintype (BitString κ)).map fun yRand => (⟨xStar, cp⟩, yRand)

/-- Explicit hybrid distribution `H_j` (`0 ≤ j ≤ n`) interpolating from `pprfRealDist`
(`idealLeaf = false, j = 0`) or `pprfIdealDist` (`idealLeaf = true, j = 0`) to `pprfSimDist`
(`j = n`) by sampling the top `j` co-path sibling seeds uniformly and computing the remaining
`n - j` levels from a fresh uniform seed. -/
private noncomputable def pprfHybridWith {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {n : ℕ} → BitString n → Bool → ℕ → PMF (PuncturedKey κ n × BitString κ)
  | 0, xStar, false, 0 =>
      (uniformOfFintype (BitString κ)).map fun s => (⟨xStar, Fin.elim0⟩, s)
  | 0, xStar, true, _ =>
      (uniformOfFintype (BitString κ)).map fun y => (⟨xStar, Fin.elim0⟩, y)
  | 0, xStar, false, _ + 1 =>
      (uniformOfFintype (BitString κ)).map fun y => (⟨xStar, Fin.elim0⟩, y)
  | _ + 1, xStar, false, 0 =>
      (uniformOfFintype (BitString κ)).map fun s =>
        (ggmPuncture G s xStar, GGM.evalBits G s xStar)
  | _ + 1, xStar, true, 0 =>
      (uniformOfFintype (BitString κ)).bind fun s =>
        (uniformOfFintype (BitString κ)).map fun yRand => (ggmPuncture G s xStar, yRand)
  | _ + 1, xStar, idealLeaf, j + 1 =>
      (uniformOfFintype (BitString κ)).bind fun sib =>
        (pprfHybridWith G (Fin.tail xStar) idealLeaf j).map fun p =>
          (⟨xStar, Fin.cons sib p.fst.copath⟩, p.snd)

/-- The hop-`j` test of `G` behind adjacent hybrids: its real and ideal experiments are
`pprfHybridWith ... j` and `pprfHybridWith ... (j + 1)` followed by `dist`
(`bind_pprfHybridWith_eq_experiments`). It is an internal step of
`ggmPPRF_selective_privacy_of_circuit_secure`, which bounds its circuit size for circuit
distinguishers; for a general `dist` it has no efficiency certificate, so it is not exported. -/
private noncomputable def pprfHopAdversaryWith {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {n : ℕ} → BitString n → Bool → ℕ → (PuncturedKey κ n × BitString κ → PMF Bool) →
      PRG.Adversary (BitString (2 * κ))
  | 0, _, _, _, _ => fun _ => PMF.pure false
  | _ + 1, xStar, idealLeaf, 0, dist => fun out =>
      let sib := BitString.block out (finTwoEquiv.symm (!(xStar 0)))
      let next := BitString.block out (finTwoEquiv.symm (xStar 0))
      if idealLeaf then
        (uniformOfFintype (BitString κ)).bind fun yRand =>
          dist (⟨xStar, Fin.cons sib (ggmPuncture G next (Fin.tail xStar)).copath⟩, yRand)
      else
        dist (⟨xStar, Fin.cons sib (ggmPuncture G next (Fin.tail xStar)).copath⟩,
          GGM.evalBits G next (Fin.tail xStar))
  | _ + 1, xStar, idealLeaf, j + 1, dist => fun out =>
      (uniformOfFintype (BitString κ)).bind fun sib =>
        pprfHopAdversaryWith G (Fin.tail xStar) idealLeaf j
          (fun p => dist (⟨xStar, Fin.cons sib p.fst.copath⟩, p.snd)) out

private theorem pprfHybridWith_false_zero {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    pprfHybridWith G xStar false 0 = pprfRealDist G xStar := by
  cases n <;> rfl

private theorem pprfHybridWith_true_zero {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    pprfHybridWith G xStar true 0 = pprfIdealDist G xStar := by
  cases n with
  | zero =>
    simp only [pprfHybridWith, pprfIdealDist, ggmPuncture]
    rw [PMF.bind_const]
  | succ n => rfl

private theorem pprfHybridWith_self {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (idealLeaf : Bool) :
    pprfHybridWith G xStar idealLeaf n = pprfSimDist xStar := by
  induction n with
  | zero =>
    cases idealLeaf <;>
    · simp only [pprfHybridWith, pprfSimDist]
      have huniq : uniformOfFintype (Fin 0 → BitString κ) = PMF.pure Fin.elim0 := by
        ext cp
        rw [Subsingleton.elim cp Fin.elim0]
        simp [uniformOfFintype_apply, PMF.pure_apply]
      rw [huniq, PMF.pure_bind]
  | succ n ih =>
    simp only [pprfHybridWith, ih (Fin.tail xStar), pprfSimDist, pmf_norm]
    relabel_uniform (Fin.consEquiv _)

private def splitChildrenEquiv (κ : ℕ) (b : Bool) :
    BitString (2 * κ) ≃ BitString κ × BitString κ :=
  (BitString.blocksEquiv (m := 2) (k := κ)).trans
    ((finTwoArrowEquiv (BitString κ)).trans (if b then Equiv.refl _ else Equiv.prodComm _ _))

private theorem block_splitChildrenEquiv_symm (κ : ℕ) (b : Bool) (sib next : BitString κ) :
    BitString.block ((splitChildrenEquiv κ b).symm (sib, next)) (finTwoEquiv.symm (!b)) = sib ∧
      BitString.block ((splitChildrenEquiv κ b).symm (sib, next)) (finTwoEquiv.symm b) = next := by
  cases b <;>
    simp [splitChildrenEquiv, finTwoArrowEquiv, finTwoEquiv, BitString.block_blocksEquiv_symm]

private theorem bind_pprfHybridWith_eq_experiments {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (idealLeaf : Bool) {j : ℕ} (hj : j < n)
    (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    (pprfHybridWith G xStar idealLeaf j).bind dist =
        G.realExperiment (pprfHopAdversaryWith G xStar idealLeaf j dist) ∧
      (pprfHybridWith G xStar idealLeaf (j + 1)).bind dist =
        Generator.idealExperiment (pprfHopAdversaryWith G xStar idealLeaf j dist) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      refine ⟨?_, ?_⟩
      · cases idealLeaf <;>
        · simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, pprfHybridWith,
            pprfHopAdversaryWith, pmf_norm, Bool.false_eq_true, ↓reduceIte]
          rfl
      · rw [Generator.idealExperiment,
          ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
            (splitChildrenEquiv κ (xStar 0)).symm]
        have hsib (sib next : BitString κ) :=
          (block_splitChildrenEquiv_symm κ (xStar 0) sib next).left
        have hnext (sib next : BitString κ) :=
          (block_splitChildrenEquiv_symm κ (xStar 0) sib next).right
        cases idealLeaf <;>
          simp only [pprfHybridWith, pprfHybridWith_false_zero, pprfHybridWith_true_zero,
            pprfRealDist, pprfIdealDist, pprfHopAdversaryWith, pmf_norm, Bool.false_eq_true,
            ↓reduceIte, hsib, hnext]
    | succ j =>
      let distTail (sib : BitString κ) : PuncturedKey κ n × BitString κ → PMF Bool :=
        fun p => dist (⟨xStar, Fin.cons sib p.fst.copath⟩, p.snd)
      have hsub := fun sib => ih (Fin.tail xStar) (Nat.lt_of_succ_lt_succ hj) (distTail sib)
      refine ⟨?_, ?_⟩
      · simp only [PRG.Generator.realExperiment, pprfHybridWith, pprfHopAdversaryWith, pmf_norm]
        pmf_swap with sib
        exact (hsub sib).left
      · simp only [Generator.idealExperiment, pprfHybridWith, pprfHopAdversaryWith, pmf_norm]
        pmf_swap with sib
        exact (hsub sib).right

/-- Exact single-hop identity: the distinguishing advantage between adjacent hybrids `j` and
`j + 1` equals `G.advantage` on the hop-`j` test `pprfHopAdversaryWith`. -/
private theorem advantage_pprfHybridWith_hop {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (idealLeaf : Bool) {j : ℕ} (hj : j < n)
    (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    (Game.advantage ((pprfHybridWith G xStar idealLeaf j).bind dist)
        ((pprfHybridWith G xStar idealLeaf (j + 1)).bind dist) : ℝ) =
      G.advantage (pprfHopAdversaryWith G xStar idealLeaf j dist) := by
  have h := bind_pprfHybridWith_eq_experiments G xStar idealLeaf hj dist
  rw [h.left, h.right, PRG.Generator.advantage_eq_game]

/-- Common `n`-hop bound between `pprfHybridWith ... idealLeaf 0` and `pprfSimDist xStar`. -/
private theorem advantage_hybrid_zero_sim_le {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (idealLeaf : Bool) (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    Game.advantage ((pprfHybridWith G xStar idealLeaf 0).bind dist)
        ((pprfSimDist xStar).bind dist) ≤
      ∑ j ∈ Finset.range n,
        Game.advantage ((pprfHybridWith G xStar idealLeaf j).bind dist)
          ((pprfHybridWith G xStar idealLeaf (j + 1)).bind dist) := by
  rw [← pprfHybridWith_self G xStar idealLeaf]
  hybrid_step

/-- **Real-vs-simulated hybrid step**: for every distinguisher `dist`, the advantage between
`(ggmPuncture G k x*, GGM.evalBits G k x*)` and `pprfSimDist x*` (uniform co-path and uniform
challenge output) is at most the sum of the advantages between the `n` pairs of adjacent hybrids
`pprfHybridWith G x* false j` and `pprfHybridWith G x* false (j + 1)`. -/
private theorem ggmPPRF_real_vs_sim_le {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    Game.advantage ((pprfRealDist G xStar).bind dist) ((pprfSimDist xStar).bind dist) ≤
      ∑ j ∈ Finset.range n,
        Game.advantage ((pprfHybridWith G xStar false j).bind dist)
          ((pprfHybridWith G xStar false (j + 1)).bind dist) := by
  simpa only [pprfHybridWith_false_zero] using advantage_hybrid_zero_sim_le G xStar false dist

/-- **Real-vs-random hybrid step**: for every distinguisher `dist`, the advantage between
`(ggmPuncture G k x*, GGM.evalBits G k x*)` and `(ggmPuncture G k x*, y_rand)` is at most the sum
of the advantages between adjacent hybrids along the two chains through `pprfSimDist x*`, `2 * n`
pairs in all. -/
private theorem ggmPPRF_privacy_le {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    Game.advantage ((pprfRealDist G xStar).bind dist) ((pprfIdealDist G xStar).bind dist) ≤
      ∑ j ∈ Finset.range n,
          Game.advantage ((pprfHybridWith G xStar false j).bind dist)
            ((pprfHybridWith G xStar false (j + 1)).bind dist) +
        ∑ j ∈ Finset.range n,
          Game.advantage ((pprfHybridWith G xStar true j).bind dist)
            ((pprfHybridWith G xStar true (j + 1)).bind dist) := by
  have hideal :
      Game.advantage ((pprfIdealDist G xStar).bind dist) ((pprfSimDist xStar).bind dist) ≤
        ∑ j ∈ Finset.range n,
          Game.advantage ((pprfHybridWith G xStar true j).bind dist)
            ((pprfHybridWith G xStar true (j + 1)).bind dist) := by
    simpa only [pprfHybridWith_true_zero] using advantage_hybrid_zero_sim_le G xStar true dist
  game_trans [(pprfSimDist xStar).bind dist] using [ggmPPRF_real_vs_sim_le G xStar dist, hideal]

/-- The real-vs-random advantage is at most the sum of `G.advantage` over the `2 * n` hop tests
`pprfHopAdversaryWith`: `ggmPPRF_privacy_le` with each pair of adjacent hybrids rewritten by
`advantage_pprfHybridWith_hop`. -/
private theorem advantage_real_ideal_le_sum_hop {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (dist : PuncturedKey κ n × BitString κ → PMF Bool) :
    (Game.advantage ((pprfRealDist G xStar).bind dist) ((pprfIdealDist G xStar).bind dist) : ℝ) ≤
      ∑ j ∈ Finset.range n, G.advantage (pprfHopAdversaryWith G xStar false j dist) +
        ∑ j ∈ Finset.range n, G.advantage (pprfHopAdversaryWith G xStar true j dist) := by
  refine (NNReal.coe_le_coe.mpr (ggmPPRF_privacy_le G xStar dist)).trans_eq ?_
  rw [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj =>
      advantage_pprfHybridWith_hop G xStar false (Finset.mem_range.mp hj) dist)
    (Finset.sum_congr rfl fun j hj =>
      advantage_pprfHybridWith_hop G xStar true (Finset.mem_range.mp hj) dist)

/-! ### Concrete circuit-level PPRF security -/

/-- Pack `n` co-path sibling seeds and a `κ`-bit challenge value into a single
`((n + 1) * κ)`-bit string using `BitString.blocksEquiv`. -/
@[expose] def packPPRF {κ n : ℕ} (cp : Fin n → BitString κ) (y : BitString κ) :
    BitString ((n + 1) * κ) :=
  (BitString.blocksEquiv (m := n + 1) (k := κ)).symm (Fin.snoc (α := fun _ => BitString κ) cp y)

/-- Every output bit of `pack` is either a fixed constant, a bit of the `n` co-path blocks, or a
bit of the challenge value `y`. -/
private def WireOrConst (n κ m : ℕ) (pack : (Fin n → BitString κ) → BitString κ → BitString m) :
    Prop :=
  ∀ idx : Fin m,
    (∃ b : Bool, ∀ cp y, pack cp y idx = b) ∨
    (∃ (i : Fin n) (l : Fin κ), ∀ cp y, pack cp y idx = cp i l) ∨
    (∃ l : Fin κ, ∀ cp y, pack cp y idx = y l)

private theorem wireOrConst_packPPRF (n κ : ℕ) :
    WireOrConst n κ ((n + 1) * κ) (packPPRF (κ := κ) (n := n)) := by
  intro idx
  obtain ⟨⟨b, l⟩, hidx⟩ : ∃ p : Fin (n + 1) × Fin κ, finProdFinEquiv p = idx :=
    ⟨finProdFinEquiv.symm idx, finProdFinEquiv.apply_symm_apply idx⟩
  subst hidx
  have heval (b' : Fin (n + 1)) (cp : Fin n → BitString κ) (y : BitString κ) :
      packPPRF cp y (finProdFinEquiv (b', l)) =
        (Fin.snoc (α := fun _ => BitString κ) cp y b') l := by
    rw [← BitString.block_apply (packPPRF cp y) b' l, packPPRF, BitString.block_blocksEquiv_symm]
  refine Fin.lastCases ?_ ?_ b
  · refine Or.inr (Or.inr ⟨l, fun cp y => ?_⟩)
    rw [heval, Fin.snoc_last]
  · intro i
    refine Or.inr (Or.inl ⟨i, l, fun cp y => ?_⟩)
    rw [heval, Fin.snoc_castSucc]

private theorem wireOrConst_cons {n κ m : ℕ}
    {pack : (Fin (n + 1) → BitString κ) → BitString κ → BitString m}
    (hpack : WireOrConst (n + 1) κ m pack) (sib : BitString κ) :
    WireOrConst n κ m (fun cp' y => pack (Fin.cons sib cp') y) := by
  intro idx
  rcases hpack idx with ⟨b, hb⟩ | ⟨i, l, hi⟩ | ⟨l, hl⟩
  · exact Or.inl ⟨b, fun cp' y => hb _ y⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · refine Or.inl ⟨sib l, fun cp' y => ?_⟩
      simpa only [Fin.cons_zero] using hi (Fin.cons sib cp') y
    · refine Or.inr (Or.inl ⟨i', l, fun cp' y => ?_⟩)
      simpa only [Fin.cons_succ] using hi (Fin.cons sib cp') y
  · exact Or.inr (Or.inr ⟨l, fun cp' y => hl _ y⟩)

/-- Query path reaching sibling `k` of `ggmPuncture G seed x`: follows `x` on the first `k`
coordinates and flips bit `k`. -/
private def copathQuery {n : ℕ} (x : BitString n) (k : ℕ) (hk : k < n) : BitString (k + 1) :=
  fun r => if hr : r.val < k then x ⟨r.val, lt_trans hr hk⟩ else !(x ⟨k, hk⟩)

private theorem ggmPuncture_copath_eq_evalBits {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (seed : BitString κ)
    (x : BitString n) (i : Fin n) :
    (ggmPuncture G seed x).copath i = GGM.evalBits G seed (copathQuery x i.val i.isLt) := by
  induction n generalizing seed with
  | zero => exact i.elim0
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [ggmPuncture, Fin.cons_zero, Fin.val_zero]
      have hq : copathQuery x 0 (Nat.zero_lt_succ n) 0 = !(x 0) := by simp [copathQuery]
      conv_rhs => rw [GGM.evalBits_succ, hq, GGM.evalBits_zero]
    · simp only [ggmPuncture, Fin.cons_succ, Fin.val_succ]
      rw [ih _ (Fin.tail x) i']
      have hq0 : copathQuery x (i'.val + 1) i'.succ.isLt 0 = x 0 := by simp [copathQuery]
      have hqt : Fin.tail (copathQuery x (i'.val + 1) i'.succ.isLt) =
          copathQuery (Fin.tail x) i'.val i'.isLt := by
        funext r
        simp only [Fin.tail, copathQuery, Fin.val_succ, Nat.succ_lt_succ_iff]
        split_ifs with hr <;> rfl
      conv_rhs => rw [GGM.evalBits_succ, hq0, hqt]

/-- Averaging a family of PRG distinguishers over a uniform parameter preserves an advantage upper
bound. -/
private theorem advantage_bind_uniform_le {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (G : PRG.Generator β γ) (A : α → PRG.Adversary γ) {ε : ℝ≥0}
    (hA : ∀ a, G.advantage (A a) ≤ ε) :
    G.advantage (fun y => (uniformOfFintype α).bind fun a => A a y) ≤ ε := by
  rw [PRG.Generator.advantage_eq_game]
  dsimp only [PRG.Generator.realExperiment, Generator.idealExperiment]
  rw [PMF.bind_comm]
  peel_binds a
  exact (PRG.Generator.advantage_eq_game G (A a)) ▸ hA a

private theorem advantage_pprfHopAdversaryWith_le_of_circuit {κ m n₀ t : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure (IsCircuitTest (t + m * (n₀ * complexity interpretation ⇑G + 1))) ε)
    (D : BitString m → Bool) (hD : complexity interpretation (single D) ≤ t)
    {n : ℕ} (hn : n ≤ n₀) (xStar : BitString n) (idealLeaf : Bool) {j : ℕ} (hj : j < n)
    (pack : (Fin n → BitString κ) → BitString κ → BitString m)
    (hpack : WireOrConst n κ m pack) :
    G.advantage (pprfHopAdversaryWith G xStar idealLeaf j
      (fun p => PMF.pure (D (pack p.fst.copath p.snd)))) ≤ ε := by
  induction j generalizing n pack with
  | zero =>
    cases n with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ n' =>
      have hn' : n' ≤ n₀ := by omega
      let cpOut (out : BitString (2 * κ)) : Fin (n' + 1) → BitString κ :=
        Fin.cons (BitString.block out (finTwoEquiv.symm (!(xStar 0))))
          (ggmPuncture G (BitString.block out (finTwoEquiv.symm (xStar 0)))
            (Fin.tail xStar)).copath
      let leafOut (yConst : BitString κ) (out : BitString (2 * κ)) : BitString κ :=
        if idealLeaf then yConst else
          GGM.evalBits G (BitString.block out (finTwoEquiv.symm (xStar 0))) (Fin.tail xStar)
      have step_det (yConst : BitString κ) :
          G.advantage (fun out => PMF.pure (D (pack (cpOut out) (leafOut yConst out)))) ≤ ε := by
        refine hG _ ⟨fun out => D (pack (cpOut out) (leafOut yConst out)), ?_, rfl⟩
        refine (complexity_comp_le _ (single D)).trans ?_
        rw [add_comm]
        refine Nat.add_le_add hD ((complexity_pi_le (I := interpretation) _).trans ?_)
        refine (Finset.sum_le_sum (g := fun _ => n₀ * complexity interpretation ⇑G + 1)
          fun idx _ => ?_).trans_eq (by simp)
        rcases hpack idx with ⟨b, hb⟩ | ⟨i, l, hi⟩ | ⟨l, hl⟩
        · simpa only [hb] using
            (Synthesis.const (s := inputs (2 * κ)) b).complexity_le.trans (Nat.le_add_left _ _)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · simp only [hi, cpOut, Fin.cons_zero, BitString.block_apply, complexity_single_proj]
            exact Nat.zero_le _
          · simpa only [hi, cpOut, Fin.cons_succ, ggmPuncture_copath_eq_evalBits] using
              (GGM.complexity_evalBits_block_le G _ _ l).trans
                ((Nat.mul_le_mul_right _ (Nat.le_trans i'.isLt hn')).trans (Nat.le_succ _))
        · cases idealLeaf
          · simpa only [hl, leafOut, Bool.false_eq_true, ↓reduceIte] using
              (GGM.complexity_evalBits_block_le G _ _ l).trans
                ((Nat.mul_le_mul_right _ hn').trans (Nat.le_succ _))
          · simpa only [hl, leafOut, ↓reduceIte] using
              (Synthesis.const (s := inputs (2 * κ)) (yConst l)).complexity_le.trans
                (Nat.le_add_left _ _)
      cases idealLeaf
      · exact step_det (fun _ => false)
      · exact advantage_bind_uniform_le G
          (fun yRand out => PMF.pure (D (pack (cpOut out) (leafOut yRand out)))) step_det
  | succ j ih =>
    cases n with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ n' =>
      exact advantage_bind_uniform_le G
        (fun sib => pprfHopAdversaryWith G (Fin.tail xStar) idealLeaf j
          (fun p => PMF.pure (D (pack (Fin.cons sib p.fst.copath) p.snd))))
        fun sib => ih (Nat.le_trans (Nat.le_succ n') hn) (Fin.tail xStar)
          (Nat.lt_of_succ_lt_succ hj) (fun cp' y => pack (Fin.cons sib cp') y)
          (wireOrConst_cons hpack sib)

/-- **Selective single-point concrete-circuit GGM PPRF security** (`xStar` is fixed before `D`): if
`G` resists deterministic De Morgan circuits of size at most `t + (n + 1) * κ * (n * C + 1)` with
advantage `ε` (`C = complexity interpretation ⇑G`), then no deterministic circuit `D` of size at
most `t` reading `packPPRF p.fst.copath p.snd` (omitting the fixed `xStar`, sound because `D` is
nonuniform) distinguishes `(ggmPuncture G k xStar, GGM.evalBits G k xStar)` from
`(ggmPuncture G k xStar, y_rand)` with advantage more than `(2 * n) * ε`. -/
theorem ggmPPRF_selective_privacy_of_circuit_secure {κ n t : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure
      (IsCircuitTest (t + (n + 1) * κ * (n * complexity interpretation ⇑G + 1))) ε)
    (xStar : BitString n) (D : BitString ((n + 1) * κ) → Bool)
    (hD : complexity interpretation (single D) ≤ t) :
    Game.advantage
        ((pprfRealDist G xStar).bind fun p => PMF.pure (D (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist G xStar).bind fun p => PMF.pure (D (packPPRF p.fst.copath p.snd))) ≤
      (2 * (n : ℝ≥0)) * ε := by
  let dist : PuncturedKey κ n × BitString κ → PMF Bool :=
    fun p => PMF.pure (D (packPPRF p.fst.copath p.snd))
  apply NNReal.coe_le_coe.mp
  refine (advantage_real_ideal_le_sum_hop G xStar dist).trans ?_
  have hsum (idealLeaf : Bool) :
      ∑ j ∈ Finset.range n, G.advantage (pprfHopAdversaryWith G xStar idealLeaf j dist) ≤
        (n : ℝ) * ε := by
    refine (Finset.sum_le_sum fun j hj =>
      advantage_pprfHopAdversaryWith_le_of_circuit G hG D hD le_rfl xStar idealLeaf
        (Finset.mem_range.mp hj) packPPRF (wireOrConst_packPPRF n κ)).trans_eq ?_
    simp
  have hadd := add_le_add (hsum false) (hsum true)
  refine hadd.trans_eq ?_
  push_cast
  ring

end Cslib.Crypto
