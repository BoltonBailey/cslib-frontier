/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Diagonal
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Infinitely-often deterministic time hierarchy with `n + α(n)` advice

Proves the infinitely-often diagonalization of `Cslib.Complexity.adviceTimeDiagonal` against
`DTIMEWithAdvice t (fun n => n + α n)` and combines it with the native `MultiTapeTM` upper bound
from `AdviceTime.Diagonal` to obtain the unrelativized (`A = ∅`) case of Theorem 1 of
[Vyas and Williams][VyasWilliams2023].

## Main results

* `Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice`: `i.o.` separation
  for `adviceTimeDiagonal`.
* `Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME`: native `DTIME` membership of
  `adviceTimeDiagonal`.
* `Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`: general `i.o.` time
  hierarchy theorem with `n + α(n)` advice ([Vyas and Williams][VyasWilliams2023]).

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter
open Cslib.Complexity.MissingString Cslib.Complexity.AdviceTime

/-! ### 1. Fixed-width padded description encoding and candidate simulation agreement -/

private def encodePaddedDesc (β : ℕ) (d : List Bool) : List Bool :=
  List.replicate (β - d.length) false ++ [true] ++ d

private theorem length_encodePaddedDesc {β : ℕ} {d : List Bool} (hd : d.length ≤ β) :
    (encodePaddedDesc β d).length = β + 1 := by
  simp only [encodePaddedDesc, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem decodePaddedDesc_encodePaddedDesc (β : ℕ) (d : List Bool) :
    decodePaddedDesc (encodePaddedDesc β d) = d := by
  unfold decodePaddedDesc encodePaddedDesc
  induction (β - d.length) with
  | zero => simp
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append, List.dropWhile_cons, Bool.not_false,
      ↓reduceIte] using ih

private theorem candEval_eq_of_computes {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) {advice : ℕ → List Bool} {g s advTail : List Bool}
    {ra b J : ℕ} {ans : Bool}
    (hadvTail_len : advTail.length = ra) (hadv_eq : g ++ advTail = advice (g ++ s).length)
    (hrunJ : (tm.runFrom (tm.initCfg (encWithAdvice advice (g ++ s))) J).Halted ∧
      (tm.runFrom (tm.initCfg (encWithAdvice advice (g ++ s))) J).output = encBool ans) :
    candEval g s ra J (advTail ++ encodePaddedDesc b (eDesc (desc eS eBit tm))) = ans := by
  set dBits := eDesc (desc eS eBit tm)
  set descCode := encodePaddedDesc b dBits
  set uM := advTail ++ descCode
  unfold candEval
  have htake_uM : uM.take ra = advTail := by simp [uM, hadvTail_len]
  have hdrop_uM : uM.drop ra = descCode := by simp [uM, hadvTail_len]
  have hdec_eq : decodeDesc (decodePaddedDesc descCode) = desc eS eBit tm := by
    rw [show descCode = encodePaddedDesc b dBits from rfl, decodePaddedDesc_encodePaddedDesc,
      show dBits = eDesc (desc eS eBit tm) from rfl, decodeDesc_eDesc]
  simp only [htake_uM, hdrop_uM, hadv_eq, hdec_eq]
  have harg : encWithAdvice advice (g ++ s) =
      encProd encBits encBits (g ++ s, advice (g ++ s).length) := rfl
  rw [harg, encBool_apply] at hrunJ
  change universalAccepts
    (universal (desc eS eBit tm,
      (encProd encBits encBits (g ++ s, advice (g ++ s).length)).map eBit, J)) = ans
  rw [universal_desc, hrunJ.2]
  simp only [universalAccepts, Cfg.Halted] at *
  rw [hrunJ.1]
  cases ans <;> simp [eBit]

/-! ### 2. Infinitely-often diagonalization and hierarchy theorems (`VyasWilliams2023`) -/

/-- **Infinitely-often diagonalization of `adviceTimeDiagonal`**:
if `β` is unbounded, `dyadicBlockExp (α n) (β n) ≤ n` eventually, and `J` eventually beats every
affine multiple `c₁ * t n + c₂`, then `{x | adviceTimeDiagonal J α β x = true}` does not belong
to `InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n))`. -/
theorem adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice {J α β t : ℕ → ℕ}
    (hβ : Tendsto β atTop atTop)
    (hblock : ∀ᶠ n in atTop, dyadicBlockExp (α n) (β n) ≤ n)
    (htJ : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * t n + c₂ ≤ J n) :
    {x | adviceTimeDiagonal J α β x = true} ∉
      InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n)) := by
  classical
  rintro ⟨B, ⟨advice, hlen, c₁, c₂, s, hdec⟩, hfreq⟩
  obtain ⟨gB, ⟨k, State, hfin, tm, htm⟩, hgB⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let dBits : List Bool := eDesc (desc eS eBit tm)
  obtain ⟨n, ⟨-, hagree⟩, ⟨hdlen, hrn, htime⟩⟩ :=
    (hfreq.and_eventually ((hβ.eventually (eventually_ge_atTop dBits.length)).and
      (hblock.and (htJ c₁ c₂)))).exists
  set r := dyadicBlockExp (α n) (β n)
  set g := (advice n).take (n - r)
  set advTail := (advice n).drop (n - r)
  set uM := advTail ++ encodePaddedDesc (β n) dBits
  have hg_len : g.length = n - r := by
    simpa only [g, List.length_take, hlen n] using Nat.min_eq_left (by omega)
  have hadvTail_len : advTail.length = r + α n := by
    simp only [advTail, List.length_drop, hlen n]
    omega
  have huM_mem : uM ∈ Cslib.BitString.enumList (r + α n + β n + 1) := by
    rw [Cslib.BitString.mem_enumList]
    have hdc := length_encodePaddedDesc hdlen
    simp only [uM, List.length_append, hadvTail_len, hdc]
    omega
  let bits : List (List Bool → Bool) :=
    (List.range (2 ^ r)).map fun i u =>
      candEval g (Cslib.BitString.increment^[i] (List.replicate r false)) (r + α n) (J n) u
  have hlt : (Cslib.BitString.enumList (r + α n + β n + 1)).length < 2 ^ bits.length := by
    rw [Cslib.BitString.length_enumList]
    simp only [bits, List.length_map, List.length_range]
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (add_dyadicBlockExp_lt_dyadicBlockLen (α n) (β n))
    simpa only [dyadicBlockLen, r, show r + α n + β n + 1 = α n + β n + 1 + r by omega] using hpow
  obtain ⟨j, hj, hdis⟩ := exists_disagree_greedyMinorityRun bits
    (Cslib.BitString.enumList (r + α n + β n + 1)) hlt huM_mem
  have hj_lt : j < 2 ^ r := by simpa only [bits, List.length_map, List.length_range] using hj
  set s_j := Cslib.BitString.increment^[j] (List.replicate r false)
  have hsj_len : s_j.length = r :=
    (Cslib.BitString.length_iterate_increment ..).trans List.length_replicate
  set x := g ++ s_j
  have hx_len : x.length = n := by
    simp only [x, List.length_append, hg_len, hsj_len]
    omega
  have hdiag_x : adviceTimeDiagonal J α β x =
      (greedyMinorityRun bits (Cslib.BitString.enumList (r + α n + β n + 1))).1.getD j false := by
    have heq := adviceTimeDiagonal_eq_of_le (J := J) (α := α) (β := β) (x := x)
      (hx_len.symm ▸ (hrn : dyadicBlockExp (α n) (β n) ≤ n))
    rw [hx_len, show x.take (n - r) = g by simp [x, hg_len],
      show x.drop (n - r) = s_j by simp [x, hg_len],
      (Cslib.BitString.iterate_increment r j hj_lt).1] at heq
    exact heq
  have hcand_uM : bits[j] uM = gB x := by
    rw [show bits[j] uM = candEval g s_j (r + α n) (J n) uM by simp [bits, s_j]]
    exact candEval_eq_of_computes eS tm hadvTail_len
      (hx_len.symm ▸ List.take_append_drop _ (advice n))
      ((htm x).runFrom_of_le (hx_len.symm ▸ htime))
  rw [hcand_uM, ← hdiag_x] at hdis
  have hagree_x := Bool.eq_iff_iff.mpr
    ((hagree x (by simpa only [encBits_apply] using hx_len)).trans (hgB x))
  exact hdis hagree_x.symm

/-- Native `DTIME` membership of `adviceTimeDiagonal`. -/
theorem exists_adviceTimeDiagonal_mem_DTIME :
    ∃ k : ℕ, ∀ {J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      {x | adviceTimeDiagonal J α β x = true} ∈ DTIME encBits
        (fun n => (α n + β n + 2) * 2 ^ (α n + β n) *
          (n + (α n + β n + 2) ^ k +
            (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)))) := by
  obtain ⟨k, hk⟩ := exists_computableInO_adviceTimeDiagonal
  exact ⟨k, fun hJ hα hβ => setOf_mem_DTIME_of_computableInO (hk hJ hα hβ) fun _ => le_rfl⟩

/-- **Vyas–Williams `i.o.` time hierarchy theorem with `n + α(n)` advice (unrelativized `A = ∅`
case)** ([Vyas and Williams][VyasWilliams2023]):
on native `Turing.MultiTapeTM` (no oracle tape), there is an absolute exponent `k` such that
whenever `J` is time-constructible and eventually beats every `c₁ * t n + c₂`, `α, β` are
unary-computable within `O(n + α n + β n)`, `β` is unbounded, `dyadicBlockExp (α n) (β n) ≤ n`
eventually, and `T` eventually dominates the dyadic `Missing-String` diagonal runtime,
`DTIME encBits T` is not contained in
`InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n))`.
Note: input-first `DTIMEWithAdvice` matches a separate-advice-tape model in the standard regime
`n ≤ t n`. -/
theorem exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice :
    ∃ k : ℕ, ∀ {t T J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      Tendsto β atTop atTop →
      (∀ᶠ n in atTop, dyadicBlockExp (α n) (β n) ≤ n) →
      (∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * t n + c₂ ≤ J n) →
      (∀ᶠ n in atTop, (α n + β n + 2) * 2 ^ (α n + β n) *
        (n + (α n + β n + 2) ^ k +
          (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1))) ≤ T n) →
      ¬ DTIME encBits T ⊆ InfinitelyOften encBits (DTIMEWithAdvice t (fun n => n + α n)) := by
  obtain ⟨k, hk⟩ := exists_adviceTimeDiagonal_mem_DTIME
  refine ⟨k, fun hJ hα hβ hβ_top hblock htJ hdom hsub => ?_⟩
  have hmem := DTIME_mono_of_eventually_le hdom (hk hJ hα hβ)
  exact adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice hβ_top hblock htJ (hsub hmem)

end Cslib.Complexity
