/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.Time.BoundedCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Delayed diagonalization against bounded-error probabilistic promise time

Bounded-error probabilistic time is a semantic class: simulating an arbitrary randomized machine
whose acceptance probability is near `1 / 2` breaks the bounded-error promise. For promise
problems, Žák's delayed diagonalization [Žák][Zak1983] still separates `PromiseBPTIME` classes
[He, Theorem 1][He2025]. This module holds the generic construction, its lower bound, and its
brute-force minority-count resource certificate, mirroring
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal` for `NTIME`.

An input `x` carries a word `w` framed at its start, and `w` carries the description of a
deterministic coin-replay verifier on pairs, followed by padding that gives each description
infinitely many words `w`. The interval of `w` runs from `P = 2 * w.length + 1` to `2 ^ H P - 1`:

* Below the end of the interval, `Cslib.Complexity.Diagonal.promiseLazyVerifier β L H` simulates
  the described verifier on `(x ++ [false], r)` for `β` steps via
  `Cslib.Complexity.Diagonal.lazyAccepts`.
* At the end of the interval, it ignores `r` and accepts deterministically iff fewer than half of
  the coin strings of length `L P` make the described verifier accept `delimit w`:
  `2 * acceptCount (lazyAccepts β code) (delimit w) (L P) < 2 ^ L P`.
* Otherwise, or when the description is not short, it rejects.

The promise problem `Cslib.Complexity.Diagonal.promiseLazyProblem β L H` takes as yes-instances
the words `x` on which at least `2 / 3` of the coin strings of length `L (x.length + 1)` are
accepted by `promiseLazyVerifier β L H`, and as no-instances those on which at least `2 / 3` are
rejected. Because the end of the interval is deterministic, its last word always lies inside the
promise; for any solver in `PromiseBPTIME encBits T`, the promise propagates downward along the
interval to the first word `delimit w`, contradicting the strict-minority flip at the end.

## Main definitions

* `Cslib.Complexity.Diagonal.promiseLazyVerifier`: the verifier of the promise lazy diagonal.
* `Cslib.Complexity.Diagonal.promiseLazyProblem`: the promise lazy diagonal problem.

## Main results

* `Cslib.Complexity.Diagonal.promiseLazyProblem_not_solves_of_sim`: no verifier simulated by
  `lazyAccepts β code` above length `M` can solve `promiseLazyProblem β L H` at coin length `L m`.
* `Cslib.Complexity.Diagonal.promiseLazyProblem_restrict_notMem_PromiseBPTIME`: no machine in
  `PromiseBPTIME encBits T` solves the promise lazy diagonal even when restricted to inputs of
  length at least `N₀`.
* `Cslib.Complexity.Diagonal.promiseLazyProblem_notMem_PromiseBPTIME`: the promise lazy diagonal
  is not in `PromiseBPTIME encBits T`.
* `Cslib.Complexity.Diagonal.exists_computableInO_promiseLazyBrute`: the deterministic minority
  accepting-count test runs within time and space `2 ^ O(|encA x| + ℓ x)`.

## References

* [S. He, *A note on a hierarchy theorem for promise-BPTIME*][He2025]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Diagonal

/-- **The verifier of the promise lazy diagonal** with step budget `β`, coin length `L`, and
horizon `H`, on an input `x` of length `n` and coin string `r`. Below the end of the interval of
the framed word `w = undelimit x`, it simulates the described verifier on `(x ++ [false], r)`;
at the end of the interval, it ignores `r` and tests whether fewer than half of the coin strings
of length `L P` make the described verifier accept `delimit w`. -/
@[expose]
def promiseLazyVerifier (β : List Bool → List Bool → ℕ) (L H : ℕ → ℕ)
    (p : List Bool × List Bool) : Bool :=
  if shortDesc (undelimit p.1) then
    if Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1) then
      lazyAccepts β (undelimit (undelimit p.1)) (p.1 ++ [false]) p.2
    else if Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1) then
      decide (2 * acceptCount (fun q => lazyAccepts β (undelimit (undelimit p.1)) q.1 q.2)
          (delimit (undelimit p.1)) (L (2 * (undelimit p.1).length + 1)) <
        2 ^ L (2 * (undelimit p.1).length + 1))
    else false
  else false

/-- **The promise lazy diagonal problem**: `x` is a yes-instance when at least two thirds of the
coin strings of length `L (x.length + 1)` are accepted by `promiseLazyVerifier β L H`, and a
no-instance when at least two thirds are rejected. -/
@[expose]
def promiseLazyProblem (β : List Bool → List Bool → ℕ) (L H : ℕ → ℕ) :
    PromiseProblem (List Bool) where
  yes := {x | 2 * 2 ^ L (x.length + 1) ≤
    3 * acceptCount (promiseLazyVerifier β L H) x (L (x.length + 1))}
  no := {x | 2 * 2 ^ L (x.length + 1) ≤
    3 * acceptCount (fun p => !promiseLazyVerifier β L H p) x (L (x.length + 1))}
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    have hsum := acceptCount_add_acceptCount_not (promiseLazyVerifier β L H) x (L (x.length + 1))
    have hpos : 0 < 2 ^ L (x.length + 1) := Nat.two_pow_pos _
    simp only [Set.mem_ofPred_eq] at hyes hno
    omega

/-- Membership in the yes-instances of `promiseLazyProblem`. -/
@[simp, scoped grind =]
theorem mem_yes_promiseLazyProblem {β : List Bool → List Bool → ℕ} {L H : ℕ → ℕ} {x : List Bool} :
    x ∈ (promiseLazyProblem β L H).yes ↔
      2 * 2 ^ L (x.length + 1) ≤
        3 * acceptCount (promiseLazyVerifier β L H) x (L (x.length + 1)) :=
  Iff.rfl

/-- Membership in the no-instances of `promiseLazyProblem`. -/
@[simp, scoped grind =]
theorem mem_no_promiseLazyProblem {β : List Bool → List Bool → ℕ} {L H : ℕ → ℕ} {x : List Bool} :
    x ∈ (promiseLazyProblem β L H).no ↔
      2 * 2 ^ L (x.length + 1) ≤
        3 * acceptCount (fun p => !promiseLazyVerifier β L H p) x (L (x.length + 1)) :=
  Iff.rfl

private theorem acceptCount_congr_of_length {V W : List Bool × List Bool → Bool} {a b : List Bool}
    {n : ℕ} (h : ∀ w : List Bool, w.length = n → V (a, w) = W (b, w)) :
    acceptCount V a n = acceptCount W b n := by
  simp only [acceptCount]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h (List.ofFn w) List.length_ofFn]

private theorem acceptCount_const_eq {V : List Bool × List Bool → Bool} {a : List Bool} {n : ℕ}
    {b : Bool} (h : ∀ w : List Bool, w.length = n → V (a, w) = b) :
    acceptCount V a n = if b then 2 ^ n else 0 := by
  cases b
  · rw [acceptCount_congr_of_length (W := fun _ => false) (b := a) h]
    simp
  · rw [acceptCount_congr_of_length (W := fun _ => true) (b := a) h]
    simp

/-- Downward induction along an interval `[P, U]`: a property that propagates from `m + 1` down to
`m` for every `P ≤ m < U` transfers from `U` to `P`. -/
private theorem downward_of_step {p : ℕ → Prop} {P U : ℕ}
    (hstep : ∀ m, P ≤ m → m < U → p (m + 1) → p m) (hPU : P ≤ U) (hU : p U) : p P := by
  suffices ∀ d, d ≤ U - P → p (U - d) by simpa [Nat.sub_sub_self hPU] using this (U - P) le_rfl
  intro d hd
  induction d with
  | zero => simpa using hU
  | succ d ih =>
    have hsucc : U - (d + 1) + 1 = U - d := by omega
    exact hstep _ (by omega) (by omega) (hsucc ▸ ih (by omega))

/-- **Core delayed-diagonalization contradiction for `promiseLazyProblem`**: no verifier `V`
whose behavior on inputs of length at least `M` is simulated by `lazyAccepts β code` can satisfy
the bounded-error conditions of `promiseLazyProblem β L H` at coin length `L m` for all `m ≥ M`.
This decouples the interval-propagation argument from the specific machine model producing `V` and
`code`. -/
theorem promiseLazyProblem_not_solves_of_sim {β : List Bool → List Bool → ℕ} {L H : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {code : List Bool} {M : ℕ}
    (hH : ∀ P, P + 1 < 2 ^ H P)
    (hsim : ∀ y v : List Bool, M ≤ y.length → v.length = L y.length →
      lazyAccepts β code y v = V (y, v))
    (hV_solves : ∀ y : List Bool, M ≤ y.length →
      (y ∈ (promiseLazyProblem β L H).yes →
        2 * 2 ^ L y.length ≤ 3 * acceptCount V y (L y.length)) ∧
      (y ∈ (promiseLazyProblem β L H).no →
        2 * 2 ^ L y.length ≤ 3 * acceptCount (fun p => !V p) y (L y.length))) :
    False := by
  set w := delimit code ++ List.replicate (2 ^ code.length + M) true
  set P := 2 * w.length + 1 with hP
  set E := H P with hE
  set U := 2 ^ E - 1 with hU
  set x : ℕ → List Bool := fun m => delimit w ++ List.replicate (m - P) false
  have hwlen : w.length = 2 * code.length + 1 + (2 ^ code.length + M) := by enc_len [w]
  have hMP : M ≤ P := by
    have := hwlen
    generalize 2 ^ code.length = e at this
    omega
  have hxlen (m : ℕ) (hm : P ≤ m) : (x m).length = m := by enc_len [x]
  have hshort : shortDesc w = true := by
    rw [shortDesc, decide_eq_true_eq, undelimit_delimit_append, hwlen]
    omega
  have hverifier (m : ℕ) (hm : P ≤ m) (v : List Bool) :
      promiseLazyVerifier β L H (x m, v) =
        if Nat.size (m + 1) ≤ E then lazyAccepts β code (x m ++ [false]) v
        else if Nat.size m ≤ E then
          decide (2 * acceptCount (fun q => lazyAccepts β code q.1 q.2) (delimit w) (L P) <
            2 ^ L P)
        else false := by
    have hu : undelimit (x m) = w := undelimit_delimit_append _ _
    have hc : undelimit w = code := undelimit_delimit_append _ _
    simp only [promiseLazyVerifier, hu, hc, hshort, hxlen m hm, ← hP, ← hE, ↓reduceIte]
  have hPE : P + 1 < 2 ^ E := hH P
  have hsol (m : ℕ) (hm : P ≤ m) :
      (x m ∈ (promiseLazyProblem β L H).yes → 2 * 2 ^ L m ≤ 3 * acceptCount V (x m) (L m)) ∧
        (x m ∈ (promiseLazyProblem β L H).no →
          2 * 2 ^ L m ≤ 3 * acceptCount (fun p => !V p) (x m) (L m)) := by
    simpa only [hxlen m hm] using hV_solves (x m) (by rw [hxlen m hm]; omega)
  have hstep_cnt (m : ℕ) (hm : P ≤ m) (hmU : m < U) :
      acceptCount (promiseLazyVerifier β L H) (x m) (L (m + 1)) =
        acceptCount V (x (m + 1)) (L (m + 1)) := by
    have hsize : Nat.size (m + 1) ≤ E := Nat.size_le.mpr (by omega)
    have hnext : x m ++ [false] = x (m + 1) := by
      simp only [x, List.append_assoc, ← List.replicate_succ', show m - P + 1 = m + 1 - P by omega]
    exact acceptCount_congr_of_length fun v hv => by
      simp only [hverifier m hm v, hsize, ↓reduceIte, hnext]
      exact hsim (x (m + 1)) v (by rw [hxlen _ (by omega)]; omega)
        (by rw [hxlen _ (by omega)]; exact hv)
  have hbase : x P = delimit w := by simp [x]
  have hcnt_eq :
      acceptCount (fun q => lazyAccepts β code q.1 q.2) (delimit w) (L P) =
        acceptCount V (x P) (L P) :=
    acceptCount_congr_of_length fun v hv => by
      rw [← hbase]
      exact hsim (x P) v (by rw [hxlen P le_rfl]; omega) (by rw [hxlen P le_rfl]; exact hv)
  have hU_val (v : List Bool) :
      promiseLazyVerifier β L H (x U, v) = decide (2 * acceptCount V (x P) (L P) < 2 ^ L P) := by
    have hsize₁ : ¬Nat.size (U + 1) ≤ E := by
      rw [Nat.size_le, hU, Nat.sub_add_cancel Nat.one_le_two_pow]
      exact lt_irrefl _
    have hsize₂ : Nat.size U ≤ E := Nat.size_le.mpr (by omega)
    simp only [hverifier U (by omega) v, hsize₁, hsize₂, ↓reduceIte, hcnt_eq]
  by_cases hlt : 2 * acceptCount V (x P) (L P) < 2 ^ L P
  · have hU_yes : x U ∈ (promiseLazyProblem β L H).yes := by
      rw [mem_yes_promiseLazyProblem, acceptCount_const_eq (b := true) fun v _ => by
        rw [hU_val v, decide_eq_true hlt]]
      simp only [↓reduceIte]
      omega
    have hP_yes : x P ∈ (promiseLazyProblem β L H).yes :=
      downward_of_step (p := fun m => x m ∈ (promiseLazyProblem β L H).yes)
        (fun m hm hmU hnext => by
          rw [mem_yes_promiseLazyProblem, hxlen m hm, hstep_cnt m hm hmU]
          exact (hsol (m + 1) (by omega)).1 hnext) (by omega) hU_yes
    have := (hsol P le_rfl).1 hP_yes
    omega
  · have hU_no : x U ∈ (promiseLazyProblem β L H).no := by
      rw [mem_no_promiseLazyProblem, acceptCount_const_eq (b := true) fun v _ => by
        rw [hU_val v, decide_eq_false hlt, Bool.not_false]]
      simp only [↓reduceIte]
      omega
    have hP_no : x P ∈ (promiseLazyProblem β L H).no :=
      downward_of_step (p := fun m => x m ∈ (promiseLazyProblem β L H).no)
        (fun m hm hmU hnext => by
          rw [mem_no_promiseLazyProblem, hxlen m hm, acceptCount_not, hstep_cnt m hm hmU,
            ← acceptCount_not]
          exact (hsol (m + 1) (by omega)).2 hnext) (by omega) hU_no
    have := (hsol P le_rfl).2 hP_no
    have := acceptCount_add_acceptCount_not V (x P) (L P)
    have : 0 < 2 ^ L P := Nat.two_pow_pos _
    omega

/-- **The promise lazy diagonal restricted to inputs of length at least `N₀` is not in
`PromiseBPTIME encBits T`**, once coin lengths `L` (`hL`) and `β` simulated steps (`hβ`) eventually
suffice for the linear-time coin-replay verifiers of
`Cslib.Complexity.exists_verifier_of_mem_PromiseBPTIME`, and every interval is nonempty (`hH`). -/
theorem promiseLazyProblem_restrict_notMem_PromiseBPTIME {β : List Bool → List Bool → ℕ}
    {L H T : ℕ → ℕ}
    (hL : ∀ c, ∃ M, ∀ m, M ≤ m → c * T m + c ≤ L m)
    (hβ : ∀ c₂, ∃ M, ∀ y v : List Bool, M ≤ y.length → v.length = L y.length →
      c₂ * ((encProd encBits encBits (y, v)).length + 1) ≤ β y v)
    (hH : ∀ P, P + 1 < 2 ^ H P) (N₀ : ℕ) :
    (promiseLazyProblem β L H).restrict {y | N₀ ≤ y.length} ∉ PromiseBPTIME encBits T := by
  intro hQ
  obtain ⟨V, c, hV, hbound⟩ := exists_verifier_of_mem_PromiseBPTIME hQ
  obtain ⟨c₂, ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨M₁, hM₁⟩ := hL c
  obtain ⟨M₂, hM₂⟩ := hβ c₂
  refine promiseLazyProblem_not_solves_of_sim (β := β) (L := L) (V := V)
    (M := M₁ + M₂ + N₀) (code := eDesc (desc eS eBit tm))
    hH (fun y v hy hv => ?_) fun y hy => ?_
  · obtain ⟨hhalt, hout⟩ := (htm (y, v)).runFrom_of_le (hM₂ y v (by omega) hv)
    simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
    exact lazyAccepts_desc eS tm β y v _ hhalt hout
  · have hLy : c * T (encBits y).length + c ≤ L y.length := hM₁ y.length (by omega)
    have hN : N₀ ≤ y.length := by omega
    exact ⟨fun h => (hbound y (L y.length) hLy).1 ⟨h, hN⟩,
      fun h => (hbound y (L y.length) hLy).2 ⟨h, hN⟩⟩

/-- **The promise lazy diagonal is not solvable in `PromiseBPTIME encBits T`**, once coin lengths
`L` (`hL`) and `β` simulated steps (`hβ`) eventually suffice for the linear-time coin-replay
verifiers of `Cslib.Complexity.exists_verifier_of_mem_PromiseBPTIME`, and every interval is
nonempty (`hH`). -/
theorem promiseLazyProblem_notMem_PromiseBPTIME {β : List Bool → List Bool → ℕ} {L H T : ℕ → ℕ}
    (hL : ∀ c, ∃ M, ∀ m, M ≤ m → c * T m + c ≤ L m)
    (hβ : ∀ c₂, ∃ M, ∀ y v : List Bool, M ≤ y.length → v.length = L y.length →
      c₂ * ((encProd encBits encBits (y, v)).length + 1) ≤ β y v)
    (hH : ∀ P, P + 1 < 2 ^ H P) :
    promiseLazyProblem β L H ∉ PromiseBPTIME encBits T := fun hQ =>
  promiseLazyProblem_restrict_notMem_PromiseBPTIME hL hβ hH 0
    (mem_PromiseBPTIME_of_subset hQ Set.inter_subset_left Set.inter_subset_left)

/-- Exhaustive minority accepting-count test after polynomial-time parameter selection. -/
theorem exists_computableInO_promiseLazyBrute
    {α : Type} {encA : α ↪ List Bool} {β : List Bool → List Bool → ℕ}
    {param : α → List Bool × List Bool} {ℓ : α → ℕ}
    (hacc : ComputableInPolyTime (fun q : List Bool × List Bool × List Bool =>
      lazyAccepts β q.1 q.2.1 q.2.2) (encProd encBits (encProd encBits encBits)) encBool)
    (hparam : ComputableInPolyTime param encA (encProd encBits encBits))
    (hℓ : ComputableInPolyTime ℓ encA encUnary) :
    ∃ K, ComputableInOWithOutput (fun x =>
      decide (2 * acceptCount (fun q : α × List Bool =>
        lazyAccepts β (param q.1).1 (param q.1).2 q.2) x (ℓ x) < 2 ^ ℓ x))
      encA encBool
      (fun x => 2 ^ (K * ((encA x).length + ℓ x)))
      (fun x => 2 ^ (K * ((encA x).length + ℓ x))) := by
  have hcomp : ComputableInPolyTime
      (fun q : α × List Bool => lazyAccepts β (param q.1).1 (param q.1).2 q.2)
      (encProd encA encBits) encBool := by polytime
  obtain ⟨T, S, hT, hS, hf⟩ := hcomp.exists_computableInO
  exact exists_computableInO_minority_acceptCount hf hT hS hℓ

end Diagonal

end Cslib.Complexity
