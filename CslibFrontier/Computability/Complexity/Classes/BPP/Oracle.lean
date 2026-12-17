/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Operators
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.BPP.Internal.OracleSim
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Bounded-error probabilistic polynomial time relative to a language oracle

`BPPWithOracle A enc` relativizes `Cslib.Complexity.BPP` by replacing `ComputableInPolyTime` with
`ComputableInPolyTimeWithOracle A`, mirroring `PWithOracle`, `NPWithOracle`, and `PPWithOracle`
[Arora and Barak, Sections 3.4 & 7.1][AroraBarak09].

The bounded-error operator on `P^A` coincides with `BPP^A` (`Cslib.Complexity.BPOp_PWithOracle`),
relativizing `Cslib.Complexity.BPOp_P`. Ignoring the random tape embeds `P^A ⊆ BPP^A`
(`Cslib.Complexity.PWithOracle_subset_BPPWithOracle`), and ignoring the oracle embeds
`BPP ⊆ BPP^A` (`Cslib.Complexity.BPP_subset_BPPWithOracle`).
For Zachos's lowness theorem `BPP^{BPP} = BPP` (`Cslib.Complexity.BPPWithOracle_eq_BPP`)
[Zachos1988], [AroraBarak09]: given `A ∈ BPP encBits` and `L ∈ BPPWithOracle A enc`, extract the
deterministic finite oracle machine behind the `BPP^A` verifier via
`Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false` (clock `N = Tpoly(|enc a|)`), and
replace each oracle query `q` (of length `≤ N`) by a majority vote of `12 (N + 4)` runs of `A`'s
`BPP` decider on independent blocks of a second random string `s`. By a union bound over the `N`
clock steps, for every fixed `(a, r)` the simulated run matches the true `A`-oracle run on at least
`15 / 16` of the strings `s`, giving overall accuracy at least `(2 / 3) · (15 / 16) = 5 / 8`, which
amplifies back to `BPP` via `Cslib.Complexity.boundedErrorAt_repeatMajority_sq`.

## Main definitions

* `Cslib.Complexity.BPPWithOracle`: bounded-error probabilistic polynomial time relative to an
  oracle language `A`.

## Main results

* `Cslib.Complexity.BPOp_PWithOracle`: `BP·P^A = BPP^A`.
* `Cslib.Complexity.PWithOracle_subset_BPPWithOracle`: `P^A ⊆ BPP^A`.
* `Cslib.Complexity.BPP_subset_BPPWithOracle`: `BPP ⊆ BPP^A` for every oracle `A`.
* `Cslib.Complexity.BPPWithOracle_eq_BPP`: Zachos (1988) lowness `BPP^A = BPP` for `A ∈ BPP`.

## References

* [S. Zachos, *Probabilistic Quantifiers and Games*][Zachos1988]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Sections 3.4,
  7.1
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

variable {α : Type}

/-- **Bounded-error probabilistic polynomial time relative to a language oracle**
[Arora and Barak, Section 7.1][AroraBarak09]: `Cslib.Complexity.BPP` with `ComputableInPolyTime`
replaced by `ComputableInPolyTimeWithOracle A`, as `PWithOracle` relativizes `P`. -/
@[expose] def BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      DecidesWithBoundedError enc p V L}

/-- **`BP·P^A = BPP^A`**: deciding with bounded error by a polynomial-time oracle verifier is
deciding with bounded error by membership in a problem in `P^A`, relativizing
`Cslib.Complexity.BPOp_P`. -/
theorem BPOp_PWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} :
    BPOp enc (PWithOracle A (encProd enc encBits)) = BPPWithOracle A enc := by
  classical
  ext L
  constructor
  · rintro ⟨p, L', ⟨f, hf, hL'⟩, h⟩
    refine ⟨p, f, hf, ?_⟩
    convert h using 1
    funext x
    simp only [hL' x, Bool.decide_eq_true]
  · rintro ⟨p, V, hV, h⟩
    refine ⟨p, {x | V x = true}, ⟨V, hV, fun _ => Iff.rfl⟩, ?_⟩
    convert h using 1
    funext x
    simp only [Set.mem_ofPred_eq, Bool.decide_eq_true]

/-- **`P^A ⊆ BPP^A`**: a deterministic oracle decider is a bounded-error oracle verifier ignoring
its random string, of length `0`. -/
theorem PWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨0, fun x => f x.1, hf.preprocess (.fst enc encBits),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp [BoundedErrorAt, (hL a).mp ha]
  · have : f a = false := by simpa [hL a] using ha
    simp [BoundedErrorAt, this]

/-- Every problem in `BPP` is in `BPP` relative to any oracle `A`. -/
theorem BPP_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPP enc ⊆ BPPWithOracle A enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle A, hL⟩

/-! ### Zachos (1988) oracle lowness (`BPP^{BPP} = BPP`) -/

/-- Second random-tape length polynomial for simulating an oracle `A ∈ BPP` over `Tpoly n` steps:
`12 * (Tpoly n + 4) * pA (Tpoly n)`. -/
private noncomputable def simSpoly (Tpoly pA : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 12 * (Tpoly + Polynomial.C 4) * pA.comp Tpoly

/-- Amplified oracle simulation using `2 * 6 * (Tpoly n + 4)` majority rows of width
`pA (Tpoly n)` drawn from the second random string `par.2`. -/
private def simOracle (Tpoly pA : Polynomial ℕ) (VA : List Bool × List Bool → Bool)
    (par : ℕ × List Bool) (q : List Bool) : Bool :=
  let N := Tpoly.eval par.1
  let M := pA.eval N
  let R := 6 * (N + 4)
  decide (R < (List.range (2 * R)).countP fun j =>
    VA (q, (BitString.listRow M j par.2).take (pA.eval q.length)))

private theorem computableInPolyTime_simOracle (Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => simOracle Tpoly pA VA z.1 z.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
  realize_ppt [simOracle]

open Classical in
/-- Single-query amplification bound: `simOracle` errs with probability at most
`2 ^ (-(Tpoly.eval n + 4))` on every query `q` of length at most `Tpoly.eval n`. -/
private theorem simOracle_error_bound {A : Set (List Bool)} {Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    (n : ℕ) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) :
    2 ^ (Tpoly.eval n + 4) *
      (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
        simOracle Tpoly pA VA (n, List.ofFn s) q = !decide (q ∈ A)).card ≤
      2 ^ (simSpoly Tpoly pA).eval n := by
  set N := Tpoly.eval n
  set M := pA.eval N
  set R := 6 * (N + 4)
  have hS : (simSpoly Tpoly pA).eval n = 2 * R * M := by
    simp only [simSpoly, R, M, N, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_comp]
    ring
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M =>
        VA (q, (List.ofFn u).take (pA.eval q.length)) = decide (q ∈ A)).card := by
    have hdec : BoundedErrorAt encBits pA VA q (decide (q ∈ A)) := by
      by_cases hqA : q ∈ A
      · simpa only [decide_eq_true hqA] using (hVA_dec q).1 hqA
      · simpa only [decide_eq_false hqA] using (hVA_dec q).2 hqA
    exact BitString.mul_two_pow_le_mul_card_filter_take (Polynomial.monotone_eval pA hq)
      (fun w => VA (q, w) = decide (q ∈ A)) hdec
  rw [hS]
  convert BPP.Internal.majorityListRows_error_bound (e := N + 4) (R := R) (M := M)
    (f := fun w => VA (q, w.take (pA.eval q.length))) (target := decide (q ∈ A)) rfl
    (by convert hgood_single) using 4
  rfl

/-- Simulated `BPP` verifier obtained by running `machine` for `Tpoly(|enc x.1|)` steps on
`(x.1, x.2.take (p(|enc x.1|)))`, answering every oracle query via `simOracle` using
`x.2.drop (p(|enc x.1|))`. -/
private def simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    (VA : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let r := x.2.take (p.eval n)
  let s := x.2.drop (p.eval n)
  let step := machine.answerStep fun q => [simOracle Tpoly pA VA (n, s) q.2]
  let init := FiniteConfig.init machine.initial (encProd enc encBits (x.1, r))
  (step^[Tpoly.eval n] init).tapes.output.headD false

/-- Space-bound step inequality for simulating an oracle machine on
`(x.1, x.2.take (p |enc x.1|))` over `i ≤ Tpoly |enc x.1|` steps. -/
theorem length_simInputWord_add_step_le {enc : α ↪ List Bool} (p Tpoly : Polynomial ℕ)
    (x : α × List Bool) {i : ℕ} (hi : i ≤ Tpoly.eval (enc x.1).length) :
    (encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))).length + i + 1 + 1 ≤
      2 * (encProd enc encBits x).length + 1 + p.eval (encProd enc encBits x).length +
        Tpoly.eval (encProd enc encBits x).length + 2 := by
  have hlen_le : (enc x.1).length ≤ (encProd enc encBits x).length := by enc_len
  have hword_le : (encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))).length ≤
      2 * (enc x.1).length + 1 + p.eval (enc x.1).length := by
    enc_len [List.length_take]
  have hp_le : p.eval (enc x.1).length ≤ p.eval (encProd enc encBits x).length :=
    Polynomial.monotone_eval p hlen_le
  have hT_le : Tpoly.eval (enc x.1).length ≤ Tpoly.eval (encProd enc encBits x).length :=
    Polynomial.monotone_eval Tpoly hlen_le
  omega

/-- Two-stage random-string counting bound: if every `mr`-bit prefix `r` satisfying `P r` has at
least an `a / b` fraction of `ms`-bit suffixes `s` satisfying `Q (r ++ s)`, then
`a * 2 ^ ms * #{r | P r} ≤ b * #{x : Fin (mr + ms) → Bool | Q x}`. -/
theorem mul_two_pow_mul_card_filter_le {mr ms a b : ℕ}
    (P : (Fin mr → Bool) → Prop) [DecidablePred P] (Q : List Bool → Prop) [DecidablePred Q]
    (hmatch : ∀ r : Fin mr → Bool, P r →
      a * 2 ^ ms ≤ b * (univ.filter fun s : Fin ms → Bool =>
        Q (List.ofFn r ++ List.ofFn s)).card) :
    a * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => P r).card ≤
      b * (univ.filter fun x : Fin (mr + ms) → Bool => Q (List.ofFn x)).card := by
  have hsplit :
      (univ.filter fun x : Fin (mr + ms) → Bool => Q (List.ofFn x)).card =
        ∑ r : Fin mr → Bool,
          (univ.filter fun s : Fin ms → Bool => Q (List.ofFn r ++ List.ofFn s)).card := by
    have h := BitString.card_filter_ofFn_add mr ms (fun u v => Q (u ++ v))
    convert h using 2
    ext x
    simp only [mem_filter, mem_univ, true_and, List.take_append_drop]
  rw [hsplit, mul_sum]
  calc a * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => P r).card
      = ∑ _r ∈ univ.filter (fun r : Fin mr → Bool => P r), a * 2 ^ ms := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ univ.filter (fun r : Fin mr → Bool => P r),
          b * (univ.filter fun s : Fin ms → Bool => Q (List.ofFn r ++ List.ofFn s)).card :=
        sum_le_sum fun r hr => hmatch r (mem_filter.mp hr).2
    _ ≤ ∑ r : Fin mr → Bool,
          b * (univ.filter fun s : Fin ms → Bool => Q (List.ofFn r ++ List.ofFn s)).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem computableInPolyTime_simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (simVerifier enc machine p Tpoly pA VA) (encProd enc encBits) encBool :=
  BPP.Internal.computableInPolyTime_iterate_answerStep_output machine
    (par := fun x : α × List Bool => ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)))
    (count := fun x : α × List Bool => Tpoly.eval (enc x.1).length)
    (initWord := fun x : α × List Bool =>
      encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_simOracle Tpoly pA hVA)
    (2 * Polynomial.X + 1 + p + Tpoly + 2)
    fun x _ hi => by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat] using length_simInputWord_add_step_le p Tpoly x hi

open Classical in
/-- Per-`(a, r)` simulation accuracy: `simVerifier` agrees with the true `A`-oracle output on at
least `15 / 16` of the second random strings `s`. -/
private theorem simVerifier_match_bound {A : Set (List Bool)} {k m : ℕ} {enc : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {p Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    {a : α} (r : BitString (p.eval (enc a).length)) {v : Bool}
    (htrue_out :
      ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false = v) :
    15 * 2 ^ (simSpoly Tpoly pA).eval (enc a).length ≤
      16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval (enc a).length) =>
        simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card := by
  convert BPP.Internal.answerStep_sim_match_bound machine (encProd enc encBits (a, List.ofFn r))
    (fun w => decide (w ∈ A))
    (fun s q => simOracle Tpoly pA VA ((enc a).length, List.ofFn s) q)
    (fun s => simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s))
    (fun s => by
      simp only [simVerifier, List.take_left' (List.length_ofFn (f := r)),
        List.drop_left' (List.length_ofFn (f := r))])
    htrue_out (simOracle_error_bound hVA_dec (enc a).length) using 2

private theorem simVerifier_weak_bound {enc : α ↪ List Bool} {p Spoly : Polynomial ℕ}
    {V Wsim : α × List Bool → Bool} {a : α} {b : Bool}
    (hb : BoundedErrorAt enc p V a b)
    (hsim_match : ∀ r : BitString (p.eval (enc a).length),
      15 * 2 ^ Spoly.eval (enc a).length ≤
        16 * (univ.filter fun s : BitString (Spoly.eval (enc a).length) =>
          Wsim (a, List.ofFn r ++ List.ofFn s) = V (a, List.ofFn r)).card) :
    2 * 2 ^ (p + Spoly).eval (enc a).length ≤
      (Polynomial.C 8 : Polynomial ℕ).eval (enc a).length *
        (2 * (univ.filter fun x : Fin ((p + Spoly).eval (enc a).length) → Bool =>
          Wsim (a, List.ofFn x) = b).card - 2 ^ (p + Spoly).eval (enc a).length) := by
  set mr := p.eval (enc a).length
  set ms := Spoly.eval (enc a).length
  have hlen : (p + Spoly).eval (enc a).length = mr + ms := Polynomial.eval_add
  rw [hlen, Polynomial.eval_C]
  have hsum_ge :
      15 * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card ≤
        16 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card :=
    mul_two_pow_mul_card_filter_le (fun r => V (a, List.ofFn r) = b) (fun w => Wsim (a, w) = b)
      fun r hr => by simpa only [hr] using hsim_match r
  have h30 : 30 * 2 ^ (mr + ms) ≤
      48 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card := by
    rw [pow_add]
    calc 30 * (2 ^ mr * 2 ^ ms)
        = 15 * 2 ^ ms * (2 * 2 ^ mr) := by ring
      _ ≤ 15 * 2 ^ ms *
            (3 * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) :=
          Nat.mul_le_mul_left _ hb
      _ = 3 * (15 * 2 ^ ms *
            (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) := by ring
      _ ≤ 3 * (16 * (univ.filter fun x : Fin (mr + ms) → Bool =>
            Wsim (a, List.ofFn x) = b).card) := Nat.mul_le_mul_left 3 hsum_ge
      _ = 48 * (univ.filter fun x : Fin (mr + ms) → Bool =>
            Wsim (a, List.ofFn x) = b).card := by ring
  omega

/-- **`BPP^{BPP} = BPP`** [Zachos1988], [AroraBarak09]: any oracle in `BPP` adds zero power to
`BPP`, for every instance encoding. -/
theorem BPPWithOracle_eq_BPP {A : Set (List Bool)} (hA : A ∈ BPP encBits) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = BPP enc := by
  classical
  refine Set.Subset.antisymm ?_ (BPP_subset_BPPWithOracle A enc)
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨pA, VA, hVA, hVA_dec⟩ := hA
  obtain ⟨program, hcert, hprogram⟩ := hV
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (2 * Polynomial.X + 1 + p + 1) ^ d
  let Spoly : Polynomial ℕ := simSpoly Tpoly pA
  let Wsim : α × List Bool → Bool := simVerifier enc machine p Tpoly pA VA
  have hWsim : ComputableInPolyTime Wsim (encProd enc encBits) encBool :=
    computableInPolyTime_simVerifier enc machine p Tpoly pA hVA
  have hsim_match (a : α) (r : BitString (p.eval (enc a).length)) :
      15 * 2 ^ Spoly.eval (enc a).length ≤
        16 * (univ.filter fun s : BitString (Spoly.eval (enc a).length) =>
          Wsim (a, List.ofFn r ++ List.ofFn s) = V (a, List.ofFn r)).card := by
    have hclock : c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d =
        Tpoly.eval (enc a).length := by
      simp only [Tpoly, length_encProd, encBits_apply, List.length_ofFn,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have htrue_out := BPP.Internal.answerStep_headD_of_interpret_run machine
      (fun w => decide (w ∈ A)) (encProd enc encBits (a, List.ofFn r)) (by
        have hr := hrun (a, List.ofFn r) (languageOracle A)
        rw [hprogram (a, List.ofFn r), hclock] at hr
        rwa [show languageOracle A = (fun q : Unit × List Bool => [decide (q.2 ∈ A)]) from
          funext fun _ => rfl] at hr)
    exact simVerifier_match_bound machine hVA_dec r htrue_out
  refine ⟨2 * (Polynomial.C 8) ^ 2 * (p + Spoly),
    repeatMajority enc ((Polynomial.C 8) ^ 2) (p + Spoly) Wsim,
    computableInPolyTime_repeatMajority hWsim _ _, fun a => ?_⟩
  exact ⟨fun ha => boundedErrorAt_repeatMajority_sq
      (simVerifier_weak_bound ((hL a).1 ha) (hsim_match a)),
    fun ha => boundedErrorAt_repeatMajority_sq
      (simVerifier_weak_bound ((hL a).2 ha) (hsim_match a))⟩

end Cslib.Complexity
