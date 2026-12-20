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
import CslibFrontier.Foundations.Computability.RecursiveInUniversal
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Foundations.Data.PFun

/-!
# A universal oracle code for partial oracles

There is a single oracle code `u` that, relative to every partial oracle `g : ℕ →. ℕ`, evaluates
the code with index `e` at `n`: `eval g u ⟨e, n⟩ = eval g (ofNat Code e) n`
(`Nat.RecursiveIn.Code.exists_universal_partial`). The code does not depend on the oracle. This
is the relativized enumeration theorem for the semantics of `Code.eval`, in which a query at a
point where the oracle is undefined diverges.

The universal code for total oracles, `Code.exists_universal`, searches over stages and reads an
oracle prefix, so it queries points that the simulated computation may never query; relative to a
partial oracle that search can diverge on a convergent computation. The code here queries the
oracle only on demand. It keeps a finite table of the answers obtained so far and runs the
simulated code against the table (`Code.evalAsk`). The run either finishes, or stops at the first
query the table cannot answer; the code then asks the oracle at that point, records the answer,
and runs again.

* *Soundness* (`Code.evalAsk_sound`): against a table that agrees with `g`, a finished run gives a
  value of `eval g c n`, and a request is at a point outside the table.
* *Completeness* (`Code.evalAsk_complete`): if `eval g c n` converges to `x`, there is a bound `N`
  such that against every table agreeing with `g` the run finishes with `x` or requests a point
  `q < N` outside the table at which `g` is defined. So every query of the simulation is a query of
  the real computation, and after at most `N` new answers the run finishes.

A run against a table is itself an oracle computation relative to a total oracle that presents the
table. The code for it is a primitive recursive translation of the simulated code, and the
universal code for total oracles evaluates it.

## Main definitions

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.evalAsk`: the run of a code against an answer table.

## Main results

* `Cslib.ForMathlib.Nat.RecursiveIn.Code.evalAsk_sound`,
  `Cslib.ForMathlib.Nat.RecursiveIn.Code.evalAsk_complete`: runs against tables agreeing with the
  oracle compute `eval`, and request only answers the computation uses.
* `Cslib.ForMathlib.Nat.RecursiveIn.Code.exists_universal_partial`: a universal code for all
  partial oracles.

## Implementation notes

`Cslib.ClockedComp.exists_code_eval` in `RecursiveInClocked.lean` turns a family of oracle
programs with a computable dialogue into one code for all partial oracles, and each compiled
code has a computable dialogue. A universal code would need the dialogue of all compiled codes
to be computable jointly in the code, which that file does not prove; this file instead compiles
runs against tables into codes and uses the universal code for total oracles.

## Relation to the unrelativized enumeration theorem

Kleene's enumeration theorem gives one partial recursive function that evaluates every partial
recursive function from its index and argument [Kleene1943]; it has no oracle. The Lean statement
`∃ u, ∀ g e n, eval g u (Nat.pair e n) = eval g (ofNat Code e) n` extends it in two ways.

* *Semantics.* The evaluated functions are those of oracle codes relative to a partial oracle
  `g`, in the library's sequential oracle-code semantics `Code.eval g`: oracle answers are bound
  with `Part.bind` along the run of the code, `prec` iterates from `0`, `rfind'` tests `0, 1, 2, …`
  and stops at the first zero, and a query at a point where `g` is undefined makes the whole
  computation diverge. A computation converges only if every query on its run is answered, so `u`
  must not query `g` anywhere else; it queries only the points that the simulated run requests.
* *Quantifier order.* The universal code `u` is chosen before the oracle: the same `u` works for
  every partial oracle `g`, every index `e` and every input `n`. Without the oracle, this is
  Kleene's statement: one fixed evaluator for all indices and arguments.

## References

* [S. C. Kleene, *Recursive predicates and quantifiers*][Kleene1943], §10, equation (35), p. 58
  (checked): `φ(x₁, …, xₙ) ≃ Φₙ(e, x₁, …, xₙ)` for every partial recursive `φ` with Gödel number
  `e`, where `Φₙ(z, x₁, …, xₙ) = U(μy Tₙ(z, x₁, …, xₙ, y))` is a fixed partial recursive
  function; so `Φₙ` enumerates the partial recursive functions of `n` variables.
* [Y. N. Moschovakis, *Kleene's amazing second recursion theorem*][Moschovakis2010], p. 190
  (checked): universal partial functions `φⁿ` with `φⁿ(e, x⃗) = {e}(x⃗)`, which, for the
  recursion theorem, Kleene takes from his enumeration theorem.
-/

public section

open Encodable Denumerable
open _root_.Nat.RecursiveIn (Code)
open _root_.Nat.RecursiveIn.Code

namespace Cslib.ForMathlib.Nat.RecursiveIn.Code

/-! ### Runs against an answer table -/

/-- Sequencing of runs against an answer table: a request `inl q` for the answer at `q` is passed
on, and a value `inr v` is fed to `f`. -/
private def askBind (p : Part (ℕ ⊕ ℕ)) (f : ℕ → Part (ℕ ⊕ ℕ)) : Part (ℕ ⊕ ℕ) :=
  p.bind (Sum.elim (fun q => Part.some (.inl q)) f)

private theorem mem_askBind {p : Part (ℕ ⊕ ℕ)} {f : ℕ → Part (ℕ ⊕ ℕ)} {r : ℕ ⊕ ℕ} :
    r ∈ askBind p f ↔ (∃ q, r = .inl q ∧ .inl q ∈ p) ∨ ∃ v, .inr v ∈ p ∧ r ∈ f v := by
  simp only [askBind, Part.mem_bind_iff]
  constructor
  · rintro ⟨s, hs, hr⟩
    cases s with
    | inl q => exact .inl ⟨q, Part.mem_some_iff.1 hr, hs⟩
    | inr v => exact .inr ⟨v, hs, hr⟩
  · rintro (⟨q, rfl, hq⟩ | ⟨v, hv, hr⟩)
    · exact ⟨_, hq, Part.mem_some _⟩
    · exact ⟨_, hv, hr⟩

/-- Evaluation of a code against the answer table `h : ℕ → Option ℕ`, in the order in which
`Code.eval` runs the computation. The run returns `inr v` if it finishes with `v` using only
answers in `h`, and `inl q` at the first query `q` that `h` does not answer. -/
def evalAsk (h : ℕ → Option ℕ) : Code → ℕ → Part (ℕ ⊕ ℕ)
  | zero => fun _ => Part.some (.inr 0)
  | succ => fun n => Part.some (.inr (n + 1))
  | left => fun n => Part.some (.inr n.unpair.1)
  | right => fun n => Part.some (.inr n.unpair.2)
  | oracle => fun n => Part.some ((h n).elim (.inl n) .inr)
  | .pair cf cg => fun n => askBind (evalAsk h cf n) fun a =>
      askBind (evalAsk h cg n) fun b => Part.some (.inr (Nat.pair a b))
  | comp cf cg => fun n => askBind (evalAsk h cg n) (evalAsk h cf)
  | prec cf cg => Nat.unpaired fun a m =>
      m.rec (evalAsk h cf a) fun y ih =>
        askBind ih fun i => evalAsk h cg (Nat.pair a (Nat.pair y i))
  | Code.rfind' cf => Nat.unpaired fun a m =>
      (Nat.rfind fun k => (evalAsk h cf (Nat.pair a (k + m))).map
        (Sum.elim (fun _ => true) fun v => decide (v = 0))).bind fun k =>
      askBind (evalAsk h cf (Nat.pair a (k + m))) fun _ => Part.some (.inr (k + m))

section Sound

variable {h : ℕ → Option ℕ} {g : ℕ →. ℕ}

private theorem mem_eval_pair_iff {cf cg : Code} {n x : ℕ} :
    x ∈ eval g (pair cf cg) n ↔ ∃ a ∈ eval g cf n, ∃ b ∈ eval g cg n, Nat.pair a b = x := by
  simp only [eval, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩

private theorem mem_eval_pair {cf cg : Code} {n a b : ℕ} (ha : a ∈ eval g cf n)
    (hb : b ∈ eval g cg n) : Nat.pair a b ∈ eval g (pair cf cg) n :=
  mem_eval_pair_iff.2 ⟨a, ha, b, hb, rfl⟩

/-- **Soundness of runs against an answer table.** If the table `h` agrees with the oracle `g`
wherever it answers, a finished run against `h` gives a value of the evaluation relative to `g`,
and a request is at a point that `h` does not answer. -/
theorem evalAsk_sound (hh : ∀ q v, h q = some v → v ∈ g q) :
    ∀ (c : Code) {n : ℕ} {r : ℕ ⊕ ℕ}, r ∈ evalAsk h c n →
      Sum.elim (fun q => h q = none) (fun v => v ∈ eval g c n) r
  | zero, n, r, hr => by
    obtain rfl := Part.mem_some_iff.1 hr
    simp [eval, pure, PFun.pure]
  | succ, n, r, hr => by
    obtain rfl := Part.mem_some_iff.1 hr
    simp [eval, PFun.coe_val]
  | left, n, r, hr => by
    obtain rfl := Part.mem_some_iff.1 hr
    simp [eval, PFun.coe_val]
  | right, n, r, hr => by
    obtain rfl := Part.mem_some_iff.1 hr
    simp [eval, PFun.coe_val]
  | oracle, n, r, hr => by
    obtain rfl := Part.mem_some_iff.1 hr
    cases hn : h n with
    | none => simpa using hn
    | some v => simpa [eval] using hh n v hn
  | .pair cf cg, n, r, hr => by
    rcases mem_askBind.1 hr with ⟨q, rfl, hq⟩ | ⟨a, ha, hr⟩
    · exact evalAsk_sound hh cf hq
    rcases mem_askBind.1 hr with ⟨q, rfl, hq⟩ | ⟨b, hb, hr⟩
    · exact evalAsk_sound hh cg hq
    obtain rfl := Part.mem_some_iff.1 hr
    exact mem_eval_pair (evalAsk_sound hh cf ha) (evalAsk_sound hh cg hb)
  | comp cf cg, n, r, hr => by
    rcases mem_askBind.1 hr with ⟨q, rfl, hq⟩ | ⟨y, hy, hr⟩
    · exact evalAsk_sound hh cg hq
    have hf := evalAsk_sound hh cf hr
    cases r with
    | inl q => exact hf
    | inr v => exact Part.mem_bind_iff.2 ⟨y, evalAsk_sound hh cg hy, hf⟩
  | prec cf cg, n, r, hr => by
    simp only [evalAsk, eval, Nat.unpaired] at hr ⊢
    generalize n.unpair.1 = a at hr ⊢
    generalize n.unpair.2 = m at hr ⊢
    induction m generalizing r with
    | zero => exact evalAsk_sound hh cf hr
    | succ m ih =>
      rcases mem_askBind.1 hr with ⟨q, rfl, hq⟩ | ⟨i, hi, hr⟩
      · exact ih _ hq
      have hg := evalAsk_sound hh cg hr
      cases r with
      | inl q => exact hg
      | inr v => exact Part.mem_bind_iff.2 ⟨i, ih _ hi, hg⟩
  | Code.rfind' cf, n, r, hr => by
    simp only [evalAsk, Nat.unpaired] at hr
    obtain ⟨k, hk, hr⟩ := Part.mem_bind_iff.1 hr
    obtain ⟨hk, hlt⟩ := Nat.mem_rfind.1 hk
    rcases mem_askBind.1 hr with ⟨q, rfl, hq⟩ | ⟨v, hv, hr⟩
    · exact evalAsk_sound hh cf hq
    obtain rfl := Part.mem_some_iff.1 hr
    obtain ⟨s, hs, hst⟩ := (Part.mem_map_iff _).1 hk
    obtain rfl := Part.mem_unique hs hv
    have hv0 : v = 0 := by simpa using hst
    subst hv0
    have h0 := evalAsk_sound hh cf hv
    simp only [Sum.elim_inr] at h0 ⊢
    simp only [eval, Nat.unpaired, Part.map_eq_map, Part.mem_map_iff]
    refine ⟨k, Nat.mem_rfind.2 ⟨Part.mem_map_iff _ |>.2 ⟨0, h0, by simp⟩, fun {j} hj => ?_⟩,
      rfl⟩
    obtain ⟨s, hs, hst⟩ := (Part.mem_map_iff _).1 (hlt hj)
    cases s with
    | inl q => simp at hst
    | inr w =>
      have hw : w ≠ 0 := by simpa using hst
      exact (Part.mem_map_iff _).2 ⟨w, evalAsk_sound hh cf hs, by simpa using hw⟩

end Sound

section Complete

variable {g : ℕ →. ℕ}

/-- The outcome of a run against `h` promised by completeness: the true value `x`, or a request
below `N` at a point where `h` has no answer and `g` is defined. -/
private def Reply (g : ℕ →. ℕ) (h : ℕ → Option ℕ) (N x : ℕ) (r : ℕ ⊕ ℕ) : Prop :=
  r = .inr x ∨ ∃ q < N, r = .inl q ∧ h q = none ∧ (g q).Dom

private theorem Reply.mono {h : ℕ → Option ℕ} {N N' x : ℕ} {r : ℕ ⊕ ℕ} (hN : N ≤ N') :
    Reply g h N x r → Reply g h N' x r :=
  Or.imp_right fun ⟨q, hq, hr⟩ => ⟨q, lt_of_lt_of_le hq hN, hr⟩

private theorem reply_askBind {h : ℕ → Option ℕ} {p : Part (ℕ ⊕ ℕ)} {f : ℕ → Part (ℕ ⊕ ℕ)}
    {N M x y : ℕ} (hp : ∃ r ∈ p, Reply g h N x r) (hf : ∃ r ∈ f x, Reply g h M y r) :
    ∃ r ∈ askBind p f, Reply g h (max N M) y r := by
  obtain ⟨r, hr, rfl | ⟨q, hq, rfl, hqh, hqg⟩⟩ := hp
  · obtain ⟨r', hr', R⟩ := hf
    exact ⟨r', mem_askBind.2 (.inr ⟨x, hr, hr'⟩), R.mono (le_max_right _ _)⟩
  · exact ⟨.inl q, mem_askBind.2 (.inl ⟨q, rfl, hr⟩),
      .inr ⟨q, lt_max_of_lt_left hq, rfl, hqh, hqg⟩⟩

private theorem evalAsk_complete_aux : ∀ (c : Code) {n x : ℕ}, x ∈ eval g c n →
    ∃ N, ∀ h : ℕ → Option ℕ, (∀ q v, h q = some v → v ∈ g q) →
      ∃ r ∈ evalAsk h c n, Reply g h N x r
  | zero, n, x, hx => by
    obtain rfl : x = 0 := Part.mem_some_iff.1 hx
    exact ⟨0, fun _ _ => ⟨_, Part.mem_some _, .inl rfl⟩⟩
  | succ, n, x, hx => by
    obtain rfl : x = n + 1 := Part.mem_some_iff.1 hx
    exact ⟨0, fun _ _ => ⟨_, Part.mem_some _, .inl rfl⟩⟩
  | left, n, x, hx => by
    obtain rfl : x = n.unpair.1 := Part.mem_some_iff.1 hx
    exact ⟨0, fun _ _ => ⟨_, Part.mem_some _, .inl rfl⟩⟩
  | right, n, x, hx => by
    obtain rfl : x = n.unpair.2 := Part.mem_some_iff.1 hx
    exact ⟨0, fun _ _ => ⟨_, Part.mem_some _, .inl rfl⟩⟩
  | oracle, n, x, hx => by
    refine ⟨n + 1, fun h hh => ⟨_, Part.mem_some _, ?_⟩⟩
    cases hn : h n with
    | none => exact .inr ⟨n, Nat.lt_succ_self n, rfl, hn, Part.dom_iff_mem.2 ⟨x, hx⟩⟩
    | some v => exact .inl (congrArg Sum.inr (Part.mem_unique (hh n v hn) hx))
  | .pair cf cg, n, x, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_eval_pair_iff.1 hx
    obtain ⟨N₁, H₁⟩ := evalAsk_complete_aux cf ha
    obtain ⟨N₂, H₂⟩ := evalAsk_complete_aux cg hb
    exact ⟨_, fun h hh => reply_askBind (H₁ h hh)
      (reply_askBind (H₂ h hh) ⟨_, Part.mem_some _, .inl rfl⟩ (M := 0))⟩
  | comp cf cg, n, x, hx => by
    obtain ⟨y, hy, hx⟩ := Part.mem_bind_iff.1 hx
    obtain ⟨N₂, H₂⟩ := evalAsk_complete_aux cg hy
    obtain ⟨N₁, H₁⟩ := evalAsk_complete_aux cf hx
    exact ⟨_, fun h hh => reply_askBind (H₂ h hh) (H₁ h hh)⟩
  | prec cf cg, n, x, hx => by
    simp only [evalAsk, eval, Nat.unpaired] at hx ⊢
    generalize n.unpair.1 = a at hx ⊢
    generalize n.unpair.2 = m at hx ⊢
    induction m generalizing x with
    | zero => exact evalAsk_complete_aux cf hx
    | succ m ih =>
      obtain ⟨i, hi, hx⟩ := Part.mem_bind_iff.1 hx
      obtain ⟨N₁, H₁⟩ := ih _ hi
      obtain ⟨N₂, H₂⟩ := evalAsk_complete_aux cg hx
      exact ⟨_, fun h hh => reply_askBind (H₁ h hh) (H₂ h hh)⟩
  | Code.rfind' cf, n, x, hx => by
    simp only [evalAsk, eval, Nat.unpaired, Part.map_eq_map, Part.mem_map_iff] at hx ⊢
    generalize n.unpair.1 = a at hx ⊢
    generalize n.unpair.2 = m at hx ⊢
    obtain ⟨k₀, hk₀, rfl⟩ := hx
    obtain ⟨htrue, hfalse⟩ := Nat.mem_rfind.1 hk₀
    have hv : ∀ j ≤ k₀, ∃ v ∈ eval g cf (Nat.pair a (j + m)), (v = 0 ↔ j = k₀) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · obtain ⟨v, hv, hd⟩ := (Part.mem_map_iff _).1 (hfalse hj)
        exact ⟨v, hv, by simp only [decide_eq_false_iff_not] at hd; omega⟩
      · obtain ⟨v, hv, hd⟩ := (Part.mem_map_iff _).1 htrue
        exact ⟨v, hv, by simpa using hd⟩
    -- Each `j ≤ k₀` has a bound; their finite maximum is a common one.
    have hb : ∀ j ≤ k₀, ∃ N, ∃ v ∈ eval g cf (Nat.pair a (j + m)), (v = 0 ↔ j = k₀) ∧
        ∀ h : ℕ → Option ℕ, (∀ q v, h q = some v → v ∈ g q) →
          ∃ r ∈ evalAsk h cf (Nat.pair a (j + m)), Reply g h N v r := fun j hj => by
      obtain ⟨v, hv, hv0⟩ := hv j hj
      obtain ⟨N, H⟩ := evalAsk_complete_aux cf hv
      exact ⟨N, v, hv, hv0, H⟩
    choose! Nj hNj using hb
    set N := (Finset.range (k₀ + 1)).sup Nj
    have hN : ∀ j ≤ k₀, ∃ v ∈ eval g cf (Nat.pair a (j + m)), (v = 0 ↔ j = k₀) ∧
        ∀ h : ℕ → Option ℕ, (∀ q v, h q = some v → v ∈ g q) →
          ∃ r ∈ evalAsk h cf (Nat.pair a (j + m)), Reply g h N v r := fun j hj => by
      obtain ⟨v, hv, hv0, H⟩ := hNj j hj
      have hle : Nj j ≤ N := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      exact ⟨v, hv, hv0, fun h hh => (H h hh).imp fun _ ⟨hr, R⟩ => ⟨hr, R.mono hle⟩⟩
    refine ⟨N, fun h hh => ?_⟩
    obtain ⟨k₁, hk₁, hk₁', hmin⟩ := Nat.exists_least_le
      (P := fun j => j = k₀ ∨ ∃ q, Sum.inl q ∈ evalAsk h cf (Nat.pair a (j + m)))
      (b := k₀) (.inl rfl)
    obtain ⟨v₁, hv₁, hv₁0, H₁⟩ := hN k₁ hk₁
    obtain ⟨r₁, hr₁, R₁⟩ := H₁ h hh
    have hstop : Sum.elim (fun _ => true) (fun v => decide (v = 0)) r₁ = true := by
      rcases R₁ with rfl | ⟨q, -, rfl, -⟩
      · rcases hk₁' with hk | ⟨q, hq⟩
        · simpa [hv₁0] using hk
        · cases Part.mem_unique hr₁ hq
      · rfl
    have hrf : k₁ ∈ Nat.rfind fun k => (evalAsk h cf (Nat.pair a (k + m))).map
        (Sum.elim (fun _ => true) fun v => decide (v = 0)) := by
      refine Nat.mem_rfind.2 ⟨(Part.mem_map_iff _).2 ⟨r₁, hr₁, hstop⟩, fun {j} hj => ?_⟩
      have hjk : j ≤ k₀ := (Nat.lt_of_lt_of_le hj hk₁).le
      obtain ⟨v, -, hv0, H⟩ := hN j hjk
      obtain ⟨r, hr, R⟩ := H h hh
      rcases R with rfl | ⟨q, -, rfl, -⟩
      · refine (Part.mem_map_iff _).2 ⟨_, hr, ?_⟩
        have : j ≠ k₀ := fun e => hmin j hj (.inl e)
        simpa [hv0] using this
      · exact absurd (.inr ⟨q, hr⟩) (hmin j hj)
    rcases R₁ with rfl | ⟨q, hq, rfl, hqh, hqg⟩
    · have hk : k₁ = k₀ := by
        rcases hk₁' with hk | ⟨q, hq⟩
        · exact hk
        · cases Part.mem_unique hr₁ hq
      refine ⟨.inr (k₀ + m), Part.mem_bind_iff.2 ⟨k₁, hrf, mem_askBind.2 (.inr ⟨v₁, hr₁, ?_⟩)⟩,
        .inl rfl⟩
      rw [hk]
      exact Part.mem_some _
    · exact ⟨.inl q, Part.mem_bind_iff.2 ⟨k₁, hrf, mem_askBind.2 (.inl ⟨q, rfl, hr₁⟩)⟩,
        .inr ⟨q, hq, rfl, hqh, hqg⟩⟩

/-- **Completeness of runs against an answer table.** If a computation relative to `g`
converges to `x`, there is a bound `N` such that against every table `h` agreeing with `g`, the
run either finishes with `x` or requests an answer at a point `q < N` that `h` does not answer and
where `g` is defined. -/
theorem evalAsk_complete {c : Code} {n x : ℕ} (hx : x ∈ eval g c n) :
    ∃ N, ∀ h : ℕ → Option ℕ, (∀ q v, h q = some v → v ∈ g q) →
      ∃ r ∈ evalAsk h c n, r = .inr x ∨ ∃ q < N, r = .inl q ∧ h q = none ∧ (g q).Dom :=
  evalAsk_complete_aux c hx

end Complete

/-! ### Compiling runs against an answer table into codes -/

section Compile

open _root_.Primrec

/-- The fixed code for a primitive recursive function on `ℕ`. -/
private noncomputable def prim (f : ℕ → ℕ) (hf : Primrec f) : Code :=
  primCode (_root_.Primrec.nat_iff.1 hf)

private theorem eval_prim (o : ℕ →. ℕ) {f : ℕ → ℕ} (hf : Primrec f) (n : ℕ) :
    eval o (prim f hf) n = Part.some (f n) :=
  eval_primCode _ o n

private theorem primrec_u1 : Primrec fun n : ℕ => n.unpair.1 := fst.comp _root_.Primrec.unpair
private theorem primrec_u2 : Primrec fun n : ℕ => n.unpair.2 := snd.comp _root_.Primrec.unpair
private theorem primrec_pair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun n => Nat.pair (f n) (g n) :=
  Primrec₂.natPair.comp hf hg

private noncomputable def cId : Code := prim id _root_.Primrec.id
private noncomputable def cZero : Code := prim (fun _ => 1) (const 1)
private noncomputable def cSucc : Code :=
  prim (fun n => 2 * (n + 1) + 1) (nat_double_succ.comp _root_.Primrec.succ)
private noncomputable def cLeft : Code :=
  prim (fun n => 2 * n.unpair.1 + 1) (nat_double_succ.comp primrec_u1)
private noncomputable def cRight : Code :=
  prim (fun n => 2 * n.unpair.2 + 1) (nat_double_succ.comp primrec_u2)
/-- On `⟨q, encode a⟩` for an answer `a : Option ℕ`, the encoded outcome of a query at `q`. -/
private noncomputable def cOracle : Code :=
  prim (fun p => Nat.casesOn (motive := fun _ => ℕ) p.unpair.2 (2 * p.unpair.1)
      fun v => 2 * v + 1)
    (nat_casesOn primrec_u2 (nat_double.comp primrec_u1) (nat_double_succ.comp snd).to₂)
private noncomputable def cPair : Code :=
  prim (fun z => 2 * Nat.pair z.unpair.1.unpair.2 z.unpair.2 + 1)
    (nat_double_succ.comp (primrec_pair (primrec_u2.comp primrec_u1) primrec_u2))
private noncomputable def cKlFlag : Code :=
  prim (fun z => Nat.pair z (z.unpair.2 % 2))
    (primrec_pair _root_.Primrec.id (nat_mod.comp primrec_u2 (const 2)))
private noncomputable def cKlArg : Code :=
  prim (fun w => Nat.pair w.unpair.1.unpair.1 (w.unpair.1.unpair.2 / 2))
    (primrec_pair (primrec_u1.comp primrec_u1)
      (nat_div.comp (primrec_u2.comp primrec_u1) (const 2)))
private noncomputable def cPrecIn : Code :=
  prim (fun w => Nat.pair (Nat.pair w.unpair.1 w.unpair.2.unpair.1) w.unpair.2.unpair.2)
    (primrec_pair (primrec_pair primrec_u1 (primrec_u1.comp primrec_u2))
      (primrec_u2.comp primrec_u2))
private noncomputable def cPrecOut : Code :=
  prim (fun z => Nat.pair z.unpair.1.unpair.1 (Nat.pair z.unpair.1.unpair.2 z.unpair.2))
    (primrec_pair (primrec_u1.comp primrec_u1) (primrec_pair (primrec_u2.comp primrec_u1)
      primrec_u2))
/-- `0` on an encoded request or on the encoded value `0`, and `1` on other encoded values. -/
private noncomputable def cTest : Code :=
  prim (fun r => r % 2 * min 1 (r / 2))
    (nat_mul.comp (nat_mod.comp _root_.Primrec.id (const 2))
      (nat_min.comp (const 1) (nat_div.comp _root_.Primrec.id (const 2))))
private noncomputable def cRfArg : Code :=
  prim (fun z => Nat.pair z.unpair.1.unpair.1 z.unpair.2)
    (primrec_pair (primrec_u1.comp primrec_u1) primrec_u2)
private noncomputable def cRfOut : Code :=
  prim (fun w => 2 * w.unpair.1.unpair.2 + 1)
    (nat_double_succ.comp (primrec_u2.comp primrec_u1))

/-- On `⟨c, encode s⟩`, pass on a request `s = inl q`, and run `F` on `⟨c, v⟩` for a value
`s = inr v`. `F` runs only on values. -/
private noncomputable def kl (F : Code) : Code :=
  comp (prec right (comp F cKlArg)) cKlFlag

private theorem eval_comp' (o : ℕ →. ℕ) (cf cg : Code) (n : ℕ) :
    eval o (comp cf cg) n = (eval o cg n).bind fun y => eval o cf y := rfl

private theorem eval_left' (o : ℕ →. ℕ) (n : ℕ) : eval o left n = Part.some n.unpair.1 := rfl

private theorem eval_right' (o : ℕ →. ℕ) (n : ℕ) : eval o right n = Part.some n.unpair.2 := rfl

private theorem eval_oracle' (o : ℕ →. ℕ) (n : ℕ) : eval o oracle n = o n := rfl

private theorem eval_prec_pair (o : ℕ →. ℕ) (cf cg : Code) (a m : ℕ) :
    eval o (prec cf cg) (Nat.pair a m) = m.rec (motive := fun _ => Part ℕ) (eval o cf a) fun y ih =>
      ih.bind fun i => eval o cg (Nat.pair a (Nat.pair y i)) := by
  simp [eval, Nat.unpaired, Part.bind_eq_bind]

private theorem eval_rfind'' (o : ℕ →. ℕ) (cf : Code) (n : ℕ) :
    eval o (Code.rfind' cf) n = (Nat.rfind fun k =>
      (fun m => decide (m = 0)) <$> eval o cf (Nat.pair n.unpair.1 (k + n.unpair.2))).map
        (· + n.unpair.2) := rfl

private theorem eval_kl_inl (o : ℕ →. ℕ) (F : Code) (c q : ℕ) :
    eval o (kl F) (Nat.pair c (2 * q)) = Part.some (2 * q) := by
  simp [kl, cKlFlag, eval_comp', eval_prim, eval_prec_pair, eval_right', Nat.mul_mod_right]

private theorem eval_kl_inr (o : ℕ →. ℕ) (F : Code) (c v : ℕ) :
    eval o (kl F) (Nat.pair c (2 * v + 1)) = eval o F (Nat.pair c v) := by
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  have h3 : (2 * v + 1) / 2 = v := by omega
  simp [kl, cKlFlag, cKlArg, eval_comp', eval_prim, eval_prec_pair, eval_right', h2, h3]

/-- Run `A`, then pass on a request, or run `F` on `⟨n, v⟩` for a value `v`. -/
private noncomputable def klAfter (F A : Code) : Code := comp (kl F) (pair cId A)

private theorem eval_pair_cId (o : ℕ →. ℕ) (A : Code) (n : ℕ) :
    eval o (pair cId A) n = (eval o A n).map (Nat.pair n) := by
  simp [eval, cId, eval_prim, Seq.seq]

private theorem eval_klAfter {o : ℕ →. ℕ} {F A : Code} {n : ℕ} {p : Part (ℕ ⊕ ℕ)}
    {f : ℕ → Part (ℕ ⊕ ℕ)} (hA : eval o A n = p.map encode)
    (hF : ∀ v, eval o F (Nat.pair n v) = (f v).map encode) :
    eval o (klAfter F A) n = (askBind p f).map encode := by
  rw [klAfter, eval_comp', eval_pair_cId, hA, Part.map_map, Part.bind_map, askBind,
    Part.map_bind]
  refine congrArg p.bind (funext fun s => ?_)
  cases s <;> simp [eval_kl_inl, eval_kl_inr, hF]

/-- The code that runs a code against an answer table supplied as its oracle. -/
private noncomputable def toAsk : Code → Code
  | .zero => cZero
  | .succ => cSucc
  | .left => cLeft
  | .right => cRight
  | .oracle => comp cOracle (pair cId oracle)
  | .pair cf cg => klAfter (klAfter cPair (comp (toAsk cg) left)) (toAsk cf)
  | .comp cf cg => klAfter (comp (toAsk cf) right) (toAsk cg)
  | .prec cf cg => prec (toAsk cf) (comp (kl (comp (toAsk cg) cPrecOut)) cPrecIn)
  | .rfind' cf => comp (klAfter cRfOut (comp (toAsk cf) cRfArg))
      (pair cId (Code.rfind' (comp cTest (toAsk cf))))

/-- The oracle presenting the answer table `h`: `0` where `h` has no answer, `v + 1` where it
answers `v`. -/
private abbrev tableOracle (h : ℕ → Option ℕ) : ℕ →. ℕ := ((fun q => encode (h q) : ℕ → ℕ) : ℕ →. ℕ)

private theorem eval_toAsk (h : ℕ → Option ℕ) :
    ∀ (c : Code) (n : ℕ), eval (tableOracle h) (toAsk c) n = (evalAsk h c n).map encode
  | .zero, n => by simp [toAsk, cZero, evalAsk, eval_prim]
  | .succ, n => by simp [toAsk, cSucc, evalAsk, eval_prim]
  | .left, n => by simp [toAsk, cLeft, evalAsk, eval_prim]
  | .right, n => by simp [toAsk, cRight, evalAsk, eval_prim]
  | .oracle, n => by
    rw [toAsk, eval_comp', eval_pair_cId, eval_oracle']
    cases hn : h n <;> simp [cOracle, evalAsk, eval_prim, PFun.coe_val, hn]
  | .pair cf cg, n => by
    refine eval_klAfter (eval_toAsk h cf n) fun a => eval_klAfter ?_ fun b => ?_
    · simp [eval_comp', eval_left', eval_toAsk h cg n]
    · simp [cPair, eval_prim]
  | .comp cf cg, n => by
    refine eval_klAfter (eval_toAsk h cg n) fun y => ?_
    simp [eval_comp', eval_right', eval_toAsk h cf y]
  | .prec cf cg, n => by
    simp only [toAsk, eval, evalAsk, Nat.unpaired]
    generalize n.unpair.1 = a
    generalize n.unpair.2 = m
    induction m with
    | zero => exact eval_toAsk h cf a
    | succ m ih =>
      simp only [Part.bind_pfun, Part.bind_eq_bind] at ih ⊢
      rw [ih, Part.bind_map, askBind, Part.map_bind]
      congr 1
      funext s
      cases s <;> simp [cPrecIn, cPrecOut, eval_comp', eval_prim, eval_kl_inl, eval_kl_inr,
        eval_toAsk h cg]
  | Code.rfind' cf, n => by
    have hT : ∀ x, (fun m => decide (m = 0)) <$> eval (tableOracle h) (comp cTest (toAsk cf)) x =
        (evalAsk h cf x).map (Sum.elim (fun _ => true) fun v => decide (v = 0)) := by
      intro x
      simp only [eval_comp', eval_toAsk h cf x, cTest, eval_prim, Part.map_eq_map,
        Part.bind_some_eq_map, Part.map_map]
      congr 1
      funext s
      cases s with
      | inl q => simp
      | inr v => simp; omega
    rw [toAsk, eval_comp', eval_pair_cId, eval_rfind'']
    simp only [hT, Part.map_map, Part.bind_map, evalAsk, Nat.unpaired, Part.map_bind]
    refine congrArg (Part.bind _) (funext fun k => ?_)
    exact eval_klAfter (by simp [eval_comp', cRfArg, eval_prim, eval_toAsk h cf])
      fun v => by simp [cRfOut, eval_prim]

end Compile

/-! ### Asking the oracle on demand -/

section Iterate

variable {g : ℕ →. ℕ}

/-- The answers recorded in a table of entries `⟨q, v⟩`; the first entry at `q` wins. -/
private def lookup (T : List ℕ) (q : ℕ) : Option ℕ :=
  T.foldr (fun p acc => if p.unpair.1 = q then some p.unpair.2 else acc) none

private theorem lookup_sound {T : List ℕ} (hT : ∀ p ∈ T, p.unpair.2 ∈ g p.unpair.1) :
    ∀ q v, lookup T q = some v → v ∈ g q := by
  induction T with
  | nil => simp [lookup]
  | cons p T ih =>
    intro q v hv
    simp only [lookup, List.foldr_cons] at hv
    split_ifs at hv with hp
    · cases hv; exact hp ▸ hT p (by simp)
    · exact ih (fun p hp => hT p (by simp [hp])) q v hv

private theorem lookup_eq_none {T : List ℕ} {q : ℕ} (h : lookup T q = none) :
    q ∉ T.map fun p => p.unpair.1 := by
  induction T with
  | nil => simp
  | cons p T ih =>
    simp only [lookup, List.foldr_cons] at h
    split_ifs at h with hp
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun e => hp e.symm, ih h⟩

/-- One round: run against the table `T` and, on a request at `q`, ask the oracle and record its
answer. -/
private def stepT (g : ℕ →. ℕ) (c : Code) (n : ℕ) (T : List ℕ) : Part (List ℕ) :=
  (evalAsk (lookup T) c n).bind
    (Sum.elim (fun q => (g q).map fun v => Nat.pair q v :: T) fun _ => Part.some T)

/-- The table after `t` rounds. -/
private def iterT (g : ℕ →. ℕ) (c : Code) (n : ℕ) : ℕ → Part (List ℕ)
  | 0 => Part.some []
  | t + 1 => (iterT g c n t).bind (stepT g c n)

/-- Run rounds until the run against the table finishes, and return its value. -/
private def univ (g : ℕ →. ℕ) (c : Code) (n : ℕ) : Part ℕ :=
  (Nat.rfind fun t => (iterT g c n t).bind fun T => (evalAsk (lookup T) c n).map Sum.isRight).bind
    fun t => (iterT g c n t).bind fun T => (evalAsk (lookup T) c n).map (Sum.elim id id)

private theorem iterT_sound {c : Code} {n : ℕ} :
    ∀ {t T}, T ∈ iterT g c n t → ∀ p ∈ T, p.unpair.2 ∈ g p.unpair.1
  | 0, T, hT => by simp [Part.mem_some_iff.1 hT]
  | t + 1, T, hT => by
    obtain ⟨T₀, h₀, hT⟩ := Part.mem_bind_iff.1 hT
    obtain ⟨s, -, hT⟩ := Part.mem_bind_iff.1 hT
    cases s with
    | inl q =>
      obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff _).1 hT
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simpa using hv
      · exact iterT_sound h₀ p hp
    | inr v => exact Part.mem_some_iff.1 hT ▸ iterT_sound h₀

private theorem univ_sound {c : Code} {n x : ℕ} (hx : x ∈ univ g c n) : x ∈ eval g c n := by
  obtain ⟨t, ht, hx⟩ := Part.mem_bind_iff.1 hx
  obtain ⟨T, hT, hx⟩ := Part.mem_bind_iff.1 hx
  obtain ⟨s, hs, rfl⟩ := (Part.mem_map_iff _).1 hx
  obtain ⟨T', hT', hr⟩ := Part.mem_bind_iff.1 (Nat.rfind_spec ht)
  obtain rfl := Part.mem_unique hT hT'
  obtain ⟨s', hs', hr⟩ := (Part.mem_map_iff _).1 hr
  obtain rfl := Part.mem_unique hs hs'
  cases s with
  | inl q => simp at hr
  | inr v => exact evalAsk_sound (lookup_sound (iterT_sound hT)) c hs

private theorem univ_dom {c : Code} {n x : ℕ} (hx : x ∈ eval g c n) : (univ g c n).Dom := by
  obtain ⟨N, hN⟩ := evalAsk_complete hx
  -- Every round is defined; its table is consistent, with distinct keys below `N`, and it has
  -- grown at every round so far unless the run against it already finishes.
  have inv : ∀ t, ∃ T ∈ iterT g c n t, (∀ p ∈ T, p.unpair.2 ∈ g p.unpair.1) ∧
      (T.map fun p => p.unpair.1).Nodup ∧ (∀ k ∈ T.map fun p => p.unpair.1, k < N) ∧
      (T.length = t ∨ ∃ v, Sum.inr v ∈ evalAsk (lookup T) c n) := by
    intro t
    induction t with
    | zero => exact ⟨[], Part.mem_some _, by simp, by simp, by simp, .inl rfl⟩
    | succ t ih =>
      obtain ⟨T, hT, hc, hnd, hlt, hlen⟩ := ih
      obtain ⟨r, hr, rfl | ⟨q, hq, rfl, hqn, hqd⟩⟩ := hN (lookup T) (lookup_sound hc)
      · exact ⟨T, Part.mem_bind_iff.2 ⟨T, hT, Part.mem_bind_iff.2 ⟨_, hr, Part.mem_some _⟩⟩,
          hc, hnd, hlt, .inr ⟨x, hr⟩⟩
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hqd
        refine ⟨Nat.pair q v :: T, Part.mem_bind_iff.2 ⟨T, hT, Part.mem_bind_iff.2 ⟨_, hr,
          (Part.mem_map_iff _).2 ⟨v, hv, rfl⟩⟩⟩, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · simpa using hv
          · exact hc p hp
        · exact List.nodup_cons.2 ⟨by simpa using lookup_eq_none hqn, hnd⟩
        · intro k hk
          simp only [List.map_cons, Nat.unpair_pair, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact hq
          · exact hlt k hk
        · rcases hlen with hlen | ⟨w, hw⟩
          · exact .inl (by simp [hlen])
          · cases Part.mem_unique hr hw
  have hdom : ∀ t, ((iterT g c n t).bind fun T => (evalAsk (lookup T) c n).map Sum.isRight).Dom ∧
      ((iterT g c n t).bind fun T => (evalAsk (lookup T) c n).map (Sum.elim id id)).Dom := by
    intro t
    obtain ⟨T, hT, hc, -⟩ := inv t
    obtain ⟨r, hr, -⟩ := hN (lookup T) (lookup_sound hc)
    exact ⟨Part.dom_iff_mem.2 ⟨_, Part.mem_bind_iff.2 ⟨T, hT, Part.mem_map _ hr⟩⟩,
      Part.dom_iff_mem.2 ⟨_, Part.mem_bind_iff.2 ⟨T, hT, Part.mem_map _ hr⟩⟩⟩
  obtain ⟨T, hT, -, hnd, hlt, hlen⟩ := inv (N + 1)
  have hfin : ∃ v, Sum.inr v ∈ evalAsk (lookup T) c n := by
    rcases hlen with hlen | hfin
    · have := (hnd.subperm fun k hk => List.mem_range.2 (hlt k hk)).length_le.trans_eq
        List.length_range
      simp only [List.length_map, hlen] at this
      omega
    · exact hfin
  obtain ⟨v, hv⟩ := hfin
  have hrf : (Nat.rfind fun t => (iterT g c n t).bind fun T =>
      (evalAsk (lookup T) c n).map Sum.isRight).Dom :=
    Nat.rfind_dom.2 ⟨N + 1, Part.mem_bind_iff.2 ⟨T, hT, (Part.mem_map_iff _).2 ⟨_, hv, rfl⟩⟩,
      fun {m} _ => (hdom m).1⟩
  exact ⟨hrf, (hdom _).2⟩

/-- Running rounds that ask the oracle only for the answers the run requests computes the
evaluation relative to every partial oracle. -/
private theorem univ_eq (g : ℕ →. ℕ) (c : Code) (n : ℕ) : univ g c n = eval g c n := by
  refine Part.ext fun x => ⟨univ_sound, fun hx => ?_⟩
  have hd := univ_dom hx
  have hy := univ_sound (Part.get_mem hd)
  exact Part.mem_unique hy hx ▸ Part.get_mem hd

end Iterate

/-! ### The universal code -/

section Universal

open _root_.Primrec

private theorem primrec_kl : _root_.Primrec kl :=
  primrec₂_comp.comp (primrec₂_prec.comp (const right)
    (primrec₂_comp.comp _root_.Primrec.id (const cKlArg))) (const cKlFlag)

private theorem primrec₂_klAfter : Primrec₂ klAfter :=
  primrec₂_comp.comp (primrec_kl.comp fst) (primrec₂_pair.comp (const cId) snd)

private theorem primrec_toAsk : _root_.Primrec toAsk := by
  have hF : _root_.Primrec fun x : Code × Code × Code × Code × Code => x.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have hG : _root_.Primrec fun x : Code × Code × Code × Code × Code => x.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have hH : _root_.Primrec fun x : Code × Code × Code => x.2.2 := snd.comp snd
  refine (primrec_recOn (c := id) _root_.Primrec.id (const cZero) (const cSucc) (const cLeft)
    (const cRight) (const (comp cOracle (pair cId oracle)))
    (pr := fun _ _ _ hf hg => klAfter (klAfter cPair (comp hg left)) hf)
    (primrec₂_klAfter.comp (primrec₂_klAfter.comp (const cPair)
      (primrec₂_comp.comp hG (const left))) hF)
    (co := fun _ _ _ hf hg => klAfter (comp hf right) hg)
    (primrec₂_klAfter.comp (primrec₂_comp.comp hF (const right)) hG)
    (pc := fun _ _ _ hf hg => prec hf (comp (kl (comp hg cPrecOut)) cPrecIn))
    (primrec₂_prec.comp hF (primrec₂_comp.comp
      (primrec_kl.comp (primrec₂_comp.comp hG (const cPrecOut))) (const cPrecIn)))
    (rf := fun _ _ hf => comp (klAfter cRfOut (comp hf cRfArg))
      (pair cId (Code.rfind' (comp cTest hf))))
    (primrec₂_comp.comp (primrec₂_klAfter.comp (const cRfOut)
      (primrec₂_comp.comp hH (const cRfArg)))
      (primrec₂_pair.comp (const cId)
        (primrec_rfind'.comp (primrec₂_comp.comp (const cTest) hH))))).of_eq fun c => ?_
  induction c <;> simp_all [toAsk]

private theorem primrec_lookup : Primrec₂ lookup := by
  have h : _root_.Primrec fun x : (List ℕ × ℕ) × ℕ × Option ℕ =>
      if x.2.1.unpair.1 = x.1.2 then some x.2.1.unpair.2 else x.2.2 :=
    _root_.Primrec.ite (_root_.Primrec.eq.comp (primrec_u1.comp (fst.comp snd)) (snd.comp fst))
      (option_some.comp (primrec_u2.comp (fst.comp snd))) (snd.comp snd)
  exact Primrec₂.mk ((list_foldr fst (const none) h.to₂).of_eq fun _ => rfl)

/-- The code computing the table oracle of an encoded table, on `⟨encode T, q⟩`. -/
private noncomputable def cTable : Code :=
  prim (fun p => encode (lookup (ofNat (List ℕ) p.unpair.1) p.unpair.2))
    (_root_.Primrec.encode.comp (primrec_lookup.comp
      ((_root_.Primrec.ofNat (List ℕ)).comp primrec_u1) primrec_u2))

/-- A code for the table oracle of `T`, relative to every oracle. -/
private noncomputable def tableCode (T : List ℕ) : Code := curry cTable (encode T)

private theorem primrec_tableCode : _root_.Primrec tableCode :=
  primrec₂_curry.comp (const cTable) _root_.Primrec.encode

private theorem eval_tableCode (o : ℕ →. ℕ) (T : List ℕ) :
    eval o (tableCode T) = tableOracle (lookup T) :=
  funext fun q => by simp [tableCode, cTable, eval_prim, PFun.coe_val]

private theorem eval_zero_eq (o : ℕ →. ℕ) : eval o zero = ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) :=
  funext fun _ => rfl

/-- The universal code for total oracles, run relative to the constant oracle `0`. -/
private noncomputable def cU0 : Code := subst (Classical.choose exists_universal) zero

private theorem eval_cU0 (o : ℕ →. ℕ) (e n : ℕ) :
    eval o cU0 (Nat.pair e n) = eval ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) (ofNat Code e) n := by
  rw [cU0, eval_subst, eval_zero_eq]
  exact Classical.choose_spec exists_universal _ e n

/-- The state `⟨⟨e, n⟩, encode T⟩` of the simulation of code `e` on input `n` with table `T`. -/
private abbrev st (e n : ℕ) (T : List ℕ) : ℕ := Nat.pair (Nat.pair e n) (encode T)

private noncomputable def idx (z : ℕ) : ℕ :=
  Nat.pair (encode (subst (toAsk (ofNat Code z.unpair.1.unpair.1))
    (tableCode (ofNat (List ℕ) z.unpair.2)))) z.unpair.1.unpair.2

private theorem primrec_idx : _root_.Primrec idx :=
  primrec_pair (_root_.Primrec.encode.comp (primrec₂_subst.comp
    (primrec_toAsk.comp ((_root_.Primrec.ofNat Code).comp (primrec_u1.comp primrec_u1)))
    (primrec_tableCode.comp ((_root_.Primrec.ofNat (List ℕ)).comp primrec_u2))))
    (primrec_u2.comp primrec_u1)

/-- One run of the simulated code against the table in the state. -/
private noncomputable def cRound : Code := comp cU0 (prim idx primrec_idx)

private theorem eval_round (o : ℕ →. ℕ) (e n : ℕ) (T : List ℕ) :
    eval o cRound (st e n T) = (evalAsk (lookup T) (ofNat Code e) n).map encode := by
  rw [cRound, eval_comp', eval_prim, Part.bind_some, idx]
  simp only [Nat.unpair_pair, ofNat_encode, eval_cU0, eval_subst, eval_tableCode, eval_toAsk]

private noncomputable def cFlag : Code :=
  prim (fun w => Nat.pair w ((w.unpair.2 + 1) % 2))
    (primrec_pair _root_.Primrec.id (nat_mod.comp (_root_.Primrec.succ.comp primrec_u2) (const 2)))
private noncomputable def cHalf : Code :=
  prim (fun w => w.unpair.2 / 2) (nat_div.comp primrec_u2 (const 2))
/-- On `⟨⟨⟨⟨e, n⟩, encode T⟩, 2q⟩, v⟩`, the state with the answer `v` at `q` recorded. -/
private noncomputable def cPush : Code :=
  prim (fun p => Nat.pair p.unpair.1.unpair.1.unpair.1
      (encode (Nat.pair (p.unpair.1.unpair.2 / 2) p.unpair.2 ::
        ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2)))
    (primrec_pair (primrec_u1.comp (primrec_u1.comp primrec_u1))
      (_root_.Primrec.encode.comp (list_cons.comp
        (primrec_pair (nat_div.comp (primrec_u2.comp primrec_u1) (const 2)) primrec_u2)
        ((_root_.Primrec.ofNat (List ℕ)).comp (primrec_u2.comp (primrec_u1.comp primrec_u1))))))

/-- One round of the simulation: run against the table, and on a request ask the oracle and
record its answer. The oracle is queried only on a request. -/
private noncomputable def cStep : Code :=
  comp (prec left (comp (comp cPush (pair cId (comp oracle cHalf))) left))
    (comp cFlag (pair cId cRound))

private theorem eval_step (g : ℕ →. ℕ) (e n : ℕ) (T : List ℕ) :
    eval g cStep (st e n T) = (stepT g (ofNat Code e) n T).map (st e n) := by
  rw [cStep, eval_comp', eval_comp', eval_pair_cId, eval_round, stepT, Part.map_bind,
    Part.map_map, Part.bind_map, Part.bind_assoc]
  refine congrArg (Part.bind _) (funext fun s => ?_)
  cases s with
  | inl q =>
    have h1 : (2 * q + 1) % 2 = 1 := by omega
    have h2 : 2 * q / 2 = q := by omega
    simp [cFlag, cHalf, cPush, eval_left', eval_prim, eval_prec_pair, eval_comp', eval_oracle',
      eval_pair_cId, h1, h2, Part.bind_some_eq_map, Part.map_map, Function.comp_def,
      Encodable.encode_list_cons]
    rfl
  | inr v =>
    have h1 : (2 * v + 1 + 1) % 2 = 0 := by omega
    simp [cFlag, eval_left', eval_prim, eval_prec_pair, eval_comp', h1]

private noncomputable def cInit : Code :=
  prim (fun a => Nat.pair a 0) (primrec_pair _root_.Primrec.id (const 0))
private noncomputable def cIterArg : Code :=
  prim (fun w => w.unpair.2.unpair.2) (primrec_u2.comp primrec_u2)

/-- The state after `t` rounds, on `⟨⟨e, n⟩, t⟩`. -/
private noncomputable def cIter : Code := prec cInit (comp cStep cIterArg)

private theorem eval_iter (g : ℕ →. ℕ) (e n t : ℕ) :
    eval g cIter (Nat.pair (Nat.pair e n) t) = (iterT g (ofNat Code e) n t).map (st e n) := by
  rw [cIter, eval_prec_pair]
  induction t with
  | zero => simp [cInit, eval_prim, iterT]
  | succ t ih =>
    refine (congrArg (fun x => Part.bind x fun i =>
      eval g (comp cStep cIterArg) (Nat.pair (Nat.pair e n) (Nat.pair t i))) ih).trans ?_
    rw [iterT, Part.map_bind, Part.bind_map]
    refine congrArg (Part.bind _) (funext fun T => ?_)
    simp [cIterArg, eval_comp', eval_prim, eval_step]

private theorem eval_after (g : ℕ →. ℕ) {f : ℕ → ℕ} (hf : _root_.Primrec f) (e n t : ℕ) :
    eval g (comp (prim f hf) (comp cRound cIter)) (Nat.pair (Nat.pair e n) t) =
      (iterT g (ofNat Code e) n t).bind fun T =>
        (evalAsk (lookup T) (ofNat Code e) n).map fun s => f (encode s) := by
  rw [eval_comp', eval_comp', eval_iter, Part.bind_map, Part.bind_assoc]
  refine congrArg (Part.bind _) (funext fun T => ?_)
  simp [eval_round, eval_prim, Part.bind_some_eq_map, Part.map_map, Function.comp_def]

/-- The universal code for partial oracles. -/
private noncomputable def cUniv : Code :=
  comp (comp (prim (· / 2) (nat_div.comp _root_.Primrec.id (const 2))) (comp cRound cIter))
    (pair cId (Code.rfind (comp (prim (fun r => (r + 1) % 2)
      (nat_mod.comp _root_.Primrec.succ (const 2))) (comp cRound cIter))))

private theorem eval_cUniv (g : ℕ →. ℕ) (e n : ℕ) :
    eval g cUniv (Nat.pair e n) = univ g (ofNat Code e) n := by
  rw [cUniv, eval_comp', eval_pair_cId, eval_rfind, Part.bind_map, univ]
  simp only [eval_after, Part.map_eq_map, Part.map_bind, Part.map_map]
  congr 1
  · congr 1
    funext t
    refine congrArg (Part.bind _) (funext fun T => ?_)
    congr 1
    funext s
    cases s with
    | inl => simp
    | inr =>
      simp only [Function.comp_apply, encode_inr, encode_nat, Sum.isRight_inr]
      exact decide_eq_true (by omega)
  · funext t
    refine congrArg (Part.bind _) (funext fun T => ?_)
    congr 1
    funext s
    cases s with
    | inl => simp
    | inr => simp; omega

/-- **A universal oracle code for partial oracles.** One code `u` evaluates, relative to every
partial oracle `g`, the code with index `e` at `n` when given `Nat.pair e n`. The code does not
depend on the oracle. Relativized form of Kleene's enumeration theorem [Kleene1943]. -/
theorem exists_universal_partial :
    ∃ u : Code, ∀ (g : ℕ →. ℕ) (e n : ℕ), eval g u (Nat.pair e n) = eval g (ofNat Code e) n :=
  ⟨cUniv, fun g e n => (eval_cUniv g e n).trans (univ_eq g _ n)⟩

end Universal

end Cslib.ForMathlib.Nat.RecursiveIn.Code
