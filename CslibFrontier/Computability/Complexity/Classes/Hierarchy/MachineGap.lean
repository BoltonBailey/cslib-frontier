/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BoundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.TotalComputability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.Primrec
import CslibFrontier.Tactic.PolyTime

/-!
# Borodin's gap theorem on canonical multi-tape Turing machines

This module formalizes Borodin's (1972) gap theorem [Borodin1972] directly on the library's
canonical deterministic multi-tape Turing machine classes `Cslib.Complexity.DTIME encBits` and
`Cslib.Complexity.DSPACE encBits`, and deduces that the constructibility hypotheses
(`TimeConstructible`, `SpaceConstructible`) in
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time` and
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space` cannot be replaced by mere
computability (even for strictly increasing, arbitrarily fast-growing total computable bounds).

Whereas `CslibFrontier.Computability.BlumComplexity.Gap` establishes Borodin's theorem for abstract
Blum complexity measures over `Nat.Partrec.Code` with the pointwise almost-everywhere class `C_t`,
the machine classes `DTIME encBits t` and `DSPACE encBits s` absorb arbitrary affine factors
`c₁ * t n + c₂` and quantify worst-case over all `2 ^ n` binary inputs of length `n` (see also
[AroraBarak09], [Sipser2013]). To bridge this gap directly on `MultiTapeTM`:

1. **Internal `MultiTapeTM` `IsComputable` loop and search combinators:** combining
   `ComputableInOWithOutput.ite` and `Internal.TotalComputability.normalizedMachine` with
   `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile` provides
   arbitrary-output conditionals, trajectory-terminating unbounded iteration, unbounded
   minimalization (`Nat.find`), and Mathlib `Computable` export via `Primrec.list_foldr_nat_bit`.
2. **Time gap (`exists_dtime_gap₂`, `exists_dtime_gap`):** for every computable stretch
   `g : ℕ → ℕ → ℕ` (`k ≤ g n k`) and computable lower bound `a : ℕ → ℕ`, we inflate `g` to
   `G n k = (n + 1) * g n k + (n + 1)` so every affine constant `(c₁, c₂)` is absorbed once
   `n ≥ max c₁ c₂`. At each input length `n`, pigeonhole over the finite set of pairs `(db, w)`
   with `db.length ≤ n` and `w.length = n` finds a threshold `t n` such that no described machine
   of description length `≤ n` halts on any input of length `n` strictly inside `(t n, G n (t n)]`.
   Testing halting within a step bound uses `Universal.universal`, yielding
   `IsComputable t encNat encNat`, `StrictMono t`, `a ≤ t`, and
   `DTIME encBits (fun n => g n (t n)) = DTIME encBits t`.
3. **Space gap (`exists_dspace_gap₂`, `exists_dspace_gap`):** for exact visited work-tape space,
   configuration-count clocking (`Universal.exists_simSpace_le_and_universal_eq_true_iff`) equates
   "machine `d` halts on `w` using at most `S` visited work-tape cells" with the decidable test
   `(spaceBoundedUniversal (d, w.map eBit, 2 ^ (spaceCfgBound d w S + 1), S)).2 = true`, which is
   native `MultiTapeTM`-computable via `computableInPolySpace_spaceBoundedUniversal`. Applying the
   same pigeonhole construction yields `IsComputable s encNat encNat`, `StrictMono s`, `a ≤ s`, and
   `DSPACE encBits (fun n => g n (s n)) = DSPACE encBits s`.
4. **Constructibility necessity:** combining the exponential gap theorems with
   `DTIME_ssubset_DTIME`, `DTIME_ssubset_DTIME_of_clock`, and `DSPACE_ssubset_DSPACE` proves that
   above every computable `a` there exist strictly increasing computable bounds `t` and `s` with
   `DTIME encBits (2 ^ · ∘ t) = DTIME encBits t` and `DSPACE encBits (2 ^ · ∘ s) = DSPACE encBits s`
   such that `¬ TimeConstructible t`, `¬ SpaceConstructible s`, `¬ SpaceConstructible (2 ^ · ∘ s)`,
   and no constructible bound lies inside the gap.

## Main results

* `Cslib.Complexity.exists_dtime_gap₂`: two-argument Borodin gap theorem on `DTIME encBits`.
* `Cslib.Complexity.exists_dtime_gap`: one-argument Borodin gap theorem on `DTIME encBits`.
* `Cslib.Complexity.exists_dspace_gap₂`: two-argument Borodin gap theorem on `DSPACE encBits`.
* `Cslib.Complexity.exists_dspace_gap`: one-argument Borodin gap theorem on `DSPACE encBits`.
* `Cslib.Complexity.exists_computable_dtime_exp_gap_not_timeConstructible`: above every computable
  bound lies a strictly increasing computable bound with an exponential `DTIME` gap that is not
  `TimeConstructible`, with no `TimeConstructible` clock separating `O(t)` from `2 ^ (t ·)`.
* `Cslib.Complexity.exists_computable_dspace_exp_gap_not_spaceConstructible`: above every
  computable bound lies a strictly increasing computable bound with an exponential `DSPACE` gap
  such that neither `s` nor `2 ^ · ∘ s` is `SpaceConstructible`, and no `SpaceConstructible`
  bound `G ≥ log₂` lies in `[ω(s), 2 ^ (s ·)]`.

## References

* [A. Borodin, *Computational complexity and the existence of complexity gaps*][Borodin1972]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Turing.MultiTapeTM

section TotalCombinators

private theorem ComputableInOWithOutput.isComputable {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T S : α → ℕ}
    (h : ComputableInOWithOutput f encIn encOut T S) : IsComputable f encIn encOut :=
  let ⟨_, hc, _⟩ := h
  hc.isComputable

private theorem ComputableInPolySpace.isComputable {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolySpace f encIn encOut) : IsComputable f encIn encOut :=
  let ⟨_, _, _, hc, _⟩ := h
  hc.isComputable

private theorem IsComputable.of_eq {α β : Type*} {f g : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : IsComputable f encIn encOut) (h : ∀ a, f a = g a) :
    IsComputable g encIn encOut :=
  (funext h) ▸ hf

private theorem IsComputable.const {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (b : β) : IsComputable (fun _ : α => b) encIn encOut :=
  (ComputableInPolyTime.const b).isComputable

private theorem IsComputable.exists_computableInO {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : IsComputable f encIn encOut) :
    ∃ T S, ComputableInOWithOutput f encIn encOut T S :=
  let ⟨t, s, h⟩ := hf
  ⟨t, fun a => s a + (encOut (f a)).length,
    ComputableInOWithOutput.of_bounds h 1 (fun _ => by omega) (fun _ => by omega) fun _ => by omega⟩

/-- Conditional selection between arbitrary `IsComputable` functions with any output encoding. -/
private theorem IsComputable.ite' {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : IsComputable c encIn encBool)
    (hf : IsComputable f encIn encOut)
    (hg : IsComputable g encIn encOut) :
    IsComputable (fun a => if c a then f a else g a) encIn encOut :=
  let ⟨_, _, hco⟩ := hc.exists_computableInO
  let ⟨_, _, hfo⟩ := hf.exists_computableInO
  let ⟨_, _, hgo⟩ := hg.exists_computableInO
  (hco.ite hfo hgo).isComputable

/-- Total unbounded iteration of an `IsComputable` step function from `init a` until its encoding
becomes empty: if `r a` is the least round with `encS (step^[r a + 1] (init a)) = []`, then
`a ↦ fin (step^[r a] (init a))` is `IsComputable`. -/
private theorem IsComputable.iterateWhile {α β γ : Type*}
    {encIn : α ↪ List Bool} {encS : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {init : α → β} {step : β → β} {fin : β → γ} {r : α → ℕ}
    (hinit : IsComputable init encIn encS)
    (hstep : IsComputable step encS encS)
    (hfin : IsComputable fin encS encOut)
    (hr : ∀ a, IsLeast {n | encS (step^[n + 1] (init a)) = []} (r a)) :
    IsComputable (fun a => fin (step^[r a] (init a))) encIn encOut := by
  obtain ⟨ti, si, ki, Si, hfi, tmi, htmi⟩ := Internal.TotalComputability.normalizedMachine hinit
  obtain ⟨ts, ss, ks, Ss, hfs, tms, htms⟩ := Internal.TotalComputability.normalizedMachine hstep
  obtain ⟨tf, sf, kf, Sf, hff, tmf, htmf⟩ := Internal.TotalComputability.normalizedMachine hfin
  let : Finite Si := hfi
  let : Finite Ss := hfs
  let : Finite Sf := hff
  let main := (tms.iterateWhile true).comp tmi true
  let total := tmf.comp main true
  refine isComputable_iff.mpr ⟨_, _, inferInstance, total, fun a => ?_⟩
  let tmax := (Finset.Iic (r a)).sup (fun n => ts (step^[n] (init a)))
  let smax := (Finset.Iic (r a)).sup (fun n => ss (step^[n] (init a)))
  let lmax := (Finset.Iic (r a)).sup (fun n => (encS (step^[n] (init a))).length)
  have hloop := computesTidily_iterateWhile (tm := tms)
    (w := fun n => encS (step^[n] (init a))) (r := r a) (t := tmax) (s := smax) (l := lmax)
    (fun n hn => by
      simpa only [Function.iterate_succ_apply'] using TransformsTapes.mono
        (htms (step^[n] (init a)))
        (Finset.le_sup (f := fun n => ts (step^[n] (init a))) (Finset.mem_Iic.mpr hn))
        (Finset.le_sup (f := fun n => ss (step^[n] (init a))) (Finset.mem_Iic.mpr hn)))
    (fun n hn => Finset.le_sup (f := fun n => (encS (step^[n] (init a))).length)
      (Finset.mem_Iic.mpr hn))
    (fun n hn hnil => absurd ((hr a).2 hnil) (by omega)) (hr a).1 true
  exact (((htmi a).comp hloop true).comp (htmf (step^[r a] (init a))) true).computesInTimeAndSpace.1

private theorem encOption_eq_nil_iff {α : Type*} (enc : α ↪ List Bool) (o : Option α) :
    encOption enc o = [] ↔ o = none := by
  cases o <;> simp [encOption]

/-- Option-wrapped total iteration: avoids duplicating `Option.getD` / `Option.isSome` plumbing
across `find`, bounded `∀`, and primitive recursion. -/
private theorem IsComputable.iterateWhileOption {α σ γ : Type}
    {encIn : α ↪ List Bool} {encσ : σ ↪ List Bool} {encOut : γ ↪ List Bool}
    (d₀ : σ) (c₀ : γ)
    {initVal : α → σ} {someStep : σ → Option σ} {finVal : σ → γ}
    {r : α → ℕ} {endState : α → σ}
    (hinit : IsComputable initVal encIn encσ)
    (hstep : IsComputable someStep encσ (encOption encσ))
    (hfin : IsComputable finVal encσ encOut)
    (hreach : ∀ a,
      (fun s : Option σ => s.bind someStep)^[r a] (some (initVal a)) = some (endState a))
    (hr : ∀ a,
      IsLeast {n | (fun s : Option σ => s.bind someStep)^[n + 1] (some (initVal a)) = none}
        (r a)) :
    IsComputable (fun a => finVal (endState a)) encIn encOut := by
  let encS := encOption encσ
  let step : Option σ → Option σ := fun s => s.bind someStep
  let fin : Option σ → γ := fun s => match s with | none => c₀ | some x => finVal x
  have hinit' : IsComputable (fun a => some (initVal a)) encIn encS :=
    (ComputableInPolyTime.optionSome encσ).isComputable.comp hinit
  have hget : IsComputable (fun s : Option σ => s.getD d₀) encS encσ :=
    (ComputableInDegree.getD d₀).isComputable
  have hisSome : IsComputable (fun s : Option σ => s.isSome) encS encBool :=
    (ComputableInPolyTime.optionIsSome .id').isComputable
  have hstep' : IsComputable step encS encS :=
    (IsComputable.ite' hisSome (hstep.comp hget) (IsComputable.const none)).of_eq fun s => by
      cases s <;> rfl
  have hfin' : IsComputable fin encS encOut :=
    (IsComputable.ite' hisSome (hfin.comp hget) (IsComputable.const c₀)).of_eq fun s => by
      cases s <;> rfl
  have hr' : ∀ a, IsLeast {n | encS (step^[n + 1] (some (initVal a))) = []} (r a) := fun a => by
    simpa only [encS, encOption_eq_nil_iff] using hr a
  exact (IsComputable.iterateWhile hinit' hstep' hfin' hr').of_eq fun a => by
    simp only [step, hreach a, fin]

/-- Unbounded minimalization (`Nat.find`) preserves `IsComputable`: if `p : α × ℕ → Bool` is
computable (with `ℕ` in binary `encNat`) and every `a` has some `k` with `p (a, k) = true`, then
`a ↦ Nat.find (hex a)` is `IsComputable` from `encA` to `encNat`. -/
private theorem IsComputable.find {α : Type} {encA : α ↪ List Bool} {p : α × ℕ → Bool}
    (hp : IsComputable p (encProd encA encNat) encBool)
    (hex : ∀ a, ∃ k, p (a, k) = true) :
    IsComputable (fun a => Nat.find (hex a)) encA encNat := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · exact (IsComputable.const 0).of_eq fun a => h.elim a
  obtain ⟨a₀⟩ := h
  let encP := encProd encA encNat
  let someStep : α × ℕ → Option (α × ℕ) := fun q => if p q then none else some (q.1, q.2 + 1)
  have hinit : IsComputable (fun a : α => (a, 0)) encA encP :=
    (by polytime : ComputableInPolyTime (fun a : α => (a, 0)) encA encP).isComputable
  have hsucc : IsComputable (fun q : α × ℕ => (q.1, q.2 + 1)) encP encP :=
    (by polytime : ComputableInPolyTime (fun q : α × ℕ => (q.1, q.2 + 1)) encP encP).isComputable
  have hstep : IsComputable someStep encP (encOption encP) :=
    IsComputable.ite' hp (IsComputable.const none)
      ((ComputableInPolyTime.optionSome encP).isComputable.comp hsucc)
  have hiter : ∀ (a : α) (m : ℕ), (∀ j < m, p (a, j) = false) →
      (fun s : Option (α × ℕ) => s.bind someStep)^[m] (some (a, 0)) = some (a, m) := by
    intro a m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hfalse
      rw [Function.iterate_succ_apply', ih (fun j hj => hfalse j (Nat.lt_succ_of_lt hj))]
      have hm : p (a, m) = false := hfalse m (Nat.lt_succ_self m)
      simp only [Option.bind_some, someStep, hm, Bool.false_eq_true, ↓reduceIte]
  have hlt_false : ∀ (a : α) (j : ℕ), j < Nat.find (hex a) → p (a, j) = false := fun a j hj =>
    Bool.eq_false_iff.mpr (Nat.find_min (hex a) hj)
  have hreach : ∀ a,
      (fun s : Option (α × ℕ) => s.bind someStep)^[Nat.find (hex a)] (some (a, 0)) =
        some (a, Nat.find (hex a)) := fun a =>
    hiter a (Nat.find (hex a)) (hlt_false a)
  have hr : ∀ a,
      IsLeast {n | (fun s : Option (α × ℕ) => s.bind someStep)^[n + 1] (some (a, 0)) = none}
        (Nat.find (hex a)) := by
    intro a
    refine ⟨?_, fun n hn => ?_⟩
    · simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', hreach a, Option.bind_some,
        someStep, Nat.find_spec (hex a), ↓reduceIte]
    · by_contra hlt
      push Not at hlt
      have hst := hiter a (n + 1) (fun j hj => hlt_false a j (by omega))
      rw [Set.mem_ofPred_eq, hst] at hn
      exact absurd hn (Option.some_ne_none _)
  exact IsComputable.iterateWhileOption (a₀, 0) 0 hinit hstep
    (by polytime : ComputableInPolyTime (fun q : α × ℕ => q.2) encP encNat).isComputable hreach hr

/-- Query argument and upper bound for bounded universal quantification `IsComputable.forall_lt`. -/
private structure ForallLtQuery (α : Type) where
  /-- Fixed query parameter. -/
  arg : α
  /-- Binary upper bound on the loop index. -/
  bound : ℕ

private enc_structure encForallLtQuery (α : Type) (encA : α ↪ List Bool) : ForallLtQuery α where
  arg : encA,
  bound : encNat

/-- Full loop state for `IsComputable.forall_lt`. -/
private structure ForallLtState (α : Type) where
  /-- Fixed argument and upper bound. -/
  query : ForallLtQuery α
  /-- Current binary loop index. -/
  idx : ℕ
  /-- Conjunction of predicate results so far. -/
  acc : Bool

private enc_structure encForallLtState (α : Type) (encA : α ↪ List Bool) : ForallLtState α where
  query : (encForallLtQuery α encA),
  idx : encNat,
  acc : encBool

private theorem IsComputable.forall_lt_step {α : Type} {encA : α ↪ List Bool}
    {p : α × ℕ → Bool} (hp : IsComputable p (encProd encA encNat) encBool) :
    IsComputable
      (fun st : ForallLtState α =>
        if st.idx < st.query.bound then
          some (ForallLtState.mk st.query (st.idx + 1) (st.acc && p (st.query.arg, st.idx)))
        else none)
      (encForallLtState α encA) (encOption (encForallLtState α encA)) := by
  let encIn := encProd encA encNat
  let encQ := encForallLtQuery α encA
  let encP := encForallLtState α encA
  have hquery : IsComputable (fun st : ForallLtState α => st.query) encP encQ :=
    (by polytime :
      ComputableInPolyTime (fun st : ForallLtState α => st.query) encP encQ).isComputable
  have hacc : IsComputable (fun st : ForallLtState α => st.acc) encP encBool :=
    (by polytime :
      ComputableInPolyTime (fun st : ForallLtState α => st.acc) encP encBool).isComputable
  have harg : IsComputable (fun st : ForallLtState α => (st.query.arg, st.idx)) encP encIn :=
    (by polytime : ComputableInPolyTime
      (fun st : ForallLtState α => (st.query.arg, st.idx)) encP encIn).isComputable
  have hlt : IsComputable (fun st : ForallLtState α => decide (st.idx < st.query.bound))
      encP encBool :=
    (by polytime : ComputableInPolyTime
      (fun st : ForallLtState α => decide (st.idx < st.query.bound)) encP encBool).isComputable
  have hi1 : IsComputable (fun st : ForallLtState α => st.idx + 1) encP encNat :=
    (by polytime : ComputableInPolyTime
      (fun st : ForallLtState α => st.idx + 1) encP encNat).isComputable
  have hand : IsComputable
      (fun st : ForallLtState α => st.acc && p (st.query.arg, st.idx))
      encP encBool :=
    (IsComputable.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
      fun b : Bool × Bool => b.1 && b.2).comp (hacc.prod (hp.comp harg))
  have hnext : IsComputable
      (fun st : ForallLtState α =>
        ForallLtState.mk st.query (st.idx + 1) (st.acc && p (st.query.arg, st.idx)))
      encP encP :=
    (ComputableInPolyTime.of_eq (encIn := encProd encQ (encProd encNat encBool))
      (f := fun (q, (i, b)) => ForallLtState.mk q i b)
      fun (_, (_, _)) => rfl).isComputable.comp
        (hquery.prod
          (enc := encProd encQ (encProd encNat encBool))
          (hi1.prod (enc := encProd encNat encBool) hand))
  exact (IsComputable.ite' hlt ((ComputableInPolyTime.optionSome encP).isComputable.comp hnext)
    (IsComputable.const none)).of_eq fun _ => by
      simp only [decide_eq_true_eq, Function.comp_apply]

private theorem IsComputable.forall_lt {α : Type} {encA : α ↪ List Bool} {p : α × ℕ → Bool}
    (hp : IsComputable p (encProd encA encNat) encBool) :
    IsComputable (fun q : α × ℕ => decide (∀ i < q.2, p (q.1, i) = true))
      (encProd encA encNat) encBool := by
  rcases isEmpty_or_nonempty α with h | h
  · exact (IsComputable.const false).of_eq fun q => h.elim q.1
  obtain ⟨a₀⟩ := h
  let encIn := encProd encA encNat
  let encP := encForallLtState α encA
  let someStep : ForallLtState α → Option (ForallLtState α) := fun st =>
    if st.idx < st.query.bound then
      some (ForallLtState.mk st.query (st.idx + 1) (st.acc && p (st.query.arg, st.idx)))
    else none
  have hinit : IsComputable (fun q : α × ℕ => ForallLtState.mk ⟨q.1, q.2⟩ 0 true) encIn encP :=
    (by polytime : ComputableInPolyTime
      (fun q : α × ℕ => ForallLtState.mk ⟨q.1, q.2⟩ 0 true) encIn encP).isComputable
  have hfin : IsComputable (fun st : ForallLtState α => st.acc) encP encBool :=
    (by polytime : ComputableInPolyTime
      (fun st : ForallLtState α => st.acc) encP encBool).isComputable
  have hiter : ∀ (q : α × ℕ) (m : ℕ), m ≤ q.2 →
      (fun s : Option (ForallLtState α) => s.bind someStep)^[m] (some ⟨⟨q.1, q.2⟩, 0, true⟩) =
        some ⟨⟨q.1, q.2⟩, m, decide (∀ i < m, p (q.1, i) = true)⟩ := by
    intro q m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
      have hlt' : m < q.2 := hm
      simp only [Option.bind_some, someStep, hlt', ↓reduceIte]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hprev, hcur⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact hprev i h
        · exact hcur
      · intro hall
        exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall m (Nat.lt_succ_self m)⟩
  have hr : ∀ q : α × ℕ,
      IsLeast
        {n | (fun s : Option (ForallLtState α) => s.bind someStep)^[n + 1]
          (some ⟨⟨q.1, q.2⟩, 0, true⟩) = none} q.2 := by
    intro q
    refine ⟨?_, fun n hn => ?_⟩
    · simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', hiter q q.2 le_rfl,
        Option.bind_some, someStep, lt_irrefl, ↓reduceIte]
    · by_contra hlt'
      push Not at hlt'
      rw [Set.mem_ofPred_eq, hiter q (n + 1) hlt'] at hn
      exact absurd hn (Option.some_ne_none _)
  exact IsComputable.iterateWhileOption (ForallLtState.mk ⟨a₀, 0⟩ 0 true) false hinit
    (IsComputable.forall_lt_step hp) hfin (fun q => hiter q q.2 le_rfl) hr

/-- Loop state for primitive-style natural recursion `IsComputable.natRec`. -/
private structure NatRecState where
  /-- Target recursion depth `n` (binary). -/
  limit : ℕ
  /-- Current iteration index `i` (binary). -/
  idx : ℕ
  /-- Current accumulator value (binary). -/
  acc : ℕ

private enc_structure encNatRecState : NatRecState where
  limit : encNat,
  idx : encNat,
  acc : encNat

private theorem IsComputable.natRec {b₀ : ℕ} {stepFn : ℕ × ℕ → ℕ}
    (hstepFn : IsComputable stepFn (encProd encNat encNat) encNat) :
    IsComputable (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) b₀
      (fun i acc => stepFn (i, acc)) n) encNat encNat := by
  let someStep : NatRecState → Option NatRecState := fun st =>
    if st.idx < st.limit then some ⟨st.limit, st.idx + 1, stepFn (st.idx, st.acc)⟩ else none
  have hinit : IsComputable (fun n : ℕ => NatRecState.mk n 0 b₀) encNat encNatRecState :=
    (by polytime : ComputableInPolyTime
      (fun n : ℕ => NatRecState.mk n 0 b₀) encNat encNatRecState).isComputable
  have hpair : IsComputable (fun st : NatRecState => (st.idx, st.acc))
      encNatRecState (encProd encNat encNat) :=
    (by polytime : ComputableInPolyTime
      (fun st : NatRecState => (st.idx, st.acc))
      encNatRecState (encProd encNat encNat)).isComputable
  have hfin : IsComputable (fun st : NatRecState => st.acc) encNatRecState encNat :=
    (by polytime : ComputableInPolyTime (fun st : NatRecState => st.acc)
      encNatRecState encNat).isComputable
  have hstep : IsComputable someStep encNatRecState (encOption encNatRecState) := by
    have hlt : IsComputable (fun st : NatRecState => decide (st.idx < st.limit))
        encNatRecState encBool :=
      (by polytime : ComputableInPolyTime
        (fun st : NatRecState => decide (st.idx < st.limit)) encNatRecState encBool).isComputable
    have hnext : IsComputable
        (fun st : NatRecState => NatRecState.mk st.limit (st.idx + 1) (stepFn (st.idx, st.acc)))
        encNatRecState encNatRecState :=
      (by polytime : ComputableInPolyTime
        (fun q : NatRecState × ℕ => NatRecState.mk q.1.limit (q.1.idx + 1) q.2)
        (encProd encNatRecState encNat) encNatRecState).isComputable.comp
        ((by polytime : ComputableInPolyTime (fun st : NatRecState => st)
          encNatRecState encNatRecState).isComputable.prod (hstepFn.comp hpair))
    exact (IsComputable.ite' hlt
      ((ComputableInPolyTime.optionSome encNatRecState).isComputable.comp hnext)
      (IsComputable.const none)).of_eq fun _ => by
        simp only [someStep, decide_eq_true_eq, Function.comp_apply]
  let val : ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ) b₀ (fun i acc => stepFn (i, acc)) m
  have hiter : ∀ (n m : ℕ), m ≤ n →
      (fun s : Option NatRecState => s.bind someStep)^[m] (some ⟨n, 0, b₀⟩) =
        some ⟨n, m, val m⟩ := by
    intro n m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
      have hlt' : m < n := hm
      simp only [Option.bind_some, someStep, hlt', ↓reduceIte, val]
  have hr : ∀ n : ℕ,
      IsLeast
        {k | (fun s : Option NatRecState => s.bind someStep)^[k + 1] (some ⟨n, 0, b₀⟩) = none}
        n := by
    intro n
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', hiter n n le_rfl,
        Option.bind_some, someStep, lt_irrefl, ↓reduceIte]
    · by_contra hlt'
      push Not at hlt'
      rw [Set.mem_ofPred_eq, hiter n (k + 1) hlt'] at hk
      exact absurd hk (Option.some_ne_none _)
  exact IsComputable.iterateWhileOption (NatRecState.mk 0 0 0) 0 hinit hstep hfin
    (fun n => hiter n n le_rfl) hr

/-- Every `MultiTapeTM`-computable function `f : ℕ → ℕ` (under binary `encNat`) is also `Computable`
in Mathlib's partial-recursive sense. -/
private theorem IsComputable.computable_nat {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    Computable f :=
  hf.computable
    (ComputableInPolyTime.unary_to_binary.isComputable.computable_enc computable_encUnary)
    Primrec.list_foldr_nat_bit.to_comp fun n => by
      rw [encNat_apply, Nat.foldr_bit_bits]

end TotalCombinators

end Turing.MultiTapeTM

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

/-- Full halting predicate query: machine description bits, resource bound, and input word. -/
private structure HaltCall where
  /-- Encoded machine description bit string. -/
  descBits : List Bool
  /-- Resource bound (time or space). -/
  bound : ℕ
  /-- Input bit string `w`. -/
  word : List Bool

private enc_structure encHaltCall : HaltCall where
  descBits : encBits,
  bound : encNat,
  word : encBits

private enc_structure encHaltCallUnary : HaltCall where
  descBits : encBits,
  bound : encUnary,
  word : encBits

/-- Machine description bits paired with a Borodin gap interval `(low, high)`. -/
private structure GapDescCtx where
  /-- Encoded machine description bit string. -/
  descBits : List Bool
  /-- Lower resource threshold `k`. -/
  low : ℕ
  /-- Upper resource threshold `B = G n k`. -/
  high : ℕ

private enc_structure encGapDescCtx : GapDescCtx where
  descBits : encBits,
  low : encNat,
  high : encNat

/-- Input length paired with a Borodin gap interval `(low, high)`. -/
private structure GapLenCtx where
  /-- Input word length `n`. -/
  len : ℕ
  /-- Lower resource threshold `k`. -/
  low : ℕ
  /-- Upper resource threshold `B = G n k`. -/
  high : ℕ

private enc_structure encGapLenCtx : GapLenCtx where
  len : encNat,
  low : encNat,
  high : encNat

/-- Input length paired with a minimum lower bound `L` for Borodin gap search. -/
private structure GapFloorSpec where
  /-- Input word length `n`. -/
  len : ℕ
  /-- Lower bound `L` on the searched threshold `k`. -/
  floor : ℕ

private enc_structure encGapFloorSpec : GapFloorSpec where
  len : encNat,
  floor : encNat

section GenericMachineGap

private theorem isComputable_max :
    IsComputable (fun q : ℕ × ℕ => max q.1 q.2) (encProd encNat encNat) encNat :=
  (ComputableInPolyTime.binary_max'
    (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)).isComputable

/-- Inflate a two-argument stretch `g` to `(n + 1) * g n k + (n + 1)` so every affine factor
`c₁ * g n k + c₂` is dominated once `n ≥ max c₁ c₂`. -/
private def affineStretch (g : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  (n + 1) * g n k + (n + 1)

private theorem computable_affineStretch {g : ℕ → ℕ → ℕ}
    (hg : IsComputable (fun p : ℕ × ℕ => g p.1 p.2) (encProd encNat encNat) encNat) :
    IsComputable (fun p : ℕ × ℕ => affineStretch g p.1 p.2) (encProd encNat encNat) encNat := by
  have hn1 : IsComputable (fun p : ℕ × ℕ => p.1 + 1) (encProd encNat encNat) encNat :=
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
      (encProd encNat encNat) encNat).isComputable
  have hmul : IsComputable (fun p : ℕ × ℕ => (p.1 + 1) * g p.1 p.2)
      (encProd encNat encNat) encNat :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2)
      (encProd encNat encNat) encNat).isComputable.comp (hn1.prod hg)
  exact (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
    (encProd encNat encNat) encNat).isComputable.comp (hmul.prod hn1)

private def noHaltPair (halts : Desc → List Bool → ℕ → Bool) (p : GapDescCtx × List Bool) : Bool :=
  !(halts (decodeDesc p.1.descBits) p.2 p.1.high &&
    !(halts (decodeDesc p.1.descBits) p.2 p.1.low))

private def noHaltWords (halts : Desc → List Bool → ℕ → Bool) (p : GapDescCtx × ℕ) : Bool :=
  (Cslib.BitString.enumList p.2).all fun w => noHaltPair halts (p.1, w)

private def noHaltDescLen (halts : Desc → List Bool → ℕ → Bool) (p : GapLenCtx × ℕ) : Bool :=
  (Cslib.BitString.enumList p.2).all fun db => noHaltWords halts (⟨db, p.1.low, p.1.high⟩, p.1.len)

private def noHaltAll (halts : Desc → List Bool → ℕ → Bool) (G : ℕ → ℕ → ℕ)
    (p : GapFloorSpec × ℕ) : Bool :=
  decide (p.1.floor ≤ p.2) &&
    decide (∀ ℓ < p.1.len + 1, noHaltDescLen halts (⟨p.1.len, p.2, G p.1.len p.2⟩, ℓ) = true)

private theorem isComputable_noHaltDescLen {halts : Desc → List Bool → ℕ → Bool}
    (hcomp : IsComputable
      (fun q : HaltCall => halts (decodeDesc q.descBits) q.word q.bound)
      encHaltCall encBool) :
    IsComputable (noHaltDescLen halts) (encProd encGapLenCtx encNat) encBool := by
  have hnoHaltPair : IsComputable (noHaltPair halts) (encProd encGapDescCtx encBits) encBool := by
    have h1 := hcomp.comp (show ComputableInPolyTime
      (fun q : GapDescCtx × List Bool => HaltCall.mk q.1.descBits q.1.low q.2)
      (encProd encGapDescCtx encBits) encHaltCall from
      encHaltCall_mk_polyTime (by polytime) (by polytime) (by polytime)).isComputable
    have h2 := hcomp.comp (show ComputableInPolyTime
      (fun q : GapDescCtx × List Bool => HaltCall.mk q.1.descBits q.1.high q.2)
      (encProd encGapDescCtx encBits) encHaltCall from
      encHaltCall_mk_polyTime (by polytime) (by polytime) (by polytime)).isComputable
    exact ((IsComputable.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
      fun b : Bool × Bool => !(b.2 && !b.1)).comp (h1.prod h2)).of_eq fun ⟨_, _⟩ => rfl
  have hnoHaltAtLen : IsComputable
      (fun p : GapLenCtx × List Bool => noHaltWords halts (⟨p.2, p.1.low, p.1.high⟩, p.1.len))
      (encProd encGapLenCtx encBits) encBool := by
    have hn : IsComputable (fun p : GapLenCtx × List Bool => p.1.len)
        (encProd encGapLenCtx encBits) encUnary :=
      ComputableInOWithOutput.natToUnary.isComputable.comp
        (by polytime : ComputableInPolyTime
          (fun p : GapLenCtx × List Bool => p.1.len)
          (encProd encGapLenCtx encBits) encNat).isComputable
    have harg : IsComputable
        (fun p : GapLenCtx × List Bool => GapDescCtx.mk p.2 p.1.low p.1.high)
        (encProd encGapLenCtx encBits) encGapDescCtx :=
      (by polytime : ComputableInPolyTime
        (fun p : GapLenCtx × List Bool => GapDescCtx.mk p.2 p.1.low p.1.high)
        (encProd encGapLenCtx encBits) encGapDescCtx).isComputable
    exact hnoHaltPair.forall_bits.comp (harg.prod hn)
  have hconv : IsComputable (fun p : GapLenCtx × ℕ => p)
      (encProd encGapLenCtx encNat) (encProd encGapLenCtx encUnary) :=
    (by polytime : ComputableInPolyTime (fun p : GapLenCtx × ℕ => p.1)
      (encProd encGapLenCtx encNat) encGapLenCtx).isComputable.prod
      (ComputableInOWithOutput.natToUnary.isComputable.comp
        (by polytime : ComputableInPolyTime (fun p : GapLenCtx × ℕ => p.2)
          (encProd encGapLenCtx encNat) encNat).isComputable)
  exact (hnoHaltAtLen.forall_bits.comp hconv).of_eq fun ⟨_, _⟩ => rfl

private theorem isComputable_noHaltAll {halts : Desc → List Bool → ℕ → Bool}
    {G : ℕ → ℕ → ℕ}
    (hcomp : IsComputable
      (fun q : HaltCall => halts (decodeDesc q.descBits) q.word q.bound)
      encHaltCall encBool)
    (hG : IsComputable (fun p : ℕ × ℕ => G p.1 p.2) (encProd encNat encNat) encNat) :
    IsComputable (noHaltAll halts G) (encProd encGapFloorSpec encNat) encBool := by
  have hfor := IsComputable.forall_lt (isComputable_noHaltDescLen hcomp)
  let encIn := encProd encGapFloorSpec encNat
  have hn : IsComputable (fun x : GapFloorSpec × ℕ => x.1.len) encIn encNat :=
    (by polytime : ComputableInPolyTime
      (fun x : GapFloorSpec × ℕ => x.1.len) encIn encNat).isComputable
  have hk : IsComputable (fun x : GapFloorSpec × ℕ => x.2) encIn encNat :=
    (by polytime : ComputableInPolyTime
      (fun x : GapFloorSpec × ℕ => x.2) encIn encNat).isComputable
  have hle : IsComputable (fun x : GapFloorSpec × ℕ => decide (x.1.floor ≤ x.2)) encIn encBool :=
    (by polytime : ComputableInPolyTime
      (fun x : GapFloorSpec × ℕ => decide (x.1.floor ≤ x.2)) encIn encBool).isComputable
  have hGnk : IsComputable (fun x : GapFloorSpec × ℕ => G x.1.len x.2) encIn encNat :=
    hG.comp (hn.prod hk)
  have hctx : IsComputable
      (fun x : GapFloorSpec × ℕ => GapLenCtx.mk x.1.len x.2 (G x.1.len x.2)) encIn encGapLenCtx :=
    (ComputableInPolyTime.of_eq (encIn := encProd encNat (encProd encNat encNat))
      (f := fun p : ℕ × ℕ × ℕ => GapLenCtx.mk p.1 p.2.1 p.2.2)
      fun (_, _, _) => rfl).isComputable.comp
      (hn.prod (enc := encProd encNat (encProd encNat encNat))
        (hk.prod (enc := encProd encNat encNat) hGnk))
  have hn1 : IsComputable (fun x : GapFloorSpec × ℕ => x.1.len + 1) encIn encNat :=
    (by polytime : ComputableInPolyTime
      (fun x : GapFloorSpec × ℕ => x.1.len + 1) encIn encNat).isComputable
  have hcheck := hfor.comp (hctx.prod hn1)
  exact ((IsComputable.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun b : Bool × Bool => b.1 && b.2).comp (hle.prod hcheck)).of_eq fun ⟨_, _⟩ => rfl

private theorem noHaltAll_eq_true_iff (halts : Desc → List Bool → ℕ → Bool) (G : ℕ → ℕ → ℕ)
    (n L k : ℕ) :
    noHaltAll halts G (⟨n, L⟩, k) = true ↔
      L ≤ k ∧ ∀ db w : List Bool, db.length ≤ n → w.length = n →
        halts (decodeDesc db) w (G n k) = true → halts (decodeDesc db) w k = true := by
  simp only [noHaltAll, Bool.and_eq_true, decide_eq_true_eq]
  simp only [noHaltDescLen, noHaltWords, noHaltPair, List.all_eq_true,
    Cslib.BitString.mem_enumList, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']
  constructor
  · rintro ⟨hLk, hall⟩
    refine ⟨hLk, fun db w hdb hw hB => ?_⟩
    have h1 := hall db.length (Nat.lt_succ_of_le hdb) db rfl w hw
    rcases h1 with hfalse | htrue
    · exact absurd hB (by simp [hfalse])
    · exact htrue
  · rintro ⟨hLk, hall⟩
    refine ⟨hLk, fun ℓ hℓ db hdb w hw => ?_⟩
    by_cases hB : halts (decodeDesc db) w (G n k) = true
    · exact Or.inr (hall db w (by omega) hw hB)
    · exact Or.inl (Bool.eq_false_iff.mpr hB)

/-- Borodin's pigeonhole existence step: at every `(n, L)` there exists `k ≥ L` such that no
described machine of description length `≤ n` halts on any input of length `n` strictly inside
`(k, G n k]`. -/
private theorem exists_noHaltAll_true
    (halts : Desc → List Bool → ℕ → Bool)
    (hmono : ∀ d w {b₁ b₂}, b₁ ≤ b₂ → halts d w b₁ = true → halts d w b₂ = true)
    (G : ℕ → ℕ → ℕ) (x : GapFloorSpec) :
    ∃ k, noHaltAll halts G (x, k) = true := by
  rcases x with ⟨n, L⟩
  let s : ℕ → ℕ := fun j => (fun k => max k (G n k))^[j] L
  have hs_succ : ∀ j, s (j + 1) = max (s j) (G n (s j)) := fun j =>
    Function.iterate_succ_apply' _ _ _
  have hs_mono : Monotone s :=
    monotone_nat_of_le_succ fun j => (hs_succ j).symm ▸ le_max_left _ _
  by_contra hne
  have hw : ∀ j, ∃ db w : List Bool, db.length ≤ n ∧ w.length = n ∧
      halts (decodeDesc db) w (G n (s j)) = true ∧ halts (decodeDesc db) w (s j) = false := by
    intro j
    by_contra hj
    push Not at hj
    refine hne ⟨s j, (noHaltAll_eq_true_iff halts G n L (s j)).mpr ⟨hs_mono (Nat.zero_le j),
      fun db w hdb hw hB => ?_⟩⟩
    exact Bool.eq_true_of_not_eq_false (hj db w hdb hw hB)
  choose db w hdb hw hB hk using hw
  let S : Finset (List Bool × List Bool) :=
    ((Finset.range (n + 1)).biUnion fun ℓ => (Cslib.BitString.enumList ℓ).toFinset) ×ˢ
      (Cslib.BitString.enumList n).toFinset
  have hmemS : ∀ j, (db j, w j) ∈ S := fun j => by
    simp only [S, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset,
      Cslib.BitString.mem_enumList]
    exact ⟨⟨(db j).length, Nat.lt_succ_of_le (hdb j), rfl⟩, hw j⟩
  obtain ⟨j, -, j', -, hne', heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun j => (db j, w j))
    (by simp) (fun j _ => Finset.mem_coe.2 (hmemS j))
  have key : ∀ {a b}, a < b → (db a, w a) = (db b, w b) → False := by
    intro a b hab he
    have hdb_eq : db a = db b := congrArg Prod.fst he
    have hw_eq : w a = w b := congrArg Prod.snd he
    have hle : G n (s a) ≤ s b :=
      (le_max_right _ _).trans ((hs_succ a).symm ▸ hs_mono (Nat.succ_le_of_lt hab))
    have htrue : halts (decodeDesc (db b)) (w b) (s b) = true :=
      hmono _ _ hle (hdb_eq ▸ hw_eq ▸ hB a)
    rw [hk b] at htrue
    exact Bool.false_ne_true htrue
  exact (lt_or_gt_of_ne hne').elim (fun h => key h heq) (fun h => key h heq.symm)

/-- Generic Borodin gap construction on bit-word machine descriptions and inputs: given any
monotone decidable halting predicate `halts : Desc → List Bool → ℕ → Bool` that is
`MultiTapeTM`-computable, together with a computable stretch `G : ℕ → ℕ → ℕ` and lower bound
`a : ℕ → ℕ`, constructs a computable, strictly increasing `t ≥ a` such that for every length `n`,
every description word `db` of length `≤ n`, and every input `w` of length `n`,
`halts (decodeDesc db) w (G n (t n)) = true` implies `halts (decodeDesc db) w (t n) = true`. -/
private theorem exists_monotone_halt_gap
    (halts : Desc → List Bool → ℕ → Bool)
    (hmono : ∀ d w {b₁ b₂}, b₁ ≤ b₂ → halts d w b₁ = true → halts d w b₂ = true)
    (hcomp : IsComputable
      (fun q : HaltCall => halts (decodeDesc q.descBits) q.word q.bound)
      encHaltCall encBool)
    {G : ℕ → ℕ → ℕ} {a : ℕ → ℕ}
    (hG : IsComputable (fun p : ℕ × ℕ => G p.1 p.2) (encProd encNat encNat) encNat)
    (ha : IsComputable a encNat encNat) :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ StrictMono t ∧ (∀ n, a n ≤ t n) ∧
      ∀ n (db w : List Bool), db.length ≤ n → w.length = n →
        halts (decodeDesc db) w (G n (t n)) = true → halts (decodeDesc db) w (t n) = true := by
  have hex := exists_noHaltAll_true halts hmono G
  let F : GapFloorSpec → ℕ := fun x => Nat.find (hex x)
  have hF : IsComputable F encGapFloorSpec encNat :=
    IsComputable.find (isComputable_noHaltAll hcomp hG) hex
  have hF_spec : ∀ n L, L ≤ F ⟨n, L⟩ ∧ ∀ db w : List Bool, db.length ≤ n → w.length = n →
      halts (decodeDesc db) w (G n (F ⟨n, L⟩)) = true →
      halts (decodeDesc db) w (F ⟨n, L⟩) = true := fun n L =>
    (noHaltAll_eq_true_iff halts G n L (F ⟨n, L⟩)).mp (Nat.find_spec (hex ⟨n, L⟩))
  let stepFn : ℕ × ℕ → ℕ := fun p => F ⟨p.1 + 1, max (a (p.1 + 1)) (p.2 + 1)⟩
  have hstepFn : IsComputable stepFn (encProd encNat encNat) encNat := by
    have hi1 : IsComputable (fun p : ℕ × ℕ => p.1 + 1) (encProd encNat encNat) encNat :=
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
        (encProd encNat encNat) encNat).isComputable
    have hacc1 : IsComputable (fun p : ℕ × ℕ => p.2 + 1) (encProd encNat encNat) encNat :=
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encProd encNat encNat) encNat).isComputable
    have hpack : IsComputable (fun p : ℕ × ℕ => GapFloorSpec.mk p.1 p.2)
        (encProd encNat encNat) encGapFloorSpec :=
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => GapFloorSpec.mk p.1 p.2)
        (encProd encNat encNat) encGapFloorSpec).isComputable
    exact hF.comp (hpack.comp (hi1.prod (isComputable_max.comp ((ha.comp hi1).prod hacc1))))
  let t : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (F ⟨0, a 0⟩)
    (fun i ti => stepFn (i, ti)) n
  have hstep : ∀ n, max (a (n + 1)) (t n + 1) ≤ t (n + 1) := fun n =>
    (hF_spec (n + 1) (max (a (n + 1)) (t n + 1))).1
  refine ⟨t, IsComputable.natRec hstepFn,
    strictMono_nat_of_lt_succ fun n => (le_max_right _ _).trans (hstep n),
    fun | 0 => (hF_spec 0 (a 0)).1 | n + 1 => (le_max_left _ _).trans (hstep n), fun n => ?_⟩
  cases n with
  | zero => exact (hF_spec 0 (a 0)).2
  | succ n => exact (hF_spec (n + 1) (max (a (n + 1)) (t n + 1))).2

/-- Shared finite-prefix absorption for `exists_dtime_gap₂` and `exists_dspace_gap₂`: given a
monotone per-word resource predicate `P w B` holding at `c₁ * g |w| (f |w|) + c₂`, if every
sufficiently long word `w` with `|eDesc (desc eS eBit tm)| ≤ |w|` and
`c₁ * g |w| (f |w|) + c₂ ≤ affineStretch g |w| (f |w|)` satisfies `P w (f |w|)`, then there is
an additive constant `C₀` with `P w (1 * f |w| + C₀)` for all `w`. -/
private theorem exists_resource_bound_of_affine_gap
    {g : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {c₁ c₂ k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (P : List Bool → ℕ → Prop)
    (hP_mono : ∀ w {b₁ b₂}, b₁ ≤ b₂ → P w b₁ → P w b₂)
    (hP_g : ∀ w, P w (c₁ * g w.length (f w.length) + c₂))
    (hgap_w : ∀ (eS : State ↪ ℕ) (w : List Bool),
      (eDesc (desc eS eBit tm)).length ≤ w.length →
      c₁ * g w.length (f w.length) + c₂ ≤ affineStretch g w.length (f w.length) →
      P w (f w.length)) :
    ∃ C₀, ∀ w, P w (1 * f w.length + C₀) := by
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let db := eDesc (desc eS eBit tm)
  let N := max db.length (max c₁ c₂)
  refine ⟨(Finset.range N).sup fun m => c₁ * g m (f m) + c₂, fun w => ?_⟩
  rcases lt_or_ge w.length N with hlt | hge
  · refine hP_mono w ?_ (hP_g w)
    exact (Finset.le_sup (f := fun m => c₁ * g m (f m) + c₂) (Finset.mem_range.mpr hlt)).trans
      (Nat.le_add_left _ _)
  · have hdb_le : db.length ≤ w.length := (le_max_left _ _).trans hge
    have hc1_le : c₁ ≤ w.length := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
    have hc2_le : c₂ ≤ w.length := ((le_max_right _ _).trans (le_max_right _ _)).trans hge
    have hB_le : c₁ * g w.length (f w.length) + c₂ ≤ affineStretch g w.length (f w.length) := by
      simp only [affineStretch]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    exact hP_mono w (by omega) (hgap_w eS w hdb_le hB_le)

end GenericMachineGap

/-! ### Borodin's gap theorem on `DTIME encBits` -/

section TimeGap

private def haltsInTime (d : Desc) (w : List Bool) (T : ℕ) : Bool :=
  (universal (d, w.map eBit, T)).2

private theorem haltsInTime_mono (d : Desc) (w : List Bool) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂)
    (ht : haltsInTime d w T₁ = true) : haltsInTime d w T₂ = true := by
  simp only [haltsInTime] at ht ⊢
  rw [universal_eq_of_snd d (w.map eBit) ht h]
  exact ht

private theorem isComputable_haltsInTime :
    IsComputable (fun q : HaltCall => haltsInTime (decodeDesc q.descBits) q.word q.bound)
      encHaltCall encBool := by
  have hd : IsComputable (fun q : HaltCall => decodeDesc q.descBits) encHaltCall eDesc :=
    computableInPolyTime_decodeDesc.isComputable.comp
      (encHaltCall_descBits_polyTime .id').isComputable
  have hw : IsComputable (fun q : HaltCall => q.word.map eBit)
      encHaltCall (encList encUnary) :=
    computableInPolyTime_map_eBit.isComputable.comp
      (encHaltCall_word_polyTime .id').isComputable
  have hT : IsComputable (fun q : HaltCall => q.bound) encHaltCall encUnary :=
    ComputableInOWithOutput.natToUnary.isComputable.comp
      (encHaltCall_bound_polyTime .id').isComputable
  exact (by polytime : ComputableInPolyTime
    (fun r : List ℕ × Bool => r.2) (encProd (encList encUnary) encBool) encBool).isComputable.comp
    (computableInPolyTime_universal.isComputable.comp
      (hd.prod (hw.prod (enc := encProd (encList encUnary) encUnary) hT)))

/-- **Borodin's gap theorem on `DTIME encBits`** [Borodin1972], with a two-argument stretch: for
every `MultiTapeTM`-computable `g : ℕ → ℕ → ℕ` with `k ≤ g n k` and every computable lower bound
`a : ℕ → ℕ`, there exists a strictly increasing, `MultiTapeTM`-computable `t : ℕ → ℕ` with
`∀ n, a n ≤ t n` such that `DTIME encBits (fun n => g n (t n)) = DTIME encBits t`. -/
theorem exists_dtime_gap₂ {g : ℕ → ℕ → ℕ} {a : ℕ → ℕ}
    (hg : IsComputable (fun p : ℕ × ℕ => g p.1 p.2) (encProd encNat encNat) encNat)
    (hgn : ∀ n k, k ≤ g n k)
    (ha : IsComputable a encNat encNat) :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ StrictMono t ∧ (∀ n, a n ≤ t n) ∧
      DTIME encBits (fun n => g n (t n)) = DTIME encBits t := by
  obtain ⟨t, ht, htm, hat, hgap⟩ := exists_monotone_halt_gap haltsInTime haltsInTime_mono
    isComputable_haltsInTime (computable_affineStretch hg) ha
  refine ⟨t, ht, htm, hat, Set.Subset.antisymm (fun A hA => ?_)
    (DTIME_mono fun n => hgn n (t n))⟩
  obtain ⟨c₁, c₂, hdec⟩ := hA
  obtain ⟨f, ⟨k, State, hfin, tm, htm'⟩, hfA⟩ := decidableInTimeAndSpace_iff.mp hdec
  have : Finite State := hfin
  have := Fintype.ofFinite State
  obtain ⟨C₀, hC₀⟩ := exists_resource_bound_of_affine_gap (g := g) (f := t) (c₁ := c₁) (c₂ := c₂)
    tm (fun w B => tm.RunsInTime w B) (fun _ _ _ hle hr => hr.mono hle)
    (fun w => by simpa only [encBits_apply] using (htm' w).2.1) fun eS w hdb_le hB_le => by
      have hrun := htm' w
      simp only [encBits_apply] at hrun
      have hhalt_B : haltsInTime (decodeDesc (eDesc (desc eS eBit tm))) w
          (affineStretch g w.length (t w.length)) = true := by
        rw [decodeDesc_eDesc, haltsInTime, universal_desc]
        exact Option.isNone_iff_eq_none.mpr (hrun.runFrom_of_le hB_le).1
      have hhalt_t := hgap w.length (eDesc (desc eS eBit tm)) w hdb_le rfl hhalt_B
      rw [decodeDesc_eDesc, haltsInTime, universal_desc] at hhalt_t
      exact MultiTapeTM.runsInTime_iff_halted.mpr (Option.isNone_iff_eq_none.mp hhalt_t)
  exact mem_DTIME_iff_exists_space.mpr ⟨1, C₀, fun n => c₁ * g n (t n) + c₂,
    decidableInTimeAndSpace_iff.mpr ⟨f, ⟨k, State, hfin, tm, fun w => by
      simpa only [encBits_apply] using ⟨(htm' w).1, hC₀ w, (htm' w).2.2⟩⟩, hfA⟩⟩

/-- **Borodin's gap theorem on `DTIME encBits`** [Borodin1972]: for every `MultiTapeTM`-computable
`g : ℕ → ℕ` with `k ≤ g k` and every computable lower bound `a : ℕ → ℕ`, there exists a strictly
increasing, `MultiTapeTM`-computable `t : ℕ → ℕ` with `∀ n, a n ≤ t n` such that
`DTIME encBits (g ∘ t) = DTIME encBits t`. -/
theorem exists_dtime_gap {g a : ℕ → ℕ}
    (hg : IsComputable g encNat encNat) (hgn : ∀ k, k ≤ g k)
    (ha : IsComputable a encNat encNat) :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ StrictMono t ∧ (∀ n, a n ≤ t n) ∧
      DTIME encBits (g ∘ t) = DTIME encBits t :=
  exists_dtime_gap₂ (g := fun _ k => g k)
    (hg.comp (by polytime : ComputableInPolyTime
      (fun p : ℕ × ℕ => p.2) (encProd encNat encNat) encNat).isComputable)
    (fun _ => hgn) ha

end TimeGap

/-! ### Borodin's gap theorem on `DSPACE encBits` -/

section SpaceGap

/-- Upper bound on `cfgSpaceBound (descLen d) w.length d.tapes S` expressed directly in terms of
`descLen d`, `w.length`, and `S` (using `d.tapes ≤ descLen d` and `|encNat (n + 1)| ≤ n + 1`). -/
private def spaceCfgBound (d : Desc) (w : List Bool) (S : ℕ) : ℕ :=
  2 * descLen d + 3 + 2 * (w.length + 1) + 1 + 3 * (2 * descLen d + 5) * 2 * S + descLen d

private theorem cfgSpaceBound_le_spaceCfgBound (d : Desc) (w : List Bool) (S : ℕ) :
    cfgSpaceBound (descLen d) (w.map eBit).length d.tapes S ≤ spaceCfgBound d w S := by
  simp only [cfgSpaceBound, spaceCfgBound, List.length_map]
  have h1 := length_encNat_le_self (w.length + 1)
  have h2 := tapes_le d
  omega

/-- Decidable exact visited-space halting predicate via `spaceBoundedUniversal` and the
configuration-count clock `2 ^ (spaceCfgBound d w S + 1)`. -/
private def haltsInSpace (d : Desc) (w : List Bool) (S : ℕ) : Bool :=
  (spaceBoundedUniversal (d, w.map eBit, 2 ^ (spaceCfgBound d w S + 1), S)).2

private theorem spaceBoundedUniversal_snd_eq_true_iff (d : Desc) (x : List ℕ) (t s : ℕ) :
    (spaceBoundedUniversal (d, x, t, s)).2 = true ↔
      simSpace d x t ≤ s ∧ (universal (d, x, t)).2 = true := by
  constructor
  · intro h
    have hpair : spaceBoundedUniversal (d, x, t, s) =
        ((spaceBoundedUniversal (d, x, t, s)).1, true) := Prod.ext rfl h
    have h' := (spaceBoundedUniversal_eq_true_iff d x t s _).mp hpair
    exact ⟨h'.1, h'.2.2⟩
  · rintro ⟨hsp, hhalt⟩
    have h' := (spaceBoundedUniversal_eq_true_iff d x t s ((universal (d, x, t)).1.take 2)).mpr
      ⟨hsp, rfl, hhalt⟩
    exact congrArg Prod.snd h'

private theorem haltsInSpace_eq_true_iff (d : Desc) (w : List Bool) (S : ℕ) :
    haltsInSpace d w S = true ↔
      ∃ t, simSpace d (w.map eBit) t ≤ S ∧ (universal (d, w.map eBit, t)).2 = true := by
  rw [haltsInSpace, spaceBoundedUniversal_snd_eq_true_iff]
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨t, hsp, hhalt⟩
    have hu : universal (d, w.map eBit, t) = ((universal (d, w.map eBit, t)).1, true) :=
      Prod.ext rfl hhalt
    have hiff := (exists_simSpace_le_and_universal_eq_true_iff d (w.map eBit) S
      (universal (d, w.map eBit, t)).1 (cfgSpaceBound_le_spaceCfgBound d w S) le_rfl).mp
      ⟨t, hsp, hu⟩
    exact ⟨hiff.1, congrArg Prod.snd hiff.2⟩

private theorem haltsInSpace_mono (d : Desc) (w : List Bool) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂)
    (hs : haltsInSpace d w S₁ = true) : haltsInSpace d w S₂ = true := by
  rw [haltsInSpace_eq_true_iff] at hs ⊢
  obtain ⟨t, hsp, hhalt⟩ := hs
  exact ⟨t, hsp.trans h, hhalt⟩

private theorem isComputable_haltsInSpace :
    IsComputable (fun q : HaltCall => haltsInSpace (decodeDesc q.descBits) q.word q.bound)
      encHaltCall encBool := by
  have hconv : IsComputable (fun q : HaltCall => q) encHaltCall encHaltCallUnary :=
    (ComputableInPolyTime.of_eq
      (encIn := encProd encBits (encProd encUnary encBits))
      (f := fun p : List Bool × ℕ × List Bool => HaltCall.mk p.1 p.2.1 p.2.2)
      fun (_, _, _) => rfl).isComputable.comp
      ((encHaltCall_descBits_polyTime .id').isComputable.prod
        (enc := encProd encBits (encProd encUnary encBits))
        ((ComputableInOWithOutput.natToUnary.isComputable.comp
          (encHaltCall_bound_polyTime .id').isComputable).prod
          (enc := encProd encUnary encBits)
          (encHaltCall_word_polyTime .id').isComputable))
  have hbuild : ComputableInPolyTime
      (fun q : HaltCall =>
        let d := decodeDesc q.descBits
        (d, q.word.map eBit, 2 ^ (spaceCfgBound d q.word q.bound + 1), q.bound))
      encHaltCallUnary eInS := by
    have := computableInPolyTime_decodeDesc
    have := computableInPolyTime_map_eBit
    have := ComputableInPolyTime.encoding_length eDesc
    have := ComputableInPolyTime.encoding_length encBits
    polytime [eInS, spaceCfgBound, descLen]
  exact (by polytime : ComputableInPolyTime
    (fun r : List ℕ × Bool => r.2) (encProd (encList encUnary) encBool) encBool).isComputable.comp
    (computableInPolySpace_spaceBoundedUniversal.isComputable.comp
      (hbuild.isComputable.comp hconv))

/-- **Borodin's gap theorem on `DSPACE encBits`** [Borodin1972], with a two-argument stretch: for
every `MultiTapeTM`-computable `g : ℕ → ℕ → ℕ` with `k ≤ g n k` and every computable lower bound
`a : ℕ → ℕ`, there exists a strictly increasing, `MultiTapeTM`-computable `s : ℕ → ℕ` with
`∀ n, a n ≤ s n` such that `DSPACE encBits (fun n => g n (s n)) = DSPACE encBits s`. -/
theorem exists_dspace_gap₂ {g : ℕ → ℕ → ℕ} {a : ℕ → ℕ}
    (hg : IsComputable (fun p : ℕ × ℕ => g p.1 p.2) (encProd encNat encNat) encNat)
    (hgn : ∀ n k, k ≤ g n k)
    (ha : IsComputable a encNat encNat) :
    ∃ s : ℕ → ℕ, IsComputable s encNat encNat ∧ StrictMono s ∧ (∀ n, a n ≤ s n) ∧
      DSPACE encBits (fun n => g n (s n)) = DSPACE encBits s := by
  obtain ⟨s, hs, hsm, has, hgap⟩ := exists_monotone_halt_gap haltsInSpace haltsInSpace_mono
    isComputable_haltsInSpace (computable_affineStretch hg) ha
  refine ⟨s, hs, hsm, has, Set.Subset.antisymm (fun A hA => ?_)
    (DSPACE_mono fun n => hgn n (s n))⟩
  obtain ⟨c₁, c₂, t, hdec⟩ := hA
  obtain ⟨f, ⟨k, State, hfin, tm, htm'⟩, hfA⟩ := decidableInTimeAndSpace_iff.mp hdec
  have : Finite State := hfin
  have := Fintype.ofFinite State
  obtain ⟨C₀, hC₀⟩ := exists_resource_bound_of_affine_gap (g := g) (f := s) (c₁ := c₁) (c₂ := c₂)
    tm (fun w B => tm.RunsInSpace w B) (fun _ _ _ hle hr => hr.mono hle)
    (fun w => by simpa only [encBits_apply] using (htm' w).2.2) fun eS w hdb_le hB_le => by
      let d := desc eS eBit tm
      have hrun := htm' w
      simp only [encBits_apply] at hrun
      have hhalt_B : haltsInSpace (decodeDesc (eDesc d)) w
          (affineStretch g w.length (s w.length)) = true := by
        rw [decodeDesc_eDesc, haltsInSpace_eq_true_iff]
        refine ⟨t w.length, ?_, ?_⟩
        · rw [simSpace_desc]
          exact (space_le_of_runsInSpace hrun.2.2 (t w.length)).trans hB_le
        · rw [universal_desc]
          exact Option.isNone_iff_eq_none.mpr (hrun.runFrom_of_le le_rfl).1
      have hhalt_s := hgap w.length (eDesc d) w hdb_le rfl hhalt_B
      rw [decodeDesc_eDesc, haltsInSpace_eq_true_iff] at hhalt_s
      obtain ⟨τ, hsp_τ, hhalt_τ⟩ := hhalt_s
      have hstate_τ : (run d (w.map eBit) τ).state = none := Option.isNone_iff_eq_none.mp hhalt_τ
      rw [runsInSpace_iff]
      intro j
      rw [← simSpace_desc eS eBit tm w j]
      rcases le_or_gt j τ with hj | hj
      · exact (simSpace_mono d (w.map eBit) hj).trans hsp_τ
      · rw [simSpace_eq_of_state_eq_none d (w.map eBit) hstate_τ hj.le]
        exact hsp_τ
  exact ⟨1, C₀, t, decidableInTimeAndSpace_iff.mpr ⟨f, ⟨k, State, hfin, tm, fun w => by
    simpa only [encBits_apply] using ⟨(htm' w).1, (htm' w).2.1, hC₀ w⟩⟩, hfA⟩⟩

/-- **Borodin's gap theorem on `DSPACE encBits`** [Borodin1972]: for every `MultiTapeTM`-computable
`g : ℕ → ℕ` with `k ≤ g k` and every computable lower bound `a : ℕ → ℕ`, there exists a strictly
increasing, `MultiTapeTM`-computable `s : ℕ → ℕ` with `∀ n, a n ≤ s n` such that
`DSPACE encBits (g ∘ s) = DSPACE encBits s`. -/
theorem exists_dspace_gap {g a : ℕ → ℕ}
    (hg : IsComputable g encNat encNat) (hgn : ∀ k, k ≤ g k)
    (ha : IsComputable a encNat encNat) :
    ∃ s : ℕ → ℕ, IsComputable s encNat encNat ∧ StrictMono s ∧ (∀ n, a n ≤ s n) ∧
      DSPACE encBits (g ∘ s) = DSPACE encBits s :=
  exists_dspace_gap₂ (g := fun _ k => g k)
    (hg.comp (by polytime : ComputableInPolyTime
      (fun p : ℕ × ℕ => p.2) (encProd encNat encNat) encNat).isComputable)
    (fun _ => hgn) ha

end SpaceGap

/-! ### Necessity of time- and space-constructibility in the hierarchy theorems -/

section ConstructibilityNecessity

private theorem isComputable_two_pow : IsComputable (2 ^ ·) encNat encNat :=
  ComputableInPolyTime.binary_two_pow.isComputable.comp
    ComputableInOWithOutput.natToUnary.isComputable

private theorem isComputable_max_id {a : ℕ → ℕ} (ha : IsComputable a encNat encNat) :
    IsComputable (fun n => max (a n) (n + 1)) encNat encNat :=
  isComputable_max.comp
    (ha.prod (by polytime : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat).isComputable)

/-- **Constructibility necessity for `DTIME`:** above every computable lower bound `a`, there
exists a strictly increasing, `MultiTapeTM`-computable (hence Mathlib `Computable`) bound `t ≥ a`
with an exponential gap `DTIME encBits (2 ^ · ∘ t) = DTIME encBits t` that is not
`TimeConstructible`, and in fact no `TimeConstructible` clock `J` separates `O(t)` from
`2 ^ (t n)` in the sense of `DTIME_ssubset_DTIME_of_clock`. -/
theorem exists_computable_dtime_exp_gap_not_timeConstructible {a : ℕ → ℕ}
    (ha : IsComputable a encNat encNat) :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ Computable t ∧ StrictMono t ∧ (∀ n, a n ≤ t n) ∧
      DTIME encBits ((2 ^ ·) ∘ t) = DTIME encBits t ∧
      ¬TimeConstructible t ∧
      ∀ J : ℕ → ℕ, TimeConstructible J →
        (∀ c, ∀ᶠ n in atTop, c * t n + c ≤ J n) →
        ¬(∀ᶠ n in atTop, (n + 1) ^ 5 * (J n + 1) ^ 3 ≤ 2 ^ t n) := by
  obtain ⟨t, ht, htm, hmax, hgap⟩ := exists_dtime_gap isComputable_two_pow
    (fun k => Nat.lt_two_pow_self.le) (isComputable_max_id ha)
  have hnt : ∀ n, n ≤ t n := fun n => (Nat.le_succ n).trans ((le_max_right _ _).trans (hmax n))
  have hexp : ∀ᶠ n in atTop, (n + 1) ^ 8 * (t n + 1) ^ 3 ≤ 2 ^ t n := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun m => (m + 1) ^ 11) (by fun_prop))
    filter_upwards [eventually_ge_atTop M] with n hn
    have htn : M ≤ t n := hn.trans (hnt n)
    have h1 : (n + 1) ^ 8 * (t n + 1) ^ 3 ≤ (t n + 1) ^ 11 := by
      have hle : (n + 1) ^ 8 ≤ (t n + 1) ^ 8 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (hnt n) 1) 8
      calc (n + 1) ^ 8 * (t n + 1) ^ 3 ≤ (t n + 1) ^ 8 * (t n + 1) ^ 3 :=
            Nat.mul_le_mul_right _ hle
        _ = (t n + 1) ^ 11 := by rw [← pow_add]
    exact h1.trans (hM (t n) htn).le
  refine ⟨t, ht, ht.computable_nat, htm, fun n => (le_max_left _ _).trans (hmax n), hgap,
    fun htc => (DTIME_ssubset_DTIME htc hnt hexp).ne hgap.symm, fun J hJ hJlo hJhi => ?_⟩
  exact (DTIME_ssubset_DTIME_of_clock hJ hJlo hJhi).ne hgap.symm

/-- If `s` is space-constructible and `n ≤ s n`, then `(n + 1) * s n` is space-constructible:
computing `n + 1` and `s n` in binary and multiplying them takes space `O((n + 1) * s n)`. -/
private theorem SpaceConstructible.succ_mul {s : ℕ → ℕ} (hs : SpaceConstructible s)
    (hn : ∀ n, n ≤ s n) : SpaceConstructible fun n => (n + 1) * s n := by
  obtain ⟨Ts, hsO⟩ := hs.computableInO
  have hlen := ComputableInOWithOutput.natSucc.comp ComputableInOWithOutput.lengthNat
  have h := computableInDegree_mul.inO.comp (hlen.prod hsO)
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le 3
  obtain ⟨C₂, hC₂⟩ := exists_pow_length_encNat_le 2
  refine SpaceConstructible.of_computableInO (150 * C + C₂ + 10) h fun x => ?_
  simp only [Function.comp_apply, length_encProd]
  set n := x.length
  have hsn := hn n
  have h1 : n ≤ (n + 1) * s n := hsn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have h2 : s n ≤ (n + 1) * s n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have h3 : ((encNat n).length + 1) ≤ C₂ * (n + 1) :=
    (Nat.le_self_pow two_ne_zero _).trans (hC₂ n)
  have h4 : ((encNat (n + 1)).length + 1) ^ 3 ≤ C * (n + 2) := hC (n + 1)
  have h5 : ((encNat (s n)).length + 1) ^ 3 ≤ C * (s n + 1) := hC (s n)
  have h6 : (2 * (encNat (n + 1)).length + 1 + (encNat (s n)).length + 1) ^ 3 ≤
      8 * (8 * ((encNat (n + 1)).length + 1) ^ 3 + ((encNat (s n)).length + 1) ^ 3) := by
    set u := 2 * ((encNat (n + 1)).length + 1)
    set v := (encNat (s n)).length + 1
    have hle : 2 * (encNat (n + 1)).length + 1 + (encNat (s n)).length + 1 ≤ u + v := by
      dsimp only [u, v]
      omega
    have hcube : (u + v) ^ 3 ≤ 8 * (u ^ 3 + v ^ 3) := by
      rcases le_total u v with huv | huv
      · have := Nat.pow_le_pow_left (show u + v ≤ 2 * v by omega) 3
        have : (2 * v) ^ 3 = 8 * v ^ 3 := by ring
        omega
      · have := Nat.pow_le_pow_left (show u + v ≤ 2 * u by omega) 3
        have : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
        omega
    have hu : u ^ 3 = 8 * ((encNat (n + 1)).length + 1) ^ 3 := by
      dsimp only [u]
      ring
    exact (Nat.pow_le_pow_left hle 3).trans (hcube.trans_eq (by rw [hu]))
  have hn2 : n + 2 ≤ 2 * ((n + 1) * s n) + 2 := by omega
  have hs1 : s n + 1 ≤ (n + 1) * s n + 1 := by omega
  have hC₂' : C₂ * (n + 1) ≤ C₂ * ((n + 1) * s n) + C₂ := by
    have : n + 1 ≤ (n + 1) * s n + 1 := by omega
    nlinarith
  have hC4 : C * (n + 2) ≤ 2 * C * ((n + 1) * s n) + 2 * C := by nlinarith
  have hC5 : C * (s n + 1) ≤ C * ((n + 1) * s n) + C := by nlinarith
  nlinarith

/-- **Constructibility necessity for `DSPACE`:** above every computable lower bound `a`, there
exists a strictly increasing, `MultiTapeTM`-computable (hence Mathlib `Computable`) bound `s ≥ a`
with an exponential gap `DSPACE encBits (2 ^ · ∘ s) = DSPACE encBits s` such that neither `s` nor
`2 ^ · ∘ s` is `SpaceConstructible`, and no `SpaceConstructible` bound `G ≥ log₂` lies in the gap
`[ω(s), 2 ^ (s ·)]`. -/
theorem exists_computable_dspace_exp_gap_not_spaceConstructible {a : ℕ → ℕ}
    (ha : IsComputable a encNat encNat) :
    ∃ s : ℕ → ℕ, IsComputable s encNat encNat ∧ Computable s ∧ StrictMono s ∧ (∀ n, a n ≤ s n) ∧
      DSPACE encBits ((2 ^ ·) ∘ s) = DSPACE encBits s ∧
      ¬SpaceConstructible s ∧
      ¬SpaceConstructible ((2 ^ ·) ∘ s) ∧
      ∀ G : ℕ → ℕ, SpaceConstructible G →
        (∀ n, Nat.log2 n ≤ G n) →
        (∀ c, ∀ᶠ n in atTop, c * s n + c ≤ G n) →
        ¬(∀ᶠ n in atTop, G n ≤ 2 ^ s n) := by
  obtain ⟨s, hs, hsm, hmax, hgap⟩ := exists_dspace_gap isComputable_two_pow
    (fun k => Nat.lt_two_pow_self.le) (isComputable_max_id ha)
  have has : ∀ n, a n ≤ s n := fun n => (le_max_left _ _).trans (hmax n)
  have hns : ∀ n, n ≤ s n := fun n => (Nat.le_succ n).trans ((le_max_right _ _).trans (hmax n))
  have hs1 : ∀ n, 1 ≤ s n := fun n => (Nat.succ_pos n).trans_le ((le_max_right _ _).trans (hmax n))
  have hnoG : ∀ G : ℕ → ℕ, SpaceConstructible G → (∀ n, Nat.log2 n ≤ G n) →
      (∀ c, ∀ᶠ n in atTop, c * s n + c ≤ G n) → ¬(∀ᶠ n in atTop, G n ≤ 2 ^ s n) :=
    fun G hG hlog hsG hGle =>
      (DSPACE_ssubset_DSPACE hG hlog hsG).not_subset
        (hgap ▸ DSPACE_mono_of_eventually_le hGle)
  have hnot_s : ¬SpaceConstructible s := fun hsc => by
    refine hnoG (fun n => (n + 1) * s n) (hsc.succ_mul hns) ?_ ?_ ?_
    · intro n
      exact (Nat.log2_le_self n).trans ((hns n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
    · intro c
      filter_upwards [eventually_ge_atTop (2 * c)] with n hn
      have h1 := hs1 n
      have : 2 * c * s n ≤ n * s n := Nat.mul_le_mul_right _ hn
      rw [Nat.succ_mul]
      nlinarith
    · obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun m => (m + 1) ^ 2) (by fun_prop))
      filter_upwards [eventually_ge_atTop M] with n hn
      have hsn : M ≤ s n := hn.trans (hns n)
      have hsq : (n + 1) * s n ≤ (s n + 1) ^ 2 := by
        have := hns n
        nlinarith
      exact hsq.trans (hM (s n) hsn).le
  have hnot_exp : ¬SpaceConstructible ((2 ^ ·) ∘ s) := fun hsc => by
    refine hnoG ((2 ^ ·) ∘ s) hsc ?_ ?_ (Eventually.of_forall fun _ => le_rfl)
    · intro n
      exact (Nat.log2_le_self n).trans ((hns n).trans Nat.lt_two_pow_self.le)
    · intro c
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun m => c * m + c) (by fun_prop))
      filter_upwards [eventually_ge_atTop M] with n hn
      exact (hM (s n) (hn.trans (hns n))).le
  exact ⟨s, hs, hs.computable_nat, hsm, has, hgap, hnot_s, hnot_exp, hnoG⟩

end ConstructibilityNecessity

end Cslib.Complexity
