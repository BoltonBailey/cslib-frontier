/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ContextFreePumping
public import CslibFrontier.Computability.Languages.GrammarSystems.Basic
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# Bounded-step derivation modes (`=k` and `≥k`) of cooperating distributed grammar systems

This module proves the context-free vs. two-component part of [DassowPaunRozenberg1997, §3.3] for
exact (`=k`) and lower-bounded (`≥k`) derivation modes of cooperating distributed (`CD`) grammar
systems:

$$\mathrm{CF} = \mathrm{CD}_1({=k}) \subsetneq \mathrm{CD}_2({=k}), \qquad
  \mathrm{CF} = \mathrm{CD}_1({\ge k}) \subsetneq \mathrm{CD}_2({\ge k}) \qquad (k \ge 2).$$

For degree `1`, `CD_1(=k) = CF` (`k ≥ 1`) and `CD_1(≥k) = CF` (all `k : ℕ`, with `k = 0` via
single-step collapse) are proved using a unified finite-monoid step-counting grammar transformation
(`Fin k` modular addition for `=k` and `Fin (k + 1)` capped addition for `≥k`). The reverse
inclusions `CF ⊆ CD_1(=k)` and `CF ⊆ CD_1(≥k)` pad derivations via a fresh start symbol with a
self-loop `S' → S'`.

For `k ≥ 2`, the strict separations `CD_1(=k) ⊂ CD_2(=k)` and `CD_1(≥k) ⊂ CD_2(≥k)` hold over
every nontrivial terminal alphabet (`[Nontrivial T]`), witnessed simultaneously in both modes by a
single 2-component system generating `Cslib.Language.aba a b = {a^n b^n a^n | n ≥ 1}`. The matrix
grammar upper bounds `CD_∞(f) ⊆ L(M, CF)` (`f ≠ t`) and `CD_∞(t) = ET0L ⊆ L(M, CF, ac)` are proved
in `CslibFrontier.Computability.Languages.GrammarSystems.MatrixBound`.

## Main results

* `Cslib.cdLanguageClass_one_exact`: `CD_1(=k) = CF` for all `k ≥ 1`.
* `Cslib.cdLanguageClass_one_atLeast`: `CD_1(≥k) = CF` for all `k : ℕ`.
* `Cslib.aba_mem_cdLanguageClass_two_exact`, `Cslib.aba_mem_cdLanguageClass_two_atLeast`:
  `{a^n b^n a^n | n ≥ 1}` lies in both `CD_2(=k)` and `CD_2(≥k)` for all `k ≥ 2`.
* `Cslib.cdLanguageClass_one_exact_ssubset_two`, `Cslib.cdLanguageClass_one_atLeast_ssubset_two`:
  strict separations `CD_1(=k) ⊂ CD_2(=k)` and `CD_1(≥k) ⊂ CD_2(≥k)` for `k ≥ 2` over any
  nontrivial alphabet `T`.

## References

* [E. Csuhaj-Varjú and J. Dassow, *On Cooperating/Distributed Grammar
  Systems*][CsuhajVarjuDassow1990]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
-/

public section

namespace Cslib

variable {T : Type*}

/-! ### Degree-1 collapse `CD_1(=k) = CF` (`k ≥ 1`) and `CD_1(≥k) = CF` -/

section DegreeOneBounded

open Classical in
/-- Add a fresh start symbol `none` with a self-loop `none → none` and `none → some g.initial`. -/
private noncomputable abbrev startLoopCFG (g : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := Option g.NT
  initial := none
  rules :=
    insert ⟨none, [.nonterminal none]⟩
      (insert ⟨none, [.nonterminal (some g.initial)]⟩
        (g.rules.image (ContextFreeRule.map id Option.some)))

private theorem startLoopCFG_pad_derives {g : ContextFreeGrammar T} {w : List T} {m : ℕ}
    (hm : Relation.RelatesInSteps g.Produces [.nonterminal g.initial] (w.map Symbol.terminal) m)
    (d : ℕ) :
    Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal none] (w.map Symbol.terminal) (d + 1 + m) := by
  classical
  have hloop : ∀ k, Relation.RelatesInSteps (startLoopCFG g).Produces
      [.nonterminal none] [.nonterminal none] k :=
    Nat.rec (.refl _) fun _ ih => .tail _ _ _ _ ih
      ⟨⟨none, [.nonterminal none]⟩, Finset.mem_insert_self _ _, .input_output⟩
  have hlift := hm.map (r' := (startLoopCFG g).Produces) (List.map (Symbol.map id Option.some))
    fun _ _ ⟨r, hr, hrw⟩ => by
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    exact ⟨r.map id Option.some,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)),
      by simpa [ContextFreeRule.map, Symbol.map, List.map_append] using
        ContextFreeRule.rewrites_of_exists_parts (r.map id Option.some)
          (p.map (Symbol.map id Option.some)) (q.map (Symbol.map id Option.some))⟩
  exact ((hloop d).trans (Relation.RelatesInSteps.single (r := (startLoopCFG g).Produces)
    ⟨⟨none, [.nonterminal (some g.initial)]⟩,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), .input_output⟩)).trans
    (by simpa [Symbol.map, Function.comp_def] using hlift)

private theorem startLoopCFG_language_le (g : ContextFreeGrammar T) :
    (startLoopCFG g).language ≤ g.language := by
  classical
  intro w hw
  have hinv {u} (hu : (startLoopCFG g).Derives u (w.map Symbol.terminal))
      (heq : u = [.nonterminal none]) :
      (startLoopCFG g).Derives [.nonterminal (some g.initial)] (w.map Symbol.terminal) := by
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => cases w <;> simp at heq
    | head hprod hrest ih =>
      subst heq
      obtain ⟨r', hr', hri, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
      simp only [startLoopCFG, Finset.mem_insert, Finset.mem_image] at hr'
      rcases hr' with rfl | rfl | ⟨_, _, rfl⟩
      · exact ih rfl
      · exact hrest
      · cases hri
  refine (ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := g) (g₂ := startLoopCFG g)
    (Option.some_injective _)
    (fun _ hr₁ =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr₁)))
    (fun r₂ hr₂ _ hA => ?_)).mp (hinv hw rfl)
  simp only [startLoopCFG, Finset.mem_insert, Finset.mem_image] at hr₂
  rcases hr₂ with rfl | rfl | ⟨r₁, hr₁, rfl⟩ <;> first | exact ⟨r₁, hr₁, rfl⟩ | cases hA

private theorem relatesInSteps_mul_phases {α : Type*} {r : α → α → Prop} {k : ℕ} :
    ∀ (q : ℕ) {a b : α}, Relation.RelatesInSteps r a b (q * k) →
      Relation.ReflTransGen (fun x y => Relation.RelatesInSteps r x y k) a b
  | 0, _, _, h => by
    simp only [Nat.zero_mul] at h
    exact h.zero ▸ .refl
  | q + 1, _, _, h => by
    rw [Nat.succ_mul, Relation.RelatesInSteps.add_iff] at h
    obtain ⟨_, h1, h2⟩ := h
    exact (relatesInSteps_mul_phases q h1).tail h2

private theorem ofCFG_startLoop_le (g : ContextFreeGrammar T) (mode : DerivationMode) :
    (CDGrammarSystem.ofCFG (startLoopCFG g)).language mode ≤ g.language := by
  intro w hw
  have hsub := (CDGrammarSystem.ofCFG (startLoopCFG g)).language_le_unionCFG mode hw
  rw [CDGrammarSystem.ofCFG_unionCFG] at hsub
  exact startLoopCFG_language_le g hsub

/-- A finite commutative monoid target for tracking derivation step counts in a CFG. -/
private structure StepMonoid where
  M : Type
  fintypeM : Fintype M
  zero : M
  one : M
  add : M → M → M
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x

private def StepMonoid.ofNat (S : StepMonoid) : ℕ → S.M
  | 0 => S.zero
  | n + 1 => S.add S.one (S.ofNat n)

private theorem StepMonoid.add_one_mid (S : StepMonoid) (x y z : S.M) :
    S.add (S.add x (S.add S.one y)) z = S.add S.one (S.add (S.add x y) z) := by
  rw [S.add_comm x (S.add S.one y), S.add_assoc S.one y x, S.add_comm y x, S.add_assoc S.one]

private def eraseTag {N M : Type*} (u : List (Symbol T (N × M))) : List (Symbol T N) :=
  u.map (Symbol.map id Prod.fst)

private def chargeSum (S : StepMonoid) {N : Type*} : List (Symbol T (N × S.M)) → S.M
  | [] => S.zero
  | .terminal _ :: rest => chargeSum S rest
  | .nonterminal (_, x) :: rest => S.add x (chargeSum S rest)

private theorem chargeSum_append (S : StepMonoid) {N : Type*}
    (u v : List (Symbol T (N × S.M))) :
    chargeSum S (u ++ v) = S.add (chargeSum S u) (chargeSum S v) := by
  induction u with
  | nil => simp [chargeSum, S.zero_add]
  | cons s rest ih =>
    cases s with
    | terminal _ => exact ih
    | nonterminal p => simp [chargeSum, ih, S.add_assoc]

private theorem chargeSum_map_terminal (S : StepMonoid) {N : Type*} (w : List T) :
    chargeSum S (w.map (Symbol.terminal (N := N × S.M))) = S.zero := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Enumerate all assignments of `S.M`-charges to the nonterminals of `rhs`, pairing each tagged
list with the sum of its charges. -/
private noncomputable def assignCharges (S : StepMonoid) {N : Type} :
    List (Symbol T N) → List (S.M × List (Symbol T (N × S.M)))
  | [] => [(S.zero, [])]
  | .terminal a :: rest =>
    (assignCharges S rest).map fun (x, l) => (x, .terminal a :: l)
  | .nonterminal A :: rest =>
    have := S.fintypeM
    (Finset.univ : Finset S.M).toList.flatMap fun x₁ =>
      (assignCharges S rest).map fun (x₂, l) => (S.add x₁ x₂, .nonterminal (A, x₁) :: l)

private theorem mem_assignCharges_iff (S : StepMonoid) {N : Type}
    (u : List (Symbol T N)) (x : S.M) (v : List (Symbol T (N × S.M))) :
    (x, v) ∈ assignCharges S u ↔ eraseTag v = u ∧ chargeSum S v = x := by
  have := S.fintypeM
  induction u generalizing x v with
  | nil =>
    cases v with
    | nil =>
      simp only [assignCharges, List.mem_singleton, Prod.mk.injEq, and_true, eraseTag, List.map_nil,
        true_and, chargeSum]
      exact eq_comm
    | cons _ _ => simp [assignCharges, eraseTag]
  | cons s rest ih =>
    cases v with
    | nil => cases s <;> simp [assignCharges, eraseTag]
    | cons t v' =>
      cases s <;> cases t
      · simp only [assignCharges, List.mem_map, Prod.exists, Prod.mk.injEq, List.cons.injEq,
          Symbol.terminal.injEq, eraseTag, List.map_cons, Symbol.map, id_eq, chargeSum, ih]
        grind
      · simp [assignCharges, eraseTag, Symbol.map]
      · simp [assignCharges, eraseTag, Symbol.map]
      · simp only [assignCharges, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
          List.mem_map, Prod.exists, Prod.mk.injEq, List.cons.injEq, Symbol.nonterminal.injEq,
          eraseTag, List.map_cons, Symbol.map, chargeSum, ih]
        grind

open Classical in
/-- Context-free grammar tracking derivation step counts of `g` in the finite monoid `S`. -/
private noncomputable abbrev stepTaggedCFG (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) : ContextFreeGrammar T where
  NT := g.NT × S.M
  initial := (g.initial, target)
  rules :=
    g.rules.biUnion fun r =>
      ((assignCharges S r.output).map fun (x, rhs) =>
        ⟨(r.input, S.add S.one x), rhs⟩).toFinset

private theorem mem_stepTaggedCFG_rules_iff (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) (r : ContextFreeRule T (g.NT × S.M)) :
    r ∈ (stepTaggedCFG g S target).rules ↔
      ∃ r₀ ∈ g.rules, r.input.1 = r₀.input ∧ eraseTag r.output = r₀.output ∧
        r.input.2 = S.add S.one (chargeSum S r.output) := by
  classical
  simp only [stepTaggedCFG, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, Prod.exists,
    mem_assignCharges_iff]
  refine ⟨fun ⟨r₀, hr₀, _, _, ⟨he, hc⟩, h⟩ => h ▸ ⟨r₀, hr₀, rfl, he, by rw [hc]⟩,
    fun ⟨r₀, hr₀, hin, he, hc⟩ => ⟨r₀, hr₀, chargeSum S r.output, r.output, ⟨he, rfl⟩, ?_⟩⟩
  cases r with
  | mk p out =>
    cases p
    simp_all

private theorem stepTaggedCFG_produces_sound {g : ContextFreeGrammar T} {S : StepMonoid}
    {target : S.M} {u' v' : List (Symbol T (g.NT × S.M))}
    (h : (stepTaggedCFG g S target).Produces u' v') :
    g.Produces (eraseTag u') (eraseTag v') ∧ chargeSum S u' = S.add S.one (chargeSum S v') := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨r₀, hr₀, hin, he, hc⟩ := (mem_stepTaggedCFG_rules_iff g S target r).mp hr
  have hrw₀ := ContextFreeRule.rewrites_of_exists_parts r₀ (eraseTag p) (eraseTag q)
  rw [← hin, ← he] at hrw₀
  refine ⟨⟨r₀, hr₀, by simpa [eraseTag, Symbol.map, List.map_append] using hrw₀⟩, ?_⟩
  simp only [chargeSum_append, chargeSum, hc, S.add_zero]
  exact S.add_one_mid _ _ _

private theorem stepTaggedCFG_derives_sound {g : ContextFreeGrammar T} {S : StepMonoid}
    {target : S.M} {u' v' : List (Symbol T (g.NT × S.M))} {n : ℕ}
    (h : Relation.RelatesInSteps (stepTaggedCFG g S target).Produces u' v' n) :
    Relation.RelatesInSteps g.Produces (eraseTag u') (eraseTag v') n ∧
      chargeSum S u' = S.add (S.ofNat n) (chargeSum S v') := by
  induction h with
  | refl => exact ⟨.refl _, (S.zero_add _).symm⟩
  | tail _ _ _ _ hp ih =>
    obtain ⟨hp', hc⟩ := stepTaggedCFG_produces_sound hp
    exact ⟨.tail _ _ _ _ ih.1 hp', by
      rw [ih.2, hc, ← S.add_assoc, S.add_comm (S.ofNat _) S.one, StepMonoid.ofNat, S.add_assoc]⟩

private theorem stepTaggedCFG_derives_complete {g : ContextFreeGrammar T} {S : StepMonoid}
    {target : S.M} {w : List T} :
    ∀ {m : ℕ} {u : List (Symbol T g.NT)},
      Relation.RelatesInSteps g.Produces u (w.map Symbol.terminal) m →
      ∃ u' : List (Symbol T (g.NT × S.M)), eraseTag u' = u ∧ chargeSum S u' = S.ofNat m ∧
        (stepTaggedCFG g S target).Derives u' (w.map Symbol.terminal)
  | 0, _, h => h.zero ▸
    ⟨w.map Symbol.terminal, by simp [eraseTag, Symbol.map, Function.comp_def],
      chargeSum_map_terminal S w, .refl _⟩
  | m + 1, _, h => by
    obtain ⟨_, ⟨r₀, hr₀, hrw⟩, hvm⟩ := h.succ'
    obtain ⟨_, _, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨_, hv'_er, hv'_ch, hv'_der⟩ := stepTaggedCFG_derives_complete hvm
    obtain ⟨_, q', rfl, hpq', hq'⟩ := List.map_eq_append_iff.mp hv'_er
    obtain ⟨p', rhs, rfl, hp', hrhs⟩ := List.map_eq_append_iff.mp hpq'
    let r : ContextFreeRule T (g.NT × S.M) := ⟨(r₀.input, S.add S.one (chargeSum S rhs)), rhs⟩
    refine ⟨p' ++ [.nonterminal r.input] ++ q', by simp [eraseTag, Symbol.map, r, hp', hq'], ?_,
      ContextFreeGrammar.Produces.trans_derives
        ⟨r, (mem_stepTaggedCFG_rules_iff g S target r).mpr ⟨r₀, hr₀, rfl, hrhs, rfl⟩,
          ContextFreeRule.rewrites_of_exists_parts r p' q'⟩ hv'_der⟩
    simp only [chargeSum_append, chargeSum, r, S.add_zero] at hv'_ch ⊢
    rw [S.add_one_mid, hv'_ch, StepMonoid.ofNat]

private theorem stepTaggedCFG_language_eq (g : ContextFreeGrammar T) (S : StepMonoid)
    (target : S.M) :
    (stepTaggedCFG g S target).language =
      { w | ∃ m : ℕ, S.ofNat m = target ∧
        Relation.RelatesInSteps g.Produces [.nonterminal g.initial]
          (w.map Symbol.terminal) m } := by
  ext w
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := hw.relatesInSteps
    obtain ⟨hder, hch⟩ := stepTaggedCFG_derives_sound hn
    exact ⟨n, by simpa [chargeSum, chargeSum_map_terminal, S.add_zero] using hch.symm,
      by simpa [eraseTag, Symbol.map, Function.comp_def] using hder⟩
  · rintro ⟨m, rfl, hm⟩
    obtain ⟨u', hu'_er, hu'_ch, hu'_der⟩ :=
      stepTaggedCFG_derives_complete (S := S) (target := S.ofNat m) hm
    rcases u' with _ | ⟨_ | ⟨A, x⟩, _ | _⟩ <;>
      simp_all [eraseTag, Symbol.map, chargeSum, S.add_zero]

private abbrev modStepMonoid (k : ℕ) (hk : 1 ≤ k) : StepMonoid where
  M := Fin k
  fintypeM := inferInstance
  zero := ⟨0, hk⟩
  one := ⟨1 % k, Nat.mod_lt _ hk⟩
  add a b := ⟨(a.val + b.val) % k, Nat.mod_lt _ hk⟩
  zero_add a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_zero a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_assoc a b c := Fin.ext (by simp [Nat.add_assoc])
  add_comm a b := Fin.ext (by simp [Nat.add_comm])

private theorem modStepMonoid_ofNat (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (modStepMonoid k hk).ofNat n = ⟨n % k, Nat.mod_lt _ hk⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [StepMonoid.ofNat, ih]
    exact Fin.ext (by simp [Nat.add_comm])

private abbrev capStepMonoid (k : ℕ) (hk : 1 ≤ k) : StepMonoid where
  M := Fin (k + 1)
  fintypeM := inferInstance
  zero := ⟨0, Nat.succ_pos k⟩
  one := ⟨1, Nat.lt_succ_of_le hk⟩
  add a b := ⟨min k (a.val + b.val), Nat.lt_succ_of_le (min_le_left _ _)⟩
  zero_add a := Fin.ext (by
    change min k (0 + a.val) = a.val
    omega)
  add_zero a := Fin.ext (by
    change min k (a.val + 0) = a.val
    omega)
  add_assoc a b c := Fin.ext (by
    change min k (min k (a.val + b.val) + c.val) = min k (a.val + min k (b.val + c.val))
    omega)
  add_comm a b := Fin.ext <| congrArg (min k) (Nat.add_comm a.val b.val)

private theorem capStepMonoid_ofNat (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (capStepMonoid k hk).ofNat n = ⟨min k n, Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
  induction n with
  | zero => simp [StepMonoid.ofNat]
  | succ n ih =>
    rw [StepMonoid.ofNat, ih]
    exact Fin.ext (by
      change min k (1 + min k n) = min k (n + 1)
      omega)

/-- **Degree-1 `=k`-mode equals `CF`** (`k ≥ 1`, [DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClass_one_exact {k : ℕ} (hk : 1 ≤ k) :
    CDLanguageClass T 1 (.exact k) = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  refine ⟨fun ⟨Γ, hdeg, hL⟩ => hL ▸ ?_, fun ⟨g, hg⟩ => hg ▸
    ⟨CDGrammarSystem.ofCFG (startLoopCFG g), rfl,
      le_antisymm (ofCFG_startLoop_le g (.exact k)) fun w hw => ?_⟩⟩
  · let i0 : Fin Γ.degree := ⟨0, by omega⟩
    refine ⟨stepTaggedCFG (Γ.component i0) (modStepMonoid k hk) ⟨0, hk⟩, ?_⟩
    rw [stepTaggedCFG_language_eq]
    ext w
    simp only [CDGrammarSystem.mem_language_iff, modStepMonoid_ofNat, Fin.mk.injEq]
    refine ⟨fun ⟨m, hmod, hm⟩ =>
      let ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      Relation.ReflTransGen.mono (fun _ _ h => ⟨i0, h⟩) _ _
        (relatesInSteps_mul_phases q ((hq.trans (Nat.mul_comm k q)) ▸ hm)), fun hder => ?_⟩
    have hsteps {v} (hv : Γ.Derives (.exact k) [.nonterminal Γ.initial] v) :
        ∃ q : ℕ, Relation.RelatesInSteps (Γ.component i0).Produces
          [.nonterminal Γ.initial] v (q * k) := by
      induction hv with
      | refl => exact ⟨0, by simp⟩
      | tail _ hstep ih =>
        obtain ⟨q, hq⟩ := ih
        obtain ⟨i, hi⟩ := hstep
        obtain rfl : i = i0 := Fin.ext (Nat.lt_one_iff.mp (hdeg ▸ i.isLt))
        exact ⟨q + 1, Nat.succ_mul q k ▸ hq.trans hi⟩
    obtain ⟨q, hq⟩ := hsteps hder
    exact ⟨q * k, Nat.mul_mod_left q k, hq⟩
  · obtain ⟨m, hm⟩ := hw.relatesInSteps
    have hcnt : (k - 1) * (m + 1) + 1 + m = (m + 1) * k := by
      rw [Nat.add_assoc, show 1 + m = 1 * (m + 1) by omega, ← Nat.add_mul, Nat.sub_add_cancel hk,
        Nat.mul_comm]
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨(0 : Fin 1), h⟩) _ _
      (relatesInSteps_mul_phases (m + 1) (hcnt ▸ startLoopCFG_pad_derives hm ((k - 1) * (m + 1))))

/-- **Degree-1 `≥k`-mode equals `CF`** (for all `k : ℕ`, [DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClass_one_atLeast (k : ℕ) :
    CDLanguageClass T 1 (.atLeast k) = { L : _root_.Language T | L.IsContextFree } := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact cdLanguageClass_eq_contextFree_of_allowsSingleStep le_rfl (Nat.zero_le 1)
  ext L
  refine ⟨fun ⟨Γ, hdeg, hL⟩ => hL ▸ ?_, fun ⟨g, hg⟩ => hg ▸
    ⟨CDGrammarSystem.ofCFG (startLoopCFG g), rfl,
      le_antisymm (ofCFG_startLoop_le g (.atLeast k)) fun w hw => ?_⟩⟩
  · let i0 : Fin Γ.degree := ⟨0, by omega⟩
    refine ⟨stepTaggedCFG (Γ.component i0) (capStepMonoid k hk) ⟨k, Nat.lt_succ_self k⟩, ?_⟩
    rw [stepTaggedCFG_language_eq]
    ext w
    simp only [CDGrammarSystem.mem_language_iff, capStepMonoid_ofNat, Fin.mk.injEq]
    refine ⟨fun ⟨m, hmin, hm⟩ => .single ⟨i0, m, by omega, hm⟩, fun hder => ?_⟩
    have hsteps {v} (hv : Γ.Derives (.atLeast k) [.nonterminal Γ.initial] v) :
        v = [.nonterminal Γ.initial] ∨
        ∃ m, k ≤ m ∧ Relation.RelatesInSteps (Γ.component i0).Produces
          [.nonterminal Γ.initial] v m := by
      induction hv with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        obtain ⟨i, m, hkm, hm⟩ := hstep
        obtain rfl : i = i0 := Fin.ext (Nat.lt_one_iff.mp (hdeg ▸ i.isLt))
        exact ih.elim (fun h => h ▸ Or.inr ⟨m, hkm, hm⟩)
          fun ⟨m₀, hkm₀, hm₀⟩ => Or.inr ⟨m₀ + m, by omega, hm₀.trans hm⟩
    rcases hsteps hder with heq | ⟨m, hkm, hm⟩
    · cases w <;> simp at heq
    · exact ⟨m, min_eq_left hkm, hm⟩
  · obtain ⟨m, hm⟩ := hw.relatesInSteps
    exact .single ⟨(0 : Fin 1), k + 1 + m, by omega, startLoopCFG_pad_derives hm k⟩

end DegreeOneBounded

/-! ### Strict separation `CF = CD_1(f) ⊂ CD_2(f)` for `f ∈ {=k, ≥k}` (`k ≥ 2`) -/

section DegreeTwoSeparation

/-- Nonterminals of the 2-component system generating `{a^n b^n a^n | n ≥ 1}` in both
`=(m + 2)` and `≥(m + 2)` modes. -/
private inductive AbaNT (m : ℕ) : Type
  | sChain (j : Fin (m + 2))
  | aChain (j : Fin (m + 1))
  | bSym
  | a'Chain (j : Fin (m + 1))
  | b'Sym
deriving DecidableEq

open Classical in
private noncomputable def abaRules0 (m : ℕ) : Finset (ContextFreeRule T (AbaNT m)) :=
  {⟨.b'Sym, [.nonterminal .bSym]⟩,
   ⟨.sChain (Fin.last (m + 1)), [.nonterminal (.aChain 0), .nonterminal .bSym]⟩,
   ⟨.a'Chain (Fin.last m), [.nonterminal (.aChain 0)]⟩} ∪
  ((Finset.univ : Finset (Fin (m + 1))).image fun j =>
    ⟨.sChain j.castSucc, [.nonterminal (.sChain j.succ)]⟩) ∪
  ((Finset.univ : Finset (Fin m)).image fun j =>
    ⟨.a'Chain j.castSucc, [.nonterminal (.a'Chain j.succ)]⟩)

open Classical in
private noncomputable def abaRules1 (a b : T) (m : ℕ) : Finset (ContextFreeRule T (AbaNT m)) :=
  {⟨.bSym, [.terminal a, .nonterminal .b'Sym]⟩,
   ⟨.bSym, [.terminal a]⟩,
   ⟨.aChain (Fin.last m), [.terminal a, .nonterminal (.a'Chain 0), .terminal b]⟩,
   ⟨.aChain (Fin.last m), [.terminal a, .terminal b]⟩} ∪
  ((Finset.univ : Finset (Fin m)).image fun j =>
    ⟨.aChain j.castSucc, [.nonterminal (.aChain j.succ)]⟩)

private noncomputable abbrev abaCD (a b : T) (m : ℕ) : CDGrammarSystem T where
  NT := AbaNT m
  initial := .sChain 0
  degree := 2
  components i := if i.val = 0 then abaRules0 m else abaRules1 a b m

private theorem mem_abaRules0_iff {m : ℕ} (r : ContextFreeRule T (AbaNT m)) :
    r ∈ (abaRules0 (T := T) m) ↔
      r = ⟨.b'Sym, [.nonterminal .bSym]⟩ ∨
      r = ⟨.sChain (Fin.last (m + 1)), [.nonterminal (.aChain 0), .nonterminal .bSym]⟩ ∨
      r = ⟨.a'Chain (Fin.last m), [.nonterminal (.aChain 0)]⟩ ∨
      (∃ j : Fin (m + 1), ⟨.sChain j.castSucc, [.nonterminal (.sChain j.succ)]⟩ = r) ∨
      (∃ j : Fin m, ⟨.a'Chain j.castSucc, [.nonterminal (.a'Chain j.succ)]⟩ = r) := by
  classical
  simp only [abaRules0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, or_assoc]

private theorem mem_abaRules1_iff {a b : T} {m : ℕ} (r : ContextFreeRule T (AbaNT m)) :
    r ∈ abaRules1 a b m ↔
      r = ⟨.bSym, [.terminal a, .nonterminal .b'Sym]⟩ ∨
      r = ⟨.bSym, [.terminal a]⟩ ∨
      r = ⟨.aChain (Fin.last m), [.terminal a, .nonterminal (.a'Chain 0), .terminal b]⟩ ∨
      r = ⟨.aChain (Fin.last m), [.terminal a, .terminal b]⟩ ∨
      (∃ j : Fin m, ⟨.aChain j.castSucc, [.nonterminal (.aChain j.succ)]⟩ = r) := by
  classical
  simp only [abaRules1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, or_assoc]

private def pot {m : ℕ} (i : Fin 2) : Symbol T (AbaNT m) → ℕ
  | .nonterminal (.sChain j) => if i.val = 0 then m + 2 - j.val else 0
  | .nonterminal (.a'Chain j) => if i.val = 0 then m + 1 - j.val else 0
  | .nonterminal .b'Sym => if i.val = 0 then 1 else 0
  | .nonterminal (.aChain j) => if i.val = 0 then 0 else m + 1 - j.val
  | .nonterminal .bSym => if i.val = 0 then 0 else 1
  | .terminal _ => 0

private theorem pot_step {a b : T} {m : ℕ} (i : Fin 2) {u v : List (Symbol T (AbaNT m))}
    (h : ((abaCD a b m).component i).Produces u v) :
    (v.map (pot i)).sum + 1 = (u.map (pot i)).sum := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  have hrule : (r.output.map (pot i)).sum + 1 = pot (T := T) i (.nonterminal r.input) := by
    match i with
    | ⟨0, _⟩ =>
      rcases (mem_abaRules0_iff r).mp hr with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp [pot] <;> omega
    | ⟨1, _⟩ =>
      rcases (mem_abaRules1_iff r).mp hr with rfl | rfl | rfl | rfl | ⟨j, rfl⟩
      all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pot,
        Nat.one_ne_zero, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      all_goals omega
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

private theorem pot_relatesInSteps {g : ContextFreeGrammar T} {f : Symbol T g.NT → ℕ}
    (hstep : ∀ {u v}, g.Produces u v → (v.map f).sum + 1 = (u.map f).sum)
    {u v : List (Symbol T g.NT)} {s : ℕ} (h : Relation.RelatesInSteps g.Produces u v s) :
    (v.map f).sum + s = (u.map f).sum := by
  induction h with
  | refl => simp
  | tail _ _ _ _ hp ih =>
    have := hstep hp
    omega

/-- Split a `≥ (p₁ + p₂)`-step derivation on `t₁ ++ [A] ++ t₂ ++ [B]` when every step drops
potential `f` by `1`, `f` vanishes on terminals, `f A = p₁`, and `f B = p₂`. -/
private theorem relatesInSteps_split_two_nonterminals {g : ContextFreeGrammar T}
    {f : Symbol T g.NT → ℕ}
    (hstep : ∀ {u v}, g.Produces u v → (v.map f).sum + 1 = (u.map f).sum)
    (hterm : ∀ a : T, f (.terminal a) = 0)
    {t₁ t₂ : List T} {A B : g.NT} {p₁ p₂ s : ℕ}
    (hA : f (.nonterminal A) = p₁) (hB : f (.nonterminal B) = p₂) (hs : p₁ + p₂ ≤ s)
    {v : List (Symbol T g.NT)}
    (h : Relation.RelatesInSteps g.Produces
      (t₁.map Symbol.terminal ++ [.nonterminal A] ++ t₂.map Symbol.terminal ++ [.nonterminal B])
      v s) :
    ∃ vA vB,
      Relation.RelatesInSteps g.Produces [.nonterminal A] vA p₁ ∧
      Relation.RelatesInSteps g.Produces [.nonterminal B] vB p₂ ∧
      v = t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ vB := by
  have htsum (l : List T) : ((l.map Symbol.terminal).map f).sum = 0 := by
    simp [List.map_map, Function.comp_def, hterm]
  have htot := pot_relatesInSteps hstep h
  obtain ⟨p, q, m₁, m₂, hp, hq, hsum, rfl⟩ := ContextFreeGrammar.relatesInSteps_append_split h
  have hpot_p := pot_relatesInSteps hstep hp
  have hpot_q := pot_relatesInSteps hstep hq
  simp only [List.map_append, List.sum_append, htsum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hA, hB] at htot hpot_p hpot_q
  obtain ⟨rfl, rfl, rfl⟩ : s = p₁ + p₂ ∧ p₁ = m₁ ∧ p₂ = m₂ := by omega
  obtain ⟨_, _, _, _, hpa, hpb, _, rfl⟩ := ContextFreeGrammar.relatesInSteps_append_split
    (u := t₁.map Symbol.terminal) (v := [.nonterminal A] ++ t₂.map Symbol.terminal)
    (by simpa [List.append_assoc] using hp)
  obtain ⟨hpa_eq, rfl⟩ := ContextFreeGrammar.relatesInSteps_map_terminal_iff.mp hpa
  obtain ⟨pc, _, mc, _, hpc, hpd, _, rfl⟩ := ContextFreeGrammar.relatesInSteps_append_split
    (u := [.nonterminal A]) (v := t₂.map Symbol.terminal) hpb
  obtain ⟨hpd_eq, rfl⟩ := ContextFreeGrammar.relatesInSteps_map_terminal_iff.mp hpd
  obtain rfl : mc = p₁ := by omega
  exact ⟨pc, q, hpc, hq, by simp [hpa_eq, hpd_eq, List.append_assoc]⟩

/-- Combine two independent derivations from `A` and `B` inside `t₁ ++ [A] ++ t₂ ++ [B]`. -/
private theorem relatesInSteps_build_two_nonterminals {g : ContextFreeGrammar T}
    {t₁ t₂ : List T} {A B : g.NT} {vA vB : List (Symbol T g.NT)} {m₁ m₂ : ℕ}
    (hA : Relation.RelatesInSteps g.Produces [.nonterminal A] vA m₁)
    (hB : Relation.RelatesInSteps g.Produces [.nonterminal B] vB m₂) :
    Relation.RelatesInSteps g.Produces
      (t₁.map Symbol.terminal ++ [.nonterminal A] ++ t₂.map Symbol.terminal ++ [.nonterminal B])
      (t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ vB) (m₁ + m₂) :=
  (hA.map (t₁.map Symbol.terminal ++ · ++ t₂.map Symbol.terminal ++ [.nonterminal B])
    fun _ _ hp => ((hp.append_left _).append_right _).append_right _).trans
    (hB.map (t₁.map Symbol.terminal ++ vA ++ t₂.map Symbol.terminal ++ ·)
      fun _ _ hp => hp.append_left _)

/-- Stepping through a deterministic linear nonterminal chain `chain 0 → ... → chain n` followed by
an exit predicate `P` at `Fin.last n` takes `n + 1` steps from `chain 0`. -/
private theorem relatesInSteps_linear_chain {g : ContextFreeGrammar T} {n : ℕ}
    (chain : Fin (n + 1) → g.NT) (P : List (Symbol T g.NT) → Prop)
    (hstep : ∀ (j : Fin n) v, g.Produces [.nonterminal (chain j.castSucc)] v ↔
      v = [.nonterminal (chain j.succ)])
    (hlast : ∀ v, g.Produces [.nonterminal (chain (Fin.last n))] v ↔ P v)
    {v : List (Symbol T g.NT)} :
    Relation.RelatesInSteps g.Produces [.nonterminal (chain 0)] v (n + 1) ↔ P v := by
  suffices ∀ j : Fin (n + 1),
      Relation.RelatesInSteps g.Produces [.nonterminal (chain j)] v (n + 1 - j.val) ↔ P v from
    this 0
  intro j
  refine Fin.reverseInduction ?_ (fun i ih => ?_) j
  · simp only [Fin.val_last, Nat.add_sub_cancel_left, Relation.RelatesInSteps.succ'_iff,
      Relation.RelatesInSteps.zero_iff, exists_eq_right, hlast]
  · rw [show n + 1 - i.castSucc.val = (n + 1 - i.succ.val) + 1 by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega,
      Relation.RelatesInSteps.succ'_iff]
    simpa [hstep i] using ih

private theorem aba0_produces_iff {a b : T} {m : ℕ}
    {A : ((abaCD a b m).component (0 : Fin 2)).NT}
    {v : List (Symbol T ((abaCD a b m).component (0 : Fin 2)).NT)} :
    ((abaCD a b m).component (0 : Fin 2)).Produces [.nonterminal A] v ↔
      (A = .b'Sym ∧ v = [.nonterminal .bSym]) ∨
      (A = .sChain (Fin.last (m + 1)) ∧ v = [.nonterminal (.aChain 0), .nonterminal .bSym]) ∨
      (A = .a'Chain (Fin.last m) ∧ v = [.nonterminal (.aChain 0)]) ∨
      (∃ j : Fin (m + 1), A = .sChain j.castSucc ∧ v = [.nonterminal (.sChain j.succ)]) ∨
      (∃ j : Fin m, A = .a'Chain j.castSucc ∧ v = [.nonterminal (.a'Chain j.succ)]) := by
  rw [ContextFreeGrammar.produces_nonterminal_iff]
  refine ⟨fun ⟨r, hr, hri, hv⟩ => ?_, fun h => ?_⟩
  · rcases (mem_abaRules0_iff r).mp hr with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp_all
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;>
      exact ⟨⟨_, _⟩, (mem_abaRules0_iff _).mpr (by simp), rfl, rfl⟩

private theorem aba1_produces_iff {a b : T} {m : ℕ}
    {A : ((abaCD a b m).component (1 : Fin 2)).NT}
    {v : List (Symbol T ((abaCD a b m).component (1 : Fin 2)).NT)} :
    ((abaCD a b m).component (1 : Fin 2)).Produces [.nonterminal A] v ↔
      (A = .bSym ∧ (v = [.terminal a, .nonterminal .b'Sym] ∨ v = [.terminal a])) ∨
      (A = .aChain (Fin.last m) ∧
        (v = [.terminal a, .nonterminal (.a'Chain 0), .terminal b] ∨
          v = [.terminal a, .terminal b])) ∨
      (∃ j : Fin m, A = .aChain j.castSucc ∧ v = [.nonterminal (.aChain j.succ)]) := by
  rw [ContextFreeGrammar.produces_nonterminal_iff]
  refine ⟨fun ⟨r, hr, hri, hv⟩ => ?_, fun h => ?_⟩
  · rcases (mem_abaRules1_iff r).mp hr with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;>
      simp_all
  · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨j, rfl, rfl⟩ <;>
      exact ⟨⟨_, _⟩, (mem_abaRules1_iff _).mpr (by simp), rfl, rfl⟩

private theorem abaCD_comp0_sChain {a b : T} {m : ℕ} {v : List (Symbol T (AbaNT m))} :
    Relation.RelatesInSteps ((abaCD a b m).component (0 : Fin 2)).Produces
      [.nonterminal (.sChain 0)] v (m + 2) ↔
    v = [.nonterminal (.aChain 0), .nonterminal .bSym] :=
  relatesInSteps_linear_chain (g := (abaCD a b m).component (0 : Fin 2)) AbaNT.sChain
    (· = [.nonterminal (.aChain 0), .nonterminal .bSym])
    (fun j v => by
      rw [aba0_produces_iff]
      simp [Fin.castSucc_ne_last, Fin.castSucc_inj])
    (fun v => by
      rw [aba0_produces_iff]
      simp [fun j => (Fin.castSucc_ne_last j).symm])

private theorem abaCD_comp0_a'Chain {a b : T} {m : ℕ} {v : List (Symbol T (AbaNT m))} :
    Relation.RelatesInSteps ((abaCD a b m).component (0 : Fin 2)).Produces
      [.nonterminal (.a'Chain 0)] v (m + 1) ↔
    v = [.nonterminal (.aChain 0)] :=
  relatesInSteps_linear_chain (g := (abaCD a b m).component (0 : Fin 2)) AbaNT.a'Chain
    (· = [.nonterminal (.aChain 0)])
    (fun j v => by
      rw [aba0_produces_iff]
      simp [Fin.castSucc_ne_last, Fin.castSucc_inj])
    (fun v => by
      rw [aba0_produces_iff]
      simp [fun j => (Fin.castSucc_ne_last j).symm])

private theorem abaCD_comp0_b'Sym {a b : T} {m : ℕ} {v : List (Symbol T (AbaNT m))} :
    Relation.RelatesInSteps ((abaCD a b m).component (0 : Fin 2)).Produces
      [.nonterminal .b'Sym] v 1 ↔ v = [.nonterminal .bSym] := by
  simp only [Relation.RelatesInSteps.succ'_iff, Relation.RelatesInSteps.zero_iff, exists_eq_right]
  rw [aba0_produces_iff]
  simp

private theorem abaCD_comp1_aChain {a b : T} {m : ℕ} {v : List (Symbol T (AbaNT m))} :
    Relation.RelatesInSteps ((abaCD a b m).component (1 : Fin 2)).Produces
      [.nonterminal (.aChain 0)] v (m + 1) ↔
    v = [.terminal a, .nonterminal (.a'Chain 0), .terminal b] ∨ v = [.terminal a, .terminal b] :=
  relatesInSteps_linear_chain (g := (abaCD a b m).component (1 : Fin 2)) AbaNT.aChain
    (fun v =>
      v = [.terminal a, .nonterminal (.a'Chain 0), .terminal b] ∨ v = [.terminal a, .terminal b])
    (fun j v => by
      rw [aba1_produces_iff]
      simp [Fin.castSucc_ne_last, Fin.castSucc_inj])
    (fun v => by
      rw [aba1_produces_iff]
      simp [fun j => (Fin.castSucc_ne_last j).symm])

private theorem abaCD_comp1_bSym {a b : T} {m : ℕ} {v : List (Symbol T (AbaNT m))} :
    Relation.RelatesInSteps ((abaCD a b m).component (1 : Fin 2)).Produces
      [.nonterminal .bSym] v 1 ↔
    v = [.terminal a, .nonterminal .b'Sym] ∨ v = [.terminal a] := by
  simp only [Relation.RelatesInSteps.succ'_iff, Relation.RelatesInSteps.zero_iff, exists_eq_right]
  rw [aba1_produces_iff]
  simp

private def abaWord (a b : T) (m n : ℕ) (x y : List (Symbol T (AbaNT m))) :
    List (Symbol T (AbaNT m)) :=
  (List.replicate n a).map Symbol.terminal ++ x ++
    (List.replicate n b ++ List.replicate n a).map Symbol.terminal ++ y

private theorem abaWord_succ (a b : T) (m n : ℕ) (x y : List (Symbol T (AbaNT m))) :
    abaWord a b m n ([.terminal a] ++ x ++ [.terminal b]) ([.terminal a] ++ y) =
      abaWord a b m (n + 1) x y := by
  simp only [abaWord, List.replicate_succ' (n := n) (a := a),
    List.replicate_succ (n := n) (a := b), List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append]

@[local simp]
private theorem pot_abaWord {a b : T} {m n : ℕ} (i : Fin 2) (x y : List (Symbol T (AbaNT m))) :
    ((abaWord a b m n x y).map (pot i)).sum = (x.map (pot i)).sum + (y.map (pot i)).sum := by
  simp [abaWord, pot]

private theorem abaCD_atLeast_sound {a b : T} (m : ℕ) :
    (abaCD a b m).language (.atLeast (m + 2)) ≤ Language.aba a b := by
  intro w hw
  have hinv {v} (hv : (abaCD a b m).Derives (.atLeast (m + 2)) [.nonterminal (.sChain 0)] v) :
      v = [.nonterminal (.sChain 0)] ∨
      (∃ n, v = abaWord a b m n [.nonterminal (.aChain 0)] [.nonterminal .bSym]) ∨
      (∃ n, v = abaWord a b m n [.nonterminal (.a'Chain 0)] [.nonterminal .b'Sym]) ∨
      (∃ n, 1 ≤ n ∧ v = abaWord a b m n [] []) ∨
      ((∀ i : Fin 2, (v.map (pot i)).sum < m + 2) ∧ ∃ A : AbaNT m, Symbol.nonterminal A ∈ v) := by
    induction hv with
    | refl => exact Or.inl rfl
    | @tail u v _ hstep ih =>
      obtain ⟨i, s, hms, hs⟩ := hstep
      have hpot := pot_relatesInSteps (pot_step i) hs
      have hlt : (u.map (pot i)).sum < m + 2 → False := fun _ => by omega
      rcases ih with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, hn1, rfl⟩ | ⟨hdead, _⟩
      · match i with
        | ⟨0, _⟩ =>
          have hsum : (([.nonterminal (.sChain 0)] : List (Symbol T (AbaNT m))).map
              (pot ⟨0, by decide⟩)).sum = m + 2 := by simp [pot]
          obtain rfl : s = m + 2 := by omega
          exact Or.inr (Or.inl ⟨0, by simpa [abaWord] using abaCD_comp0_sChain.mp hs⟩)
        | ⟨1, _⟩ => exact (hlt (by simp [pot])).elim
      · match i with
        | ⟨0, _⟩ => exact (hlt (by simp [pot])).elim
        | ⟨1, _⟩ =>
          obtain ⟨vA, vB, hA, hB, rfl⟩ := relatesInSteps_split_two_nonterminals
            (p₁ := m + 1) (p₂ := 1) (pot_step 1) (fun _ => rfl) (by simp [pot]) (by simp [pot])
            (by omega) hs
          rcases abaCD_comp1_aChain.mp hA with rfl | rfl <;>
            rcases abaCD_comp1_bSym.mp hB with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨n + 1,
              abaWord_succ a b m n [.nonterminal (.a'Chain 0)] [.nonterminal .b'Sym]⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨fun | ⟨0, _⟩ | ⟨1, _⟩ => by simp [pot], .a'Chain 0, by simp⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨fun | ⟨0, _⟩ | ⟨1, _⟩ => by simp [pot], .b'Sym, by simp⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n + 1, Nat.succ_pos n,
              abaWord_succ a b m n [] []⟩)))
      · match i with
        | ⟨0, _⟩ =>
          obtain ⟨vA, vB, hA, hB, rfl⟩ := relatesInSteps_split_two_nonterminals
            (p₁ := m + 1) (p₂ := 1) (pot_step 0) (fun _ => rfl) (by simp [pot]) (by simp [pot])
            (by omega) hs
          rw [abaCD_comp0_a'Chain.mp hA, abaCD_comp0_b'Sym.mp hB]
          exact Or.inr (Or.inl ⟨n, rfl⟩)
        | ⟨1, _⟩ => exact (hlt (by simp [pot])).elim
      · exact (hlt (by simp)).elim
      · exact (hlt (hdead i)).elim
  rcases hinv hw with h | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, hn1, ht⟩ | ⟨_, _, hA⟩
  · cases w <;> simp at h
  · exact absurd (h ▸ (by simp [abaWord] : Symbol.nonterminal (AbaNT.bSym : AbaNT m) ∈
      abaWord a b m n [.nonterminal (.aChain 0)] [.nonterminal .bSym])) (by simp)
  · exact absurd (h ▸ (by simp [abaWord] : Symbol.nonterminal (AbaNT.b'Sym : AbaNT m) ∈
      abaWord a b m n [.nonterminal (.a'Chain 0)] [.nonterminal .b'Sym])) (by simp)
  · exact ⟨n, hn1, List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
      (by simpa [abaWord, List.append_assoc] using ht)⟩
  · simp at hA

private theorem abaCD_exact_complete {a b : T} (m : ℕ) :
    Language.aba a b ≤ (abaCD a b m).language (.exact (m + 2)) := by
  rintro w ⟨n, hn1, rfl⟩
  have hstep2 {i : Fin 2} {r : ℕ} {A B : AbaNT m} {vA vB}
      (hA : Relation.RelatesInSteps ((abaCD a b m).component i).Produces
        [.nonterminal A] vA (m + 1))
      (hB : Relation.RelatesInSteps ((abaCD a b m).component i).Produces [.nonterminal B] vB 1) :
      (abaCD a b m).PhaseStep (.exact (m + 2)) i
        (abaWord a b m r [.nonterminal A] [.nonterminal B]) (abaWord a b m r vA vB) := by
    change Relation.RelatesInSteps _ _ _ ((m + 1) + 1)
    exact relatesInSteps_build_two_nonterminals hA hB
  have hreach (r : ℕ) : (abaCD a b m).Derives (.exact (m + 2)) [.nonterminal (.sChain 0)]
      (abaWord a b m r [.nonterminal (.aChain 0)] [.nonterminal .bSym]) :=
    Nat.rec
      (.single ⟨0, by simpa [CDGrammarSystem.PhaseStep, abaWord] using abaCD_comp0_sChain.mpr rfl⟩)
      (fun r ih =>
        (ih.tail ⟨1, abaWord_succ a b m r [.nonterminal (.a'Chain 0)] [.nonterminal .b'Sym] ▸
          hstep2 (abaCD_comp1_aChain.mpr (Or.inl rfl)) (abaCD_comp1_bSym.mpr (Or.inl rfl))⟩).tail
          ⟨0, hstep2 (abaCD_comp0_a'Chain.mpr rfl) (abaCD_comp0_b'Sym.mpr rfl)⟩) r
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hfin : (abaCD a b m).PhaseStep (.exact (m + 2)) 1
      (abaWord a b m r [.nonterminal (.aChain 0)] [.nonterminal .bSym])
      (abaWord a b m (r + 1) [] []) :=
    abaWord_succ a b m r [] [] ▸
      hstep2 (abaCD_comp1_aChain.mpr (Or.inr rfl)) (abaCD_comp1_bSym.mpr (Or.inr rfl))
  change (abaCD a b m).Derives (.exact (m + 2)) _ _
  simpa [abaWord, List.append_assoc] using (hreach r).tail ⟨1, hfin⟩

private theorem abaCD_exact_le_atLeast {a b : T} (m : ℕ) :
    (abaCD a b m).language (.exact (m + 2)) ≤ (abaCD a b m).language (.atLeast (m + 2)) :=
  fun _ hw => Relation.ReflTransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨i, m + 2, le_rfl, hi⟩) _ _ hw

/-- For every `k ≥ 2`, `{a^n b^n a^n | n ≥ 1}` lies in `CD_2(=k)`. -/
theorem aba_mem_cdLanguageClass_two_exact (a b : T) {k : ℕ} (hk : 2 ≤ k) :
    Language.aba a b ∈ CDLanguageClass T 2 (.exact k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨abaCD a b m, rfl, le_antisymm ((abaCD_exact_le_atLeast m).trans (abaCD_atLeast_sound m))
    (abaCD_exact_complete m)⟩

/-- For every `k ≥ 2`, `{a^n b^n a^n | n ≥ 1}` lies in `CD_2(≥k)`. -/
theorem aba_mem_cdLanguageClass_two_atLeast (a b : T) {k : ℕ} (hk : 2 ≤ k) :
    Language.aba a b ∈ CDLanguageClass T 2 (.atLeast k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨abaCD a b m, rfl, le_antisymm (abaCD_atLeast_sound m)
    ((abaCD_exact_complete m).trans (abaCD_exact_le_atLeast m))⟩

/-- **Strict separation in `=k`-mode (`k ≥ 2`)** [DassowPaunRozenberg1997, §3.3]: over any
nontrivial terminal alphabet `T`, `CD_1(=k) ⊂ CD_2(=k)`. -/
theorem cdLanguageClass_one_exact_ssubset_two [Nontrivial T] {k : ℕ} (hk : 2 ≤ k) :
    CDLanguageClass T 1 (.exact k) ⊂ CDLanguageClass T 2 (.exact k) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) _, fun heq => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : Language.aba a b ∈ CDLanguageClass T 1 (.exact k) :=
    heq ▸ aba_mem_cdLanguageClass_two_exact a b hk
  rw [cdLanguageClass_one_exact (by omega)] at hmem
  exact Language.not_isContextFree_aba hab hmem

/-- **Strict separation in `≥k`-mode (`k ≥ 2`)** [DassowPaunRozenberg1997, §3.3]: over any
nontrivial terminal alphabet `T`, `CD_1(≥k) ⊂ CD_2(≥k)`. -/
theorem cdLanguageClass_one_atLeast_ssubset_two [Nontrivial T] {k : ℕ} (hk : 2 ≤ k) :
    CDLanguageClass T 1 (.atLeast k) ⊂ CDLanguageClass T 2 (.atLeast k) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) _, fun heq => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : Language.aba a b ∈ CDLanguageClass T 1 (.atLeast k) :=
    heq ▸ aba_mem_cdLanguageClass_two_atLeast a b hk
  rw [cdLanguageClass_one_atLeast] at hmem
  exact Language.not_isContextFree_aba hab hmem

end DegreeTwoSeparation

end Cslib
