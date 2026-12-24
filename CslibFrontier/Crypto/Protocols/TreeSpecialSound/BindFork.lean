/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.CoordFork
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Call Binding Forker (`bindFork`) for Aggregation Rounds

Original explicit-constant probabilistic extractor for a single random-linear-combination (RLC)
aggregation round, extending `CslibFrontier.Crypto.Protocols.TreeSpecialSound.CoordFork` and
motivated by the aggregation-round extractors of [BeullensSeiler2023] (locator not verified) and
the single-round without-replacement sampling game of [AFK2022] (*J. Cryptol.* 36:36 (2023)
open-access extended version, Section 2.7, printed/PDF pp. 15-16, Lemma 1 on p. 15, and Section 3,
printed/PDF pp. 16-21, Figure 2 and Lemma 2 on pp. 17-19; no theorem is directly transcribed).

Given a randomized cost-tracking sub-extractor `sub : X → PMF (Option (B ⊕ E) × ℕ)` returning
either a committed bundle `b : B` or a break `e : E`:

1. Sample `x₀ ← X` uniformly and run `sub x₀`.
2. If it returns `some (.inl b₀)` with `isGood b₀ = true`, or `some (.inr e)`, return immediately.
3. If it returns `some (.inl b₀)` with `isGood b₀ = false`, run `fiberScan 1 sub x₀` to obtain one
   additional succeeding challenge `x₁ ∈ X \ {x₀}` in uniformly random order and apply
   `collide b₀ b₁` to extract a binding break `e : E` whenever `x₁ ∉ bad b₀`.

Whenever every bad bundle `b₀` produced at `x₀` satisfies `x₀ ∈ bad b₀` and `|bad b₀| ≤ Bmax`, we
obtain:

* success probability at least `(𝔼 x, extSuccProb (sub x)) - Bmax / |X|` (with no cost-cap
  hypothesis), and
* expected run count at most `2 * (𝔼 x, extExpCost (sub x))` whenever `sub` has a hard worst-case
  cost cap `M`.

An inline private example at the end of the file checks `X = Fin 4`, `Bmax = 1`, and a unit-cost
sub-extractor succeeding on `3` of `4` challenges (`1` good, `2` bad), yielding
`1 / 2 ≤ extSuccProb`, `extExpCost ≤ 2`, support soundness, and worst-case cost `≤ 4`.

## Scope

* **Cost-cap hypothesis on expected cost:** `bindFork_expCost_le` requires a hard support cap `M`
  on `sub`'s cost counter (inherited from `fiberScan_cost_avg_le`). `le_bindFork_prob` imposes no
  cost-cap hypothesis, and `bindFork_cost_le` gives the hard cap `|X| * M`.
* **No protocol-specific algebra:** this module is purely combinatorial/probabilistic over an
  arbitrary finite nonempty challenge type `X`; concrete RLC bad-set bounds and collision
  extractors live in downstream protocol modules (such as the LaBRADOR fold stack, #16535).
* **Source correspondence:** original explicit-constant construction and bounds motivated by
  [BeullensSeiler2023] (locator not verified, so exact constant correspondence with
  [BeullensSeiler2023] is not claimed) and the single-round without-replacement sampling game of
  [AFK2022] (*J. Cryptol.* 36:36 (2023) open-access extended version, Section 2.7, printed/PDF
  pp. 15-16, Lemma 1 on p. 15, and Section 3, printed/PDF pp. 16-21, Figure 2 and Lemma 2 on
  pp. 17-19).

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.bindFork`: two-call binding forker over a finite
  nonempty challenge type `X` (kept opaque behind its four theorems below).

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.bindFork_sound`: support soundness (every returned
  bundle satisfies `Q`, every returned break satisfies `R`).
* `Cslib.Crypto.Protocols.TreeSpecialSound.bindFork_cost_le`: hard worst-case cost cap `|X| * M`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.bindFork_expCost_le`: expected cost at most
  `2 * 𝔼 x, extExpCost (sub x)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.le_bindFork_prob`: success probability at least
  `(𝔼 x, extSuccProb (sub x)) - Bmax / |X|`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [T. Attema, S. Fehr, and M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.7 (negative hypergeometric distribution, printed/PDF pp. 15-16;
  Lemma 1 on p. 15) and Section 3 (abstract without-replacement sampling game, printed/PDF
  pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. First-hit bound on a uniform `TailPerm` -/

private def scanOneHead {X α : Type} (l : ScanResult X α 1) : X × α :=
  l.val[0]'(by rw [l.property.1]; decide)

private theorem scanOneHead_mem {X α : Type} (l : ScanResult X α 1) :
    scanOneHead l ∈ l.val :=
  List.getElem_mem _

private def firstKey {X α : Type} (o : Option (ScanResult X α 1) × ℕ) : Option X :=
  o.1.map fun l => (scanOneHead l).1

private def tailGoodCount {X : Type} [Fintype X] [DecidableEq X]
    (x₀ : X) (ω : X → Bool) : ℕ :=
  ((Finset.univ.filter fun x : X => ω x = true).erase x₀).card

private theorem tailGoodCount_update {X : Type} [Fintype X] [DecidableEq X]
    (x₀ : X) (ω : X → Bool) (v : Bool) :
    tailGoodCount x₀ (Function.update ω x₀ v) = tailGoodCount x₀ ω := by
  dsimp only [tailGoodCount]
  congr 1
  ext x
  by_cases hx : x = x₀ <;> simp [hx]

private theorem tailGoodCount_add_one {X : Type} [Fintype X] [DecidableEq X]
    (x₀ : X) (ω : X → Bool) (hx : ω x₀ = true) :
    tailGoodCount x₀ ω + 1 = (Finset.univ.filter fun x : X => ω x = true).card := by
  have hmem : x₀ ∈ Finset.univ.filter fun x : X => ω x = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [tailGoodCount, Finset.card_erase_of_mem hmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x₀, hmem⟩)

private theorem card_tailPerm_find?_eq {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    {x₀ a b : X} (ω : X → Bool) (ha0 : a ≠ x₀) (hb0 : b ≠ x₀) (hωab : ω a = ω b) :
    (Finset.univ.filter fun π : TailPerm X x₀ =>
        (List.ofFn π.val).tail.find? ω = some a).card =
      (Finset.univ.filter fun π : TailPerm X x₀ =>
        (List.ofFn π.val).tail.find? ω = some b).card := by
  have hω : ω ∘ Equiv.swap a b = ω := funext fun x => by
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp [*]
  let e : TailPerm X x₀ ≃ TailPerm X x₀ :=
    Function.Involutive.toPerm
      (fun π => ⟨π.val.trans (Equiv.swap a b), by
        rw [Equiv.trans_apply, π.property, Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm]⟩)
      (fun π => Subtype.ext (Equiv.ext fun i => by simp))
  refine Finset.card_equiv e fun π => ?_
  have hfind : (List.ofFn (e π).val).tail.find? ω =
      ((List.ofFn π.val).tail.find? ω).map (Equiv.swap a b) := by
    change (List.ofFn (Equiv.swap a b ∘ π.val)).tail.find? ω = _
    rw [← List.map_ofFn, ← List.map_tail, List.find?_map, hω]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfind, Option.map_eq_some_iff]
  exact ⟨fun h => ⟨a, h, Equiv.swap_apply_left a b⟩, fun ⟨z, hz, hzb⟩ => by
    rwa [show z = a by simpa using congrArg (Equiv.swap a b) hzb] at hz⟩

private theorem tailPerm_find?_in_set_le {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (x₀ : X) (ω : X → Bool) (S : Finset X) (hx₀ : x₀ ∈ S) :
    (𝔼 π : TailPerm X x₀,
        match (List.ofFn π.val).tail.find? ω with
        | none => (1 : ℝ)
        | some x => if x ∈ S then (1 : ℝ) else 0) ≤
      (S.card : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ) := by
  set A : Finset X := (Finset.univ.filter fun x : X => ω x = true).erase x₀
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  change _ ≤ (S.card : ℝ) / ((A.card + 1 : ℕ) : ℝ)
  by_cases hsmall : A.card ≤ S.card - 1
  · refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun π _ => ?_).trans ?_
    · cases (List.ofFn π.val).tail.find? ω with
      | none => exact le_rfl
      | some _ => dsimp only; split_ifs <;> norm_num
    · rw [Finset.expect_const Finset.univ_nonempty, one_le_div (by positivity)]
      exact_mod_cast (by omega : A.card + 1 ≤ S.card)
  · have hApos : 0 < A.card := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hApos
    obtain ⟨ha₀0, hωa₀⟩ := Finset.mem_erase.mp ha₀
    let emb : X ↪ Option X := ⟨some, Option.some_injective X⟩
    let fib (a : X) := Finset.univ.filter fun π : TailPerm X x₀ =>
      (List.ofFn π.val).tail.find? ω = some a
    have hfib_eq : ∀ a ∈ A, (fib a).card = (fib a₀).card := fun a ha =>
      let ⟨ha0, hωa⟩ := Finset.mem_erase.mp ha
      card_tailPerm_find?_eq ω ha0 ha₀0
        ((Finset.mem_filter.mp hωa).2.trans (Finset.mem_filter.mp hωa₀).2.symm)
    have hmemA (π : TailPerm X x₀) : (List.ofFn π.val).tail.find? ω ∈ A.map emb := by
      cases hf : (List.ofFn π.val).tail.find? ω with
      | none =>
        have hall := List.mem_ofFn.mpr ⟨π.val.symm a₀, Equiv.apply_symm_apply _ _⟩
        rw [list_ofFn_eq_cons_tail, π.property, List.mem_cons] at hall
        exact (List.find?_eq_none.mp hf _ (hall.resolve_left ha₀0)
          (Finset.mem_filter.mp hωa₀).2).elim
      | some x =>
        have hnd := List.nodup_ofFn.mpr π.val.injective
        rw [list_ofFn_eq_cons_tail, π.property] at hnd
        exact Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨fun he =>
          (List.nodup_cons.mp hnd).1 (by simpa only [he] using List.mem_of_find?_eq_some hf),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.find?_some hf⟩⟩, rfl⟩
    have htot : Fintype.card (TailPerm X x₀) = A.card * (fib a₀).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (t := A.map emb)
        (fun π _ => hmemA π), Finset.sum_map]
      exact (Finset.sum_congr rfl hfib_eq).trans (by rw [Finset.sum_const, smul_eq_mul])
    have hsum : ∑ π : TailPerm X x₀, (match (List.ofFn π.val).tail.find? ω with
          | none => (1 : ℝ) | some x => if x ∈ S then (1 : ℝ) else 0) =
        ((A ∩ S).card : ℝ) * (fib a₀).card := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := A.map emb) (fun π _ => hmemA π), Finset.sum_map]
      refine (Finset.sum_congr (g := fun a => if a ∈ S then ((fib a₀).card : ℝ) else 0)
        rfl fun a ha => ?_).trans
        (by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter])
      change ∑ π ∈ fib a, _ = _
      rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
        Finset.sum_const, nsmul_eq_mul, hfib_eq a ha]
      by_cases haS : a ∈ S <;> simp [haS]
    have hfib_ne : ((fib a₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 =>
      Fintype.card_ne_zero (α := TailPerm X x₀) (by rw [htot, h0, mul_zero])
    have hAS : (A ∩ S).card ≤ S.card - 1 :=
      (Finset.card_le_card fun _ hx => let ⟨hA, hS⟩ := Finset.mem_inter.mp hx
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hA).1, hS⟩).trans_eq
        (Finset.card_erase_of_mem hx₀)
    rw [Fintype.expect_eq_sum_div_card, hsum, htot, Nat.cast_mul, mul_div_mul_right _ _ hfib_ne,
      div_le_div_iff₀ (Nat.cast_pos.mpr hApos) (by positivity)]
    exact_mod_cast (by
      zify [hSpos] at hAS hsmall ⊢
      nlinarith : (A ∩ S).card * (A.card + 1) ≤ S.card * A.card)

/-! ### 2. `bindFork` definition, soundness, and cost -/

private noncomputable def bindForkAt {X B E : Type} [Fintype X] [DecidableEq X]
    (sub : X → PMF (Option (B ⊕ E) × ℕ)) (isGood : B → Bool) (collide : B → B → Option E)
    (x₀ : X) : PMF (Option (B ⊕ E) × ℕ) := do
  let o₀ ← sub x₀
  match o₀.1 with
  | none => return (none, o₀.2)
  | some (.inr e) => return (some (.inr e), o₀.2)
  | some (.inl b₀) =>
      if isGood b₀ then return (some (.inl b₀), o₀.2)
      else (fiberScan 1 sub x₀).map fun o₁ =>
        (match o₁.1 with
         | none => none
         | some l => match (scanOneHead l).2 with
             | .inr e₁ => some (.inr e₁)
             | .inl b₁ => (collide b₀ b₁).map Sum.inr,
         o₀.2 + o₁.2)

/-- Two-call binding forker for aggregation rounds: draws a uniform `x₀ : X`, runs `sub x₀`, and on
a bad bundle `b₀` (`isGood b₀ = false`) runs `fiberScan 1 sub x₀` to obtain a second distinct
succeeding challenge and invoke `collide b₀`. Kept opaque behind `bindFork_sound`,
`bindFork_cost_le`, `bindFork_expCost_le`, and `le_bindFork_prob`. -/
noncomputable def bindFork {X B E : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (sub : X → PMF (Option (B ⊕ E) × ℕ)) (isGood : B → Bool) (collide : B → B → Option E) :
    PMF (Option (B ⊕ E) × ℕ) := do
  let x₀ ← PMF.uniformOfFintype X
  bindForkAt sub isGood collide x₀

/-- Support soundness of `bindFork`: every returned bundle satisfies `Q` and every returned break
satisfies `R`. -/
theorem bindFork_sound {X B E : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    {sub : X → PMF (Option (B ⊕ E) × ℕ)} {isGood : B → Bool} {collide : B → B → Option E}
    {P : X → B → Prop} {Q : B → Prop} {R : E → Prop}
    (hSub : ∀ x r d, (some r, d) ∈ (sub x).support →
      match r with | .inl b => P x b | .inr e => R e)
    (hGood : ∀ x b, P x b → isGood b = true → Q b)
    (hCol : ∀ x₀ b₀ x₁ b₁ e, P x₀ b₀ → isGood b₀ = false → P x₁ b₁ → x₁ ≠ x₀ →
      collide b₀ b₁ = some e → R e)
    {r : B ⊕ E} {d : ℕ} (hm : (some r, d) ∈ (bindFork sub isGood collide).support) :
    match r with | .inl b => Q b | .inr e => R e := by
  dsimp only [bindFork, bindForkAt] at hm
  supp_cases hm with ⟨x₀, ⟨o₀, d₀⟩, ho₀, hrest⟩
  rcases o₀ with _ | (b₀ | e)
  · simp at hrest
  · have hs0 : P x₀ b₀ := hSub x₀ (.inl b₀) d₀ ho₀
    dsimp only at hrest
    by_cases hg : isGood b₀ = true
    · simp only [hg, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq,
        Option.some.injEq] at hrest
      exact hrest.1 ▸ hGood x₀ b₀ hs0 hg
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hrest
      obtain ⟨⟨o₁, d₁⟩, ho₁, heq⟩ := hrest
      rcases o₁ with _ | l
      · simp at heq
      · obtain ⟨hne1, h1⟩ := fiberScan_sound (f := sub)
          (P := fun x v => match v with | .inl b => P x b | .inr e => R e)
          hSub ho₁ (scanOneHead l) (scanOneHead_mem l)
        cases hh : (scanOneHead l).2 with
        | inr e₁ =>
          rw [hh] at h1
          simp only [hh, Prod.mk.injEq, Option.some.injEq] at heq
          exact heq.1 ▸ h1
        | inl b₁ =>
          rw [hh] at h1
          cases hc : collide b₀ b₁ with
          | none => simp [hh, hc] at heq
          | some e =>
            simp only [hh, hc, Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
            exact heq.1 ▸ hCol x₀ b₀ (scanOneHead l).1 b₁ e hs0
              (Bool.eq_false_iff.mpr hg) h1 hne1 hc
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hrest
    exact hrest.1 ▸ hSub x₀ (.inr e) d₀ ho₀

private theorem bindForkAt_cost_le {X B E : Type} [Fintype X] [DecidableEq X]
    {M : ℕ} {sub : X → PMF (Option (B ⊕ E) × ℕ)} {isGood : B → Bool}
    {collide : B → B → Option E} (hM : ∀ x o d, (o, d) ∈ (sub x).support → d ≤ M)
    (x₀ : X) {o : Option (B ⊕ E)} {d : ℕ}
    (hm : (o, d) ∈ (bindForkAt sub isGood collide x₀).support) :
    d ≤ Fintype.card X * M := by
  have h1 : 1 + (Fintype.card X - 1) = Fintype.card X := by
    have := Fintype.card_pos_iff.mpr ⟨x₀⟩; omega
  have hleM : M ≤ Fintype.card X * M := by
    rw [← h1, add_mul, one_mul]; exact Nat.le_add_right _ _
  dsimp only [bindForkAt] at hm
  supp_cases hm with ⟨⟨o₀, d₀⟩, ho₀, hrest⟩
  have hd₀ := hM x₀ o₀ d₀ ho₀
  rcases o₀ with _ | (b₀ | _)
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
    exact hrest.2 ▸ hd₀.trans hleM
  · dsimp only at hrest
    by_cases hg : isGood b₀ = true
    · simp only [hg, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
      exact hrest.2 ▸ hd₀.trans hleM
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hrest
      obtain ⟨⟨_, d₁⟩, ho₁, heq⟩ := hrest
      rw [← (Prod.mk.inj heq).2, ← h1, add_mul, one_mul]
      exact Nat.add_le_add hd₀ (fiberScan_cost_le hM ho₁)
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
    exact hrest.2 ▸ hd₀.trans hleM

/-- Hard worst-case cost cap for `bindFork`: at most `|X| * M` whenever every run of `sub` has cost
at most `M`. -/
theorem bindFork_cost_le {X B E : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    {M : ℕ} {sub : X → PMF (Option (B ⊕ E) × ℕ)} {isGood : B → Bool}
    {collide : B → B → Option E} (hM : ∀ x o d, (o, d) ∈ (sub x).support → d ≤ M)
    {o : Option (B ⊕ E)} {d : ℕ} (hm : (o, d) ∈ (bindFork sub isGood collide).support) :
    d ≤ Fintype.card X * M := by
  dsimp only [bindFork] at hm
  supp_cases hm with ⟨x₀, hx⟩
  exact bindForkAt_cost_le hM x₀ hx

private theorem bindForkAt_expCost_le {X B E : Type} [Fintype X] [DecidableEq X]
    {M : ℕ} (sub : X → PMF (Option (B ⊕ E) × ℕ)) (isGood : B → Bool)
    (collide : B → B → Option E) (hM : ∀ x o d, (o, d) ∈ (sub x).support → d ≤ M) (x₀ : X) :
    extExpCost (bindForkAt sub isGood collide x₀) ≤
      extExpCost (sub x₀) + extSuccProb (sub x₀) * extExpCost (fiberScan 1 sub x₀) := by
  have hfsTop : extExpCostE (fiberScan 1 sub x₀) ≠ ⊤ :=
    extExpCostE_ne_top (M := (Fintype.card X - 1) * M) fun _ _ hm => fiberScan_cost_le hM hm
  have hE : extExpCostE (bindForkAt sub isGood collide x₀) ≤
      extExpCostE (sub x₀) +
        ((sub x₀).map fun o => o.1.isSome) true * extExpCostE (fiberScan 1 sub x₀) := by
    dsimp only [bindForkAt]
    rw [monad_bind_eq_bind, extExpCostE_bind]
    calc _ ≤ ∑' o : Option (B ⊕ E) × ℕ,
            ((sub x₀) o * (o.2 : ℝ≥0∞) +
              (if true = o.1.isSome then (sub x₀) o else 0) *
                extExpCostE (fiberScan 1 sub x₀)) := by
          refine tsum_le_tsum fun ⟨o₀, d₀⟩ => ?_
          rcases o₀ with _ | (b₀ | _)
          · simp [monad_pure_eq_pure]
          · dsimp only
            by_cases hg : isGood b₀ = true
            · simp [hg, monad_pure_eq_pure]
            · simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, extExpCostE,
                tsum_map_mul, Nat.cast_add, mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_add]
          · simp [monad_pure_eq_pure]
      _ = _ := by
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.map_apply]
          congr 2
          exact tsum_congr fun a => by cases a.1.isSome <;> simp
  have hsubTop : extExpCostE (sub x₀) ≠ ⊤ := extExpCostE_ne_top (hM x₀)
  dsimp only [extExpCost, extSuccProb]
  ennreal_to_real at hE
  exact hE

/-- Original expected-cost bound for `bindFork` (motivated by [BeullensSeiler2023], locator not
verified, and [AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version, Section 2.7
Lemma 1, printed/PDF p. 15, and Section 3 Lemma 2, printed/PDF pp. 17-19): at most
`2 * 𝔼 x, extExpCost (sub x)` whenever `sub` has a hard worst-case cost cap `M`. -/
theorem bindFork_expCost_le {X B E : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    {M : ℕ} {sub : X → PMF (Option (B ⊕ E) × ℕ)} (isGood : B → Bool)
    (collide : B → B → Option E) (hM : ∀ x o d, (o, d) ∈ (sub x).support → d ≤ M) :
    extExpCost (bindFork sub isGood collide) ≤ 2 * (𝔼 x : X, extExpCost (sub x)) := by
  dsimp only [bindFork]
  rw [monad_bind_eq_bind, extExpCost_uniform_bind fun x =>
    extExpCostE_ne_top fun _ _ hm => bindForkAt_cost_le hM x hm]
  have h1 := (Finset.expect_le_expect (s := Finset.univ) fun x₀ _ =>
    bindForkAt_expCost_le sub isGood collide hM x₀).trans_eq
    (Finset.expect_add_distrib Finset.univ _ _)
  have h2 := fiberScan_cost_avg_le 1 hM
  simp only [Nat.cast_one, one_mul] at h2
  linarith

/-! ### 3. Success probability of `bindFork` -/

private theorem fiberScan_one_bad_prob_le {X α : Type} [Fintype X] [DecidableEq X]
    (sub : X → PMF (Option α × ℕ)) (x₀ : X) (S : Finset X) (hx₀ : x₀ ∈ S) :
    let pB : X → PMF Bool := fun x => (sub x).map fun o => o.1.isSome
    let isBad : Option X → Bool := fun | none => true | some x => decide (x ∈ S)
    (((fiberScan 1 sub x₀).map (isBad ∘ firstKey)) true).toReal ≤
      ∑ ω : X → Bool, (Probability.PMF.pi pB ω).toReal *
        ((S.card : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ)) := by
  intro pB isBad
  have : Nonempty X := ⟨x₀⟩
  have hmap : (((fiberScan 1 sub x₀).map (isBad ∘ firstKey)) true).toReal =
      𝔼 π : TailPerm X x₀, ∑ ω : X → Bool, (Probability.PMF.pi pB ω).toReal *
        (match (List.ofFn π.val).tail.find? ω with
         | none => (1 : ℝ) | some x => if x ∈ S then (1 : ℝ) else 0) := by
    dsimp only [fiberScan]
    rw [monad_bind_eq_bind, PMF.map_bind, toReal_uniformOfFintype_bind_apply]
    refine Finset.expect_congr rfl fun π _ => ?_
    have hsc := scanChallenges_one_map_firstKey sub 0
      (List.nodup_ofFn.mpr π.val.injective).tail
    rw [← PMF.map_comp]
    unfold firstKey scanOneHead
    rw [hsc, PMF.map_comp, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => by split_ifs <;> (first | exact PMF.apply_ne_top _ _ | simp)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [Function.comp_apply, isBad, pB]
    rcases Option.eq_none_or_eq_some ((List.ofFn π.val).tail.find? ω) with hf | ⟨x, hf⟩
    · simp [hf]
    · by_cases hx : x ∈ S <;> simp [hf, hx]
  rw [hmap, Fintype.expect_eq_sum_div_card, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc, ← Fintype.expect_eq_sum_div_card]
  exact mul_le_mul_of_nonneg_left (tailPerm_find?_in_set_le x₀ ω S hx₀) ENNReal.toReal_nonneg

private theorem bindForkAt_second_cover {X B E : Type} [Fintype X] [DecidableEq X]
    (sub : X → PMF (Option (B ⊕ E) × ℕ)) (collide : B → B → Option E)
    {P : X → B → Prop} (S : Finset X) (x₀ : X) (b₀ : B)
    (hSub : ∀ x b d, (some (.inl b), d) ∈ (sub x).support → P x b)
    (hCol : ∀ x₁ b₁, P x₁ b₁ → x₁ ∉ S → (collide b₀ b₁).isSome = true) :
    let isBad : Option X → Bool := fun | none => true | some x => decide (x ∈ S)
    let stg : Option (ScanResult X (B ⊕ E) 1) × ℕ → Bool := fun o₁ =>
      (match o₁.1 with
       | none => (none : Option (B ⊕ E))
       | some l => match (scanOneHead l).2 with
           | .inr e₁ => some (.inr e₁)
           | .inl b₁ => (collide b₀ b₁).map Sum.inr).isSome
    (1 : ℝ≥0∞) ≤ ((fiberScan 1 sub x₀).map stg) true +
      ((fiberScan 1 sub x₀).map (isBad ∘ firstKey)) true := by
  intro isBad stg
  rw [← (fiberScan 1 sub x₀).tsum_coe, PMF.map_apply, PMF.map_apply, ← tsum_add]
  refine tsum_le_tsum fun ⟨o₁, d₁⟩ => ?_
  by_cases hm1 : (o₁, d₁) ∈ (fiberScan 1 sub x₀).support
  · rcases o₁ with _ | l
    · simp [firstKey, isBad]
    · by_cases hxS : (scanOneHead l).1 ∈ S
      · simp [firstKey, isBad, hxS]
      · have h1 := (fiberScan_sound (f := sub)
          (P := fun x v => match v with | .inl b => P x b | .inr _ => True)
          (fun x r d hr => by cases r with | inl b => exact hSub x b d hr | inr _ => trivial)
          hm1 (scanOneHead l) (scanOneHead_mem l)).2
        have hst : stg (some l, d₁) = true := by
          dsimp only [stg]
          cases hh : (scanOneHead l).2 with
          | inr _ => rfl
          | inl b₁ =>
            rw [hh] at h1
            exact Option.isSome_map.trans (hCol _ b₁ h1 hxS)
        simp [hst]
  · rw [((fiberScan 1 sub x₀).apply_eq_zero_iff _).mpr hm1]; exact zero_le

private theorem extSuccProb_le_bindForkAt_add {X B E : Type} [Fintype X] [DecidableEq X]
    {sub : X → PMF (Option (B ⊕ E) × ℕ)} {isGood : B → Bool} {collide : B → B → Option E}
    {P : X → B → Prop} (bad : B → Finset X) (Bmax : ℕ)
    (hSub : ∀ x b d, (some (.inl b), d) ∈ (sub x).support → P x b)
    (hBadCard : ∀ x₀ b₀, P x₀ b₀ → isGood b₀ = false → (bad b₀).card ≤ Bmax)
    (hBadSelf : ∀ x₀ b₀, P x₀ b₀ → isGood b₀ = false → x₀ ∈ bad b₀)
    (hColComp : ∀ x₀ b₀ x₁ b₁, P x₀ b₀ → isGood b₀ = false → P x₁ b₁ → x₁ ∉ bad b₀ →
      (collide b₀ b₁).isSome = true) (x₀ : X) :
    let pB : X → PMF Bool := fun x => (sub x).map fun o => o.1.isSome
    let L : ℝ := ∑ ω : X → Bool, (Probability.PMF.pi pB ω).toReal *
      ((Bmax : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ))
    extSuccProb (sub x₀) ≤ extSuccProb (bindForkAt sub isGood collide x₀) +
      extSuccProb (sub x₀) * L := by
  intro pB L
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hE : ((sub x₀).map fun o => o.1.isSome) true ≤
      ((bindForkAt sub isGood collide x₀).map fun o => o.1.isSome) true +
        ((sub x₀).map fun o => o.1.isSome) true * ENNReal.ofReal L := by
    dsimp only [bindForkAt]
    rw [monad_bind_eq_bind, PMF.map_bind, PMF.bind_apply, PMF.map_apply _ (sub x₀),
      ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun ⟨o₀, d₀⟩ => ?_
    by_cases hm : (o₀, d₀) ∈ (sub x₀).support
    · rcases o₀ with _ | (b₀ | _)
      · simp
      · have hPb₀ : P x₀ b₀ := hSub x₀ b₀ d₀ hm
        cases hg : isGood b₀ with
        | true => simp [hg, monad_pure_eq_pure]
        | false =>
          simp only [Option.isSome_some, ↓reduceIte, hg, Bool.false_eq_true, PMF.map_comp,
            ← mul_add]
          refine (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
          have hcov := bindForkAt_second_cover sub collide (bad b₀) x₀ b₀ hSub
            (fun x₁ b₁ h1 hxS => hColComp x₀ b₀ x₁ b₁ hPb₀ hg h1 hxS)
          have hbadLe : ((fiberScan 1 sub x₀).map
              ((fun | none => true | some x => decide (x ∈ bad b₀)) ∘ firstKey)) true ≤
                ENNReal.ofReal L := by
            rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal
              ((fiberScan_one_bad_prob_le sub x₀ (bad b₀) (hBadSelf x₀ b₀ hPb₀ hg)).trans
                (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hBadCard x₀ b₀ hPb₀ hg))
                    (Nat.cast_nonneg _)) ENNReal.toReal_nonneg))
          exact hcov.trans (add_le_add le_rfl hbadLe)
      · simp [monad_pure_eq_pure]
    · rw [((sub x₀).apply_eq_zero_iff _).mpr hm]
      split_ifs <;> exact zero_le
  dsimp only [extSuccProb]
  ennreal_to_real at hE
  exact hE

/-- Original success-probability bound for `bindFork` (motivated by [BeullensSeiler2023], locator
not verified, and [AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version, Section 3
Figure 2 and Lemma 2, printed/PDF pp. 17-19): at least `(𝔼 x, extSuccProb (sub x)) - Bmax / |X|`,
with no cost-cap hypothesis on `sub`. -/
theorem le_bindFork_prob {X B E : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (sub : X → PMF (Option (B ⊕ E) × ℕ)) (isGood : B → Bool) (collide : B → B → Option E)
    {P : X → B → Prop} (bad : B → Finset X) (Bmax : ℕ)
    (hSub : ∀ x b d, (some (.inl b), d) ∈ (sub x).support → P x b)
    (hBadCard : ∀ x₀ b₀, P x₀ b₀ → isGood b₀ = false → (bad b₀).card ≤ Bmax)
    (hBadSelf : ∀ x₀ b₀, P x₀ b₀ → isGood b₀ = false → x₀ ∈ bad b₀)
    (hColComp : ∀ x₀ b₀ x₁ b₁, P x₀ b₀ → isGood b₀ = false → P x₁ b₁ → x₁ ∉ bad b₀ →
      (collide b₀ b₁).isSome = true) :
    (𝔼 x : X, extSuccProb (sub x)) - (Bmax : ℝ) / Fintype.card X ≤
      extSuccProb (bindFork sub isGood collide) := by
  let pB : X → PMF Bool := fun x => (sub x).map fun o => o.1.isSome
  let piP := Probability.PMF.pi pB
  have hloss : (𝔼 x₀ : X, extSuccProb (sub x₀) *
        ∑ ω : X → Bool, (piP ω).toReal * ((Bmax : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ))) ≤
      (Bmax : ℝ) / Fintype.card X := by
    have hfac : ∀ x₀ : X, extSuccProb (sub x₀) *
          (∑ ω : X → Bool, (piP ω).toReal * ((Bmax : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ))) =
        ∑ ω : X → Bool, (piP ω).toReal *
          ((if ω x₀ then (1 : ℝ) else 0) * ((Bmax : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ))) :=
      fun x₀ => by
        symm
        rw [sum_pi_mul_update pB x₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Fintype.sum_bool, Function.update_self, tailGoodCount_update, ↓reduceIte,
          one_mul, Bool.false_eq_true, zero_mul, mul_zero, add_zero]
        dsimp only [extSuccProb, pB, piP]
        ring
    rw [Fintype.expect_eq_sum_div_card]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp_rw [hfac]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ ω : X → Bool, (piP ω).toReal * (Bmax : ℝ) := Finset.sum_le_sum fun ω _ => by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            let G := Finset.univ.filter fun x : X => ω x = true
            have hterm : ∀ x₀ ∈ (Finset.univ : Finset X),
                (if ω x₀ then (1 : ℝ) else 0) *
                  ((Bmax : ℝ) / ((tailGoodCount x₀ ω + 1 : ℕ) : ℝ)) =
                if ω x₀ = true then (Bmax : ℝ) / (G.card : ℝ) else 0 := fun x₀ _ => by
              by_cases hx : ω x₀ = true <;> simp [hx, tailGoodCount_add_one, G]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            by_cases hG : G.card = 0
            · change (G.card : ℝ) * _ ≤ _
              simp only [hG, Nat.cast_zero, zero_mul, Nat.cast_nonneg]
            · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hG)]
      _ = (Bmax : ℝ) := by rw [← Finset.sum_mul, sum_toReal piP, one_mul]
  dsimp only [bindFork]
  rw [monad_bind_eq_bind, extSuccProb_uniform_bind]
  have havg := (Finset.expect_le_expect (s := Finset.univ) fun x₀ _ =>
    extSuccProb_le_bindForkAt_add bad Bmax hSub hBadCard hBadSelf hColComp x₀).trans_eq
    (Finset.expect_add_distrib Finset.univ _ _)
  linarith

/-! ### 4. Inline non-vacuity check -/

-- Concrete check at `X = Fin 4`, `Bmax = 1`: `sub` succeeds with unit cost on `{0, 1, 2}` (good at
-- `0`, bad at `1, 2` with singleton bad sets `{b}`) and fails at `3`. Exercises all four public
-- theorems: `1 / 2 ≤ extSuccProb`, `extExpCost ≤ 2`, soundness, and hard cost cap `≤ 4`.
private example :
    let sub : Fin 4 → PMF (Option (Fin 4 ⊕ Unit) × ℕ) :=
      fun x => if x = 3 then PMF.pure (none, 1) else PMF.pure (some (.inl x), 1)
    let isGood : Fin 4 → Bool := fun b => decide (b = 0)
    let collide : Fin 4 → Fin 4 → Option Unit := fun b₀ b₁ => if b₀ ≠ b₁ then some () else none
    (1 / 2 : ℝ) ≤ extSuccProb (bindFork sub isGood collide) ∧
      extExpCost (bindFork sub isGood collide) ≤ 2 ∧
      (∀ r d, (some r, d) ∈ (bindFork sub isGood collide).support →
        match r with | .inl b => b = 0 | .inr _ => True) ∧
      (∀ o d, (o, d) ∈ (bindFork sub isGood collide).support → d ≤ 4) := by
  intro sub isGood collide
  have hM : ∀ x o d, (o, d) ∈ (sub x).support → d ≤ 1 := fun x _ _ hm => by
    dsimp only [sub] at hm
    split_ifs at hm
    · simp at hm; omega
    · simp at hm; omega
  have havg : (𝔼 x : Fin 4, extSuccProb (sub x)) = 3 / 4 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four]
    simp [sub, extSuccProb]; norm_num
  have hcost : (𝔼 x : Fin 4, extExpCost (sub x)) = 1 := by
    have hpt : ∀ x, extExpCost (sub x) = 1 := fun x => by
      dsimp only [sub, extExpCost]
      split_ifs <;> simp
    simp [hpt]
  refine ⟨?_, ?_, ?_, fun o d hm => by simpa using bindFork_cost_le hM hm⟩
  · have hp := le_bindFork_prob sub isGood collide (P := fun x b => b = x)
      (fun b => {b}) 1
      (fun x b d hm => by
        dsimp only [sub] at hm
        split_ifs at hm
        · simp at hm
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq,
            Sum.inl.injEq] at hm
          exact hm.1)
      (fun _ _ _ _ => by simp)
      (fun _ _ h _ => by simp [h])
      (fun _ b₀ _ b₁ _ _ h1 hne => by
        dsimp only [collide]
        rw [ite_eq_left (fun h => hne (by simp [← h1, h]))]
        rfl)
    rw [havg, Fintype.card_fin] at hp
    norm_num at hp ⊢
    linarith
  · have hc := bindFork_expCost_le isGood collide hM
    rw [hcost] at hc; linarith
  · intro r d hm
    have hs := bindFork_sound (P := fun x b => b = x) (Q := fun b => b = 0) (R := fun _ => True)
      (fun x r' _ hr => by
        dsimp only [sub] at hr
        split_ifs at hr
        · simp at hr
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hr
          rcases hr with ⟨rfl, _⟩
          rfl)
      (fun _ _ _ hg => of_decide_eq_true hg)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) hm
    cases r <;> exact hs

end Cslib.Crypto.Protocols.TreeSpecialSound
