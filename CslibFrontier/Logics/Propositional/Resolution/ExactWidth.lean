/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole.Extension
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard

/-!
# Exact Resolution Refutation Widths for `PHP`, `EPHP`, `GT`, and `Count₂`

Library-original zero-slack exact Resolution refutation width characterizations (`↔`) for four
canonical proof-complexity CNF families, using `Cslib.Logic.PL.CNF.RefutableInWidth` (maximum
distinct literals in any line of a resolution refutation):

1. **Wide pigeonhole `PHP^m_n`** (`Cslib.Logic.PL.CNF.refutableInWidth_pigeonhole_iff`): for all
   `n < m`, `(CNF.pigeonhole m n).RefutableInWidth w ↔ (if n = 0 then 0 else max 2 n) ≤ w`. The
   lower bound follows directly from `CNF.not_refutableInWidth_of_eval` (all-false rules out width
   `< n` since every pigeon clause has width `n`; all-true rules out width `< 2` for `n ≥ 1`), and
   the upper bound matches by induction on partial matchings.
2. **Extended `3`-CNF pigeonhole `EPHP^m_n`**
   (`Cslib.Logic.PL.CNF.refutableInWidth_pigeonholeExt_iff`): for all `n < m`,
   `(CNF.pigeonholeExt m n).RefutableInWidth w ↔ (if n = 0 then 1 else max 3 n) ≤ w`. The lower
   bound combines `le_of_refutableInWidth_pigeonholeExt` (in
   `CslibFrontier.Logics.Propositional.Resolution.PigeonholeSpace`, extending
   [AtseriasDalmau2008, §5 Lemma 6, pp. 7–8] to arbitrary pigeon count with Lean's uncomplemented
   extension bits) with `CNF.not_refutableInWidth_of_eval` below width `3` (and width `1` at
   `n = 0`). The upper bound unfolds each pigeon's extension chain via `CNF.IsProof.exists_chain`
   and replays a width-`max 2 n` refutation of `PHP^m_n` via `CNF.IsProof.relabel` and
   `CNF.IsProof.comp`.
3. **Wide ordering principle `GT_n`** (`Cslib.Logic.PL.CNF.refutableInWidth_ordering_iff`): for all
   `1 ≤ n`, `(CNF.ordering n).RefutableInWidth w ↔ (if n = 1 then 0 else if n = 2 then 2 else
   max 3 (n - 1)) ≤ w`. The upper bound reuses the simultaneous `n ^ 3`-line and sharp-width
   refinement `CNF.refutableInSizeAndWidth_ordering` in
   `CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple` (an original width-tracked
   refinement of the elimination, related to the polynomial-size `GT_n` refutations of
   [BonetGalesi2001, §3 Theorem 3.1, pp. 6–8] and historical [Stalmarck1996]); the lower bound
   follows directly from `CNF.not_refutableInWidth_of_eval` (all-false below `n - 1`, all-true at
   `n = 2`, and a cyclic predecessor assignment below width `3` for `n ≥ 3`).
4. **Odd-set `MOD₂` counting principle `Count₂(2 * k + 1)`**
   (`Cslib.Logic.PL.CNF.nonempty_duplicatorStrategy_countTwo`,
   `Cslib.Logic.PL.CNF.refutableInWidth_countTwo_iff`): an original `2 * k`-pebble Atserias–Dalmau
   existential Duplicator strategy (for `1 ≤ k`; `countTwo 1` contains the empty clause) using the
   strategy-to-width implication [AtseriasDalmau2008, §3 Definition 2 and Lemma 3, pp. 5–6]
   together with a matching-induction upper bound establishes
   `(CNF.countTwo (2 * k + 1)).RefutableInWidth w ↔ 2 * k ≤ w`. The counting principle originates
   with [Ajtai1990] and [BeameEtAl1996, §1 Definition 1.1 and §4 Definition 4.1] (via overlapping
   subsets, whose negation at `q = 2` matches Lean's `countTwo` up to edge representation).

## Main results

* `Cslib.Logic.PL.CNF.refutableInWidth_pigeonhole_iff`: exact Resolution width of `PHP^m_n`
  (`n < m`).
* `Cslib.Logic.PL.CNF.refutableInWidth_pigeonholeExt_iff`: exact Resolution width of `EPHP^m_n`
  (`n < m`).
* `Cslib.Logic.PL.CNF.refutableInWidth_ordering_iff`: exact Resolution width of `GT_n` (`1 ≤ n`).
* `Cslib.Logic.PL.CNF.nonempty_duplicatorStrategy_countTwo`: winning `2 * k`-pebble existential
  Duplicator strategy on `Count₂(2 * k + 1)` for `1 ≤ k`.
* `Cslib.Logic.PL.CNF.refutableInWidth_countTwo_iff`: exact Resolution width `2 * k` of
  `Count₂(2 * k + 1)`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-! ### Shared width-accounting and bounded positive-literal elimination helpers -/

/-- Width bound for a clause whose literals are positive images of elements of `U \ A` together
with negative literals from a bag `negBag` of length at most `A.card`. -/
private theorem width_le_of_pos_avoid_neg {α β : Type*} [DecidableEq V] [DecidableEq α]
    {c : Clause V} {U A : Finset α} {posLit : {a : α // a ∈ U \ A} → Literal V}
    {negBag : List β} {negLit : β → Literal V}
    (hA : A ⊆ U) (hB : negBag.length ≤ A.card)
    (hc : ∀ l ∈ c,
      (∃ a : {a : α // a ∈ U \ A}, l = posLit a) ∨ ∃ b ∈ negBag, l = negLit b) :
    c.width ≤ U.card := by
  let S₁ : Finset (Literal V) := (U \ A).attach.image posLit
  let S₂ : Finset (Literal V) := (negBag.map negLit).toFinset
  have hsub : c.toFinset ⊆ S₁ ∪ S₂ := fun l hl => by
    rcases hc l (List.mem_toFinset.1 hl) with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ a))
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hb))
  have hc₁ : S₁.card ≤ (U \ A).card := Finset.card_image_le.trans_eq Finset.card_attach
  have hc₂ : S₂.card ≤ negBag.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
  rw [Clause.width]
  finset_card

/-- Generic width-bounded resolution loop eliminating positive literals `(var a, true)` for
`a ∈ rem` from a clause `d`, preserving background literals `keep` while accumulating side literals
`add a` on top of `pre.flatMap add ++ baseBag`. Shared across both the matched-elimination loops
and the matching-induction refutations for `pigeonhole` and `countTwo`. -/
private theorem resolve_pos_list_width {α : Type*} [DecidableEq V] {φ : CNF V} {W : ℕ}
    {keep : Literal V → Prop} {var : α → V} {add : α → List (Literal V)}
    {baseBag : List (Literal V)} :
    ∀ (pre rem : List α),
      (∀ a ∈ rem, ∃ ls_a, φ.IsProof ls_a ∧ (∀ c ∈ ls_a, c.width ≤ W) ∧
        ∃ c_a ∈ ls_a, ∀ l ∈ c_a, l = (var a, false) ∨ l ∈ add a ++ baseBag) →
      (∀ (p : List α) (a : α) (t : List α) (c : Clause V),
        p ++ a :: t = pre ++ rem →
        (∀ l ∈ c, (∃ b ∈ t, l = (var b, true)) ∨ keep l ∨
          l ∈ (p ++ [a]).flatMap add ++ baseBag) →
        c.width ≤ W) →
      ∀ {ls : List (Clause V)} {d : Clause V},
        φ.IsProof ls → (∀ c ∈ ls, c.width ≤ W) → d ∈ ls →
        (∀ l ∈ d, (∃ b ∈ rem, l = (var b, true)) ∨ keep l ∨ l ∈ pre.flatMap add ++ baseBag) →
        ∃ ls' : List (Clause V), φ.IsProof ls' ∧ (∀ c ∈ ls', c.width ≤ W) ∧
          ∃ c ∈ ls', ∀ l ∈ c, keep l ∨ l ∈ (pre ++ rem).flatMap add ++ baseBag
  | pre, [], _, _, ls, d, hp, hw, hd_mem, hd =>
    ⟨ls, hp, hw, d, hd_mem, fun l hl => by
      have := hd l hl
      grind⟩
  | pre, a :: tail, horacle, hwidth, ls, d, hp, hw, hd_mem, hd => by
    have hsplit : (pre ++ [a]) ++ tail = pre ++ a :: tail := by
      simp only [List.append_assoc, List.singleton_append]
    have hnext {ls d} (hp' : φ.IsProof ls) (hw' : ∀ c ∈ ls, c.width ≤ W) (hd_m : d ∈ ls) hd' :=
      hsplit ▸ resolve_pos_list_width (pre ++ [a]) tail
        (fun x hx => horacle x (List.mem_cons_of_mem _ hx))
        (fun p b t c heq => hwidth p b t c (heq.trans hsplit)) hp' hw' hd_m hd'
    by_cases hmem : (var a, true) ∈ d
    · obtain ⟨ls_a, hp_a, hw_a, ca, hca_mem, hca⟩ := horacle a List.mem_cons_self
      by_cases hca_neg : (var a, false) ∈ ca
      · let d' := d.resolvent ca (var a)
        have hd'_prop : ∀ l ∈ d', (∃ b ∈ tail, l = (var b, true)) ∨ keep l ∨
            l ∈ (pre ++ [a]).flatMap add ++ baseBag := fun l hl => by
          rcases Clause.mem_resolvent.1 hl with ⟨hld, hne⟩ | ⟨hlca, hne⟩
          · have := hd l hld
            grind
          · have := hca l hlca
            grind
        exact hnext
          ((hp.append hp_a).resolvent (var a) (List.mem_append_left _ hd_mem)
            (List.mem_append_right _ hca_mem) hmem hca_neg)
          (fun c hc => (List.mem_cons.1 hc).elim (· ▸ hwidth pre a tail d' rfl hd'_prop) fun hc' =>
            (List.mem_append.1 hc').elim (hw c) (hw_a c))
          List.mem_cons_self hd'_prop
      · refine ⟨ls_a, hp_a, hw_a, ca, hca_mem, fun l hl => Or.inr ?_⟩
        have := hca l hl
        grind
    · refine hnext hp hw hd_mem fun l hl => ?_
      have := hd l hl
      grind

/-! ### 1. Wide Pigeonhole `PHP^m_n` -/

private theorem exists_hole_mem_pigeonhole {m n : ℕ} {i p₁ : Fin m} (hne : i ≠ p₁) (j : Fin n) :
    ∃ ax ∈ pigeonhole m n, ax.width ≤ 2 ∧
      ∀ l ∈ ax, l ≠ ((i, j), false) → l = ((p₁, j), false) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨holeClause i p₁ j, mem_pigeonhole.2 (.inr ⟨i, p₁, j, h, rfl⟩),
      (List.toFinset_card_le _).trans (by simp), by grind [holeClause]⟩
  · exact ⟨holeClause p₁ i j, mem_pigeonhole.2 (.inr ⟨p₁, i, j, h, rfl⟩),
      (List.toFinset_card_le _).trans (by simp), by grind [holeClause]⟩

private theorem php_width_le_of_avoid {m n : ℕ} {i : Fin m} {c : Clause (Fin m × Fin n)}
    {done : List (Fin m × Fin n)} (hnd : (done.map Prod.snd).Nodup)
    (hc : ∀ l ∈ c, (∃ j : Fin n, j ∉ done.map Prod.snd ∧ l = ((i, j), true)) ∨
      l ∈ done.map (fun q => (q, false))) :
    c.width ≤ max 2 n := by
  have hcard : (done.map Prod.snd).toFinset.card = done.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  refine (width_le_of_pos_avoid_neg (U := Finset.univ) (A := (done.map Prod.snd).toFinset)
    (posLit := fun j => ((i, j.val), true)) (negBag := done) (negLit := fun q => (q, false))
    (Finset.subset_univ _) (by omega) fun l hl => ?_).trans
    (by simpa only [Finset.card_univ, Fintype.card_fin] using le_max_right 2 n)
  rcases hc l hl with ⟨j, hj, rfl⟩ | hneg
  · exact Or.inl ⟨⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simpa using hj⟩⟩, rfl⟩
  · exact Or.inr (by simpa [List.mem_map, eq_comm] using hneg)

private theorem php_elim_matched_holes {m n : ℕ} {M : List (Fin m × Fin n)}
    (hnd₂ : (M.map Prod.snd).Nodup) {i : Fin m} (hi : i ∉ M.map Prod.fst) :
    ∃ ls : List (Clause (Fin m × Fin n)),
      (pigeonhole m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 2 n) ∧
      ∃ d ∈ ls, ∀ l ∈ d,
        (∃ j : Fin n, j ∉ M.map Prod.snd ∧ l = ((i, j), true)) ∨
        l ∈ M.map (fun p => (p, false)) := by
  let keep : Literal (Fin m × Fin n) → Prop :=
    fun l => ∃ j : Fin n, j ∉ M.map Prod.snd ∧ l = ((i, j), true)
  obtain ⟨ls, hp, hw, d, hd_mem, hd⟩ := resolve_pos_list_width (φ := pigeonhole m n)
    (W := max 2 n) (keep := keep) (var := fun p : Fin m × Fin n => (i, p.2))
    (add := fun p => [(p, false)]) (baseBag := []) [] M
    (fun p hpM => by
      have hip : i ≠ p.1 := fun heq => hi (heq ▸ List.mem_map_of_mem hpM)
      obtain ⟨ax, hax_in, hax_w, hax_other⟩ := exists_hole_mem_pigeonhole hip p.2
      exact ⟨[ax], IsProof.nil.mem hax_in, fun c hc => (List.mem_singleton.1 hc ▸ hax_w).trans
        (le_max_left 2 n), ax, List.mem_cons_self, fun l hl => by grind⟩)
    (fun pre p tail c heq hc => by
      let done := pre ++ [p]
      have hM_eq : done ++ tail = M := by
        simpa only [done, List.append_assoc, List.singleton_append, List.nil_append] using heq
      have hnd_eq : ((done.map Prod.snd) ++ (tail.map Prod.snd)).Nodup := by
        rwa [← List.map_append, hM_eq]
      refine php_width_le_of_avoid (i := i) hnd_eq.of_append_left fun l hl => ?_
      rcases hc l hl with ⟨q, hqt, rfl⟩ | ⟨j, hjM, rfl⟩ | hbag
      · exact Or.inl ⟨q.2, fun hmem =>
          (List.nodup_append.1 hnd_eq).2.2 _ hmem _ (List.mem_map_of_mem hqt) rfl, rfl⟩
      · exact Or.inl ⟨j, fun hmem => hjM (by grind), rfl⟩
      · exact Or.inr (by grind))
    (IsProof.nil.mem (mem_pigeonhole.2 (.inl ⟨i, rfl⟩)))
    (fun c hc => (List.mem_singleton.1 hc).symm ▸ (List.toFinset_card_le _).trans (by simp))
    List.mem_cons_self
    (fun l hl => by
      simp only [pigeonClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      by_cases hj : j ∈ M.map Prod.snd
      · obtain ⟨p, hpM, rfl⟩ := List.mem_map.1 hj
        exact Or.inl ⟨p, hpM, rfl⟩
      · exact Or.inr (Or.inl ⟨j, hj, rfl⟩))
  exact ⟨ls, hp, hw, d, hd_mem, fun l hl => (hd l hl).elim Or.inl fun hbag => Or.inr (by grind)⟩

private theorem php_matching_refute {m n : ℕ} (hnm : n < m) (rem : ℕ)
    (M : List (Fin m × Fin n)) (hrem : n - M.length = rem) (hMlen : M.length ≤ n)
    (hnd₁ : (M.map Prod.fst).Nodup) (hnd₂ : (M.map Prod.snd).Nodup) :
    ∃ ls : List (Clause (Fin m × Fin n)),
      (pigeonhole m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 2 n) ∧
      ∃ c ∈ ls, ∀ l ∈ c, l ∈ M.map (fun p => (p, false)) := by
  have hle₁ : (M.map Prod.fst).toFinset.card ≤ M.length :=
    (List.toFinset_card_le _).trans_eq (List.length_map _)
  obtain ⟨i, hi_fin⟩ : ∃ i : Fin m, i ∉ (M.map Prod.fst).toFinset := by finset_card
  have hi : i ∉ M.map Prod.fst := by simpa using hi_fin
  obtain ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, hd₁⟩ := php_elim_matched_holes hnd₂ hi
  match rem with
  | 0 =>
    exact ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, fun l hl => (hd₁ l hl).elim (fun ⟨j, hjnot, _⟩ =>
      absurd (hnd₂.mem_of_subset_of_card_le_length (s := Finset.univ) (fun _ _ => Finset.mem_univ _)
        (by simpa only [Finset.card_univ, Fintype.card_fin, List.length_map] using
          Nat.le_of_sub_eq_zero hrem) (Finset.mem_univ j)) hjnot) id⟩
  | rem + 1 =>
    let freeHoles : List (Fin n) := (List.finRange n).filter (· ∉ M.map Prod.snd)
    have hfree_mem : ∀ j, j ∈ freeHoles ↔ j ∉ M.map Prod.snd := fun j => by simp [freeHoles]
    obtain ⟨ls, hp, hw, c, hc_mem, hc⟩ := resolve_pos_list_width (φ := pigeonhole m n)
      (W := max 2 n) (keep := fun _ => False) (var := fun j : Fin n => (i, j))
      (add := fun _ => []) (baseBag := M.map (fun p => (p, false))) [] freeHoles
      (fun j hj => by
        obtain ⟨ls_sub, hp_sub, hw_sub, cj, hcj_mem, hcj⟩ :=
          php_matching_refute hnm rem ((i, j) :: M) (by grind) (by grind)
            (List.nodup_cons.2 ⟨hi, hnd₁⟩) (List.nodup_cons.2 ⟨(hfree_mem j).1 hj, hnd₂⟩)
        exact ⟨ls_sub, hp_sub, hw_sub, cj, hcj_mem, fun l hl => List.mem_cons.1 (hcj l hl)⟩)
      (fun pre j tail c heq hc => php_width_le_of_avoid (i := i) hnd₂ fun l hl => by
        rcases hc l hl with ⟨j', hj't, rfl⟩ | hfalse | hbag
        · have hj'F : j' ∈ freeHoles := by grind
          exact Or.inl ⟨j', (hfree_mem j').1 hj'F, rfl⟩
        · exact False.elim hfalse
        · exact Or.inr (by grind))
      hp₁ hw₁ hd₁_mem
      (fun l hl => (hd₁ l hl).elim (fun ⟨j, hjnot, hlj⟩ => Or.inl ⟨j, (hfree_mem j).2 hjnot, hlj⟩)
        (Or.inr ∘ Or.inr))
    exact ⟨ls, hp, hw, c, hc_mem, fun l hl => by grind⟩

/-- **Exact Resolution refutation width of `CNF.pigeonhole m n`** (library-original zero-slack
characterization): for all `n < m`, `PHP^m_n` is refutable in width `w` iff
`(if n = 0 then 0 else max 2 n) ≤ w`. -/
theorem refutableInWidth_pigeonhole_iff {m n w : ℕ} (hnm : n < m) :
    (CNF.pigeonhole m n).RefutableInWidth w ↔ (if n = 0 then 0 else max 2 n) ≤ w := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, Nat.zero_le, iff_true]
    exact ⟨[[]], IsProof.nil.mem (mem_pigeonhole.2 (.inl ⟨⟨0, hnm⟩, rfl⟩)), List.mem_cons_self,
      fun c hc => (List.mem_singleton.1 hc).symm ▸ Nat.zero_le w⟩
  · simp only [hn0, ↓reduceIte]
    constructor
    · intro hw
      have hn_le : n ≤ w := by
        by_contra hlt
        refine not_refutableInWidth_of_eval (σ := fun _ => false) (fun c hc hcw => ?_) hw
        rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, -, rfl⟩
        · have hcard : (pigeonClause n i).width = n := by
            simp only [Clause.width, pigeonClause, List.toFinset_map,
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2),
              List.toFinset_finRange, Finset.card_univ, Fintype.card_fin]
          omega
        · simp [holeClause]
      have h2_le : 2 ≤ w := by
        by_contra hlt
        refine not_refutableInWidth_of_eval (σ := fun _ => true) (fun c hc hcw => ?_)
          (hw.mono (show w ≤ 1 by omega))
        rcases mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
        · exact (eval_pigeonClause _ _).2 ⟨⟨0, by omega⟩, rfl⟩
        · have hne : ((i, j), false) ≠ ((i', j), false) := fun h =>
            hii'.ne (Prod.mk.inj (Prod.mk.inj h).1).1
          have : 1 < (holeClause i i' j).width :=
            Finset.one_lt_card.2 ⟨_, by simp [holeClause], _, by simp [holeClause], hne⟩
          omega
      exact max_le h2_le hn_le
    · intro hw
      obtain ⟨ls, hp, hls_w, c, hc_mem, hc_nil⟩ :=
        php_matching_refute hnm n [] (Nat.sub_zero n) (Nat.zero_le n) List.nodup_nil List.nodup_nil
      have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc_nil l hl
      exact RefutableInWidth.mono ⟨ls, hp, hnil ▸ hc_mem, hls_w⟩ hw

/-! ### 2. Extended Pigeonhole `EPHP^m_n` -/

private theorem derive_pigeonClause_inl {m n : ℕ} (i : Fin m) :
    ∃ ls : List (Clause (PHPExtVar m n)),
      (pigeonholeExt m n).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ max 3 n) ∧
      (pigeonClause n i).relabel Sum.inl ∈ ls := by
  obtain ⟨ls, hp, -, hw, hmem⟩ := IsProof.exists_chain (φ := pigeonholeExt m n)
    (fun k => .inr (i, k)) (fun j => some (.inl (i, j), true))
    (fun _ _ _ h => by grind)
    (mem_pigeonholeExt.2 (.inl ⟨i, rfl⟩))
    (mem_pigeonholeExt.2 (.inr (.inl ⟨i, rfl⟩)))
    (fun j => mem_pigeonholeExt.2 (.inr (.inr (.inl ⟨i, j, rfl⟩))))
  have heq : (List.finRange n).filterMap (fun j => some ((.inl (i, j) : PHPExtVar m n), true)) =
      (pigeonClause n i).relabel Sum.inl := by
    simp only [pigeonClause, Clause.relabel, List.map_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [show (fun j : Fin n => some ((.inl (i, j) : PHPExtVar m n), true)) =
        Option.some ∘ (fun j : Fin n => ((.inl (i, j) : PHPExtVar m n), true)) from rfl,
      ← List.filterMap_map, List.filterMap_some]
  exact ⟨ls, hp, hw, heq ▸ hmem⟩

private theorem three_le_of_refutableInWidth_pigeonholeExt {m n w : ℕ} (hn0 : n ≠ 0)
    (hw : (pigeonholeExt m n).RefutableInWidth w) : 3 ≤ w := by
  by_contra hlt
  let σ : PHPExtVar m n → Bool
    | .inl _ => false
    | .inr (_, k) => decide (k.val = 0)
  refine not_refutableInWidth_of_eval (σ := σ) (fun c hc hcw => ?_)
    (hw.mono (show w ≤ 2 by omega))
  rcases mem_pigeonholeExt.1 hc with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, -, rfl⟩
  · simp [phpStartClause, Clause.eval, Literal.eval, σ]
  · simp [phpStopClause, Clause.eval, Literal.eval, σ, hn0]
  · have : 2 < (phpStepClause i j).width :=
      Finset.two_lt_card.2 ⟨(.inr (i, j.castSucc), false), by simp [phpStepClause],
        (.inl (i, j), true), by simp [phpStepClause],
        (.inr (i, j.succ), true), by simp [phpStepClause], by simp, by simp, by simp⟩
    omega
  · simp [phpExtHoleClause, Clause.eval, Literal.eval, σ]

private theorem derive_pigeonhole_relabel_inl {m n : ℕ}
    (cs : List (Clause (PHPExtVar m n))) (hcs : ∀ c ∈ cs, c ∈ (pigeonhole m n).relabel Sum.inl) :
    ∃ ls : List (Clause (PHPExtVar m n)),
      (pigeonholeExt m n).IsProof ls ∧ (∀ d ∈ ls, d.width ≤ max 3 n) ∧ ∀ c ∈ cs, c ∈ ls := by
  induction cs with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨ls₀, hp₀, hw₀, hcov₀⟩ := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 (hcs c List.mem_cons_self)
    rcases mem_pigeonhole.1 hc₀ with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · obtain ⟨ls₁, hp₁, hw₁, hmem₁⟩ := derive_pigeonClause_inl i
      exact ⟨ls₁ ++ ls₀, hp₁.append hp₀, fun d hd => (List.mem_append.1 hd).elim (hw₁ d) (hw₀ d),
        fun x hx => (List.mem_cons.1 hx).elim (· ▸ List.mem_append_left _ hmem₁) fun hx' =>
          List.mem_append_right _ (hcov₀ x hx')⟩
    · have hmem_ext : phpExtHoleClause i i' j ∈ pigeonholeExt m n :=
        mem_pigeonholeExt.2 (.inr (.inr (.inr ⟨i, i', j, hii', rfl⟩)))
      refine ⟨phpExtHoleClause i i' j :: ls₀, hp₀.mem hmem_ext, fun d hd => ?_, fun x hx => ?_⟩
      · exact (List.mem_cons.1 hd).elim
          (· ▸ (width_le_three_of_mem_pigeonholeExt hmem_ext).trans (le_max_left 3 n)) (hw₀ d)
      · exact (List.mem_cons.1 hx).elim (· ▸ List.mem_cons_self) fun hx' =>
          List.mem_cons_of_mem _ (hcov₀ x hx')

/-- **Exact Resolution refutation width of `3`-CNF `CNF.pigeonholeExt m n`** (library-original
zero-slack characterization refining `le_of_refutableInWidth_pigeonholeExt` [AtseriasDalmau2008,
§5 Lemma 6, pp. 7–8]): for all `n < m`, `EPHP^m_n` is refutable in width `w` iff
`(if n = 0 then 1 else max 3 n) ≤ w`. -/
theorem refutableInWidth_pigeonholeExt_iff {m n w : ℕ} (hnm : n < m) :
    (CNF.pigeonholeExt m n).RefutableInWidth w ↔ (if n = 0 then 1 else max 3 n) ≤ w := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte]
    constructor
    · intro hw
      by_contra hlt
      refine not_refutableInWidth_of_eval (w := 0) (σ := fun _ => false) (fun c hc hcw => ?_)
        (hw.mono (by omega))
      obtain rfl := Clause.eq_nil_of_width_eq_zero (Nat.eq_zero_of_le_zero hcw)
      rcases mem_pigeonholeExt.1 hc with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, j, -⟩ | ⟨_, _, j, -⟩ <;>
        exact Fin.elim0 j
    · intro hw
      let i₀ : Fin m := ⟨0, hnm⟩
      have hproof := ((IsProof.nil.mem (mem_pigeonholeExt.2 (.inl ⟨i₀, rfl⟩))).mem
        (mem_pigeonholeExt.2 (.inr (.inl ⟨i₀, rfl⟩)))).resolvent (.inr (i₀, 0))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        List.mem_cons_self List.mem_cons_self
      have hres_nil :
          (phpStartClause 0 i₀).resolvent (phpStopClause 0 i₀) (.inr (i₀, 0)) = [] := rfl
      refine RefutableInWidth.mono ⟨_, hproof, hres_nil ▸ List.mem_cons_self, fun c hc => ?_⟩ hw
      exact (List.toFinset_card_le c).trans (by grind [phpStartClause, phpStopClause])
  · simp only [hn0, ↓reduceIte]
    constructor
    · intro hw
      exact max_le (three_le_of_refutableInWidth_pigeonholeExt hn0 hw)
        (le_of_refutableInWidth_pigeonholeExt hw)
    · intro hw
      obtain ⟨ls_base, hp_base, hw_base, hcov_base⟩ :=
        derive_pigeonhole_relabel_inl ((pigeonhole m n).relabel Sum.inl) fun _ h => h
      obtain ⟨ls_php, hp_php, hnil_php, hw_ls_php⟩ :=
        (refutableInWidth_pigeonhole_iff (w := max 2 n) hnm).2 (by simp [hn0])
      obtain ⟨ls_top, hp_tot, hup, hsub_top⟩ :=
        (hp_php.relabel Sum.inl_injective).comp hp_base hcov_base
      refine RefutableInWidth.mono ⟨ls_top ++ ls_base, hp_tot,
        hup [] (List.mem_map_of_mem hnil_php), fun d hd => ?_⟩ hw
      rcases List.mem_append.1 hd with hd_top | hd_base
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 (hsub_top d hd_top)
        rw [Clause.width_relabel Sum.inl_injective]
        exact (hw_ls_php c₀ hc₀).trans (max_le (by omega) (le_max_right 3 n))
      · exact hw_base d hd_base

/-! ### 3. Ordering Principle `GT_n` (`CNF.ordering n`) -/

private theorem three_le_of_refutableInWidth_ordering {n w : ℕ} (hn3 : 3 ≤ n)
    (hw : (ordering n).RefutableInWidth w) : 3 ≤ w := by
  by_contra hlt
  let σ : Fin n × Fin n → Bool := fun p => decide ((p.1.val + 1) % n = p.2.val)
  have hmod (x : Fin n) : (x.val + 1) % n = if x.val + 1 < n then x.val + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show x.val + 1 = n by omega, Nat.mod_self]
  refine not_refutableInWidth_of_eval (σ := σ) (fun c hc hcw => ?_)
    (hw.mono (show w ≤ 2 by omega))
  rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
  · rw [eval_orderingNoMinClause]
    by_cases hj0 : j.val = 0
    · refine ⟨⟨n - 1, by omega⟩, Fin.ne_of_val_ne (show n - 1 ≠ j.val by omega), ?_⟩
      simp [σ, hmod, hj0, show ¬ n - 1 + 1 < n by omega]
    · refine ⟨⟨j.val - 1, by omega⟩, Fin.ne_of_val_ne (show j.val - 1 ≠ j.val by omega), ?_⟩
      simp [σ, hmod, show j.val - 1 + 1 = j.val by omega]
  · simp only [eval_orderingAsymClause, σ, decide_eq_false_iff_not, hmod]
    split_ifs <;> omega
  · have : 2 < (orderingTransClause i j k).width :=
      Finset.two_lt_card.2 ⟨((i, j), false), by simp [orderingTransClause],
        ((j, k), false), by simp [orderingTransClause],
        ((i, k), true), by simp [orderingTransClause],
        fun h => hij (Prod.mk.inj (Prod.mk.inj h).1).1, by simp, by simp⟩
    omega

/-- **Exact Resolution refutation width of `CNF.ordering n`** (library-original zero-slack
characterization, reusing the width-tracked elimination `refutableInSizeAndWidth_ordering` and
direct narrow-axiom soundness): for every `1 ≤ n`, `GT_n` is refutable in width `w` iff
`(if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) ≤ w`. -/
theorem refutableInWidth_ordering_iff {n w : ℕ} (hn : 1 ≤ n) :
    (CNF.ordering n).RefutableInWidth w ↔
      (if n = 1 then 0 else if n = 2 then 2 else max 3 (n - 1)) ≤ w := by
  obtain ⟨ls_ord, hp_ord, hnil_ord, -, hw_ord⟩ := refutableInSizeAndWidth_ordering hn
  refine ⟨fun hw => ?_, fun hw => RefutableInWidth.mono ⟨ls_ord, hp_ord, hnil_ord, hw_ord⟩ hw⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n 2 with rfl | hn2
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      by_contra hlt
      refine not_refutableInWidth_of_eval (σ := fun _ => true) (fun c hc hcw => ?_)
        (hw.mono (show w ≤ 1 by omega))
      rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, -⟩
      · rw [eval_orderingNoMinClause]
        revert j
        decide
      · have hne : ((i, j), false) ≠ ((j, i), false) := fun h =>
          hij.ne (Prod.mk.inj (Prod.mk.inj h).1).1
        have : 1 < (orderingAsymClause i j).width :=
          Finset.one_lt_card.2
            ⟨_, by simp [orderingAsymClause], _, by simp [orderingAsymClause], hne⟩
        omega
      · exfalso
        revert i j k
        decide
    · simp only [hn1, hn2, ↓reduceIte]
      have hnm1 : n - 1 ≤ w := by
        by_contra hlt
        refine not_refutableInWidth_of_eval (σ := fun _ => false) (fun c hc hcw => ?_) hw
        rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, k, -, -, -, rfl⟩
        · have hfin : (orderingNoMinClause n j).toFinset =
              (Finset.univ.erase j).image (fun i : Fin n => ((i, j), true)) := by
            ext l
            simp [orderingNoMinClause]
          have hinj : Function.Injective (fun i : Fin n => ((i, j), true)) :=
            fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1
          finset_card [Clause.width, hfin]
        · simp [orderingAsymClause]
        · simp [orderingTransClause]
      exact max_le (three_le_of_refutableInWidth_ordering (by omega) hw) hnm1

/-! ### 4. Odd-Set Counting Principle `Count₂(2 * k + 1)` -/

private def countIncidentEdges {m : ℕ} (u : Fin m) : Finset (CountEdge m) :=
  (Finset.univ.erase u).attach.image fun v =>
    countEdgeOfNe u v.val (Finset.ne_of_mem_erase v.property).symm

private theorem card_countIncidentEdges {m : ℕ} (u : Fin m) :
    (countIncidentEdges u).card = m - 1 := by
  have hinj : Function.Injective (fun v : {v : Fin m // v ∈ Finset.univ.erase u} =>
      countEdgeOfNe u v.val (Finset.ne_of_mem_erase v.property).symm) := fun v₁ v₂ h => by
    rw [countEdgeOfNe_eq_iff] at h
    rcases h with ⟨-, hv⟩ | ⟨huv₂, -⟩
    · exact Subtype.ext hv
    · exact absurd huv₂.symm (Finset.ne_of_mem_erase v₂.property)
  rw [countIncidentEdges, Finset.card_image_of_injective _ hinj, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

private theorem mem_atLeastOneClause_of_mem_incidentEdges {m : ℕ} {u : Fin m} {e : CountEdge m}
    (he : e ∈ countIncidentEdges u) : (e, true) ∈ atLeastOneClause u := by
  obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.1 he
  simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨v, by simp [(Finset.mem_erase.1 hv).1.symm]⟩

private theorem not_falsifies_atLeastOne_of_true_mem {k : ℕ} {τ : CountEdge (2 * k + 1) → Bool}
    {d : Finset (CountEdge (2 * k + 1))} (hd : d.card ≤ 2 * k) {et : CountEdge (2 * k + 1)}
    (het_d : et ∈ d) (het_true : τ et = true) (u : Fin (2 * k + 1)) :
    ¬ Falsifies τ d (atLeastOneClause u) := by
  intro hf
  have hsub : countIncidentEdges u ⊆ d := fun e he =>
    (hf _ (mem_atLeastOneClause_of_mem_incidentEdges he)).1
  have heq : countIncidentEdges u = d := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_countIncidentEdges]
    omega)
  exact (hf _ (mem_atLeastOneClause_of_mem_incidentEdges (heq ▸ het_d))).2 het_true

/-- **Existence of a winning `2 * k`-pebble existential Duplicator strategy on
`CNF.countTwo (2 * k + 1)`** (library-original construction for the Atserias–Dalmau pebble game
[AtseriasDalmau2008, §3 Definition 2 and Lemma 3, pp. 5–6]): for every `1 ≤ k`, positions record at
most `2 * k` edges with at most one true edge and no falsified vertex clause (`countTwo 1` contains
the empty clause, so `1 ≤ k` is sharp). -/
theorem nonempty_duplicatorStrategy_countTwo (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (DuplicatorStrategy (CNF.countTwo (2 * k + 1)) (2 * k)) := by
  let m := 2 * k + 1
  refine ⟨{
    Mem := fun σ d =>
      d.card ≤ 2 * k ∧
      (∀ e₁ ∈ d, ∀ e₂ ∈ d, σ e₁ = true → σ e₂ = true → e₁ = e₂) ∧
      ∀ u : Fin m, ¬ Falsifies σ d (atLeastOneClause u)
    nonempty := by
      refine ⟨fun _ => false, ∅, Nat.zero_le _, by simp, fun u hf => ?_⟩
      obtain ⟨e, he⟩ := Finset.card_pos.1 (by
        rw [card_countIncidentEdges u]
        omega)
      exact Finset.notMem_empty e (hf _ (mem_atLeastOneClause_of_mem_incidentEdges he)).1
    card_le := fun h => h.1
    restrict := fun ⟨hcard, huniq, hnf⟩ hed =>
      ⟨(Finset.card_le_card hed).trans hcard,
        fun e₁ h₁ e₂ h₂ => huniq e₁ (hed h₁) e₂ (hed h₂),
        fun u hfe => hnf u fun l hl => ⟨hed (hfe l hl).1, (hfe l hl).2⟩⟩
    extend := by
      rintro σ d ⟨hcard, huniq, hnf⟩ hd e₀
      by_cases he₀ : e₀ ∈ d
      · exact ⟨σ, fun _ _ => rfl, (Finset.insert_eq_of_mem he₀).symm ▸ ⟨hcard, huniq, hnf⟩⟩
      · have hcard' : (insert e₀ d).card ≤ 2 * k := (Finset.card_insert_le e₀ d).trans hd
        have hag (b : Bool) : ∀ x ∈ d, Function.update σ e₀ b x = σ x := fun x hx =>
          Function.update_of_ne (fun h : x = e₀ => he₀ (h ▸ hx)) b σ
        by_cases hex : ∃ et ∈ d, σ et = true
        · obtain ⟨et, het_d, het_true⟩ := hex
          refine ⟨Function.update σ e₀ false, hag false, hcard',
            by grind [Function.update_apply],
            not_falsifies_atLeastOne_of_true_mem hcard' (Finset.mem_insert_of_mem het_d)
              ((hag false et het_d).trans het_true)⟩
        · refine ⟨Function.update σ e₀ true, hag true, hcard',
            by grind [Function.update_apply],
            not_falsifies_atLeastOne_of_true_mem hcard' (Finset.mem_insert_self e₀ d) (by simp)⟩
    not_falsifies := by
      rintro σ d ⟨-, huniq, hnf⟩ c hc
      rcases mem_countTwo.1 hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
      · exact hnf u
      · intro hf
        have h₁ := hf (countEdgeOfNe u v huv, false) List.mem_cons_self
        have h₂ := hf (countEdgeOfNe u w huw, false) (List.mem_cons_of_mem _ List.mem_cons_self)
        have heq := huniq _ h₁.1 _ h₂.1
          (Bool.eq_true_of_not_eq_false h₁.2) (Bool.eq_true_of_not_eq_false h₂.2)
        have := hvw.ne
        grind [countEdgeOfNe_eq_iff]
  }⟩

private def edgeVerts {m : ℕ} (M : List (CountEdge m)) : List (Fin m) :=
  M.flatMap fun e => [e.fst, e.snd]

private theorem length_edgeVerts {m : ℕ} (M : List (CountEdge m)) :
    (edgeVerts M).length = 2 * M.length := by
  simp [edgeVerts, List.length_flatMap, Nat.mul_comm]

private theorem countTwo_width_le_of_avoid {k : ℕ} {u : Fin (2 * k + 1)}
    {c : Clause (CountEdge (2 * k + 1))} {A : Finset (Fin (2 * k + 1))}
    {β : Type*} {negBag : List β} {negLit : β → Literal (CountEdge (2 * k + 1))}
    (hA : A ⊆ Finset.univ.erase u) (hB : negBag.length ≤ A.card)
    (hc : ∀ l ∈ c,
      (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v), v ∉ A ∧ l = (countEdgeOfNe u v huv, true)) ∨
      ∃ b ∈ negBag, l = negLit b) :
    c.width ≤ 2 * k := by
  refine (width_le_of_pos_avoid_neg (U := Finset.univ.erase u) (A := A)
    (posLit := fun v => (countEdgeOfNe u v.val
      (Finset.ne_of_mem_erase (Finset.mem_sdiff.1 v.property).1).symm, true))
    (negBag := negBag) (negLit := negLit) hA hB fun l hl => ?_).trans (by finset_card)
  rcases hc l hl with ⟨v, huv, hvA, rfl⟩ | hneg
  · exact Or.inl ⟨⟨v, Finset.mem_sdiff.2
      ⟨Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ _⟩, hvA⟩⟩, rfl⟩
  · exact Or.inr hneg

private theorem mem_atLeastOneClause {m : ℕ} {u : Fin m} {l : Literal (CountEdge m)}
    (hl : l ∈ atLeastOneClause u) :
    ∃ (v : Fin m) (huv : u ≠ v), l = (countEdgeOfNe u v huv, true) := by
  simp only [atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hl
  obtain ⟨v, hv⟩ := hl
  split_ifs at hv with huv
  exact ⟨v, huv, (Option.some.inj hv).symm⟩

private theorem width_atLeastOneClause {k : ℕ} (u : Fin (2 * k + 1)) :
    (atLeastOneClause u).width ≤ 2 * k :=
  countTwo_width_le_of_avoid (A := ∅) (negBag := ([] : List (CountEdge (2 * k + 1))))
    (negLit := fun e => (e, false)) (Finset.empty_subset _) le_rfl fun _ hl =>
    let ⟨v, huv, hlv⟩ := mem_atLeastOneClause hl
    Or.inl ⟨v, huv, Finset.notMem_empty _, hlv⟩

private theorem exists_atMostOne_of_endpoint {m : ℕ} {M : List (CountEdge m)} {u a : Fin m}
    {e : CountEdge m} (hu : u ∉ edgeVerts M) (heM : e ∈ M) (ha : a = e.fst ∨ a = e.snd)
    (hua : u ≠ a) :
    ∃ ax ∈ countTwo m, ax.width ≤ 2 ∧
      ∀ l ∈ ax, l ≠ (countEdgeOfNe u a hua, false) → l = (e, false) := by
  obtain ⟨b, hab, hbu, rfl⟩ :
      ∃ (b : Fin m) (hab : a ≠ b), b ≠ u ∧ countEdgeOfNe a b hab = e := by
    rcases ha with rfl | rfl
    · exact ⟨e.snd, e.property.ne, fun h => hu (by grind [edgeVerts]), countEdgeOfNe_edge e⟩
    · exact ⟨e.fst, e.property.ne.symm, fun h => hu (by grind [edgeVerts]),
        (countEdgeOfNe_comm _).trans (countEdgeOfNe_edge e)⟩
  have hcomm : countEdgeOfNe a u hua.symm = countEdgeOfNe u a hua := countEdgeOfNe_comm hua.symm
  rcases lt_or_gt_of_ne hbu with h | h
  · exact ⟨atMostOneClause a b u hab hua.symm,
      mem_countTwo.2 (.inr ⟨a, b, u, h, hab, hua.symm, rfl⟩),
      (List.toFinset_card_le _).trans (by simp [atMostOneClause]), by grind [atMostOneClause]⟩
  · exact ⟨atMostOneClause a u b hua.symm hab,
      mem_countTwo.2 (.inr ⟨a, u, b, h, hua.symm, hab, rfl⟩),
      (List.toFinset_card_le _).trans (by simp [atMostOneClause]), by grind [atMostOneClause]⟩

private theorem nodup_edgeVerts_cons {m : ℕ} {M : List (CountEdge m)} (hnd : (edgeVerts M).Nodup)
    {u v : Fin m} (huv : u ≠ v) (hu : u ∉ edgeVerts M) (hv : v ∉ edgeVerts M) :
    (edgeVerts (countEdgeOfNe u v huv :: M)).Nodup := by
  change ((countEdgeOfNe u v huv).fst :: (countEdgeOfNe u v huv).snd :: edgeVerts M).Nodup
  dsimp only [countEdgeOfNe]
  split_ifs <;> simp [CountEdge.fst, CountEdge.snd, List.nodup_cons, huv, huv.symm, hu, hv, hnd]

private def edgePairs {m : ℕ} (M : List (CountEdge m)) : List (Fin m × CountEdge m) :=
  M.flatMap fun e => [(e.fst, e), (e.snd, e)]

private theorem edgePairs_map_fst {m : ℕ} (M : List (CountEdge m)) :
    (edgePairs M).map Prod.fst = edgeVerts M := by
  simp only [edgePairs, edgeVerts, List.map_flatMap, List.map_cons, List.map_nil]

private theorem mem_edgePairs {m : ℕ} {M : List (CountEdge m)} {x : Fin m × CountEdge m}
    (hx : x ∈ edgePairs M) :
    x.2 ∈ M ∧ (x.1 = x.2.fst ∨ x.1 = x.2.snd) := by
  grind [edgePairs]

private theorem countTwo_elim_matched {k : ℕ} (hk : 1 ≤ k)
    {M : List (CountEdge (2 * k + 1))} (hnd : (edgeVerts M).Nodup)
    {u : Fin (2 * k + 1)} (hu : u ∉ edgeVerts M) :
    ∃ ls : List (Clause (CountEdge (2 * k + 1))),
      (countTwo (2 * k + 1)).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
      ∃ d ∈ ls, ∀ l ∈ d,
        (∃ (v : Fin (2 * k + 1)) (huv : u ≠ v),
          v ∉ edgeVerts M ∧ l = (countEdgeOfNe u v huv, true)) ∨
        l ∈ M.map (fun e => (e, false)) := by
  let m := 2 * k + 1
  have hu_F : ∀ x ∈ edgePairs M, u ≠ x.1 := fun x hx h =>
    hu (edgePairs_map_fst M ▸ h ▸ List.mem_map_of_mem hx)
  let var : {x : Fin m × CountEdge m // x ∈ edgePairs M} → CountEdge m :=
    fun x => countEdgeOfNe u x.val.1 (hu_F x.val x.property)
  obtain ⟨ls, hp, hw, d, hd_mem, hd⟩ := resolve_pos_list_width (φ := countTwo m) (W := 2 * k)
    (keep := fun l => ∃ (v : Fin m) (huv : u ≠ v),
      v ∉ edgeVerts M ∧ l = (countEdgeOfNe u v huv, true))
    (var := var) (add := fun x => [(x.val.2, false)]) (baseBag := []) [] (edgePairs M).attach
    (fun x _ => by
      obtain ⟨heM, ha⟩ := mem_edgePairs x.property
      obtain ⟨ax, hax_in, hax_w, hax_other⟩ :=
        exists_atMostOne_of_endpoint hu heM ha (hu_F x.val x.property)
      exact ⟨[ax], IsProof.nil.mem hax_in, fun c hc => (List.mem_singleton.1 hc ▸ hax_w).trans
        (by omega), ax, List.mem_cons_self, fun l hl => by_cases Or.inl fun h =>
          Or.inr (List.mem_singleton.2 (hax_other l hl h))⟩)
    (fun pre x tail c heq hc => by
      let done := pre ++ [x]
      have hF_eq : (done.map (·.val.1)) ++ (tail.map (·.val.1)) = edgeVerts M := by
        rw [← List.map_append, show done ++ tail = (edgePairs M).attach by simpa [done] using heq,
          ← edgePairs_map_fst M]
        exact List.attach_map_val (f := Prod.fst)
      have hnd_eq : ((done.map (·.val.1)) ++ (tail.map (·.val.1))).Nodup := hF_eq ▸ hnd
      have hcard_A : (done.map (·.val.1)).toFinset.card = done.length := by
        rw [List.toFinset_card_of_nodup hnd_eq.of_append_left, List.length_map]
      refine countTwo_width_le_of_avoid (u := u) (A := (done.map (·.val.1)).toFinset)
        (negBag := done) (negLit := fun y => (y.val.2, false))
        (fun v hv => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
          exact Finset.mem_erase.2 ⟨(hu_F y.val y.property).symm, Finset.mem_univ _⟩)
        (by omega) fun l hl => ?_
      rcases hc l hl with ⟨y, hyt, rfl⟩ | ⟨v, huv, hvM, rfl⟩ | hbag
      · exact Or.inl ⟨y.val.1, hu_F y.val y.property, by
          simpa using fun hmem =>
            (List.nodup_append.1 hnd_eq).2.2 _ hmem _ (List.mem_map_of_mem hyt) rfl, rfl⟩
      · exact Or.inl ⟨v, huv, by simpa using fun hmem => hvM (hF_eq ▸ List.mem_append_left _ hmem),
          rfl⟩
      · exact Or.inr
          (by simpa only [List.append_nil, List.mem_flatMap, List.mem_singleton] using hbag))
    (IsProof.nil.mem (mem_countTwo.2 (.inl ⟨u, rfl⟩)))
    (fun c hc => (List.mem_singleton.1 hc).symm ▸ width_atLeastOneClause u)
    List.mem_cons_self
    (fun _ hl => by
      obtain ⟨v, huv, rfl⟩ := mem_atLeastOneClause hl
      by_cases hvM : v ∈ edgeVerts M
      · obtain ⟨x, hxF, rfl⟩ := List.mem_map.1 (edgePairs_map_fst M ▸ hvM)
        exact Or.inl ⟨⟨x, hxF⟩, List.mem_attach _ _, rfl⟩
      · exact Or.inr (Or.inl ⟨v, huv, hvM, rfl⟩))
  refine ⟨ls, hp, hw, d, hd_mem, fun l hl => (hd l hl).elim Or.inl fun hbag => Or.inr ?_⟩
  simp only [List.nil_append, List.append_nil, List.mem_flatMap, List.mem_singleton] at hbag
  obtain ⟨x, -, rfl⟩ := hbag
  exact List.mem_map_of_mem (mem_edgePairs x.property).1

private theorem countTwo_matching_refute {k : ℕ} (hk : 1 ≤ k) (rem : ℕ)
    (M : List (CountEdge (2 * k + 1))) (hrem : k - M.length = rem) (hnd : (edgeVerts M).Nodup) :
    ∃ ls : List (Clause (CountEdge (2 * k + 1))),
      (countTwo (2 * k + 1)).IsProof ls ∧ (∀ c ∈ ls, c.width ≤ 2 * k) ∧
      ∃ c ∈ ls, ∀ l ∈ c, l ∈ M.map (fun e => (e, false)) := by
  let m := 2 * k + 1
  have hcard_M : (edgeVerts M).toFinset.card = 2 * M.length := by
    rw [List.toFinset_card_of_nodup hnd, length_edgeVerts]
  have hM_le : M.length ≤ k := by finset_card
  obtain ⟨u, hu_fin⟩ : ∃ u : Fin m, u ∉ (edgeVerts M).toFinset := by finset_card
  have hu : u ∉ edgeVerts M := by simpa using hu_fin
  have hsub_M : (edgeVerts M).toFinset ⊆ Finset.univ.erase u := fun x hx =>
    Finset.mem_erase.2 ⟨fun hxu => hu (hxu ▸ List.mem_toFinset.1 hx), Finset.mem_univ x⟩
  obtain ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, hd₁⟩ := countTwo_elim_matched hk hnd hu
  match rem with
  | 0 =>
    have heq : (edgeVerts M).toFinset = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub_M (by finset_card)
    exact ⟨ls₁, hp₁, hw₁, d₁, hd₁_mem, fun l hl => (hd₁ l hl).elim (fun ⟨v, huv, hvnot, _⟩ =>
      absurd (List.mem_toFinset.1 (heq ▸ Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩)) hvnot)
      id⟩
  | rem + 1 =>
    let freeVerts : List (Fin m) := (List.finRange m).filter (fun v => v ≠ u ∧ v ∉ edgeVerts M)
    have hfree_mem : ∀ v, v ∈ freeVerts ↔ u ≠ v ∧ v ∉ edgeVerts M := fun v => by
      simp [freeVerts, ne_comm]
    let var : {v : Fin m // v ∈ freeVerts} → CountEdge m := fun v =>
      countEdgeOfNe u v.val ((hfree_mem v.val).1 v.property).1
    obtain ⟨ls, hp, hw, c, hc_mem, hc⟩ := resolve_pos_list_width (φ := countTwo m)
      (W := 2 * k) (keep := fun _ => False) (var := var) (add := fun _ => [])
      (baseBag := M.map (fun e => (e, false))) [] freeVerts.attach
      (fun v _ => by
        obtain ⟨huv, hv_free⟩ := (hfree_mem v.val).1 v.property
        obtain ⟨ls_sub, hp_sub, hw_sub, cv, hcv_mem, hcv⟩ := countTwo_matching_refute hk rem
          (var v :: M) (by grind) (nodup_edgeVerts_cons hnd huv hu hv_free)
        exact ⟨ls_sub, hp_sub, hw_sub, cv, hcv_mem, fun l hl => List.mem_cons.1 (hcv l hl)⟩)
      (fun _ _ _ _ _ hc => countTwo_width_le_of_avoid (u := u) (A := (edgeVerts M).toFinset)
        (negBag := M) (negLit := fun e => (e, false)) hsub_M (by omega) fun l hl => by
          rcases hc l hl with ⟨w, _, rfl⟩ | hfalse | hbag
          · obtain ⟨huw, hwM⟩ := (hfree_mem w.val).1 w.property
            exact Or.inl ⟨w.val, huw, by simpa using hwM, rfl⟩
          · exact False.elim hfalse
          · exact Or.inr (by simpa [List.mem_flatMap, List.mem_map, eq_comm] using hbag))
      hp₁ hw₁ hd₁_mem
      (fun l hl => (hd₁ l hl).elim
        (fun ⟨v, huv, hvnot, hlv⟩ => Or.inl ⟨⟨v, (hfree_mem v).2 ⟨huv, hvnot⟩⟩,
          List.mem_attach _ _, hlv⟩)
        (Or.inr ∘ Or.inr))
    exact ⟨ls, hp, hw, c, hc_mem, fun l hl => by simpa [List.mem_flatMap] using hc l hl⟩

/-- **Exact Resolution refutation width of `CNF.countTwo (2 * k + 1)`** (library-original zero-slack
characterization): for every `k : ℕ`, `Count₂(2 * k + 1)` is refutable in width `w` iff
`2 * k ≤ w`. -/
theorem refutableInWidth_countTwo_iff {k w : ℕ} :
    (CNF.countTwo (2 * k + 1)).RefutableInWidth w ↔ 2 * k ≤ w := by
  have hupper : (countTwo (2 * k + 1)).RefutableInWidth (2 * k) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨[[]], IsProof.nil.mem (mem_countTwo.2 (.inl ⟨0, rfl⟩)), List.mem_cons_self,
        fun c hc => by simp [List.mem_singleton.1 hc]⟩
    · obtain ⟨ls, hp, hw, c, hc_mem, hc_nil⟩ :=
        countTwo_matching_refute (Nat.one_le_iff_ne_zero.2 hk0) k [] (Nat.sub_zero k) List.nodup_nil
      have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc_nil l hl
      exact ⟨ls, hp, hnil ▸ hc_mem, hw⟩
  refine ⟨fun hw => ?_, hupper.mono⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Nat.zero_le w
  · by_contra hlt
    obtain ⟨S⟩ := nonempty_duplicatorStrategy_countTwo k (Nat.one_le_iff_ne_zero.2 hk0)
    have hS : DuplicatorStrategy (countTwo (2 * k + 1)) ((2 * k - 1) + 1) :=
      (by omega : 2 * k = (2 * k - 1) + 1) ▸ S
    exact hS.not_refutableInWidth (hw.mono (by omega))

end Cslib.Logic.PL.CNF
