/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery

/-!
# The comparisons made along an oracle's path

`Cslib.Query.LEQuery.queriedPairs oracle p` lists, in order, the pairs `(a, b)` that the
comparison program `p : FreeM (LEQuery α) γ` asks about (`a ≤ b`?) along the path that `oracle`
determines. It has exactly `p.countQueries oracle` entries, and two oracles that answer these
comparisons alike drive `p` along the same path, so they make the same comparisons and lead to the
same result. These facts are the bookkeeping behind adversary and fooling arguments for
comparison lower bounds.

## Main definitions

* `Cslib.Query.LEQuery.queriedPairs`: the comparisons made along an oracle's path.

## Main results

* `Cslib.Query.LEQuery.length_queriedPairs`: one entry per comparison.
* `Cslib.Query.LEQuery.queriedPairs_eq_of_agree`, `Cslib.Query.LEQuery.eval_eq_of_agree`: two
  oracles that answer the comparisons along the first one's path alike make the same comparisons
  and produce the same result.
* `Cslib.Query.LEQuery.exists_countQueries_ge_clog_of_separated`: `n` oracles, any two of which
  answer differently on a comparison made along the first one's path, force `⌈log₂ n⌉` comparisons
  under one of them, whether or not the results differ.
-/

public section

namespace Cslib.Query

variable {α γ : Type}

/-- The pairs `(a, b)` compared (`a ≤ b`?) along the path of `p` that `oracle` determines, in
order. -/
def LEQuery.queriedPairs (oracle : {ι : Type} → LEQuery α ι → ι) :
    FreeM (LEQuery α) γ → List (α × α)
  | .pure _ => []
  | .liftBind (.le a b) cont => (a, b) :: LEQuery.queriedPairs oracle (cont (oracle (.le a b)))

@[simp] theorem LEQuery.queriedPairs_pure (oracle : {ι : Type} → LEQuery α ι → ι) (x : γ) :
    LEQuery.queriedPairs oracle (pure x : FreeM (LEQuery α) γ) = [] := by
  rw [LEQuery.queriedPairs.eq_def]; rfl

@[simp] theorem LEQuery.queriedPairs_liftBind (oracle : {ι : Type} → LEQuery α ι → ι) (a b : α)
    (cont : Bool → FreeM (LEQuery α) γ) :
    LEQuery.queriedPairs oracle (FreeM.lift (.le a b) >>= cont) =
      (a, b) :: LEQuery.queriedPairs oracle (cont (oracle (.le a b))) := by
  rw [LEQuery.queriedPairs.eq_def]; rfl

/-- One entry per comparison: the list of compared pairs has length `p.countQueries oracle`. -/
@[simp] theorem LEQuery.length_queriedPairs (oracle : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ) :
    (LEQuery.queriedPairs oracle p).length = p.countQueries oracle := by
  induction p with
  | pure => rfl
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    simp only [FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, FreeM.countQueries_liftBind,
      List.length_cons, ih, Nat.add_comm]

/-- If `oracle'` answers every comparison along `oracle`'s path of `p` as `oracle` does, then it
drives `p` along the same path and makes the same comparisons. -/
theorem LEQuery.queriedPairs_eq_of_agree (oracle oracle' : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ)
    (hagree : ∀ a b, (a, b) ∈ LEQuery.queriedPairs oracle p →
      oracle (.le a b) = oracle' (.le a b)) :
    LEQuery.queriedPairs oracle' p = LEQuery.queriedPairs oracle p := by
  induction p with
  | pure => rfl
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    rw [FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, LEQuery.queriedPairs_liftBind,
      ← hagree a b (List.mem_cons_self ..),
      ih _ fun c d hcd => hagree c d (List.mem_cons_of_mem _ hcd)]

/-- If `oracle'` answers every comparison along `oracle`'s path of `p` as `oracle` does, then `p`
evaluates to the same result under both. -/
theorem LEQuery.eval_eq_of_agree (oracle oracle' : {ι : Type} → LEQuery α ι → ι)
    (p : FreeM (LEQuery α) γ)
    (hagree : ∀ a b, (a, b) ∈ LEQuery.queriedPairs oracle p →
      oracle (.le a b) = oracle' (.le a b)) :
    p.eval oracle' = p.eval oracle := by
  induction p with
  | pure => rfl
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    rw [FreeM.bind_eq_bind, FreeM.eval_liftBind, FreeM.eval_liftBind,
      ← hagree a b (List.mem_cons_self ..)]
    exact ih _ fun c d hcd => hagree c d (List.mem_cons_of_mem _ hcd)

/-- Finset form of `LEQuery.exists_countQueries_ge_clog_of_separated`, for the induction. -/
private theorem LEQuery.exists_mem_countQueries_ge_clog_of_separated {n : ℕ}
    (oracles : Fin n → ({ι : Type} → LEQuery α ι → ι)) (p : FreeM (LEQuery α) γ)
    (S : Finset (Fin n)) (hS : S.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ a b, (a, b) ∈ LEQuery.queriedPairs (oracles i) p ∧
      oracles i (.le a b) ≠ oracles j (.le a b)) :
    ∃ i ∈ S, Nat.clog 2 S.card ≤ p.countQueries (oracles i) := by
  induction p generalizing S with
  | pure x =>
    obtain ⟨i, hi⟩ := hS
    refine ⟨i, hi, ?_⟩
    have hS1 : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      by_contra hne
      obtain ⟨a, b, hab, -⟩ := hsep i hi j hj hne
      simp at hab
    simp [Nat.clog_of_right_le_one hS1]
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    by_cases hle : S.card ≤ 1
    · obtain ⟨i, hi⟩ := hS
      exact ⟨i, hi, by simp [Nat.clog_of_right_le_one hle]⟩
    -- The larger of the two answer classes keeps at least half of the oracles.
    obtain ⟨r, hr⟩ : ∃ r : Bool,
        S.card ≤ 2 * (S.filter fun i => oracles i (.le a b) = r).card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := S)
        (fun i => oracles i (.le a b) = true)
      simp only [Bool.not_eq_true] at hsplit
      by_cases h : (S.filter fun i => oracles i (.le a b) = true).card ≤
          (S.filter fun i => oracles i (.le a b) = false).card
      · exact ⟨false, by omega⟩
      · exact ⟨true, by omega⟩
    set S' := S.filter fun i => oracles i (.le a b) = r
    have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hiq⟩ := ih r S' hS' fun i hi j hj hne => by
      have him := Finset.mem_filter.mp hi
      have hjm := Finset.mem_filter.mp hj
      obtain ⟨c, d, hcd, hne'⟩ := hsep i him.1 j hjm.1 hne
      rw [FreeM.bind_eq_bind, LEQuery.queriedPairs_liftBind, List.mem_cons] at hcd
      rcases hcd with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact absurd (him.2.trans hjm.2.symm) hne'
      · exact ⟨c, d, him.2 ▸ h, hne'⟩
    have him := Finset.mem_filter.mp hi
    refine ⟨i, him.1, ?_⟩
    rw [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, him.2]
    calc Nat.clog 2 S.card
        = Nat.clog 2 ((S.card + 2 - 1) / 2) + 1 := Nat.clog_of_two_le Nat.one_lt_two (by omega)
      _ ≤ Nat.clog 2 S'.card + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      _ ≤ 1 + (cont r).countQueries (oracles i) := by omega

/-- **Counting bound for separated oracles.** If any two of `n` oracles are separated by a
comparison that `p` asks along the first one's path, on which they answer differently, then the
`n` oracles drive `p` along `n` distinct paths, so `p` makes at least `⌈log₂ n⌉` comparisons under
one of them. Unlike `FreeM.exists_countQueries_ge_clog`, the results need not be distinct. -/
theorem LEQuery.exists_countQueries_ge_clog_of_separated {n : ℕ}
    (p : FreeM (LEQuery α) γ) (oracles : Fin n → ({ι : Type} → LEQuery α ι → ι)) (hn : 0 < n)
    (hsep : ∀ i j, i ≠ j → ∃ a b, (a, b) ∈ LEQuery.queriedPairs (oracles i) p ∧
      oracles i (.le a b) ≠ oracles j (.le a b)) :
    ∃ i, Nat.clog 2 n ≤ p.countQueries (oracles i) := by
  obtain ⟨i, -, hi⟩ := LEQuery.exists_mem_countQueries_ge_clog_of_separated oracles p Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i _ j _ => hsep i j
  rw [Finset.card_univ, Fintype.card_fin] at hi
  exact ⟨i, hi⟩

end Cslib.Query
