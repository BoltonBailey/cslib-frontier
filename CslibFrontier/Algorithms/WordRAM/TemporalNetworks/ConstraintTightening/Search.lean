/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.LocalIncrementalPathConsistency
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Steps

/-!
# The search of the constraint-tightening program

The rounds of the program make the visits of `IncrementalPathConsistency.localSearch`, for some
order of the vertices in its input list, and their cost is paid by the full visits.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open TemporalNetworks.IncrementalPathConsistency (State tag localSearch)
open Cslib.Algorithms.Lean.MaximumCardinalitySearch (count)
open EntryRemoval (Bd bd_top bd_zero)

variable {n m : ℕ} {g : Arrays n m}

@[simp] theorem Arrays.head_back (j : Fin (2 * m)) : g.head (back j) = g.tail j := by
  simp [Arrays.head]

@[simp] theorem Arrays.tail_back (j : Fin (2 * m)) : g.tail (back j) = g.head j := rfl

/-! ### All comparisons of a visit -/

/-- The new bound for an entry. -/
private def St.val (g : Arrays n m) (c : WithTop ℤ) (σ : St n m) (j : Fin (2 * m)) : WithTop ℤ :=
  σ.toA (g.tail j) + c + σ.fromB (g.head j)

private theorem changed_eq_one {σ : St n m} {j : Fin (2 * m)} {v : WithTop ℤ} {ch : ℕ} :
    σ.changed j v ch = 1 ↔ ch = 1 ∨ ¬σ.weight j ≤ v := by
  unfold St.changed
  split_ifs <;> simp [*]

/-- What the comparison with the first arc on the list of `v` does. -/
private theorem compare_cons (c : WithTop ℤ) {v : Fin n} {σ : St n m} {i : Fin (2 * m)}
    {K : List (Fin (2 * m))} (hK : σ.lst v = i :: K) (hi : g.head i = v) (ch : ℕ) :
    let q := St.compare g c v (σ, ch)
    (∀ j, q.1.weight j = if j = i ∨ j = back i then σ.weight j ⊓ σ.val g c j else σ.weight j) ∧
    (q.2 = 1 ↔ (ch = 1 ∨ ¬σ.weight i ≤ σ.val g c i) ∨
      ¬σ.weight (back i) ≤ σ.val g c (back i)) ∧
    q.1.lst = Function.update σ.lst v K ∧ q.1.val g c = σ.val g c := by
  dsimp only
  refine ⟨fun j => ?_, ?_, ?_, by funext j; simp [St.val]⟩
  · by_cases h₁ : j = back i
    · subst h₁
      simp [St.compare, hK, St.low, St.val, hi, back_ne]
    · by_cases h₂ : j = i
      · subst h₂
        simp [St.compare, hK, St.low, St.val, hi, h₁]
      · simp [St.compare, hK, St.low, h₁, h₂]
  · simp only [St.compare, hK, changed_eq_one]
    simp [St.low, St.val, hi, back_ne]
  · simp [St.compare, hK, St.low]

/-- What the comparisons with all arcs on the list of `v` do. -/
private theorem iter_compare (c : WithTop ℤ) (v : Fin n) :
    ∀ (K : List (Fin (2 * m))) (σ : St n m) (ch : ℕ),
    σ.lst v = K → K.Nodup → (∀ j ∈ K, g.head j = v ∧ g.tail j ≠ v) →
    let q := (St.compare g c v)^[K.length] (σ, ch)
    (∀ j, q.1.weight j = if j ∈ K ∨ back j ∈ K then σ.weight j ⊓ σ.val g c j else σ.weight j) ∧
    (q.2 = 1 ↔ ch = 1 ∨ ∃ j ∈ K, ¬σ.weight j ≤ σ.val g c j ∨
      ¬σ.weight (back j) ≤ σ.val g c (back j)) ∧
    q.1.lst = Function.update σ.lst v []
  | [], σ, ch, hK, _, _ => by
    have : Function.update σ.lst v [] = σ.lst := by rw [← hK, Function.update_eq_self]
    simp [this]
  | i :: K, σ, ch, hK, hnd, hv => by
    obtain ⟨hiK, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hi, hit⟩ := hv i List.mem_cons_self
    have hb : back i ∉ K := fun h => hit (by simpa using (hv _ (List.mem_cons_of_mem _ h)).1)
    obtain ⟨hwt, hch, hlst, hval⟩ := compare_cons (g := g) c hK hi ch
    rw [List.length_cons, Function.iterate_succ_apply]
    generalize St.compare g c v (σ, ch) = q at hwt hch hlst hval ⊢
    obtain ⟨h₁, h₂, h₃⟩ := iter_compare c v K q.1 q.2 (by simp [hlst]) hnd
      fun j hj => hv j (List.mem_cons_of_mem _ hj)
    rw [hval] at h₁ h₂
    have hne {j} (hj : j ∈ K) : ¬(j = i ∨ j = back i) := by
      rintro (rfl | rfl)
      exacts [hiK hj, hb hj]
    have hne' {j} (hj : back j ∈ K) : ¬(j = i ∨ j = back i) := by
      rintro (rfl | rfl)
      exacts [hb hj, hiK (by simpa using hj)]
    refine ⟨fun j => ?_, h₂.trans ?_, h₃.trans (by simp [hlst])⟩
    · rw [h₁, hwt]
      have hbi : back j = i ↔ j = back i := ⟨fun e => by simp [← e], fun e => by simp [e]⟩
      have hiff : (j ∈ i :: K ∨ back j ∈ i :: K) ↔
          (j ∈ K ∨ back j ∈ K) ∨ (j = i ∨ j = back i) := by
        rw [List.mem_cons, List.mem_cons, hbi, or_or_or_comm, or_comm]
      by_cases hj : j ∈ K ∨ back j ∈ K
      · rw [ite_eq_left hj, ite_eq_right (hj.elim hne hne'), ite_eq_left (hiff.mpr (.inl hj))]
      · rw [ite_eq_right hj]
        by_cases hj' : j = i ∨ j = back i
        · rw [ite_eq_left hj', ite_eq_left (hiff.mpr (.inr hj'))]
        · rw [ite_eq_right hj', ite_eq_right fun h => (hiff.mp h).elim hj hj']
    · have : (∃ j ∈ K, ¬q.1.weight j ≤ σ.val g c j ∨ ¬q.1.weight (back j) ≤ σ.val g c (back j)) ↔
          ∃ j ∈ K, ¬σ.weight j ≤ σ.val g c j ∨ ¬σ.weight (back j) ≤ σ.val g c (back j) := by
        refine exists_congr fun j => and_congr_right fun hj => ?_
        rw [hwt, hwt, ite_eq_right (hne hj), ite_eq_right (hne' (by simpa))]
      rw [hch, this]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-! ### Passing on along all arcs -/

/-- The number of arcs on the stacks. -/
def St.stacked (σ : St n m) : ℕ := ∑ k ∈ Finset.range (n + 1), (σ.stk k).length

/-- The number of arcs on the lists of unmarked vertices. -/
def St.listed (σ : St n m) : ℕ := ∑ u, if σ.mark u then 0 else σ.cnt u

/-- What passing on along the arcs `O` does. -/
private structure Passed (g : Arrays n m) (x y : WithTop ℤ) (O : List (Fin (2 * m)))
    (p q : St n m × ℕ) : Prop where
  mark : q.1.mark = p.1.mark
  weight : q.1.weight = p.1.weight
  off u : (p.1.mark u = true ∨ ∀ j ∈ O, g.head j ≠ u) → q.1.toA u = p.1.toA u ∧
    q.1.fromB u = p.1.fromB u ∧ q.1.lst u = p.1.lst u ∧ q.1.cnt u = p.1.cnt u
  on j : j ∈ O → p.1.mark (g.head j) = false →
    q.1.toA (g.head j) = p.1.toA (g.head j) ⊓ (p.1.weight (back j) + x) ∧
    q.1.fromB (g.head j) = p.1.fromB (g.head j) ⊓ (y + p.1.weight j) ∧
    q.1.lst (g.head j) = j :: p.1.lst (g.head j) ∧
    q.1.cnt (g.head j) = p.1.cnt (g.head j) + 1
  stk k j : j ∈ q.1.stk k ↔
    j ∈ p.1.stk k ∨ j ∈ O ∧ p.1.mark (g.head j) = false ∧ k = p.1.cnt (g.head j) + 1
  top_le : p.2 ≤ q.2
  le_top j : j ∈ O → p.1.mark (g.head j) = false → p.1.cnt (g.head j) + 1 ≤ q.2
  top_le_n : p.2 ≤ n → (∀ j ∈ O, p.1.mark (g.head j) = false → p.1.cnt (g.head j) < n) → q.2 ≤ n
  top_add : q.2 ≤ p.2 + O.length
  stacked : q.1.stacked ≤ p.1.stacked + O.length
  listed : q.1.listed ≤ p.1.listed + O.length

private theorem passed_one (x y : WithTop ℤ) (p : St n m × ℕ) (i : Fin (2 * m)) (hp : ∀ u,
    p.1.mark u = false → p.1.cnt u ≤ p.2) : Passed g x y [i] p (St.pass g x y p i) := by
  unfold St.pass
  dsimp only
  split_ifs with hm
  · constructor <;> simp +contextual [hm]
  · have hm : p.1.mark (g.head i) = false := by simpa using hm
    refine ⟨rfl, rfl, fun u hu => ?_, fun j hj _ => ?_, fun k j => ?_, le_max_left _ _,
      fun j hj _ => ?_, fun h₁ h₂ => max_le h₁ (h₂ i (by simp) hm), ?_, ?_, ?_⟩
    · have : u ≠ g.head i := by
        rintro rfl
        simp [hm] at hu
      simp [this]
    · simp [List.mem_singleton.mp hj]
    · by_cases hk : k = p.1.cnt (g.head i) + 1
      · subst hk
        simp only [Function.update_self, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => h.elim (fun h => .inr ⟨h, h ▸ hm, h ▸ rfl⟩) .inl,
          fun h => h.elim .inr fun h => .inl h.1⟩
      · simp only [Function.update_of_ne hk, List.mem_singleton]
        refine ⟨.inl, ?_⟩
        rintro (h | ⟨rfl, -, h⟩)
        exacts [h, (hk h).elim]
    · exact List.mem_singleton.mp hj ▸ le_max_right _ _
    · exact max_le (Nat.le_succ _) (Nat.succ_le_succ (hp _ hm))
    · simp only [St.stacked, List.length_singleton]
      calc _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((p.1.stk k).length + if k = p.1.cnt (g.head i) + 1 then 1 else 0) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k = p.1.cnt (g.head i) + 1
            · subst hk
              simp
            · simp [hk]
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            split_ifs <;> omega
    · simp only [St.listed, List.length_singleton]
      calc _ ≤ ∑ u, ((if p.1.mark u then 0 else p.1.cnt u) + if u = g.head i then 1 else 0) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hu : u = g.head i
            · subst hu
              simp [hm]
            · simp [hu]
        _ ≤ _ := by simp [Finset.sum_add_distrib]

private theorem passed_foldl (x y : WithTop ℤ) : ∀ (O : List (Fin (2 * m))) (p : St n m × ℕ),
    (O.map g.head).Nodup → (∀ u, p.1.mark u = false → p.1.cnt u ≤ p.2) →
      Passed g x y O p (O.foldl (St.pass g x y) p)
  | [], p, _, _ => by constructor <;> simp
  | i :: O, p, hO, hp => by
    obtain ⟨hi, hO⟩ := List.nodup_cons.mp hO
    have hi : ∀ j ∈ O, g.head j ≠ g.head i := fun j hj e => hi (e ▸ List.mem_map_of_mem hj)
    have h₁ := passed_one (g := g) x y p i hp
    have h₂ := passed_foldl x y O (St.pass g x y p i) hO fun u hu => by
      rw [h₁.mark] at hu
      by_cases hiu : g.head i = u
      · subst hiu
        exact ((h₁.on i (by simp) hu).2.2.2).trans_le (h₁.le_top i (by simp) hu)
      · exact (h₁.off u (.inr (by simpa using hiu))).2.2.2.trans_le ((hp u hu).trans h₁.top_le)
    rw [List.foldl_cons]
    have hlen {a b : ℕ} (h : a ≤ b + [i].length) : a + O.length ≤ b + (i :: O).length := by
      simp only [List.length_cons, List.length_nil] at *
      omega
    have hcnt (j) (hj : j ∈ O) := h₁.off (g.head j) (.inr (by simpa using (hi j hj).symm))
    refine ⟨h₂.mark.trans h₁.mark, h₂.weight.trans h₁.weight, fun u hu => ?_, fun j hj hm => ?_,
      fun k j => ?_, h₁.top_le.trans h₂.top_le, fun j hj hm => ?_, fun hn hc => ?_, ?_, ?_, ?_⟩
    · have e₁ := h₁.off u (hu.imp_right (by simp +contextual))
      have e₂ := h₂.off u (hu.imp (h₁.mark ▸ id) (by simp +contextual))
      exact ⟨e₂.1.trans e₁.1, e₂.2.1.trans e₁.2.1, e₂.2.2.1.trans e₁.2.2.1,
        e₂.2.2.2.trans e₁.2.2.2⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · have e₂ := h₂.off (g.head j) (.inr hi)
        rw [e₂.1, e₂.2.1, e₂.2.2.1, e₂.2.2.2]
        exact h₁.on j (by simp) hm
      · have := h₂.on j hj (by rwa [h₁.mark])
        rwa [h₁.weight, (hcnt j hj).1, (hcnt j hj).2.1, (hcnt j hj).2.2.1, (hcnt j hj).2.2.2]
          at this
    · rw [h₂.stk, h₁.stk, h₁.mark]
      have : (j ∈ O ∧ p.1.mark (g.head j) = false ∧ k = (St.pass g x y p i).1.cnt (g.head j) + 1) ↔
          j ∈ O ∧ p.1.mark (g.head j) = false ∧ k = p.1.cnt (g.head j) + 1 :=
        and_congr_right fun hj => by rw [(hcnt j hj).2.2.2]
      rw [this]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (h₁.le_top j (by simp) hm).trans h₂.top_le
      · simpa only [(hcnt j hj).2.2.2] using h₂.le_top j hj (by rwa [h₁.mark])
    · refine h₂.top_le_n (h₁.top_le_n hn fun j hj => hc j ?_) fun j hj hm => ?_
      · simp [List.mem_singleton.mp hj]
      · exact (hcnt j hj).2.2.2.trans_lt (hc j (List.mem_cons_of_mem _ hj) (h₁.mark ▸ hm))
    · exact h₂.top_add.trans (hlen h₁.top_add)
    · exact h₂.stacked.trans (hlen h₁.stacked)
    · exact h₂.listed.trans (hlen h₁.listed)

/-! ### The relation to the algorithm -/

/-- The arrays represent the graph `Γ`. -/
structure Arrays.Rep (g : Arrays n m) (Γ : SimpleGraph (Fin n)) : Prop where
  mem_out v j : j ∈ g.out v ↔ g.tail j = v
  simple v : g.Simple v
  adj u v : Γ.Adj u v ↔ ∃ j, g.tail j = u ∧ g.head j = v

private theorem Arrays.Rep.inj {Γ : SimpleGraph (Fin n)} (hg : g.Rep Γ) {i j : Fin (2 * m)}
    (ht : g.tail i = g.tail j) (hh : g.head i = g.head j) : i = j :=
  List.inj_on_of_nodup_map (hg.simple (g.tail j)) ((hg.mem_out _ _).mpr ht)
    ((hg.mem_out _ _).mpr rfl) hh

theorem Arrays.Rep.arc {Γ : SimpleGraph (Fin n)} (hg : g.Rep Γ) (j : Fin (2 * m)) :
    Γ.Adj (g.tail j) (g.head j) := (hg.adj _ _).mpr ⟨j, rfl, rfl⟩

/-- The abstract state `σ` with the largest list length `top` belongs to the state and the full
visits in `p`. The arcs on the stacks lead to every unmarked vertex with a list, if `E` holds for
it. The numbers are bounded in terms of `M`. -/
structure Rel (g : Arrays n m) (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    (D : Fin n → Fin n → WithTop ℤ) (M : ℕ) (E : Fin n → Prop) (σ : St n m) (top : ℕ)
    (p : State (Fin n) ℤ × List (Fin n)) : Prop where
  weight j : σ.weight j = p.1.weight (g.tail j) (g.head j)
  orig j : ¬(g.tail j ∈ p.2 ∧ g.head j ∈ p.2) → σ.weight j = D (g.tail j) (g.head j)
  mark v : v ∈ p.2 → σ.mark v = true
  nodup : p.2.Nodup
  toA u : u ∈ p.2 ∨ σ.mark u = false → σ.toA u = p.1.toA u
  fromB u : u ∈ p.2 ∨ σ.mark u = false → σ.fromB u = p.1.fromB u
  lst_nodup u : (σ.lst u).Nodup
  lst u j : j ∈ σ.lst u → g.head j = u ∧ g.tail j ∈ p.2
  mem_lst j : σ.mark (g.head j) = false → g.tail j ∈ p.2 → j ∈ σ.lst (g.head j)
  length u : σ.mark u = false → (σ.lst u).length = σ.cnt u
  cnt u : σ.mark u = false → σ.cnt u = count Γ p.2 u
  stk k j : j ∈ σ.stk k → g.tail j ∈ p.2 ∧ k ≤ top ∧
    (σ.mark (g.head j) = false → k ≤ σ.cnt (g.head j))
  exists_stk u : σ.mark u = false → E u → 0 < σ.cnt u → ∃ j ∈ σ.stk (σ.cnt u), g.head j = u
  cnt_le u : σ.mark u = false → σ.cnt u ≤ top
  top_le : top ≤ n
  bd_toA u : Bd (p.2.length * M) (σ.toA u)
  bd_fromB u : Bd (p.2.length * M) (σ.fromB u)
  bd_weight j : Bd ((2 * n + 1) * M) (σ.weight j)

variable {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj] {D : Fin n → Fin n → WithTop ℤ} {M : ℕ}
  {E : Fin n → Prop} {σ : St n m} {top : ℕ} {p : State (Fin n) ℤ × List (Fin n)}

private theorem Rel.length_le (h : Rel g Γ D M E σ top p) : p.2.length ≤ n := by
  simpa using h.nodup.length_le_card

private theorem Rel.small (h : Rel g Γ D M E σ top p) {c : ℤ} (hc : Bd M (c : WithTop ℤ)) :
    Small ((2 * n + 1) * M) (c : WithTop ℤ) σ := by
  have := Nat.mul_le_mul_right M h.length_le
  have e : (2 * n + 1) * M = 2 * (n * M) + M := by ring
  exact ⟨hc.mono (by omega), fun v => (h.bd_toA v).mono (by omega),
    fun v => (h.bd_fromB v).mono (by omega), fun v => ((h.bd_toA v).add hc).mono (by omega)⟩

/-- Whether the visit of `v` is a full one. -/
private def Full (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] (c : ℤ) (v : Fin n)
    (p : State (Fin n) ℤ × List (Fin n)) : Prop :=
  ∃ x ∈ p.2, (tag Γ c p.2 v p.1).weight x v ≠ p.1.weight x v ∨
    (tag Γ c p.2 v p.1).weight v x ≠ p.1.weight v x

/-- The comparisons of a visit do what `tag` does with the entries. -/
private theorem Rel.compared (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) (c : ℤ) {v : Fin n}
    (hv : σ.mark v = false) (ch : ℕ) :
    (∀ j, (σ.compared g c v ch).1.weight j =
      (tag Γ c p.2 v p.1).weight (g.tail j) (g.head j)) ∧
    ((σ.compared g c v ch).2 = 1 ↔ ch = 1 ∨ Full Γ c v p) ∧
    (σ.compared g c v ch).1.lst = Function.update σ.lst v [] := by
  have hvL : v ∉ p.2 := fun h' => by simp [h.mark v h'] at hv
  obtain ⟨h₁, h₂, h₃⟩ := iter_compare (g := g) (c : WithTop ℤ) v (σ.lst v)
    { σ with mark := Function.update σ.mark v true } ch rfl (h.lst_nodup v)
    fun j hj => ⟨(h.lst v j hj).1, fun e => hvL (e ▸ (h.lst v j hj).2)⟩
  rw [h.length v hv] at h₁ h₂ h₃
  have hmem (j) : j ∈ σ.lst v ↔ g.head j = v ∧ g.tail j ∈ p.2 :=
    ⟨h.lst v j, fun ⟨e, ht⟩ => e ▸ h.mem_lst j (by rwa [e]) ht⟩
  have hval (j) (hj : j ∈ σ.lst v ∨ back j ∈ σ.lst v) :
      St.val g c { σ with mark := Function.update σ.mark v true } j =
        p.1.toA (g.tail j) + c + p.1.fromB (g.head j) := by
    simp only [hmem, Arrays.head_back, Arrays.tail_back] at hj
    simp only [St.val]
    rw [h.toA _ (hj.elim (fun h => .inl h.2) fun h => .inr (h.1 ▸ hv)),
      h.fromB _ (hj.elim (fun h => .inr (h.1 ▸ hv)) fun h => .inl h.2)]
  have hw (j) : (tag Γ c p.2 v p.1).weight (g.tail j) (g.head j) =
      if j ∈ σ.lst v ∨ back j ∈ σ.lst v then
        σ.weight j ⊓ St.val g c { σ with mark := Function.update σ.mark v true } j
      else σ.weight j := by
    have hiff : (Γ.Adj (g.tail j) (g.head j) ∧
        (g.tail j ∈ p.2 ∧ g.head j = v ∨ g.tail j = v ∧ g.head j ∈ p.2)) ↔
          j ∈ σ.lst v ∨ back j ∈ σ.lst v := by
      simp only [hmem, Arrays.head_back, Arrays.tail_back, hg.arc, true_and]
      tauto
    simp only [tag, hiff, h.weight]
    split_ifs with hj
    · rw [hval j hj]
    · rfl
  refine ⟨fun j => (h₁ j).trans (hw j).symm, h₂.trans (or_congr_right ?_), h₃⟩
  constructor
  · rintro ⟨j, hj, hlt⟩
    obtain ⟨rfl, ht⟩ := h.lst v j hj
    refine ⟨g.tail j, ht, hlt.imp (fun hlt => ?_) fun hlt => ?_⟩
    · rw [hw j, ite_eq_left (.inl hj), ← h.weight j]
      exact fun e => hlt (inf_eq_left.mp e)
    · have := hw (back j)
      simp only [Arrays.head_back, Arrays.tail_back, back_back] at this
      rw [this, ite_eq_left (.inr hj)]
      have e := h.weight (back j)
      simp only [Arrays.head_back, Arrays.tail_back] at e
      rw [← e]
      exact fun e => hlt (inf_eq_left.mp e)
  · rintro ⟨x, hx, hne⟩
    have hadj : Γ.Adj x v := by
      by_contra hn
      simp only [tag, hn, false_and, ite_false, ne_eq, not_true_eq_false, false_or,
        ite_eq_right_iff, not_forall] at hne
      obtain ⟨h', -⟩ := hne
      exact hn h'.1.symm
    obtain ⟨j, rfl, rfl⟩ := (hg.adj _ _).mp hadj
    have hj := (hmem j).mpr ⟨rfl, hx⟩
    refine ⟨j, hj, hne.imp (fun hne hle => hne ?_) fun hne hle => hne ?_⟩
    · rw [hw j, ite_eq_left (.inl hj), ← h.weight j, inf_eq_left.mpr hle]
    · have := hw (back j)
      simp only [Arrays.head_back, Arrays.tail_back, back_back] at this
      have e := h.weight (back j)
      simp only [Arrays.head_back, Arrays.tail_back] at e
      rw [this, ite_eq_left (.inr hj), ← e, inf_eq_left.mpr hle]

@[simp] private theorem compared_mark (c : WithTop ℤ) (v : Fin n) (ch : ℕ) :
    (σ.compared g c v ch).1.mark = Function.update σ.mark v true := by simp [St.compared]

@[simp] private theorem compared_cnt (c : WithTop ℤ) (v : Fin n) (ch : ℕ) :
    (σ.compared g c v ch).1.cnt = σ.cnt := by simp [St.compared]

@[simp] private theorem compared_toA (c : WithTop ℤ) (v : Fin n) (ch : ℕ) :
    (σ.compared g c v ch).1.toA = σ.toA := by simp [St.compared]

@[simp] private theorem compared_fromB (c : WithTop ℤ) (v : Fin n) (ch : ℕ) :
    (σ.compared g c v ch).1.fromB = σ.fromB := by simp [St.compared]

@[simp] private theorem compared_stk (c : WithTop ℤ) (v : Fin n) (ch : ℕ) :
    (σ.compared g c v ch).1.stk = σ.stk := by simp [St.compared]

private theorem update_eq_false {f : Fin n → Bool} {u v : Fin n} :
    Function.update f v true u = false ↔ u ≠ v ∧ f u = false := by
  by_cases h : u = v
  · subst h
    simp
  · simp [h]

private theorem Rel.notMem (h : Rel g Γ D M E σ top p) {v : Fin n} (hv : σ.mark v = false) :
    v ∉ p.2 :=
  fun h' => by simp [h.mark v h'] at hv

private theorem Rel.cnt_lt (h : Rel g Γ D M E σ top p) {v : Fin n} (hv : σ.mark v = false) :
    σ.cnt v < n := by
  rw [h.cnt v hv]
  have := (List.nodup_cons.mpr ⟨h.notMem hv, h.nodup⟩).length_le_card
  rw [List.length_cons, Fintype.card_fin] at this
  exact (List.countP_le_length).trans_lt this

/-- The entries of `tag` stay small. -/
private theorem Rel.bd_tag (h : Rel g Γ D M E σ top p) {c : ℤ} (hc : Bd M (c : WithTop ℤ))
    {v : Fin n} (hv : σ.mark v = false) (j : Fin (2 * m)) :
    Bd ((2 * n + 1) * M) ((tag Γ c p.2 v p.1).weight (g.tail j) (g.head j)) := by
  simp only [tag, ← h.weight j]
  split_ifs with hj
  · refine (h.bd_weight j).inf ?_
    rw [← h.toA _ (hj.2.elim (fun h => .inl h.1) fun h => .inr (h.1 ▸ hv)),
      ← h.fromB _ (hj.2.elim (fun h => .inr (h.2 ▸ hv)) fun h => .inl h.2)]
    have := Nat.mul_le_mul_right M h.length_le
    have e : (2 * n + 1) * M = 2 * (n * M) + M := by ring
    exact (((h.bd_toA _).add hc).add (h.bd_fromB _)).mono (by omega)
  · exact h.bd_weight j

/-- The entries of `tag` between vertices that are not both visited are those of the network. -/
private theorem Rel.tag_orig (h : Rel g Γ D M E σ top p) (c : ℤ) {v : Fin n} (j : Fin (2 * m))
    (hj : ¬(g.tail j ∈ v :: p.2 ∧ g.head j ∈ v :: p.2)) :
    (tag Γ c p.2 v p.1).weight (g.tail j) (g.head j) = D (g.tail j) (g.head j) := by
  simp only [tag]
  rw [ite_eq_right, ← h.weight j,
    h.orig j fun h => hj ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩]
  rintro ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> exact hj (by simp [h₁, h₂])

private theorem Rel.visitOk (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hc : Bd M (c : WithTop ℤ)) {v : Fin n} (hv : σ.mark v = false) (ch : ℕ) :
    VisitOk ((2 * n + 1) * M) g c v ch σ := by
  obtain ⟨hw, -, hl⟩ := h.compared hg c hv ch
  refine ⟨h.small hc, hg.simple v, fun _ j hj hm => ?_⟩
  have ht := (hg.mem_out v j).mp hj
  have hvL := h.notMem hv
  rw [compared_mark, update_eq_false] at hm
  have hB := h.small hc
  refine ⟨fun u hu => ?_, fun k hk => ?_, by simpa using h.cnt_lt hm.2,
    hw (back j) ▸ h.bd_tag hc hv _, hw j ▸ h.bd_tag hc hv _, hB.toA v, hB.fromB v⟩
  · rw [hl] at hu
    by_cases huv : u = v
    · subst huv
      simp at hu
    · rw [Function.update_of_ne huv] at hu
      exact hvL (ht ▸ (h.lst u j hu).2)
  · rw [compared_stk] at hk
    exact hvL (ht ▸ (h.stk k j hk).1)

/-- **A visit that is dropped.** -/
private theorem Rel.drop (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) {c : ℤ} {v : Fin n}
    (hv : σ.mark v = false) (hE : ∀ u, u ≠ v → E u) (hF : ¬Full Γ c v p) :
    Rel g Γ D M (fun _ => True) (σ.compared g c v 0).1 top p := by
  obtain ⟨hw, -, hl⟩ := h.compared hg c hv 0
  have hsame (j) : (tag Γ c p.2 v p.1).weight (g.tail j) (g.head j) =
      p.1.weight (g.tail j) (g.head j) := by
    by_contra hne
    have hj : g.tail j ∈ p.2 ∧ g.head j = v ∨ g.tail j = v ∧ g.head j ∈ p.2 := by
      by_contra hj
      exact hne (by simp [tag, hj])
    rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hF ⟨_, h₁, .inl (h₂ ▸ hne)⟩
    · exact hF ⟨_, h₂, .inr (h₁ ▸ hne)⟩
  have hw' (j) := (hw j).trans (hsame j)
  constructor <;> try simp only [compared_mark, compared_cnt, compared_toA, compared_fromB,
    compared_stk, update_eq_false, hl]
  · exact hw'
  · exact fun j hj => (hw' j).trans ((h.weight j).symm.trans (h.orig j hj))
  · exact fun u hu => by by_cases huv : u = v <;> simp [huv, h.mark u hu]
  · exact h.nodup
  · exact fun u hu => h.toA u (hu.imp_right And.right)
  · exact fun u hu => h.fromB u (hu.imp_right And.right)
  · exact fun u => by by_cases huv : u = v <;> simp [huv, h.lst_nodup u]
  · intro u j hj
    by_cases huv : u = v <;> simp only [huv, Function.update_self, ne_eq, not_false_eq_true,
      Function.update_of_ne, List.not_mem_nil] at hj
    exact h.lst u j hj
  · exact fun j hj ht => by simpa [hj.1] using h.mem_lst j hj.2 ht
  · exact fun u hu => by simpa [hu.1] using h.length u hu.2
  · exact fun u hu => h.cnt u hu.2
  · exact fun k j hj => ⟨(h.stk k j hj).1, (h.stk k j hj).2.1, fun hm => (h.stk k j hj).2.2 hm.2⟩
  · exact fun u hu _ hc => h.exists_stk u hu.2 (hE u hu.1) hc
  · exact fun u hu => h.cnt_le u hu.2
  · exact h.top_le
  · exact h.bd_toA
  · exact h.bd_fromB
  · exact fun j => (hw' j).trans (h.weight j).symm ▸ h.bd_weight j

/-- What a full visit of `v` does with a vertex `u`: it gets an arc from `v`, or it stays as it is
because it is `v`, marked, or no neighbor of `v`. -/
private theorem Rel.full_vertex (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hD : ∀ i j, Bd M (D i j)) {v : Fin n} (hv : σ.mark v = false) (ch : ℕ) {q : St n m × ℕ}
    (hP : Passed g (σ.toA v) (σ.fromB v) (g.out v) ((σ.compared g c v ch).1, top) q) (u : Fin n) :
    (∃ j ∈ g.out v, g.head j = u ∧ (u ≠ v ∧ σ.mark u = false ∧ Γ.Adj u v) ∧
      (Bd M (p.1.weight u v) ∧ Bd M (p.1.weight v u)) ∧
      q.1.toA u = σ.toA u ⊓ (p.1.weight u v + σ.toA v) ∧
      q.1.fromB u = σ.fromB u ⊓ (σ.fromB v + p.1.weight v u) ∧
      q.1.lst u = j :: σ.lst u ∧ q.1.cnt u = σ.cnt u + 1) ∨
    (σ.mark u = false → ¬Γ.Adj u v) ∧ q.1.toA u = σ.toA u ∧ q.1.fromB u = σ.fromB u ∧
      q.1.lst u = (if u = v then [] else σ.lst u) ∧ q.1.cnt u = σ.cnt u := by
  obtain ⟨hw, -, hl⟩ := h.compared hg c hv ch
  have hoff := hP.off u
  simp only [compared_mark, compared_toA, compared_fromB, compared_cnt, hl,
    Function.update_apply] at hoff
  by_cases hu : u = v ∨ σ.mark u = true
  · refine .inr ⟨fun hm hadj => ?_, hoff (.inl (by simpa [or_iff_not_imp_left] using hu))⟩
    rcases hu with rfl | hu
    exacts [hadj.ne rfl, by simp [hu] at hm]
  obtain ⟨huv, hm⟩ := not_or.mp hu
  rw [Bool.not_eq_true] at hm
  by_cases hadj : Γ.Adj u v
  · obtain ⟨j, ht, rfl⟩ := (hg.adj _ _).mp hadj.symm
    have hj := (hg.mem_out v j).mpr ht
    have hon := hP.on j hj (by simp [huv, hm])
    have hu := h.notMem hm
    have hvL := h.notMem hv
    have h₁ := h.weight j
    have h₂ := h.weight (back j)
    have e₁ := hw j
    have e₂ := hw (back j)
    simp only [Arrays.tail_back, Arrays.head_back, ht] at h₁ h₂ e₁ e₂
    simp only [compared_toA, compared_fromB, compared_cnt, hl, Function.update_of_ne huv, e₁, e₂,
      tag, hu, hvL, false_and, and_false, or_self, ite_false] at hon
    refine .inl ⟨j, hj, rfl, ⟨huv, hm, hadj⟩, ⟨?_, ?_⟩, hon⟩
    · rw [← h₂, h.orig (back j) (by simp [hu])]
      exact hD _ _
    · rw [← h₁, h.orig j (by simp [hu])]
      exact hD _ _
  · exact .inr ⟨fun _ => hadj, hoff (.inr fun j hj e =>
      hadj ((hg.adj _ _).mpr ⟨j, (hg.mem_out v j).mp hj, e⟩).symm)⟩

/-- **A full visit.** -/
private theorem Rel.full (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j)) {v : Fin n}
    (hv : σ.mark v = false) (hE : ∀ u, u ≠ v → E u) (ch : ℕ) {q : St n m × ℕ}
    (hP : Passed g (σ.toA v) (σ.fromB v) (g.out v) ((σ.compared g c v ch).1, top) q) :
    Rel g Γ D M (fun _ => True) q.1 q.2 (tag Γ c p.2 v p.1, v :: p.2) := by
  have hw := (h.compared hg c hv ch).1
  have hvL := h.notMem hv
  have hM (u) : q.1.mark u = false ↔ u ≠ v ∧ σ.mark u = false := by
    rw [hP.mark, compared_mark, update_eq_false]
  have hcase := h.full_vertex hg hD hv ch hP
  have hold {u} (hu : u ∈ v :: p.2 ∨ q.1.mark u = false) : u ∈ p.2 ∨ σ.mark u = false :=
    hu.elim (fun hu => (List.mem_cons.mp hu).elim (fun e => .inr (e ▸ hv)) .inl)
      fun hu => .inr ((hM u).mp hu).2
  have hstk (k j) : j ∈ q.1.stk k ↔ j ∈ σ.stk k ∨ j ∈ g.out v ∧
      (g.head j ≠ v ∧ σ.mark (g.head j) = false) ∧ k = σ.cnt (g.head j) + 1 := by
    simpa only [compared_stk, compared_mark, compared_cnt, update_eq_false] using hP.stk k j
  have htop (j) (hj : j ∈ g.out v) (hm : g.head j ≠ v ∧ σ.mark (g.head j) = false) :
      σ.cnt (g.head j) + 1 ≤ q.2 := by
    simpa using hP.le_top j hj (by rwa [compared_mark, update_eq_false])
  have hlen : (v :: p.2).length * M = M + p.2.length * M := by
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
  refine ⟨fun j => (congrFun hP.weight j).trans (hw j),
    fun j hj => (congrFun hP.weight j).trans ((hw j).trans (h.tag_orig c j hj)), fun u hu => ?_,
    List.nodup_cons.mpr ⟨hvL, h.nodup⟩, fun u hu => ?_, fun u hu => ?_, fun u => ?_,
    fun u j hj => ?_, fun j hj ht => ?_, fun u hu => ?_, fun u hu => ?_, fun k j hj => ?_,
    fun u hu _ hpos => ?_, fun u hu => ?_, ?_, fun u => ?_, fun u => ?_, fun j => ?_⟩
  · by_contra hm
    obtain ⟨huv, hm⟩ := (hM u).mp (by simpa using hm)
    exact (List.mem_cons.mp hu).elim huv (h.notMem hm)
  · rcases hcase u with ⟨_, -, -, ⟨-, hm, hadj⟩, -, e, -⟩ | ⟨hna, e, -⟩
    · simp [e, h.toA u (.inr hm), h.toA v (.inr hv), tag, hadj, h.notMem hm]
    · rw [e, h.toA u (hold hu)]
      exact (ite_eq_right fun h' => hna ((hold hu).resolve_left h'.2) h'.1).symm
  · rcases hcase u with ⟨_, -, -, ⟨-, hm, hadj⟩, -, -, e, -⟩ | ⟨hna, -, e, -⟩
    · simp [e, h.fromB u (.inr hm), h.fromB v (.inr hv), tag, hadj, h.notMem hm]
    · rw [e, h.fromB u (hold hu)]
      exact (ite_eq_right fun h' => hna ((hold hu).resolve_left h'.2) h'.1).symm
  · rcases hcase u with ⟨i, hi, -, -, -, -, -, e, -⟩ | ⟨-, -, -, e, -⟩ <;> rw [e]
    · exact List.nodup_cons.mpr
        ⟨fun h' => hvL ((hg.mem_out v i).mp hi ▸ (h.lst u i h').2), h.lst_nodup u⟩
    · split_ifs
      exacts [List.nodup_nil, h.lst_nodup u]
  · rcases hcase u with ⟨i, hi, hiu, -, -, -, -, e, -⟩ | ⟨-, -, -, e, -⟩ <;> rw [e] at hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hiu, by simp [(hg.mem_out v j).mp hi]⟩
      · exact (h.lst u j hj).imp_right (List.mem_cons_of_mem _)
    · split_ifs at hj
      · simp at hj
      · exact (h.lst u j hj).imp_right (List.mem_cons_of_mem _)
  · obtain ⟨hjv, hm⟩ := (hM _).mp hj
    rcases hcase (g.head j) with ⟨i, hi, hij, -, -, -, -, e, -⟩ | ⟨hna, -, -, e, -⟩ <;> rw [e]
    · rcases List.mem_cons.mp ht with ht | ht
      · rw [hg.inj (((hg.mem_out v i).mp hi).trans ht.symm) hij]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.mem_lst j hm ht)
    · rw [ite_eq_right hjv]
      refine h.mem_lst j hm ((List.mem_cons.mp ht).resolve_left fun ht => ?_)
      exact hna hm (ht ▸ (hg.arc j).symm)
  · obtain ⟨huv, hm⟩ := (hM _).mp hu
    rcases hcase u with ⟨i, -, -, -, -, -, -, e, e'⟩ | ⟨-, -, -, e, e'⟩ <;> rw [e, e']
    · rw [List.length_cons, h.length u hm]
    · rw [ite_eq_right huv, h.length u hm]
  · have hm := ((hM _).mp hu).2
    rw [count, List.countP_cons, ← count]
    rcases hcase u with ⟨i, -, -, ⟨-, -, hadj⟩, -, -, -, -, e⟩ | ⟨hna, -, -, -, e⟩
    · simp [e, h.cnt u hm, hadj]
    · simp [e, h.cnt u hm, hna hm]
  · rcases (hstk k j).mp hj with hj | ⟨hjv, hm, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h.stk k j hj
      refine ⟨List.mem_cons_of_mem _ h₁, h₂.trans hP.top_le, fun hm => ?_⟩
      have h₃ := h₃ ((hM _).mp hm).2
      rcases hcase (g.head j) with ⟨_, -, -, -, -, -, -, -, e⟩ | ⟨-, -, -, -, e⟩ <;> omega
    · refine ⟨by simp [(hg.mem_out v j).mp hjv], htop j hjv hm, fun _ => ?_⟩
      rcases hcase (g.head j) with ⟨_, -, -, -, -, -, -, -, e⟩ | ⟨hna, -⟩
      · exact e.ge
      · exact (hna hm.2 ((hg.mem_out v j).mp hjv ▸ (hg.arc j).symm)).elim
  · obtain ⟨huv, hm⟩ := (hM _).mp hu
    rcases hcase u with ⟨i, hi, rfl, -, -, -, -, -, e⟩ | ⟨-, -, -, -, e⟩
    · exact ⟨i, (hstk _ i).mpr (.inr ⟨hi, ⟨huv, hm⟩, e⟩), rfl⟩
    · rw [e] at hpos ⊢
      obtain ⟨j, hj, hju⟩ := h.exists_stk u hm (hE u huv) hpos
      exact ⟨j, (hstk _ j).mpr (.inl hj), hju⟩
  · have hm := (hM _).mp hu
    rcases hcase u with ⟨i, hi, rfl, -, -, -, -, -, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e]
    · exact htop i hi hm
    · exact (h.cnt_le u hm.2).trans hP.top_le
  · refine hP.top_le_n h.top_le fun j _ hm => ?_
    rw [compared_mark, update_eq_false] at hm
    exact (compared_cnt ..).symm ▸ h.cnt_lt hm.2
  · change Bd ((v :: p.2).length * M) _
    rw [hlen]
    rcases hcase u with ⟨_, -, -, -, ⟨b, -⟩, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    · exact ((h.bd_toA u).mono (by omega)).inf (b.add (h.bd_toA v))
    · exact (h.bd_toA u).mono (by omega)
  · change Bd ((v :: p.2).length * M) _
    rw [hlen]
    rcases hcase u with ⟨_, -, -, -, ⟨-, b⟩, -, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
    · exact ((h.bd_fromB u).mono (by omega)).inf (((h.bd_fromB v).add b).mono (by omega))
    · exact (h.bd_fromB u).mono (by omega)
  · exact (congrFun hP.weight j).trans (hw j) ▸ h.bd_tag hc hv j

/-! ### Cost of the visits -/

/-- The number of arcs from the vertices of a list. -/
def Arrays.degSum (g : Arrays n m) (L : List (Fin n)) : ℕ := (L.map fun v => (g.out v).length).sum

@[simp] private theorem Arrays.degSum_cons (v : Fin n) (L : List (Fin n)) :
    g.degSum (v :: L) = (g.out v).length + g.degSum L := by simp [Arrays.degSum]

omit [DecidableRel Γ.Adj] in
theorem Arrays.Rep.degSum_le (hg : g.Rep Γ) {L : List (Fin n)} (hL : L.Nodup) :
    g.degSum L ≤ 2 * m := by
  have : (L.flatMap g.out).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => (hg.simple v).of_map _, hL.imp fun {u v} huv => ?_⟩
    intro j hu hv
    exact huv (((hg.mem_out u j).mp hu).symm.trans ((hg.mem_out v j).mp hv))
  simpa [Arrays.degSum, List.length_flatMap] using this.length_le_card

/-- The work that is still to be paid for. -/
def St.pot (q : St n m × ℕ) : ℕ := q.2 + 11 * q.1.stacked + 14 * q.1.listed

private theorem listed_compared (c : WithTop ℤ) {v : Fin n} (hv : σ.mark v = false) (ch : ℕ) :
    (σ.compared g c v ch).1.listed + σ.cnt v = σ.listed := by
  simp only [St.listed, compared_mark, compared_cnt]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase (a := v) _ (fun u => if σ.mark u then 0 else σ.cnt u)
      (Finset.mem_univ v)]
  have : ∑ u ∈ Finset.univ.erase v, (if Function.update σ.mark v true u then 0 else σ.cnt u) =
      ∑ u ∈ Finset.univ.erase v, if σ.mark u then 0 else σ.cnt u :=
    Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]
  rw [this]
  simp [hv]
  omega

/-- **A visit**: the new state, and what pays for it. -/
private theorem Rel.visit (h : Rel g Γ D M E σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j)) {v : Fin n}
    (hv : σ.mark v = false) (hE : ∀ u, u ≠ v → E u) {ch : ℕ} (hch : ch = 0 ∨ ch = 1) :
    ∃ p', (ch = 1 ∨ Full Γ c v p → p' = (tag Γ c p.2 v p.1, v :: p.2)) ∧
      (¬(ch = 1 ∨ Full Γ c v p) → p' = p) ∧
      Rel g Γ D M (fun _ => True) (St.visit g c v ch (σ, top)).1 (St.visit g c v ch (σ, top)).2
        p' ∧
      (St.visit g c v ch (σ, top)).1.mark = Function.update σ.mark v true ∧
      visitCost g v σ ((σ.compared g c v ch).2 = 1) + St.pot (St.visit g c v ch (σ, top)) +
        45 * g.degSum p.2 ≤ 6 + St.pot (σ, top) + 45 * g.degSum p'.2 ∧
      (St.visit g c v ch (σ, top)).2 + (St.visit g c v ch (σ, top)).1.stacked +
        2 * g.degSum p.2 ≤ top + σ.stacked + 2 * g.degSum p'.2 := by
  have hfull := (h.compared hg c hv ch).2.1
  have hl := listed_compared (g := g) (c : WithTop ℤ) hv ch
  have hs : (σ.compared g c v ch).1.stacked = σ.stacked := by simp [St.stacked]
  by_cases hF : ch = 1 ∨ Full Γ c v p
  · refine ⟨_, fun _ => rfl, fun h => (h hF).elim, ?_⟩
    have hP := passed_foldl (g := g) (σ.toA v) (σ.fromB v) (g.out v)
      ((σ.compared g c v ch).1, top) (hg.simple v) fun u hu => by
        rw [compared_mark, update_eq_false] at hu
        rw [compared_cnt]
        exact h.cnt_le u hu.2
    have e : St.visit g c v ch (σ, top) = (g.out v).foldl (St.pass g (σ.toA v) (σ.fromB v))
        ((σ.compared g c v ch).1, top) := ite_eq_left (hfull.mpr hF)
    have h₁ := hP.top_add
    have h₂ := hP.stacked
    have h₃ := hP.listed
    dsimp only at h₁ h₂ h₃
    rw [e]
    refine ⟨h.full hg hc hD hv hE ch hP, hP.mark.trans (by simp), ?_, ?_⟩ <;>
      simp only [St.pot, visitCost, hfull.mpr hF, ite_true, Arrays.degSum_cons] <;>
      omega
  · refine ⟨_, fun h => (hF h).elim, fun _ => rfl, ?_⟩
    obtain rfl : ch = 0 := hch.resolve_right fun h => hF (.inl h)
    have hne : ¬(σ.compared g c v 0).2 = 1 := fun h => hF (hfull.mp h)
    have e : St.visit g c v 0 (σ, top) = ((σ.compared g c v 0).1, top) := ite_eq_right hne
    rw [e]
    refine ⟨h.drop hg hv hE fun h => hF (.inr h), by simp, ?_, by dsimp only; omega⟩
    simp only [St.pot, visitCost, hne, ite_false]
    omega

/-! ### The rounds -/

/-- `rem` lists the unmarked vertices. -/
def Rest (σ : St n m) (rem : List (Fin n)) : Prop := rem.Nodup ∧ ∀ v, v ∈ rem ↔ σ.mark v = false

private theorem localSearch_cons (c : ℤ) (p : State (Fin n) ℤ × List (Fin n)) {v : Fin n}
    {rem : List (Fin n)} (hv : v ∉ rem) (hmax : ∀ u ∈ rem, count Γ p.2 u ≤ count Γ p.2 v)
    (h₂ : 2 ≤ count Γ p.2 v) : localSearch Γ c p (v :: rem) =
      localSearch Γ c (TemporalNetworks.IncrementalPathConsistency.visit Γ c v p) rem := by
  have hm : (v :: rem).argmax (count Γ p.2) = some v := by
    rw [List.argmax_cons]
    cases h : rem.argmax (count Γ p.2) with
    | none => rfl
    | some u => exact ite_eq_right (hmax u (List.argmax_mem h)).not_gt
  have hf : (v :: rem).filter (fun u => u ≠ v) = rem := by
    rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
    intro u hu
    simpa using fun e : u = v => hv (e ▸ hu)
  rw [localSearch]
  split
  next h => simp [hm] at h
  next u h =>
    obtain rfl : v = u := Option.some.inj (hm.symm.trans h)
    rw [ite_eq_right (by omega), hf]

private theorem localSearch_stop (c : ℤ) (p : State (Fin n) ℤ × List (Fin n)) {rem : List (Fin n)}
    (h : ∀ u ∈ rem, count Γ p.2 u ≤ 1) : localSearch Γ c p rem = p := by
  rw [localSearch]
  split
  · rfl
  next u hu => exact ite_eq_left (Nat.lt_succ_of_le (h u (List.argmax_mem hu)))

private theorem stacked_pop {j : Fin (2 * m)} {L : List (Fin (2 * m))}
    (hs : σ.stk top = j :: L) (ht : top ≤ n) : (σ.pop top).stacked + 1 = σ.stacked := by
  have hm : top ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  simp only [St.stacked, St.pop]
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun k => (σ.stk k).length) hm]
  have : ∑ k ∈ (Finset.range (n + 1)).erase top,
      (Function.update σ.stk top (σ.stk top).tail k).length =
      ∑ k ∈ (Finset.range (n + 1)).erase top, (σ.stk k).length :=
    Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [this]
  simp [hs]
  omega

/-- Taking an arc off a stack. -/
private theorem Rel.pop (h : Rel g Γ D M (fun _ => True) σ top p) {j : Fin (2 * m)}
    {L : List (Fin (2 * m))} (hs : σ.stk top = j :: L) :
    Rel g Γ D M (fun u => u ≠ g.head j) (σ.pop top) top p :=
  { h with
    stk := fun k i hi => h.stk k i (by
      by_cases hk : k = top
      · subst hk
        simp only [St.pop, Function.update_self] at hi
        exact List.mem_of_mem_tail hi
      · simpa [St.pop, hk] using hi)
    exists_stk := fun u hu hne hpos => by
      obtain ⟨i, hi, hiu⟩ := h.exists_stk u hu trivial hpos
      refine ⟨i, ?_, hiu⟩
      change i ∈ Function.update σ.stk top (σ.stk top).tail (σ.cnt u)
      by_cases hk : σ.cnt u = top
      · rw [hk, hs] at hi
        rw [hk, Function.update_self, hs]
        exact (List.mem_cons.mp hi).resolve_left fun e => hne (by rw [← hiu, e])
      · rwa [Function.update_of_ne hk] }

private theorem Rel.weaken {E' : Fin n → Prop} (h : Rel g Γ D M E σ top p)
    (hE : ∀ u, σ.mark u = false → E' u → E u) : Rel g Γ D M E' σ top p :=
  { h with exists_stk := fun u hu he => h.exists_stk u hu (hE u hu he) }

theorem Rel.roundOk (h : Rel g Γ D M (fun _ => True) σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hc : Bd M (c : WithTop ℤ)) : RoundOk ((2 * n + 1) * M) g c (σ, top) := by
  refine ⟨h.top_le, fun j hj hm => ?_⟩
  dsimp only at hj hm ⊢
  cases hs : σ.stk top with
  | nil => simp [hs] at hj
  | cons i L =>
    obtain rfl : i = j := by simpa [hs] using hj
    exact (h.pop hs).visitOk hg hc hm 0

/-- **A round**: the program makes no visit, or the next visit of the search. -/
theorem Rel.round (h : Rel g Γ D M (fun _ => True) σ top p) (hg : g.Rep Γ) {c : ℤ}
    (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j)) (ht : 1 < top) :
    ∃ p', Rel g Γ D M (fun _ => True) (St.round g c (σ, top)).1 (St.round g c (σ, top)).2 p' ∧
      roundCost g c (σ, top) + St.pot (St.round g c (σ, top)) + 45 * g.degSum p.2 ≤
        St.pot (σ, top) + 45 * g.degSum p'.2 ∧
      (St.round g c (σ, top)).2 + (St.round g c (σ, top)).1.stacked + 2 * g.degSum p.2 + 1 ≤
        top + σ.stacked + 2 * g.degSum p'.2 ∧
      ∀ rem', Rest (St.round g c (σ, top)).1 rem' → ∃ rem, Rest σ rem ∧
        localSearch Γ c p rem = localSearch Γ c p' rem' := by
  cases hs : σ.stk top with
  | nil =>
    have e : St.round g c (σ, top) = (σ, top - 1) := by simp [St.round, hs]
    have e' : roundCost g c (σ, top) = 1 := by simp [roundCost, hs]
    rw [e, e']
    refine ⟨p, { h with
        stk := fun k j hj => ?_
        cnt_le := fun u hu => ?_
        top_le := (Nat.sub_le _ _).trans h.top_le }, ?_, ?_, fun rem hr => ⟨rem, hr, rfl⟩⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h.stk k j hj
      have : k ≠ top := fun e => by simp [e, hs] at hj
      exact ⟨h₁, by omega, h₃⟩
    · have h₁ := h.cnt_le u hu
      have : σ.cnt u ≠ top := fun e => by
        obtain ⟨j, hj, -⟩ := h.exists_stk u hu trivial (by omega)
        simp [e, hs] at hj
      exact Nat.le_sub_one_of_lt (h₁.lt_of_ne this)
    · simp only [St.pot]
      omega
    · dsimp only
      omega
  | cons j L =>
    have hstk := stacked_pop hs h.top_le
    have hlist : (σ.pop top).listed = σ.listed := rfl
    cases hm : σ.mark (g.head j) with
    | true =>
      have e : St.round g c (σ, top) = (σ.pop top, top) := by simp [St.round, hs, hm, St.pop]
      have e' : roundCost g c (σ, top) = 5 := by simp [roundCost, hs, hm]
      rw [e, e']
      refine ⟨p, (h.pop hs).weaken fun u hu _ e => ?_, ?_, ?_, fun rem hr => ⟨rem, hr, rfl⟩⟩
      · simp [e, St.pop, hm] at hu
      · simp only [St.pot]
        omega
      · dsimp only
        omega
    | false =>
      have e : St.round g c (σ, top) = St.visit g c (g.head j) 0 (σ.pop top, top) := by
        simp [St.round, hs, hm, St.pop]
      have e' : roundCost g c (σ, top) = 5 + visitCost g (g.head j) (σ.pop top)
          (((σ.pop top).compared g c (g.head j) 0).2 = 1) := by
        simp only [roundCost, hs, hm, Bool.false_eq_true, ite_false]
        rfl
      obtain ⟨p', hp₁, hp₂, hR, hmark, h₁, h₂⟩ := (h.pop hs).visit hg hc hD (v := g.head j) hm
        (fun _ h => h) (.inl rfl)
      rw [e, e']
      refine ⟨p', hR, ?_, by omega, fun rem' hr => ?_⟩
      · simp only [St.pot] at h₁ ⊢
        omega
      have hmem (u) : u ∈ rem' ↔ u ≠ g.head j ∧ σ.mark u = false := by
        rw [hr.2, hmark, update_eq_false, St.pop]
      refine ⟨g.head j :: rem', ?_, ?_⟩
      · refine ⟨List.nodup_cons.mpr ⟨fun h => ((hmem _).mp h).1 rfl, hr.1⟩, fun u => ?_⟩
        rw [List.mem_cons, hmem]
        by_cases hu : u = g.head j
        · simp [hu, hm]
        · simp [hu]
      · have htop : count Γ p.2 (g.head j) = top := by
          rw [← h.cnt _ hm]
          exact (h.cnt_le _ hm).antisymm ((h.stk top j (by simp [hs])).2.2 hm)
        rw [localSearch_cons c p (fun h => ((hmem _).mp h).1 rfl) (fun u hu => ?_) (by omega)]
        · congr 1
          by_cases hF : Full Γ c (g.head j) p
          · exact (ite_eq_left hF).trans (hp₁ (.inr hF)).symm
          · exact (ite_eq_right hF).trans (hp₂ (by simp [hF])).symm
        · have hu := ((hmem u).mp hu).2
          exact htop ▸ h.cnt u hu ▸ h.cnt_le u hu

/-- **All rounds**: the program ends in the result of the search, for some order of the unmarked
vertices, and the full visits pay for its cost. -/
private theorem Rel.run (hg : g.Rep Γ) {c : ℤ} (hc : Bd M (c : WithTop ℤ))
    (hD : ∀ i j, Bd M (D i j)) :
    ∀ (N : ℕ) {σ : St n m} {top : ℕ} {p : State (Fin n) ℤ × List (Fin n)},
      Rel g Γ D M (fun _ => True) σ top p → top + σ.stacked + 4 * m ≤ N + 2 * g.degSum p.2 →
      ∃ rem, Rest σ rem ∧ (St.run g c N (σ, top)).2 ≤ 1 ∧
        Rel g Γ D M (fun _ => True) (St.run g c N (σ, top)).1 (St.run g c N (σ, top)).2
          (localSearch Γ c p rem) ∧
        runCost g c N (σ, top) + 45 * g.degSum p.2 ≤
          St.pot (σ, top) + 45 * g.degSum (localSearch Γ c p rem).2 := by
  have stop {σ : St n m} {top : ℕ} {p : State (Fin n) ℤ × List (Fin n)}
      (h : Rel g Γ D M (fun _ => True) σ top p) (ht : top ≤ 1) :
      ∃ rem, Rest σ rem ∧ localSearch Γ c p rem = p := by
    refine ⟨(List.finRange n).filter fun v => σ.mark v = false,
      ⟨(List.nodup_finRange n).filter _, by simp⟩, localSearch_stop c p fun u hu => ?_⟩
    have hu : σ.mark u = false := by simpa using hu
    rw [← h.cnt u hu]
    exact (h.cnt_le u hu).trans ht
  intro N
  induction N with
  | zero =>
    intro σ top p h hN
    have := hg.degSum_le h.nodup
    obtain ⟨rem, hr, e⟩ := stop h (by omega)
    exact ⟨rem, hr, by simp only [St.run]; omega, by rwa [e], by simp only [runCost, e]; omega⟩
  | succ N ih =>
    intro σ top p h hN
    by_cases ht : 1 < top
    · obtain ⟨p', hR, h₁, h₂, hrem⟩ := h.round hg hc hD ht
      obtain ⟨rem', hr', hle, hR', hcost⟩ := ih hR (by omega)
      obtain ⟨rem, hr, e⟩ := hrem rem' hr'
      refine ⟨rem, hr, ?_⟩
      have e₁ : St.run g c (N + 1) (σ, top) = St.run g c N (St.round g c (σ, top)) :=
        ite_eq_left ht
      have e₂ : runCost g c (N + 1) (σ, top) =
          roundCost g c (σ, top) + runCost g c N (St.round g c (σ, top)) := ite_eq_left ht
      simp only [Prod.mk.eta] at hle hR' hcost h₁
      rw [e₁, e₂, e]
      exact ⟨hle, hR', by omega⟩
    · obtain ⟨rem, hr, e⟩ := stop h (by omega)
      have e₁ : St.run g c (N + 1) (σ, top) = (σ, top) := ite_eq_right ht
      have e₂ : runCost g c (N + 1) (σ, top) = 0 := ite_eq_right ht
      rw [e₁, e₂]
      exact ⟨rem, hr, by dsimp only; omega, by rwa [e], by rw [e]; omega⟩

/-! ### The whole search -/

/-- The state before the first visit. -/
def St.init (g : Arrays n m) (D : Fin n → Fin n → WithTop ℤ) (a b : Fin n) : St n m where
  weight j := D (g.tail j) (g.head j)
  mark _ := false
  cnt _ := 0
  toA v := if v = a then 0 else ⊤
  fromB v := if v = b then 0 else ⊤
  lst _ := []
  stk _ := []

private theorem Rel.init (hD : ∀ i j, Bd M (D i j)) (a b : Fin n) (c : ℤ) :
    Rel g Γ D M (fun _ => True) (St.init g D a b) 0
      (TemporalNetworks.IncrementalPathConsistency.propagate Γ D a b c [], []) where
  weight _ := rfl
  orig _ _ := rfl
  mark v hv := by simp at hv
  nodup := .nil
  toA _ _ := rfl
  fromB _ _ := rfl
  lst_nodup _ := .nil
  lst _ j hj := by simp [St.init] at hj
  mem_lst j _ ht := by simp at ht
  length _ _ := rfl
  cnt _ _ := rfl
  stk _ j hj := by simp [St.init] at hj
  exists_stk _ _ _ h := by simp [St.init] at h
  cnt_le _ _ := le_rfl
  top_le := Nat.zero_le _
  bd_toA u := by
    simp only [St.init]
    split_ifs
    exacts [bd_zero, bd_top]
  bd_fromB u := by
    simp only [St.init]
    split_ifs
    exacts [bd_zero, bd_top]
  bd_weight j := (hD _ _).mono (Nat.le_mul_of_pos_left _ (by omega))

/-- The state after the visits of `a` and `b`. -/
def St.start (g : Arrays n m) (c : WithTop ℤ) (a b : Fin n) (σ : St n m) : St n m × ℕ :=
  St.visit g c b 0 (St.visit g c a 1 (σ, 0))

/-- The cost of the visits of `a` and `b`. -/
def startCost (g : Arrays n m) (c : WithTop ℤ) (a b : Fin n) (σ : St n m) : ℕ :=
  let q := St.visit g c a 1 (σ, 0)
  visitCost g a σ ((σ.compared g c a 1).2 = 1) + visitCost g b q.1 ((q.1.compared g c b 0).2 = 1)

/-- **The program follows the algorithm.** For some order `vs` of the vertices, it ends in the
entries of `localRun`, and the vertices visited in full pay for its cost. -/
theorem search_spec (hg : g.Rep Γ) {c : ℤ} (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j))
    {a b : Fin n} (hab : a ≠ b) {N : ℕ} (hN : 4 * m ≤ N) :
    let σ := St.init g D a b
    let q := St.start g c a b σ
    VisitOk ((2 * n + 1) * M) g c a 1 σ ∧
    VisitOk ((2 * n + 1) * M) g c b 0 (St.visit g c a 1 (σ, 0)).1 ∧
    (∃ p, Rel g Γ D M (fun _ => True) q.1 q.2 p) ∧ (St.run g c N q).2 ≤ 1 ∧
    ∃ vs : List (Fin n), (∀ v, v ∈ vs) ∧
      (∀ j, (St.run g c N q).1.weight j =
        (TemporalNetworks.IncrementalPathConsistency.localRun Γ vs D a b c).1.weight
          (g.tail j) (g.head j)) ∧
      startCost g c a b σ + runCost g c N q ≤ 12 + 45 * g.degSum
        (TemporalNetworks.IncrementalPathConsistency.localRun Γ vs D a b c).2 := by
  dsimp only
  have h₀ := Rel.init (g := g) (Γ := Γ) hD a b c
  obtain ⟨p₁, e₁, -, h₁, hm₁, hc₁, hr₁⟩ := h₀.visit hg hc hD (v := a) rfl (fun _ _ => trivial)
    (.inr rfl)
  obtain rfl := e₁ (.inl rfl)
  have hb : (St.visit g c a 1 (St.init g D a b, 0)).1.mark b = false := by
    rw [hm₁, update_eq_false]
    exact ⟨hab.symm, rfl⟩
  obtain ⟨p₂, e₂, e₂', h₂, hm₂, hc₂, hr₂⟩ := h₁.visit hg hc hD hb (fun _ _ => trivial) (.inl rfl)
  have hinit : (St.init g D a b).stacked = 0 ∧ (St.init g D a b).listed = 0 := by
    simp [St.stacked, St.listed, St.init]
  have hq : St.start g c a b (St.init g D a b) = St.visit g c b 0
      ((St.visit g c a 1 (St.init g D a b, 0)).1, (St.visit g c a 1 (St.init g D a b, 0)).2) := rfl
  rw [← hq] at h₂ hm₂ hc₂ hr₂
  obtain ⟨rem, ⟨hnd, hrem⟩, hle, hR, hcost⟩ := Rel.run hg hc hD N h₂ (by
    simp only [Arrays.degSum_cons] at hr₁ hr₂ ⊢
    simp only [Arrays.degSum, List.map_nil, List.sum_nil] at hr₁ hr₂ ⊢
    omega)
  refine ⟨h₀.visitOk hg hc rfl 1, h₁.visitOk hg hc hb 0, ⟨_, h₂⟩, hle, a :: b :: rem, fun v => ?_,
    ?_⟩
  · have := hrem v
    rw [hm₂, update_eq_false, hm₁, update_eq_false] at this
    rw [List.mem_cons, List.mem_cons, this]
    by_cases ha : v = a <;> by_cases hb : v = b <;> simp [ha, hb, St.init]
  have hrun : TemporalNetworks.IncrementalPathConsistency.localRun Γ (a :: b :: rem) D a b c =
      localSearch Γ c p₂ rem := by
    have hf : (a :: b :: rem).filter (fun v => v ≠ a ∧ v ≠ b) = rem := by
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp),
        List.filter_eq_self]
      intro v hv
      have := (hrem v).mp hv
      rw [hm₂, update_eq_false, hm₁, update_eq_false] at this
      simpa using ⟨this.2.1, this.1⟩
    unfold TemporalNetworks.IncrementalPathConsistency.localRun
    rw [hf]
    congr 1
    by_cases hF : Full Γ c b (tag Γ c [] a
        (TemporalNetworks.IncrementalPathConsistency.propagate Γ D a b c []), [a])
    · rw [e₂ (.inr hF)]
      exact ite_eq_left hF
    · rw [e₂' (by simpa using hF)]
      exact ite_eq_right hF
  rw [hrun]
  refine ⟨hR.weight, ?_⟩
  simp only [startCost]
  simp only [St.pot, hinit, Arrays.degSum, List.map_nil, List.sum_nil, Prod.mk.eta]
    at hc₁ hc₂ hcost ⊢
  omega

end Cslib.Algorithms.WordRAM.ConstraintTightening
