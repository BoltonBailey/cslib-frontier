/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.QuickRemoval
public import CslibFrontier.Algorithms.WordRAM.BellmanFord
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The values in the tables of the entry-removal program

This is the part of the correctness proof without a machine: Floyd–Warshall with a zero diagonal
computes `ExtendedSTNU.nonnegDist`, a round adds one correct row to each table, and all values stay
in `O(n M)` for `n` time-points and numbers of the network up to `M` (`fw_bound`, `Rounds.next`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encode)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)

variable {n m : ℕ}

/-! ### Bounded values -/

/-- `v` is `⊤` or an integer between `-b` and `b`. -/
def Bd (b : ℕ) (v : WithTop ℤ) : Prop := ∀ z : ℤ, v = z → -b ≤ z ∧ z ≤ b

theorem bd_coe {b : ℕ} {z : ℤ} : Bd b z ↔ -b ≤ z ∧ z ≤ b :=
  ⟨fun h => h z rfl, fun h y hy => by rwa [← WithTop.coe_injective hy]⟩

theorem bd_top {b : ℕ} : Bd b ⊤ := fun _ h => absurd h.symm (WithTop.coe_ne_top)

theorem bd_zero {b : ℕ} : Bd b 0 := by rw [← WithTop.coe_zero, bd_coe]; omega

theorem Bd.mono {b c : ℕ} {v : WithTop ℤ} (h : Bd b v) (hbc : b ≤ c) : Bd c v := fun z hz => by
  have := h z hz; omega

theorem Bd.inf {b : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd b v) : Bd b (u ⊓ v) := by
  rcases le_total u v with h | h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

theorem Bd.sup {b : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd b v) : Bd b (u ⊔ v) := by
  rcases le_total u v with h | h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

theorem Bd.add {b c : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd c v) : Bd (b + c) (u + v) := by
  cases u with
  | top => simpa using bd_top
  | coe x => cases v with
    | top => simpa using bd_top
    | coe y =>
      rw [bd_coe] at hu hv
      rw [← WithTop.coe_add, bd_coe]; push_cast; omega

theorem Bd.encode_le {b : ℕ} {v : WithTop ℤ} (h : Bd b v) : encodeDist v ≤ 2 * b + 1 := by
  cases v with
  | top => simp
  | coe z =>
    rw [bd_coe] at h
    exact Cslib.WordRAM.Signed.encode_le_two_mul_add_one (by omega)

theorem bd_finset_inf {ι : Type*} {b : ℕ} (s : Finset ι) {f : ι → WithTop ℤ}
    (h : ∀ i ∈ s, Bd b (f i)) : Bd b (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bd_top
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (h a (Finset.mem_insert_self a s)).inf (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Minima over the first indices -/

/-- The least value for the first `k` indices. -/
def pre (f : Fin n → WithTop ℤ) (k : ℕ) : WithTop ℤ := {z : Fin n | z.val < k}.toFinset.inf f

@[simp] theorem pre_zero (f : Fin n → WithTop ℤ) : pre f 0 = ⊤ := by simp [pre]
theorem pre_succ (f : Fin n → WithTop ℤ) {k : ℕ} (hk : k < n) :
    pre f (k + 1) = pre f k ⊓ f ⟨k, hk⟩ := by
  have : {z : Fin n | z.val < k + 1}.toFinset =
      insert ⟨k, hk⟩ {z : Fin n | z.val < k}.toFinset := by
    ext z; simp [Fin.ext_iff]; omega
  rw [pre, this, Finset.inf_insert, inf_comm, pre]

theorem pre_all (f : Fin n → WithTop ℤ) : pre f n = Finset.univ.inf f := by
  rw [pre]; congr 1; ext z; simp

theorem Bd.pre {b : ℕ} {f : Fin n → WithTop ℤ} (h : ∀ i, Bd b (f i)) (k : ℕ) :
    Bd b (EntryRemoval.pre f k) := bd_finset_inf _ fun i _ => h i

/-! ### Floyd–Warshall -/

/-- The distances after the first `k` pivots. -/
def fw (E : Fin n → Fin n → WithTop ℤ) (k : ℕ) : Fin n → Fin n → WithTop ℤ :=
  ((List.finRange n).take k).foldl relax E

@[simp] theorem fw_zero (E : Fin n → Fin n → WithTop ℤ) : fw E 0 = E := rfl
theorem fw_succ (E : Fin n → Fin n → WithTop ℤ) {k : ℕ} (hk : k < n) :
    fw E (k + 1) = relax (fw E k) ⟨k, hk⟩ := by
  unfold fw
  rw [List.take_add_one, List.foldl_append]
  simp [hk]

private theorem fw_all (E : Fin n → Fin n → WithTop ℤ) :
    fw E n = (List.finRange n).foldl relax E := by
  unfold fw; rw [List.take_of_length_le (by simp)]

/-- `E` with zeros on the diagonal. -/
def zeroDiag (E : Fin n → Fin n → WithTop ℤ) (x y : Fin n) : WithTop ℤ := if x = y then 0 else E x y

private theorem relax_nonneg {E : Fin n → Fin n → WithTop ℤ} (h : ∀ x y, 0 ≤ E x y)
    (k x y : Fin n) : 0 ≤ relax E k x y := le_min (h x y) (add_nonneg (h x k) (h k y))

private theorem close_eq_foldl {E : Fin n → Fin n → WithTop ℤ} (h : ∀ x y, 0 ≤ E x y)
    (ks : List (Fin n)) :
    close E ks = .inr (ks.foldl relax E) := by
  induction ks generalizing E with
  | nil => rfl
  | cons k ks ih =>
    have := ih (relax_nonneg h k)
    unfold close at this ⊢
    rw [closeWith, ite_eq_right (not_lt.mpr (h k k)), this]; rfl

private theorem relax_zeroDiag {E : Fin n → Fin n → WithTop ℤ} (h : ∀ x y, 0 ≤ E x y) (k : Fin n) :
    relax (zeroDiag E) k = zeroDiag (relax E k) := by
  have h₀ : ∀ x y, 0 ≤ zeroDiag E x y := fun x y => by unfold zeroDiag; split_ifs <;> simp [h]
  funext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [relax, zeroDiag, ite_true]
    exact min_eq_left (add_nonneg (h₀ x k) (h₀ k x))
  · simp only [relax, zeroDiag, hxy, ite_false]
    by_cases hxk : x = k
    · subst hxk
      simp only [ite_true, hxy, ite_false, zero_add, min_self]
      exact (min_eq_left (le_add_of_nonneg_left (h x x))).symm
    · by_cases hky : k = y
      · subst hky
        simp only [ite_true, hxk, ite_false, add_zero, min_self]
        exact (min_eq_left (le_add_of_nonneg_right (h k k))).symm
      · simp [hxk, hky]

private theorem foldl_relax_zeroDiag {E : Fin n → Fin n → WithTop ℤ} (h : ∀ x y, 0 ≤ E x y)
    (ks : List (Fin n)) : ks.foldl relax (zeroDiag E) = zeroDiag (ks.foldl relax E) := by
  induction ks generalizing E with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, relax_zeroDiag h, ih (relax_nonneg h k)]; rfl

section Bound
variable {E : Fin n → Fin n → WithTop ℤ} (h : ∀ x y, 0 ≤ E x y) (hd : ∀ x, E x x = 0)
include h

theorem fw_nonneg (k : ℕ) (x y : Fin n) : 0 ≤ fw E k x y := by
  unfold fw
  generalize (List.finRange n).take k = ks
  induction ks generalizing E with
  | nil => exact h x y
  | cons k ks ih => exact ih (relax_nonneg h k)

include hd in
private theorem fw_diag (k : ℕ) (x : Fin n) : fw E k x x = 0 := by
  induction k with
  | zero => exact hd x
  | succ k ih =>
    by_cases hk : k < n
    · rw [fw_succ E hk, relax, ih]
      exact min_eq_left (add_nonneg (fw_nonneg h k _ _) (fw_nonneg h k _ _))
    · rw [show fw E (k + 1) = fw E k by
        unfold fw; rw [List.take_of_length_le (by simp; omega),
          List.take_of_length_le (by simp; omega)]]
      exact ih

private theorem fw_triangle {k : ℕ} (x y : Fin n) {a : Fin n} (ha : a.val < k) :
    fw E k x y ≤ fw E k x a + fw E k a y :=
  le_add_of_close_eq_inr (close_eq_foldl h _) (by
    rw [List.mem_take_iff_getElem]; exact ⟨a, by simp [ha], by simp⟩) x y

omit h in
private theorem fw_le (k : ℕ) (x y : Fin n) : fw E k x y ≤ E x y := by
  unfold fw
  generalize (List.finRange n).take k = ks
  induction ks generalizing E with
  | nil => exact le_rfl
  | cons k ks ih => exact ih.trans (min_le_left _ _)

omit h in
/-- What is at a finite distance from `x` is in each set that the finite entries do not leave. -/
private theorem mem_of_fw_ne_top (S : Finset (Fin n)) {k : ℕ} (hk : k ≤ n) {x y : Fin n}
    (hx : x ∈ S)
    (hS : ∀ a ∈ S, a = x ∨ a.val < k → ∀ b, E a b ≠ ⊤ → b ∈ S) (hy : fw E k x y ≠ ⊤) : y ∈ S := by
  induction k generalizing x y with
  | zero => exact hS x hx (.inl rfl) y hy
  | succ k ih =>
    have ih' := @ih (by omega)
    by_cases h₁ : fw E k x y ≠ ⊤
    · exact ih' hx (fun a ha h => hS a ha (h.imp_right (by omega))) h₁
    · rw [fw_succ E hk, relax, not_not.mp h₁, min_eq_right le_top, WithTop.add_ne_top] at hy
      have hkS := ih' hx (fun a ha h => hS a ha (h.imp_right (by omega))) hy.1
      exact ih' hkS (fun a ha h => hS a ha
        (.inr (by rcases h with rfl | h <;> simp; omega))) hy.2

include hd in
/-- Finite distances are at most `n` times the greatest finite entry. -/
private theorem fw_bound {M : ℕ} (hM : ∀ x y, Bd M (E x y)) {k : ℕ} (hk : k ≤ n) (x y : Fin n) :
    Bd (n * M) (fw E k x y) := by
  classical
  let S : ℕ → Finset (Fin n) := fun t => {y | fw E k x y ≤ ((t * M : ℕ) : ℤ)}
  have mono : ∀ {s t}, s ≤ t → S s ⊆ S t := fun hst y hy => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.trans (by exact_mod_cast Nat.mul_le_mul_right M hst)
  obtain ⟨t, htn, ht⟩ : ∃ t < n, S (t + 1) ⊆ S t := by
    by_contra hcon
    push Not at hcon
    have : ∀ t, t ≤ n → t + 1 ≤ (S t).card := by
      intro t
      induction t with
      | zero => exact fun _ => Finset.card_pos.mpr ⟨x, by simp [S, fw_diag h hd]⟩
      | succ t ih =>
        intro ht
        have h₁ := ih (by omega)
        have h₂ := Finset.card_lt_card ⟨mono (Nat.le_add_right t 1), hcon t (by omega)⟩
        omega
    have h₁ := this n le_rfl
    have h₂ := (S n).card_le_univ
    rw [Fintype.card_fin] at h₂; omega
  intro z hz
  have h₀ : (0 : WithTop ℤ) ≤ z := hz ▸ fw_nonneg h k x y
  have hy : y ∈ S t := mem_of_fw_ne_top (S t) hk
    (mono (Nat.zero_le t) (by simp [S, fw_diag h hd]))
    (fun a ha hak b hb => ht (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hb
      have heM := (hM a b e he.symm).2
      have h₁ : fw E k a b ≤ (M : ℤ) := (fw_le k a b).trans (he ▸ by exact_mod_cast heM)
      have h₂ : fw E k x b ≤ fw E k x a + fw E k a b := by
        rcases hak with rfl | hak
        · rw [fw_diag h hd, zero_add]
        · exact fw_triangle h x b hak
      refine (h₂.trans (add_le_add ha h₁)).trans ?_
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; push_cast; ring_nf; exact le_rfl))
    (hz ▸ WithTop.coe_ne_top)
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hz, WithTop.coe_le_coe] at hy
  have : t * M ≤ n * M := Nat.mul_le_mul_right M htn.le
  have h₀ : 0 ≤ z := by exact_mod_cast h₀
  constructor <;> omega
end Bound

/-- Floyd–Warshall with zeros on the diagonal computes `nonnegDist`. -/
theorem fw_eq_nonnegDist (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    fw (zeroDiag N.nonnegPart) n = N.nonnegDist (List.finRange n) := by
  have h := ExtendedSTNU.zero_le_nonnegPart (N := N)
  funext x y
  rw [fw_all, foldl_relax_zeroDiag h, ExtendedSTNU.nonnegDist,
    close_eq_foldl h]
  rfl

/-! ### Rows of the current network -/

section Rows
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (ω : Fin m → ℤ) (x z : Fin n)

/-- What link `k` adds to the entry from `x` to `z`. -/
def linkEntry (k : Fin m) : WithTop ℤ :=
  (if N.act k = x ∧ N.tgt k = z then (ω k : WithTop ℤ) else ⊤) ⊓
    if N.act k = z then
      (if N.tgt k = x then ((-ω k : ℤ) : WithTop ℤ) else ⊤) ⊓
        (N.wait x k ⊔ ((-ω k : ℤ) : WithTop ℤ))
    else ⊤

theorem projection_eq : N.projection ω x z = N.req x z ⊓ pre (linkEntry N ω x z) m := by
  rw [pre_all]; rfl

/-- All numbers of the network are between `-M` and `M`. -/
structure NetBd (M : ℕ) : Prop where
  req x z : Bd M (N.req x z)
  wait x k : Bd M (N.wait x k)
  lower k : Bd M (N.lower k)
  upper k : Bd M (N.upper k)

variable {N ω x z} {M : ℕ}

theorem bd_neg {z : ℤ} (h : Bd M z) : Bd M ((-z : ℤ) : WithTop ℤ) := by
  rw [bd_coe] at *; omega

private theorem bd_linkEntry (hw : ∀ x k, Bd M (N.wait x k)) (hω : ∀ k, Bd M (ω k)) (k : Fin m) :
    Bd M (linkEntry N ω x z k) := by
  unfold linkEntry
  refine Bd.inf ?_ ?_
  · split_ifs; exacts [hω k, bd_top]
  · split_ifs
    exacts [(bd_neg (hω k)).inf ((hw x k).sup (bd_neg (hω k))),
      bd_top.inf ((hw x k).sup (bd_neg (hω k))), bd_top]

private theorem bd_projection (hN : NetBd N M) (hω : ∀ k, Bd M (ω k)) :
    Bd M (N.projection ω x z) := by
  rw [projection_eq]; exact (hN.req x z).inf (Bd.pre (bd_linkEntry hN.wait hω) m)

theorem bd_negPart (hN : NetBd N M) : Bd M (N.negPart x z) := by
  unfold ExtendedSTNU.negPart; split_ifs; exacts [bd_projection hN hN.lower, bd_top]

theorem bd_nonnegPart (hN : NetBd N M) : Bd M (N.nonnegPart x z) := by
  unfold ExtendedSTNU.nonnegPart; split_ifs; exacts [bd_projection hN hN.upper, bd_top]

theorem bd_fw (hN : NetBd N M) {k : ℕ} (hk : k ≤ n) (x y : Fin n) :
    Bd (n * M) (fw (zeroDiag N.nonnegPart) k x y) :=
  fw_bound (fun x y => by unfold zeroDiag; split_ifs <;> simp [ExtendedSTNU.zero_le_nonnegPart])
    (by simp [zeroDiag])
    (fun x y => by
      unfold zeroDiag; split_ifs
      exacts [bd_zero, bd_nonnegPart hN]) hk x y

theorem NetBd.without (hN : NetBd N M) (e : Entry (Fin n) (Fin m)) : NetBd (N.without e) M where
  req x z := by simp only [ExtendedSTNU.without]; split_ifs; exacts [bd_top, hN.req x z]
  wait x k := by simp only [ExtendedSTNU.without]; split_ifs; exacts [bd_top, hN.wait x k]
  lower := hN.lower
  upper := hN.upper
end Rows

/-! ### Rounds -/

section Rounds
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ)

/-- The row of distances for `x`, from rows that are already there. -/
def nextT (T : Fin n → Fin n → WithTop ℤ) (x y : Fin n) : WithTop ℤ :=
  N.nonnegDist (List.finRange n) x y ⊓ (Finset.univ.inf fun z => N.negPart x z + T z y) ⊓
    Finset.univ.inf fun k =>
      N.nonnegDist (List.finRange n) (N.tgt k) y ⊔ (N.wait x k + T (N.act k) y)

/-- The row of waits for `x`, from rows that are already there. -/
def nextQ (Q : Fin n → Fin m → WithTop ℤ) (x : Fin n) (k : Fin m) : WithTop ℤ :=
  (N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : ℤ) : WithTop ℤ) else ⊤) ⊓
    Finset.univ.inf fun z => N.negPart x z + Q z k

/-- The tables `T` and `Q` have the right rows for the finished time-points `S`, and all their
values are at most `b`. -/
structure Rounds (S : Finset (Fin n)) (T : Fin n → Fin n → WithTop ℤ)
    (Q : Fin n → Fin m → WithTop ℤ) (b : ℕ) : Prop where
  dist x (_ : x ∈ S) y : T x y = N.worstDist (List.finRange n) x y
  wait x (_ : x ∈ S) k : Q x k = N.waitDist (List.finRange n) x k
  bdT x y : Bd b (T x y)
  bdQ x k : Bd b (Q x k)

variable {N} {M b : ℕ} {S : Finset (Fin n)} {T : Fin n → Fin n → WithTop ℤ}
  {Q : Fin n → Fin m → WithTop ℤ}

theorem negPart_act_ne_top (hN : N.WellFormed) {x : Fin n} {k : Fin m} (h : N.wait x k ≠ ⊤) :
    N.negPart x (N.act k) ≠ ⊤ := by
  have hlt : N.projection N.lower x (N.act k) < 0 := by
    refine (ExtendedSTNU.projection_wait x k).trans_lt (max_lt (hN.wait_neg x k h) ?_)
    exact_mod_cast neg_neg_of_pos (hN.lower_pos k)
  rw [ExtendedSTNU.negPart, ite_eq_left hlt]
  exact (hlt.trans_le le_top).ne

theorem Rounds.next (hR : Rounds N S T Q b) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hM : NetBd N M) (hb : n * M ≤ b) {x : Fin n} (hx : ∀ z, z ∉ S → N.negPart x z = ⊤) :
    Rounds N (insert x S) (Function.update T x (nextT N T x)) (Function.update Q x (nextQ N Q x))
      (M + b) := by
  have hz : ∀ z, N.negPart x z ≠ ⊤ → z ∈ S := fun z h => by_contra fun hz => h (hx z hz)
  have hdT : nextT N T x = N.worstDist (List.finRange n) x := funext fun y => by
    rw [hD.worstDist_eq hN List.mem_finRange, nextT]
    congr 1
    · congr 1; refine Finset.inf_congr rfl fun z _ => ?_
      by_cases h : N.negPart x z = ⊤
      · rw [h, top_add, top_add]
      · rw [hR.dist z (hz z h)]
    · refine Finset.inf_congr rfl fun k _ => ?_
      by_cases h : N.wait x k = ⊤
      · rw [h, top_add, top_add]
      · rw [hR.dist _ (hz _ (negPart_act_ne_top hN h))]
  have hdQ : nextQ N Q x = N.waitDist (List.finRange n) x := funext fun k => by
    rw [hD.waitDist_eq hN List.mem_finRange, nextQ]
    congr 1; refine Finset.inf_congr rfl fun z _ => ?_
    by_cases h : N.negPart x z = ⊤
    · rw [h, top_add, top_add]
    · rw [hR.wait z (hz z h)]
  have hnn : ∀ x y, Bd (n * M) (N.nonnegDist (List.finRange n) x y) := fun x y => by
    rw [← fw_eq_nonnegDist]; exact bd_fw hM le_rfl x y
  constructor
  · intro y hy
    by_cases h : y = x
    · subst h; rw [Function.update_self, hdT]; exact fun _ => rfl
    · rw [Function.update_of_ne h]
      exact hR.dist y ((Finset.mem_insert.mp hy).resolve_left h)
  · intro y hy
    by_cases h : y = x
    · subst h; rw [Function.update_self, hdQ]; exact fun _ => rfl
    · rw [Function.update_of_ne h]
      exact hR.wait y ((Finset.mem_insert.mp hy).resolve_left h)
  · intro y v
    by_cases h : y = x
    · subst h; rw [Function.update_self]
      exact (((hnn _ _).mono (by omega)).inf (bd_finset_inf _ fun z _ =>
        (bd_negPart hM).add (hR.bdT z v))).inf (bd_finset_inf _ fun k _ =>
          ((hnn _ _).mono (by omega)).sup ((hM.wait _ k).add (hR.bdT _ v)))
    · rw [Function.update_of_ne h]; exact (hR.bdT y v).mono (by omega)
  · intro y k
    by_cases h : y = x
    · subst h; rw [Function.update_self]
      refine (((hM.wait _ k).inf ?_).mono (by omega)).inf (bd_finset_inf _ fun z _ =>
        (bd_negPart hM).add (hR.bdQ z k))
      split_ifs; exacts [bd_neg (hM.upper k), bd_top]
    · rw [Function.update_of_ne h]; exact (hR.bdQ y k).mono (by omega)
end Rounds

/-! ### Tests -/

section Tests
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (T : Fin n → Fin n → WithTop ℤ)
  (Q : Fin n → Fin m → WithTop ℤ)

/-- The value that the test of the wait of `x` for `k` compares. -/
def waitTest (x : Fin n) (k : Fin m) (c : WithTop ℤ) : WithTop ℤ :=
  Finset.univ.inf fun z => (N.without (.inr (x, k))).negPart x z + (T z (N.act k) ⊓ (Q z k ⊔ c))

/-- Minus the duration of `k` that is closest to its wait at `x`. -/
def negTime (x : Fin n) (k : Fin m) : WithTop ℤ :=
  ((-N.lower k : ℤ) : WithTop ℤ) ⊓ (((-N.upper k : ℤ) : WithTop ℤ) ⊔ N.wait x k)

theorem quickRemove_inr (x : Fin n) (k : Fin m) :
    N.quickRemove T Q (.inr (x, k)) = true ↔ N.wait x k = ⊤ ∨ N.tgt k = x ∨
      waitTest N T Q x k (negTime N x k) ≤ N.wait x k ⊔ negTime N x k := by
  unfold ExtendedSTNU.quickRemove waitTest negTime
  cases h : N.wait x k with
  | top => simp [h]
  | coe q =>
    have : ((-N.lower k : ℤ) : WithTop ℤ) ⊓ (((-N.upper k : ℤ) : WithTop ℤ) ⊔ (q : WithTop ℤ)) =
        ((-max (N.lower k) (min (N.upper k) (-q)) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_max, ← WithTop.coe_min, WithTop.coe_inj]; omega
    simp only [h, this, WithTop.coe_ne_top, false_or, WithTop.coe_max]
    exact decide_eq_true_iff
end Tests
end Cslib.Algorithms.WordRAM.EntryRemoval
