/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Store
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.List.FinRange
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.ENat.Basic

/-!
# Applying rules for bounds until nothing changes

The checkers for conditional networks keep a table with the largest lower bound found so far for
every *cell*, for example every time-point and label. `saturate` uses all rules on all bounds in the
table, again and again. It stops when a bound cannot hold, or when nothing changes. A bound cannot
hold if it is a positive one for one of the `goals`, or above the horizon `h`.

`saturate_iff` is the correctness of this loop for any rules. It terminates because an entry rises
in every round except the last, no entry can rise above the horizon, and the entries are whole
numbers.

## Main definitions

* `saturate`: the loop.
* `saturateFor`: the loop with a limit on the number of rounds.
* `listAll`, `ofBound`, `ofCon`: helpers to write down what the rules give as a list.

## Main results

* `saturate_iff`: the loop answers whether the rules give a contradiction.
* `saturate_eq`: its value, computed with a limit on the number of rounds.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

variable {α β : Type*} {c : ℕ}

/-- All elements of a numbered type. -/
@[expose] def listAll (e : α ≃ Fin c) : List α := (List.finRange c).map e.symm

theorem mem_listAll (e : α ≃ Fin c) (a : α) : a ∈ listAll e := by
  simp only [listAll, List.mem_map, List.mem_finRange, true_and]
  exact ⟨e a, e.symm_apply_apply a⟩

/-- What `f` gives for a bound in the table, or nothing if there is none. -/
@[expose] def ofBound (t : WithBot ℤ) (f : ℤ → List β) : List β :=
  match t with
  | ⊥ => []
  | (d : ℤ) => f d

theorem mem_ofBound {q : β} {t : WithBot ℤ} {f : ℤ → List β} :
    q ∈ ofBound t f ↔ ∃ d : ℤ, t = d ∧ q ∈ f d := by
  cases t <;> simp [ofBound]

/-- What `f` gives for the bound of a constraint, or nothing if there is none. -/
@[expose] def ofCon (t : WithTop ℤ) (f : ℤ → List β) : List β :=
  match t with
  | ⊤ => []
  | (w : ℤ) => f w

theorem mem_ofCon {q : β} {t : WithTop ℤ} {f : ℤ → List β} :
    q ∈ ofCon t f ↔ ∃ w : ℤ, t = w ∧ q ∈ f w := by
  cases t <;> simp [ofCon]

/-- Raise the entries of the stored table to the given bounds. -/
@[expose] def raise (e : α ≃ Fin c) (v : Vector (WithBot ℤ) c) (l : List (α × ℤ)) :
    Vector (WithBot ℤ) c :=
  l.foldl (fun v q => v.set (e q.1) (max (fetch e v q.1) q.2)) v

section Raise

variable {e : α ≃ Fin c}

private theorem le_raise (l : List (α × ℤ)) (v : Vector (WithBot ℤ) c) :
    fetch e v ≤ fetch e (raise e v l) := by
  classical
  induction l generalizing v with
  | nil => exact le_rfl
  | cons q l ih =>
    refine le_trans (fun a => ?_) (ih _)
    rw [fetch_set, Function.update_apply]
    split_ifs with h
    exacts [h ▸ le_max_left _ _, le_rfl]

private theorem le_raise_of_mem {l : List (α × ℤ)} {q : α × ℤ} (hq : q ∈ l)
    (v : Vector (WithBot ℤ) c) : (q.2 : WithBot ℤ) ≤ fetch e (raise e v l) q.1 := by
  classical
  induction l generalizing v with
  | nil => simp at hq
  | cons r l ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · refine le_trans ?_ (le_raise l _ q.1)
      rw [fetch_set, Function.update_self]
      exact le_max_right _ _
    · exact ih hq _

/-- An entry is an old one, or one of the given bounds. -/
private theorem raise_induction {R : α → ℤ → Prop} {l : List (α × ℤ)}
    {v : Vector (WithBot ℤ) c} (hv : ∀ a d, fetch e v a = (d : ℤ) → R a d)
    (hl : ∀ q ∈ l, R q.1 q.2) {a : α} {d : ℤ} (h : fetch e (raise e v l) a = d) : R a d := by
  classical
  induction l generalizing v with
  | nil => exact hv a d h
  | cons q l ih =>
    refine ih (fun b d hb => ?_) (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h
    rw [fetch_set, Function.update_apply] at hb
    split_ifs at hb with hbq
    · subst hbq
      rcases max_choice (fetch e v q.1) (q.2 : WithBot ℤ) with hm | hm <;> rw [hm] at hb
      · exact hv _ _ hb
      · exact WithBot.coe_injective hb ▸ hl q List.mem_cons_self
    · exact hv b d hb

end Raise

/-- Some bound cannot hold: a positive one for a goal, or one above the horizon. -/
@[expose] def Fails (e : α ≃ Fin c) (goals : List α) (h : ℤ) (T : α → WithBot ℤ) : Prop :=
  (∃ a ∈ goals, 0 < T a) ∨ ∃ a ∈ listAll e, h < T a

instance (e : α ≃ Fin c) (goals : List α) (h : ℤ) (T : α → WithBot ℤ) :
    Decidable (Fails e goals h T) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- One round: use every rule on every bound. -/
@[expose] def saturateRound (e : α ≃ Fin c) (rules : (α → WithBot ℤ) → List (α × ℤ))
    (v : Vector (WithBot ℤ) c) : Vector (WithBot ℤ) c :=
  raise e v (rules (fetch e v))

/-- How far a bound can still rise. -/
private def room (h : ℤ) : WithBot ℤ → ℕ∞
  | ⊥ => ⊤
  | (d : ℤ) => (h - d).toNat

private theorem room_lt {h : ℤ} {a b : WithBot ℤ} (hab : a < b) (hb : b ≤ h) :
    room h b < room h a := by
  induction b with
  | bot => simp at hab
  | coe b =>
    induction a with
    | bot => exact ENat.natCast_lt_top _
    | coe a =>
      have h₁ : a < b := by exact_mod_cast hab
      have h₂ : b ≤ h := by exact_mod_cast hb
      have h₃ : (h - b).toNat < (h - a).toNat := by omega
      simpa only [room] using ENat.natCast_lt_natCast.mpr h₃

/-- How far the entries of the table can still rise. It decreases in every round. -/
private def potential (h : ℤ) (v : Vector (WithBot ℤ) c) : Fin c → ℕ∞ :=
  fun i => room h (fetch (.refl _) v i)

variable {e : α ≃ Fin c} {rules : (α → WithBot ℤ) → List (α × ℤ)} {goals : List α} {h : ℤ}

private theorem potential_saturateRound_lt {v : Vector (WithBot ℤ) c}
    (hf : ¬ Fails e goals h (fetch e (saturateRound e rules v)))
    (hv : saturateRound e rules v ≠ v) :
    potential h (saturateRound e rules v) < potential h v := by
  have hfe : ∀ (v : Vector (WithBot ℤ) c) i, fetch (.refl _) v i = fetch e v (e.symm i) := by
    simp [fetch]
  have hle : ∀ i, fetch (.refl _) v i ≤ fetch (.refl _) (saturateRound e rules v) i := fun i => by
    rw [hfe, hfe]; exact le_raise _ _ _
  have hh : ∀ i, fetch (.refl _) (saturateRound e rules v) i ≤ h := fun i =>
    not_lt.mp fun hi => hf (.inr ⟨e.symm i, mem_listAll _ _, hfe _ i ▸ hi⟩)
  refine lt_of_le_not_ge (fun i => ?_) fun hc => hv (Vector.ext fun i hi => ?_)
  · rcases (hle i).eq_or_lt with h' | h'
    exacts [(congrArg (room h) h').ge, (room_lt h' (hh i)).le]
  · have := (hle ⟨i, hi⟩).eq_or_lt.resolve_right fun h' =>
      absurd (room_lt h' (hh _)) (not_lt.mpr (hc _))
    simpa [fetch] using this.symm

variable (e rules goals h) in
/-- Rounds, until a bound fails or nothing changes. -/
private def saturateFrom (v : Vector (WithBot ℤ) c) : Bool :=
  let v' := saturateRound e rules v
  if _ : Fails e goals h (fetch e v') then false
  else if _ : v' = v then true
  else saturateFrom v'
termination_by wellFounded_lt.wrap (potential h v)
decreasing_by exact potential_saturateRound_lt ‹_› ‹_›

/-- Use the rules on a table without bounds, until a bound fails (`false`) or nothing changes
(`true`). `rules` lists everything that one use of a rule gives for the bounds in a table. -/
def saturate (e : α ≃ Fin c) (rules : (α → WithBot ℤ) → List (α × ℤ)) (goals : List α) (h : ℤ) :
    Bool :=
  saturateFrom e rules goals h (store e fun _ => ⊥)

private theorem saturateFrom_iff {R : α → ℤ → Prop} {C : Prop}
    (sound : ∀ T : α → WithBot ℤ, (∀ a d, T a = (d : ℤ) → R a d) → ∀ q ∈ rules T, R q.1 q.2)
    (complete : ∀ T : α → WithBot ℤ, (∀ q ∈ rules T, (q.2 : WithBot ℤ) ≤ T q.1) →
      ∀ a d, R a d → ↑d ≤ T a)
    (hC : C ↔ ∃ a ∈ goals, ∃ d, 0 < d ∧ R a d) (bounded : ¬ C → ∀ a d, R a d → d ≤ h)
    {v : Vector (WithBot ℤ) c} (hv : ∀ a d, fetch e v a = (d : ℤ) → R a d) :
    saturateFrom e rules goals h v = true ↔ ¬ C := by
  have hs : ∀ a d, fetch e (saturateRound e rules v) a = (d : ℤ) → R a d := fun a d hd =>
    raise_induction hv (sound _ hv) hd
  rw [saturateFrom]
  dsimp only
  split_ifs with hf he
  · refine iff_of_false (by simp) (not_not.mpr ?_)
    rcases hf with ⟨a, ha, h'⟩ | ⟨a, -, h'⟩ <;>
      obtain ⟨d, hd, h0⟩ := WithBot.lt_iff_exists_coe.mp h'
    · exact hC.mpr ⟨a, ha, d, by exact_mod_cast h0, hs _ _ hd⟩
    · by_contra hc
      exact absurd (bounded hc _ _ (hs _ _ hd)) (not_le.mpr (by exact_mod_cast h0))
  · refine iff_of_true rfl fun hc => ?_
    obtain ⟨a, ha, d, h0, hd⟩ := hC.mp hc
    rw [he] at hf
    refine hf (.inl ⟨a, ha, lt_of_lt_of_le (by exact_mod_cast h0) (complete _ ?_ a d hd)⟩)
    exact fun q hq => he ▸ le_raise_of_mem (e := e) hq v
  · exact saturateFrom_iff sound complete hC bounded hs
termination_by wellFounded_lt.wrap (potential h v)
decreasing_by exact potential_saturateRound_lt hf he

/-- **Correctness of the loop.** Let `R a d` say that the bound `d` is derived for the cell `a`. The
loop answers `true` exactly when there is no contradiction `C`, that is, no positive bound for a
goal. This needs that one use of the rules only gives derived bounds, that a table which the rules
cannot raise contains all of them, and that without a contradiction none is above the horizon. -/
theorem saturate_iff {R : α → ℤ → Prop} {C : Prop}
    (sound : ∀ T : α → WithBot ℤ, (∀ a d, T a = (d : ℤ) → R a d) → ∀ q ∈ rules T, R q.1 q.2)
    (complete : ∀ T : α → WithBot ℤ, (∀ q ∈ rules T, (q.2 : WithBot ℤ) ≤ T q.1) →
      ∀ a d, R a d → ↑d ≤ T a)
    (hC : C ↔ ∃ a ∈ goals, ∃ d, 0 < d ∧ R a d) (bounded : ¬ C → ∀ a d, R a d → d ≤ h) :
    saturate e rules goals h = true ↔ ¬ C :=
  saturateFrom_iff sound complete hC bounded fun a d hd => by simp at hd

variable (e rules goals h) in
/-- The loop for at most a given number of rounds. The kernel can evaluate it. -/
@[expose] def saturateFor : ℕ → Vector (WithBot ℤ) c → Option Bool
  | 0, _ => none
  | r + 1, v =>
    let v' := saturateRound e rules v
    if Fails e goals h (fetch e v') then some false
    else if v' = v then some true else saturateFor r v'

/-- The answer of the loop, if `r` rounds are enough. -/
theorem saturate_eq {b : Bool} (r : ℕ)
    (hb : saturateFor e rules goals h r (store e fun _ => ⊥) = some b) :
    saturate e rules goals h = b := by
  rw [saturate]
  generalize store e (fun _ => (⊥ : WithBot ℤ)) = v at hb ⊢
  induction r generalizing v with
  | zero => simp [saturateFor] at hb
  | succ r ih =>
    rw [saturateFrom]
    simp only [saturateFor] at hb
    dsimp only
    split_ifs at hb ⊢
    exacts [Option.some_injective _ hb, Option.some_injective _ hb, ih _ hb]

end Cslib.Algorithms.TemporalNetworks
