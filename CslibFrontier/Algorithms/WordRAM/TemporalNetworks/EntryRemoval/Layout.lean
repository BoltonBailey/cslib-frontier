/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Program
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Values
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.SplitIfs

/-!
# The memory of the entry-removal program

`Holds w ws σ s` says that the memory `s` represents the network, tables and rows in `σ`. There is
one lemma for each kind of write, so the loops of the program are verified with equations between
abstract states instead of statements about addresses.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encode)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m : ℕ}

/-- What the memory represents while the program runs. -/
structure St (n m : ℕ) where
  /-- The network with the entries that are left. -/
  net : ExtendedSTNU (Fin n) (Fin m) ℤ
  /-- The matrix of distances along nonnegative entries. -/
  P : Fin n → Fin n → WithTop ℤ
  /-- The table for `ExtendedSTNU.worstDist`. -/
  T : Fin n → Fin n → WithTop ℤ
  /-- The table for `ExtendedSTNU.waitDist`. -/
  Q : Fin n → Fin m → WithTop ℤ
  /-- Whether the rows of a time-point in the tables are finished. -/
  done : Fin n → Bool
  /-- The row of negative entries. -/
  rN : Fin n → WithTop ℤ
  /-- The row of nonnegative entries. -/
  rP : Fin n → WithTop ℤ

theorem cell_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  rw [mul_comm i]; exact Nat.mul_add_lt_mul_of_lt_of_lt hi hj

/-- `s` represents `σ`, with the workspace at `ws`. All cells fit into words of `w` bits. -/
structure Holds (w ws : ℕ) (σ : St n m) (s : Memory.State) : Prop where
  fit a : Fits w (s.mem a)
  fr : ws + wsSize n m ≤ s.frontier
  base : 3 + n * n + 4 * m + n * m ≤ ws
  req (i j : Fin n) : s.mem (3 + i * n + j) = encodeDist (σ.net.req i j)
  act (k : Fin m) : s.mem (3 + n * n + k) = σ.net.act k
  tgt (k : Fin m) : s.mem (3 + n * n + m + k) = σ.net.tgt k
  low (k : Fin m) : s.mem (3 + n * n + m + m + k) = encodeDist (σ.net.lower k)
  upp (k : Fin m) : s.mem (3 + n * n + m + m + m + k) = encodeDist (σ.net.upper k)
  wait (i : Fin n) (k : Fin m) :
    s.mem (3 + n * n + m + m + m + m + i * m + k) = encodeDist (σ.net.wait i k)
  P (i j : Fin n) : s.mem (ws + i * n + j) = encodeDist (σ.P i j)
  T (i j : Fin n) : s.mem (ws + n * n + i * n + j) = encodeDist (σ.T i j)
  Q (i : Fin n) (k : Fin m) : s.mem (ws + n * n + n * n + i * m + k) = encodeDist (σ.Q i k)
  done (i : Fin n) : s.mem (ws + n * n + n * n + n * m + i) = (σ.done i).toNat
  rN (i : Fin n) : s.mem (ws + n * n + n * n + n * m + n + i) = encodeDist (σ.rN i)
  rP (i : Fin n) : s.mem (ws + n * n + n * n + n * m + n + n + i) = encodeDist (σ.rP i)

/-- One changed entry of a table. -/
def set2 {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α) (y : β) (v : γ) :
    α → β → γ := fun i j => if i = x ∧ j = y then v else f i j

@[simp] theorem set2_self {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) (v : γ) : set2 f x y v x y = v := by simp [set2]

@[simp] theorem set2_set2 {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) (u v : γ) : set2 (set2 f x y u) x y v = set2 f x y v := by
  funext i j; unfold set2; split_ifs <;> rfl

theorem set2_eq_self {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) : set2 f x y (f x y) = f := by
  funext i j; unfold set2; split_ifs with h; exacts [by rw [h.1, h.2], rfl]

theorem set2_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) {x i : α}
    (y j : β) (v : γ) (h : i ≠ x) : set2 f x y v i j = f i j := by simp [set2, h]

/-- Extending a changed part of a row by one entry. -/
theorem set2_row {p q : ℕ} {α : Type*} (A : Fin p → Fin q → α) (F : Fin q → α)
    (x : Fin p) (z : Fin q) :
    set2 (fun i j => if i = x ∧ j.val < z.val then F j else A i j) x z (F z) =
      fun i j => if i = x ∧ j.val < z.val + 1 then F j else A i j := by
  funext i j
  unfold set2
  by_cases hi : i = x
  · subst hi
    by_cases hj : j = z
    · subst hj; simp
    · have : j.val ≠ z.val := fun h => hj (Fin.ext h)
      simp only [hj, and_false, ite_false, true_and]; congr 1; exact propext (by omega)
  · simp [hi]

section Writes
variable {w ws : ℕ} {σ : St n m} {s : Memory.State}

private theorem fit_update (h : Holds w ws σ s) {a v : ℕ} (hv : Fits w v) (b : ℕ) :
    Fits w (Function.update s.mem a v b) := by
  rw [Function.update_apply]; split_ifs; exacts [hv, h.fit b]

/-- A cell of another row or table keeps its value. -/
local macro "keep₁ " h:term:max k:ident : tactic => `(tactic|
  (have := Fin.isLt $k; exact (Function.update_of_ne (by omega) _ _).trans ($h $k)))

/-- A cell of another matrix or row keeps its value. -/
local macro "keep₂ " h:term:max i:ident j:ident : tactic => `(tactic|
  (have := cell_lt (Fin.isLt $i) (Fin.isLt $j)
   exact (Function.update_of_ne (by omega) _ _).trans ($h $i $j)))

/-- The changed row or table has one new value. -/
local macro "change₁ " h:term:max k:ident x:ident : tactic => `(tactic|
  (refine (Function.update_apply _ _ _ _).trans ?_
   by_cases hk : $k = $x
   · rw [hk, ite_eq_left rfl]; simp
   · rw [ite_eq_right fun he => hk (Fin.ext (by omega))]; simpa [hk] using $h $k))

/-- The changed matrix has one new value. -/
local macro "change₂ " h:term:max i:ident j:ident x:ident y:ident : tactic => `(tactic|
  (refine (Function.update_apply _ _ _ _).trans ?_
   by_cases hij : $i = $x ∧ $j = $y
   · rw [hij.1, hij.2, ite_eq_left rfl]; simp [set2]
   · rw [ite_eq_right fun he => hij (List.fin_mul_add_inj.mp (by omega))]
     simpa [set2, hij] using $h $i $j))

private theorem Holds.set_req (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with net := { σ.net with req := set2 σ.net.req x y v } }
      ⟨Function.update s.mem (3 + x * n + y) (encodeDist v), s.frontier⟩ := by
  have hb := h.base
  have hx := cell_lt x.isLt y.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by change₂ h.req i j x y
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_wait (h : Holds w ws σ s) (x : Fin n) (y : Fin m) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with net := { σ.net with wait := set2 σ.net.wait x y v } }
      ⟨Function.update s.mem (3 + n * n + m + m + m + m + x * m + y) (encodeDist v),
        s.frontier⟩ := by
  have hb := h.base
  have hx := cell_lt x.isLt y.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by change₂ h.wait i j x y
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_P (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with P := set2 σ.P x y v }
      ⟨Function.update s.mem (ws + x * n + y) (encodeDist v), s.frontier⟩ := by
  have hb := h.base
  have hx := cell_lt x.isLt y.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by change₂ h.P i j x y
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_T (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with T := set2 σ.T x y v }
      ⟨Function.update s.mem (ws + n * n + x * n + y) (encodeDist v), s.frontier⟩ := by
  have hb := h.base
  have hx := cell_lt x.isLt y.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by change₂ h.T i j x y
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_Q (h : Holds w ws σ s) (x : Fin n) (y : Fin m) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with Q := set2 σ.Q x y v }
      ⟨Function.update s.mem (ws + n * n + n * n + x * m + y) (encodeDist v), s.frontier⟩ := by
  have hb := h.base
  have hx := cell_lt x.isLt y.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by change₂ h.Q i j x y
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_done (h : Holds w ws σ s) (x : Fin n) {v : Bool}
    (hv : Fits w v.toNat) :
    Holds w ws { σ with done := Function.update σ.done x v }
      ⟨Function.update s.mem (ws + n * n + n * n + n * m + x) v.toNat, s.frontier⟩ := by
  have hb := h.base
  have hx := x.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by change₁ h.done k x
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_rN (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with rN := Function.update σ.rN x v }
      ⟨Function.update s.mem (ws + n * n + n * n + n * m + n + x) (encodeDist v), s.frontier⟩ := by
  have hb := h.base
  have hx := x.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by change₁ h.rN k x
    rP k := by keep₁ h.rP k
  }

private theorem Holds.set_rP (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    Holds w ws { σ with rP := Function.update σ.rP x v }
      ⟨Function.update s.mem (ws + n * n + n * n + n * m + n + n + x) (encodeDist v),
        s.frontier⟩ := by
  have hb := h.base
  have hx := x.isLt
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by change₁ h.rP k x
  }

/-- Cells from the output block on do not matter. -/
private theorem Holds.set_out (h : Holds w ws σ s) {a v : ℕ}
    (ha : ws + 2 * (n * n) + n * m + 3 * n ≤ a) (hv : Fits w v) :
    Holds w ws σ ⟨Function.update s.mem a v, s.frontier⟩ := by
  have hb := h.base
  exact
  { fit := fit_update h hv
    fr := h.fr
    base := h.base
    req i j := by keep₂ h.req i j
    act k := by keep₁ h.act k
    tgt k := by keep₁ h.tgt k
    low k := by keep₁ h.low k
    upp k := by keep₁ h.upp k
    wait i j := by keep₂ h.wait i j
    P i j := by keep₂ h.P i j
    T i j := by keep₂ h.T i j
    Q i j := by keep₂ h.Q i j
    done k := by keep₁ h.done k
    rN k := by keep₁ h.rN k
    rP k := by keep₁ h.rP k
  }
end Writes

/-! ### Rules -/
section Rules
variable {α β : Type} {w ws : ℕ} {σ σ' : St n m} {s : Memory.State}

/-- A framed triple without a frame: `Holds` says what stays the same. -/
abbrev HT (w : ℕ) (s : Memory.State) (p : Memory.Prog α) (c : ℕ) (Q : α → Memory.State → Prop) :=
  Memory.FramedTriple w s p c Set.univ Q

theorem rd {Q : α → Memory.State → Prop} {a v c : ℕ} {k : ℕ → Memory.Prog α} (ha : a < s.frontier)
    (hv : s.mem a = v) (h : HT w s (k v) (c - 1) Q) (hc : 1 ≤ c := by omega) :
    HT w s (Memory.read a >>= k) c Q :=
  (Memory.FramedTriple.read_bind ha (hv ▸ h)).mono (by omega) fun _ _ => id

/-- A write that can be anywhere. -/
theorem wr {Q : α → Memory.State → Prop} {a v c : ℕ} {k : Unit → Memory.Prog α}
    (ha : a < s.frontier) (hv : Fits w v)
    (h : HT w ⟨Function.update s.mem a v, s.frontier⟩ (k ()) (c - 1) Q) (hc : 1 ≤ c := by omega) :
    HT w s (Memory.write a v >>= k) c Q :=
  (Memory.FramedTriple.write_bind_of_mem ha hv trivial h).mono (by omega) fun _ _ => id

theorem cl {p : Memory.Prog β} {k : β → Memory.Prog α} {c₁ c : ℕ} {Q₁ : β → Memory.State → Prop}
    {Q : α → Memory.State → Prop} (hp : HT w s p c₁ Q₁)
    (hk : ∀ b t, Q₁ b t → HT w t (k b) (c - c₁) Q) (hc : c₁ ≤ c := by omega) :
    HT w s (p >>= k) c Q :=
  (Memory.FramedTriple.call hp subset_rfl fun b t h _ => hk b t h).mono (by omega) fun _ _ => id

theorem loop {Env : Type} {body : Env × ℕ → Memory.Prog Unit} {env : Env} {N c : ℕ}
    {Q : Memory.State → Prop} (I : ℕ → Memory.State → Prop) (h₀ : I 0 s)
    (hs : ∀ (z : Fin N) t, I z t → HT w t (body (env, z)) c fun _ t' => I (z + 1) t')
    (hQ : ∀ t, I N t → Q t) : HT w s (forRangeProg body env N) (c * N) fun _ t => Q t :=
  forRangeProg_framed_triple I h₀ (fun k hk t h _ => hs ⟨k, hk⟩ t h) fun t h _ => hQ t h

theorem foldLoop {Env : Type} {body : (Env × ℕ) × ℕ → Memory.Prog ℕ} {env : Env} {N c a : ℕ}
    {Q : ℕ → Memory.State → Prop} (I : ℕ → ℕ → Memory.State → Prop) (h₀ : I 0 a s)
    (hs : ∀ (z : Fin N) b t, I z b t → HT w t (body ((env, z), b)) c (I (z + 1)))
    (hQ : ∀ b t, I N b t → Q b t) : HT w s (forRangeFoldProg body env N a) (c * N) Q :=
  forRangeFoldProg_framed_triple I h₀ (fun k hk b t h _ => hs ⟨k, hk⟩ b t h) fun b t h _ => hQ b t h

theorem Holds.pos (h : Holds w ws σ s) : 0 < s.frontier := by
  have := h.fr; have := h.base; omega

theorem Holds.cast (h : Holds w ws σ s) (e : σ = σ') : Holds w ws σ' s := e ▸ h

/-- `f` lowered to `v` at `a`. -/
def cap {ι : Type*} [DecidableEq ι] (f : ι → WithTop ℤ) (a : ι) (v : WithTop ℤ) : ι → WithTop ℤ :=
  fun z => f z ⊓ if a = z then v else ⊤

private theorem update_inf {ι : Type*} [DecidableEq ι] (f : ι → WithTop ℤ) (a : ι) (v : WithTop ℤ) :
    Function.update f a (f a ⊓ v) = cap f a v := by
  funext z; unfold cap; by_cases h : a = z
  · subst h; simp
  · simp [h, Ne.symm h]

theorem update_lt {α : Type*} (f g : Fin n → α) (x : Fin n) :
    Function.update (fun z : Fin n => if z.val < x.val then f z else g z) x (f x) =
      fun z => if z.val < x.val + 1 then f z else g z := by
  funext z; by_cases h : z = x
  · subst h; simp
  · have : z.val ≠ x.val := fun h' => h (Fin.ext h')
    simp only [Function.update_of_ne h]; congr 1; exact propext (by omega)

private theorem fit_inf {u v : WithTop ℤ} (hu : Fits w (encodeDist u))
    (hv : Fits w (encodeDist v)) : Fits w (encodeDist (u ⊓ v)) := by
  rcases le_total u v with h | h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

theorem fit_sup {u v : WithTop ℤ} (hu : Fits w (encodeDist u)) (hv : Fits w (encodeDist v)) :
    Fits w (encodeDist (u ⊔ v)) := by
  rcases le_total u v with h | h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

theorem fit_add {u v : WithTop ℤ} (h : Fits w (encodeDist u + encodeDist v + 1)) :
    Fits w (encodeDist (u + v)) := by
  rw [← cadd_eq]; exact h.of_le (cadd_le _ _)

theorem fit_top (h1 : Fits w 1) : Fits w (encodeDist ⊤) := by simpa using h1

private theorem minAt_triple (h : Holds w ws σ s) {a : ℕ} {u v : WithTop ℤ} (ha : a < s.frontier)
    (hu : s.mem a = encodeDist u) (hv : Fits w (encodeDist v)) {Q : Memory.State → Prop}
    (hQ : Fits w (encodeDist (u ⊓ v)) →
      Q ⟨Function.update s.mem a (encodeDist (u ⊓ v)), s.frontier⟩) :
    HT w s (minAt a (encodeDist v)) 2 fun _ t => Q t := by
  have hf := fit_inf (hu ▸ h.fit a) hv
  unfold minAt minP
  refine rd ha hu ?_
  simp only [pure_bind, cmin_eq]
  exact .write ha hf trivial (hQ hf)

private theorem out_eq : Lay.out ⟨n, m, ws⟩ = ws + n * n + n * n + n * m + n + n + n := rfl

theorem Holds.lt_out (h : Holds w ws σ s) : Lay.out ⟨n, m, ws⟩ < s.frontier := by
  have hfr := h.fr; unfold wsSize at hfr; rw [out_eq]; omega

theorem Holds.setOut (h : Holds w ws σ s) {v : ℕ} (hv : Fits w v) :
    Holds w ws σ ⟨Function.update s.mem (Lay.out ⟨n, m, ws⟩) v, s.frontier⟩ :=
  h.set_out (by rw [out_eq]; omega) hv

theorem Holds.addT (h : Holds w ws σ s) {a b : WithTop ℤ}
    (hf : Fits w (encodeDist a + encodeDist b + 1)) :
    HT w s (addP (Lay.out ⟨n, m, ws⟩) (encodeDist a) (encodeDist b)) 1
      fun r t => r = encodeDist (a + b) ∧ Holds w ws σ t := by
  rw [addP_eq]
  exact Memory.FramedTriple.write_bind_of_mem h.lt_out hf trivial
    (.pure ⟨cadd_eq a b, h.setOut hf⟩)

theorem Holds.negT (h : Holds w ws σ s) {z : ℤ} (hf : Fits w (encodeDist z + 1)) :
    HT w s (negP (Lay.out ⟨n, m, ws⟩) (encodeDist z)) 1
      fun r t => r = encodeDist ((-z : ℤ) : WithTop ℤ) ∧ Holds w ws σ t := by
  rw [negP_eq]
  exact Memory.FramedTriple.write_bind_of_mem h.lt_out hf trivial
    (.pure ⟨cneg_eq z, h.setOut hf⟩)

theorem maxT {a b : WithTop ℤ} {Q : Memory.State → Prop} (h : Q s) :
    HT w s (maxP (encodeDist a) (encodeDist b)) 0 fun r t => r = encodeDist (a ⊔ b) ∧ Q t :=
  .pure ⟨cmax_eq a b, h⟩

theorem minT {a b : WithTop ℤ} {Q : Memory.State → Prop} (h : Q s) :
    HT w s (minP (encodeDist a) (encodeDist b)) 0 fun r t => r = encodeDist (a ⊓ b) ∧ Q t :=
  .pure ⟨cmin_eq a b, h⟩

theorem Holds.lt_req (h : Holds w ws σ s) (i : Fin n) (j : Fin n) :
    3 + i * n + j < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := cell_lt i.isLt j.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_act (h : Holds w ws σ s) (i : Fin m) : 3 + n * n + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_tgt (h : Holds w ws σ s) (i : Fin m) : 3 + n * n + m + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_low (h : Holds w ws σ s) (i : Fin m) : 3 + n * n + m + m + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_upp (h : Holds w ws σ s) (i : Fin m) : 3 + n * n + m + m + m + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_wait (h : Holds w ws σ s) (i : Fin n) (j : Fin m) :
    3 + n * n + m + m + m + m + i * m + j < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := cell_lt i.isLt j.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_P (h : Holds w ws σ s) (i : Fin n) (j : Fin n) :
    ws + i * n + j < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := cell_lt i.isLt j.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_T (h : Holds w ws σ s) (i : Fin n) (j : Fin n) :
    ws + n * n + i * n + j < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := cell_lt i.isLt j.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_Q (h : Holds w ws σ s) (i : Fin n) (j : Fin m) :
    ws + n * n + n * n + i * m + j < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := cell_lt i.isLt j.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_done (h : Holds w ws σ s) (i : Fin n) :
    ws + n * n + n * n + n * m + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_rN (h : Holds w ws σ s) (i : Fin n) :
    ws + n * n + n * n + n * m + n + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.lt_rP (h : Holds w ws σ s) (i : Fin n) :
    ws + n * n + n * n + n * m + n + n + i < s.frontier := by
  have h₁ := h.fr; have h₂ := h.base; have h₃ := i.isLt; unfold wsSize at h₁; omega

theorem Holds.min_rN (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ} (hv : Fits w (encodeDist v)) :
    HT w s (minAt (ws + n * n + n * n + n * m + n + x) (encodeDist v)) 2 fun _ t =>
      Holds w ws { σ with rN := cap σ.rN x v } t :=
  minAt_triple h (h.lt_rN x) (h.rN x) hv fun hf => update_inf σ.rN x v ▸ h.set_rN x hf

theorem Holds.min_rP (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ} (hv : Fits w (encodeDist v)) :
    HT w s (minAt (ws + n * n + n * n + n * m + n + n + x) (encodeDist v)) 2 fun _ t =>
      Holds w ws { σ with rP := cap σ.rP x v } t :=
  minAt_triple h (h.lt_rP x) (h.rP x) hv fun hf => update_inf σ.rP x v ▸ h.set_rP x hf

theorem Holds.min_P (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (minAt (ws + x * n + y) (encodeDist v)) 2 fun _ t =>
      Holds w ws { σ with P := set2 σ.P x y (σ.P x y ⊓ v) } t :=
  minAt_triple h (h.lt_P x y) (h.P x y) hv fun hf => h.set_P x y hf

theorem Holds.min_T (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (minAt (ws + n * n + x * n + y) (encodeDist v)) 2 fun _ t =>
      Holds w ws { σ with T := set2 σ.T x y (σ.T x y ⊓ v) } t :=
  minAt_triple h (h.lt_T x y) (h.T x y) hv fun hf => h.set_T x y hf

theorem Holds.min_Q (h : Holds w ws σ s) (x : Fin n) (y : Fin m) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (minAt (ws + n * n + n * n + x * m + y) (encodeDist v)) 2 fun _ t =>
      Holds w ws { σ with Q := set2 σ.Q x y (σ.Q x y ⊓ v) } t :=
  minAt_triple h (h.lt_Q x y) (h.Q x y) hv fun hf => h.set_Q x y hf

theorem Holds.wr_rN (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ} (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (ws + n * n + n * n + n * m + n + x) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with rN := Function.update σ.rN x v } t :=
  .write (h.lt_rN x) hv trivial (h.set_rN x hv)

theorem Holds.wr_rP (h : Holds w ws σ s) (x : Fin n) {v : WithTop ℤ} (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (ws + n * n + n * n + n * m + n + n + x) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with rP := Function.update σ.rP x v } t :=
  .write (h.lt_rP x) hv trivial (h.set_rP x hv)

theorem Holds.wr_done (h : Holds w ws σ s) (x : Fin n) {v : Bool} (hv : Fits w v.toNat) :
    HT w s (Memory.write (ws + n * n + n * n + n * m + x) v.toNat) 1 fun _ t =>
      Holds w ws { σ with done := Function.update σ.done x v } t :=
  .write (h.lt_done x) hv trivial (h.set_done x hv)

theorem Holds.wr_P (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (ws + x * n + y) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with P := set2 σ.P x y v } t :=
  .write (h.lt_P x y) hv trivial (h.set_P x y hv)

theorem Holds.wr_T (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (ws + n * n + x * n + y) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with T := set2 σ.T x y v } t :=
  .write (h.lt_T x y) hv trivial (h.set_T x y hv)

theorem Holds.wr_Q (h : Holds w ws σ s) (x : Fin n) (y : Fin m) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (ws + n * n + n * n + x * m + y) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with Q := set2 σ.Q x y v } t :=
  .write (h.lt_Q x y) hv trivial (h.set_Q x y hv)

theorem Holds.wr_req (h : Holds w ws σ s) (x : Fin n) (y : Fin n) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (3 + x * n + y) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with net := { σ.net with req := set2 σ.net.req x y v } } t :=
  .write (h.lt_req x y) hv trivial (h.set_req x y hv)

theorem Holds.wr_wait (h : Holds w ws σ s) (x : Fin n) (y : Fin m) {v : WithTop ℤ}
    (hv : Fits w (encodeDist v)) :
    HT w s (Memory.write (3 + n * n + m + m + m + m + x * m + y) (encodeDist v)) 1 fun _ t =>
      Holds w ws { σ with net := { σ.net with wait := set2 σ.net.wait x y v } } t :=
  .write (h.lt_wait x y) hv trivial (h.set_wait x y hv)
end Rules
end Cslib.Algorithms.WordRAM.EntryRemoval
