/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Shelah's Primitive-Recursive Hales–Jewett Theorem and Sharpness

Self-contained, purely finitary, zero-`Real` / zero-`Complex` formalization of Shelah's
primitive-recursive cube-string proof [Shelah1988] of the Hales–Jewett combinatorial lines theorem
[HalesJewett1963], together with exact sharpness at `r = 1` and `k = 2`.

Combinatorial `m`-cubes are represented internally via a coordinate-role map
`Fin p → Fin m ⊕ Fin (k' + 1)`, making wildcard disjointness and background constancy structural.

## Main definitions

* `Cslib.Combinatorics.RamseyAdditive.IsCombLine`,
  `Cslib.Combinatorics.RamseyAdditive.shelahSuffixSum`,
  `Cslib.Combinatorics.RamseyAdditive.shelahHJ`: combinatorial lines and Shelah's
  primitive-recursive Hales–Jewett threshold (`shelahHJ k 1 = 1`, `shelahHJ 2 r = r`).

## Main results

* `Cslib.Combinatorics.RamseyAdditive.IsCombLine.sum_comp`: linear decomposition of additive
  coordinate weights along any combinatorial line.
* `Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine`,
  `Cslib.Combinatorics.RamseyAdditive.hales_jewett_exact_sharpness`: Shelah's primitive-recursive
  Hales–Jewett theorem and exact sharpness at `r = 1` and `k = 2`.

## References

* [A. W. Hales, R. I. Jewett, *Regularity and positional games*][HalesJewett1963]
* [S. Shelah, *Primitive recursive bounds for van der Waerden numbers*][Shelah1988]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.RamseyAdditive

open Finset
open scoped BigOperators

/-- A combinatorial line `L : Fin k → (Fin N → Fin k)` in the cube `[k]^N`: determined by a
nonempty active wildcard set `W ⊆ Fin N` (`L a i = a` on `W`) and fixed background coordinates
`f i` outside `W`. -/
@[expose] def IsCombLine {N k : ℕ} (L : Fin k → Fin N → Fin k) : Prop :=
  ∃ (W : Finset (Fin N)) (f : Fin N → Fin k),
    W.Nonempty ∧ ∀ (a : Fin k) (i : Fin N), L a i = if i ∈ W then a else f i

/-- Evaluating an additive coordinate weight `g : Fin k → M` along a combinatorial line decomposes
into a constant background sum plus `W.card • g a`. -/
theorem IsCombLine.sum_comp.{u} {N k : ℕ} {L : Fin k → Fin N → Fin k} (hL : IsCombLine L) :
    ∃ (W : Finset (Fin N)) (f : Fin N → Fin k),
      W.Nonempty ∧
      ∀ {M : Type u} [AddCommMonoid M] (g : Fin k → M) (a : Fin k),
        (∑ i : Fin N, g (L a i)) = (∑ i ∈ univ \ W, g (f i)) + W.card • g a := by
  rcases hL with ⟨W, f, hWne, hL⟩
  refine ⟨W, f, hWne, fun g a => ?_⟩
  rw [← Finset.sum_add_sum_compl W fun i => g (L a i), add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [hL a i, ite_eq_right (mem_sdiff.mp hi).2]
  · rw [Finset.sum_congr rfl fun i hi => by rw [hL a i, ite_eq_left hi], sum_const]

/-- Backward cumulative block lengths in Shelah's cube-string step from alphabet size `k` to
`k + 1`, defined by pure structural primitive recursion ([Shelah1988]). -/
@[expose] def shelahSuffixSum (k r M : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let s := shelahSuffixSum k r M j
    s + r ^ ((k + 1) ^ (M - 1 - j + s))

/-- Shelah's explicit primitive-recursive Hales–Jewett bound `shelahHJ k r : ℕ` ([Shelah1988]),
hitting `shelahHJ k 1 = 1` for all `k ≥ 1` and `shelahHJ 2 r = r` for all `r ≥ 1` exactly (proved
in `hales_jewett_exact_sharpness`). -/
@[expose] def shelahHJ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, r =>
    let M := shelahHJ (k + 1) r
    shelahSuffixSum (k + 1) r M M

private theorem shelahSuffixSum_mono (k r M : ℕ) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → shelahSuffixSum k r M j₁ ≤ shelahSuffixSum k r M j₂ := by
  intro j₁ j₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step j _ ih =>
    conv_rhs => unfold shelahSuffixSum
    exact ih.trans (Nat.le_add_right _ _)

private theorem shelahSuffixSum_pos (k r M j : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    1 ≤ shelahSuffixSum k r M j := by
  cases j with
  | zero => omega
  | succ j' =>
    dsimp only [shelahSuffixSum]
    exact (Nat.one_le_pow _ _ hr).trans (Nat.le_add_left _ _)

/-- Evaluate a combinatorial `m`-cube specified by coordinate roles `Fin p → Fin m ⊕ Fin α`:
each coordinate `i` reads either parameter `γ t` (`.inl t`) or a fixed constant `v` (`.inr v`). -/
private def evalCube {m p α : ℕ} (role : Fin p → Fin m ⊕ Fin α)
    (γ : Fin m → Fin α) (i : Fin p) : Fin α :=
  (role i).elim γ id

/-- Append two `Fin`-indexed tuples along a length equality `a + b = N`. -/
private def joinVec {a b N : ℕ} {α : Type*} (h : a + b = N)
    (u : Fin a → α) (v : Fin b → α) (i : Fin N) : α :=
  Fin.append u v (Fin.cast h.symm i)

/-- Single-block threshold role for Shelah's cube-string extension. -/
private def blockRole {m n α : ℕ} (a b : Fin (n + 1)) (prevSym lastSym : Fin α) :
    Fin n → Fin (m + 1) ⊕ Fin α :=
  fun j => if j.val < a.val then .inr prevSym
    else if j.val < b.val then .inl (Fin.last m) else .inr lastSym

@[local simp]
private theorem joinVec_cast_castAdd {a b N : ℕ} {α : Type*} (h : a + b = N)
    (u : Fin a → α) (v : Fin b → α) (i : Fin a) :
    joinVec h u v (Fin.cast h (Fin.castAdd b i)) = u i := by
  simp [joinVec]

private theorem joinVec_cast_natAdd {a b N : ℕ} {α : Type*} (h : a + b = N)
    (u : Fin a → α) (v : Fin b → α) (j : Fin b) :
    joinVec h u v (Fin.cast h (Fin.natAdd a j)) = v j := by
  simp [joinVec]

private theorem joinVec_of_lt {a b N : ℕ} {α : Type*} (h : a + b = N)
    (u : Fin a → α) (v : Fin b → α) {i : Fin N} (hi : i.val < a) :
    joinVec h u v i = u ⟨i.val, hi⟩ := by
  rw [joinVec, show Fin.cast h.symm i = Fin.castAdd b ⟨i.val, hi⟩ by fin_index, Fin.append_left]

private theorem joinVec_of_ge {a b N : ℕ} {α : Type*} (h : a + b = N)
    (u : Fin a → α) (v : Fin b → α) {i : Fin N} (hi : ¬ i.val < a) :
    joinVec h u v i = v ⟨i.val - a, by omega⟩ := by
  rw [joinVec, show Fin.cast h.symm i = Fin.natAdd a ⟨i.val - a, by omega⟩ by fin_index,
    Fin.append_right]

private theorem joinVec_assoc {a b c ab bc N : ℕ} {α : Type*}
    (hab : a + b = ab) (h1 : ab + c = N) (hbc : b + c = bc) (h2 : a + bc = N)
    (u : Fin a → α) (v : Fin b → α) (w : Fin c → α) :
    joinVec h1 (joinVec hab u v) w = joinVec h2 u (joinVec hbc v w) := by
  funext i
  by_cases hlt1 : i.val < a
  · rw [joinVec_of_lt h1 _ _ (by omega), joinVec_of_lt hab _ _ hlt1, joinVec_of_lt h2 _ _ hlt1]
  · by_cases hlt2 : i.val < ab
    · rw [joinVec_of_lt h1 _ _ hlt2, joinVec_of_ge hab _ _ hlt1, joinVec_of_ge h2 _ _ hlt1,
        joinVec_of_lt hbc _ _ (show i.val - a < b by omega)]
    · rw [joinVec_of_ge h1 _ _ hlt2, joinVec_of_ge h2 _ _ hlt1,
        joinVec_of_ge hbc _ _ (show ¬ i.val - a < b by omega)]
      congr 1
      fin_index

private theorem evalCube_joinVec {m p n p1 α : ℕ} (h : p + n = p1)
    (role : Fin p → Fin m ⊕ Fin α) (block : Fin n → Fin (m + 1) ⊕ Fin α)
    (γ : Fin (m + 1) → Fin α) :
    evalCube (joinVec h (fun i => (role i).map Fin.castSucc id) block) γ =
      joinVec h (evalCube role (γ ∘ Fin.castSucc)) (evalCube block γ) := by
  funext idx
  by_cases hlt : idx.val < p
  · rw [evalCube, joinVec_of_lt h _ _ hlt, joinVec_of_lt h _ _ hlt]
    cases hr : role ⟨idx.val, hlt⟩ <;> simp [evalCube, hr]
  · rw [evalCube, joinVec_of_ge h _ _ hlt, joinVec_of_ge h _ _ hlt]
    rfl

private theorem joinVec_elim0 {a b N : ℕ} {α : Type*} (h : a + b = N)
    (ha : a = N) (u : Fin a → α) (v : Fin b → α) :
    joinVec h u v = u ∘ Fin.cast ha.symm := by
  funext i
  exact joinVec_of_lt h u v (by omega)

private theorem evalCube_blockRole_last {m n α : ℕ} {a b : Fin (n + 1)}
    (prevSym lastSym : Fin α) (γ : Fin (m + 1) → Fin α) :
    evalCube (blockRole a b prevSym lastSym) (Function.update γ (Fin.last m) lastSym) =
      fun idx => if idx.val < a.val then prevSym else lastSym := by
  funext idx
  dsimp only [evalCube, blockRole]
  split_ifs <;> simp

private theorem evalCube_blockRole_prev {m n α : ℕ} {a b : Fin (n + 1)} (hab : a.val ≤ b.val)
    (prevSym lastSym : Fin α) (γ : Fin (m + 1) → Fin α) :
    evalCube (blockRole a b prevSym lastSym) (Function.update γ (Fin.last m) prevSym) =
      fun idx => if idx.val < b.val then prevSym else lastSym := by
  funext idx
  dsimp only [evalCube, blockRole]
  split_ifs
  · rfl
  · omega
  · simp
  · rfl

private theorem evalCube_blockRole_castSucc {m n α : ℕ} (a b : Fin (n + 1))
    (prevSym lastSym : Fin α) (γ : Fin (m + 1) → Fin α) (t₀ : Fin m) (sym : Fin α) :
    evalCube (blockRole a b prevSym lastSym) (Function.update γ t₀.castSucc sym) =
      evalCube (blockRole a b prevSym lastSym) γ := by
  funext idx
  dsimp only [evalCube, blockRole]
  split_ifs
  · rfl
  · exact Function.update_of_ne (Fin.castSucc_ne_last t₀).symm sym γ
  · rfl

private theorem evalCube_isCombLine {M N k' : ℕ} {role : Fin N → Fin M ⊕ Fin (k' + 1)}
    (hsurj : ∀ t : Fin M, ∃ i : Fin N, role i = .inl t)
    {S : Finset (Fin M)} (hSne : S.Nonempty) (f₀ : Fin M → Fin k') :
    IsCombLine fun a : Fin (k' + 1) =>
      evalCube role fun t => if t ∈ S then a else (f₀ t).castSucc := by
  classical
  let W : Finset (Fin N) :=
    univ.filter fun i => match role i with | .inl t => t ∈ S | .inr _ => False
  obtain ⟨t₀, ht₀⟩ := hSne
  obtain ⟨i₀, hi₀⟩ := hsurj t₀
  refine ⟨W, evalCube role fun t => if t ∈ S then 0 else (f₀ t).castSucc,
    ⟨i₀, by simp [W, hi₀, ht₀]⟩, fun a i => ?_⟩
  dsimp only [evalCube]
  cases hri : role i with
  | inl t =>
    by_cases ht : t ∈ S <;> simp [W, hri, ht]
  | inr v => simp [W, hri]

private theorem shelah_cube_step_pigeonhole {k' r m p p1 s N : ℕ}
    (c : (Fin N → Fin (k' + 1)) → Fin r)
    (G : (Fin m → Fin (k' + 1)) → (Fin p → Fin (k' + 1)))
    (hpref : p + r ^ ((k' + 1) ^ (m + s)) = p1) (hN : p1 + s = N)
    (prevSym lastSym : Fin (k' + 1)) :
    let n_m := r ^ ((k' + 1) ^ (m + s))
    let σ (a : Fin (n_m + 1)) : Fin n_m → Fin (k' + 1) :=
      fun idx => if idx.val < a.val then prevSym else lastSym
    ∃ a b : Fin (n_m + 1), a.val < b.val ∧
      ∀ (γ : Fin m → Fin (k' + 1)) (t : Fin s → Fin (k' + 1)),
        c (joinVec hN (joinVec hpref (G γ) (σ a)) t) =
          c (joinVec hN (joinVec hpref (G γ) (σ b)) t) := by
  intro n_m σ
  let prof (a : Fin (n_m + 1)) :
      ((Fin m → Fin (k' + 1)) × (Fin s → Fin (k' + 1))) → Fin r :=
    fun ps => c (joinVec hN (joinVec hpref (G ps.1) (σ a)) ps.2)
  have hcard :
      Fintype.card (((Fin m → Fin (k' + 1)) × (Fin s → Fin (k' + 1))) → Fin r) <
        Fintype.card (Fin (n_m + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.lt_succ_self n_m
  obtain ⟨a₀, b₀, hab_ne, hprof⟩ := Fintype.exists_ne_map_eq_of_card_lt prof hcard
  rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
  · exact ⟨a₀, b₀, hlt, fun γ t => congrFun hprof (γ, t)⟩
  · exact ⟨b₀, a₀, hgt, fun γ t => congrFun hprof.symm (γ, t)⟩

private theorem shelah_cube_induction {k' r M : ℕ}
    (c : (Fin (shelahSuffixSum k' r M M) → Fin (k' + 1)) → Fin r) :
    let N := shelahSuffixSum k' r M M
    let suf (m : ℕ) := shelahSuffixSum k' r M (M - m)
    let pref (m : ℕ) := N - suf m
    ∀ (m : ℕ), m ≤ M →
      ∃ role : Fin (pref m) → Fin m ⊕ Fin (k' + 1),
        (∀ t : Fin m, ∃ i : Fin (pref m), role i = .inl t) ∧
        ∀ (t : Fin m) (γ : Fin m → Fin (k' + 1)) (u : Fin (suf m) → Fin (k' + 1)),
          have hps : pref m + suf m = N :=
            Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M m))
          c (joinVec hps (evalCube role (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) u) =
            c (joinVec hps (evalCube role (Function.update γ t ⟨k' - 1, by omega⟩)) u) := by
  intro N suf pref m
  induction m with
  | zero =>
    intro _
    have hp0 : pref 0 = 0 := by simp [pref, suf, N]
    exact ⟨fun i => Fin.elim0 (hp0 ▸ i), fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ m ih =>
    intro hm
    obtain ⟨role, hsurj, hGins⟩ := ih (Nat.le_of_succ_le hm)
    have hsuf_eq : suf m = suf (m + 1) + r ^ ((k' + 1) ^ (m + suf (m + 1))) := by
      dsimp only [suf]
      rw [show M - m = (M - (m + 1)) + 1 by omega, shelahSuffixSum,
        show M - 1 - (M - (m + 1)) = m by omega]
    set n_m : ℕ := r ^ ((k' + 1) ^ (m + suf (m + 1)))
    have hps_m : pref m + suf m = N :=
      Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M m))
    have hps_m1 : pref (m + 1) + suf (m + 1) = N :=
      Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M (m + 1)))
    have hpref_eq : pref m + n_m = pref (m + 1) := by omega
    let prevSym : Fin (k' + 1) := ⟨k' - 1, by omega⟩
    let lastSym : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
    obtain ⟨a, b, hab, hprof⟩ :=
      shelah_cube_step_pigeonhole c (evalCube role) hpref_eq hps_m1 prevSym lastSym
    let blk : Fin n_m → Fin (m + 1) ⊕ Fin (k' + 1) := blockRole a b prevSym lastSym
    let role' : Fin (pref (m + 1)) → Fin (m + 1) ⊕ Fin (k' + 1) :=
      joinVec hpref_eq (fun i => (role i).map Fin.castSucc id) blk
    refine ⟨role', ?_, fun t γ u => ?_⟩
    · intro t
      refine Fin.lastCases ?_ (fun t => ?_) t
      · refine ⟨Fin.cast hpref_eq (Fin.natAdd (pref m) ⟨a.val, by omega⟩), ?_⟩
        dsimp only [role']
        rw [joinVec_cast_natAdd]
        simp [blk, blockRole, hab]
      · obtain ⟨i, hi⟩ := hsurj t
        exact ⟨Fin.cast hpref_eq (Fin.castAdd n_m i), by simp [role', hi]⟩
    · dsimp only
      rw [evalCube_joinVec, evalCube_joinVec]
      refine Fin.lastCases (fun γ => ?_) (fun t₀ γ => ?_) t γ
      · have hpref_eq' : ∀ sym, Function.update γ (Fin.last m) sym ∘ Fin.castSucc =
            γ ∘ Fin.castSucc := fun sym =>
          funext fun v => by exact Function.update_of_ne (Fin.castSucc_ne_last v) sym γ
        rw [hpref_eq' lastSym, hpref_eq' prevSym,
          evalCube_blockRole_last, evalCube_blockRole_prev hab.le]
        exact hprof (γ ∘ Fin.castSucc) u
      · have hpref_upd : ∀ sym, Function.update γ t₀.castSucc sym ∘ Fin.castSucc =
            Function.update (γ ∘ Fin.castSucc) t₀ sym := fun sym =>
          funext fun v => by simp [Function.update_apply]
        have hs0 : n_m + suf (m + 1) = suf m := by omega
        rw [hpref_upd lastSym, hpref_upd prevSym, evalCube_blockRole_castSucc,
          evalCube_blockRole_castSucc, joinVec_assoc hpref_eq hps_m1 hs0 hps_m,
          joinVec_assoc hpref_eq hps_m1 hs0 hps_m]
        exact hGins t₀ (γ ∘ Fin.castSucc) (joinVec hs0 (evalCube blk γ) u)

private theorem flip_finset_eq {M : ℕ} {α β : Type*} (F : (Fin M → α) → β) {a b : α}
    (hF : ∀ (t : Fin M) (γ : Fin M → α), F (Function.update γ t a) = F (Function.update γ t b))
    (T : Finset (Fin M)) (g : Fin M → α) :
    F (fun t => if t ∈ T then a else g t) = F (fun t => if t ∈ T then b else g t) := by
  classical
  induction T using Finset.induction_on generalizing g with
  | empty => simp
  | @insert t₀ T' ht₀ ih =>
    let γ : Fin M → α := fun t => if t ∈ T' then a else g t
    have h1 : (fun t => if t ∈ insert t₀ T' then a else g t) = Function.update γ t₀ a :=
      funext fun t => by by_cases h : t = t₀ <;> simp [γ, h]
    have h2 : Function.update γ t₀ b =
        fun t => if t ∈ T' then a else Function.update g t₀ b t :=
      funext fun t => by by_cases h : t = t₀ <;> simp [γ, h, ht₀]
    have h3 : (fun t => if t ∈ T' then b else Function.update g t₀ b t) =
        fun t => if t ∈ insert t₀ T' then b else g t :=
      funext fun t => by by_cases h : t = t₀ <;> simp [h]
    rw [h1, hF t₀ γ, h2, ih (Function.update g t₀ b), h3]

/-- Shelah's primitive-recursive proof [Shelah1988] of the Hales–Jewett combinatorial lines theorem
[HalesJewett1963]: for every alphabet size `1 ≤ k` and color count `1 ≤ r`, `1 ≤ shelahHJ k r` and
every `r`-coloring of `Fin (shelahHJ k r) → Fin k` admits a monochromatic combinatorial line. -/
theorem hales_jewett_combLine {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    1 ≤ shelahHJ k r ∧
    ∀ c : (Fin (shelahHJ k r) → Fin k) → Fin r,
      ∃ (col : Fin r) (L : Fin k → Fin (shelahHJ k r) → Fin k),
        IsCombLine L ∧ ∀ a : Fin k, c (L a) = col := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨le_rfl, fun c => ⟨c fun _ => 0, fun _ _ => 0,
        ⟨univ, fun _ => 0, ⟨⟨0, Nat.zero_lt_one⟩, mem_univ _⟩,
          fun a _ => by simp [show a = 0 by fin_index]⟩, fun _ => rfl⟩⟩
    | succ k =>
      classical
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      obtain ⟨hMpos, ih_c⟩ := ih hk1
      set k' := k + 1
      set M := shelahHJ k' r
      set N := shelahHJ (k' + 1) r
      refine ⟨shelahSuffixSum_pos k' r M M hr hMpos, fun c => ?_⟩
      obtain ⟨role₀, hsurj₀, hGins₀⟩ := shelah_cube_induction c M le_rfl
      have hsufM : shelahSuffixSum k' r M (M - M) = 0 := by simp [shelahSuffixSum]
      have hprefM : N - shelahSuffixSum k' r M (M - M) = N := by omega
      let role : Fin N → Fin M ⊕ Fin (k' + 1) := role₀ ∘ Fin.cast hprefM.symm
      have hsurj : ∀ t : Fin M, ∃ i : Fin N, role i = .inl t := fun t =>
        let ⟨i₀, hi₀⟩ := hsurj₀ t
        ⟨Fin.cast hprefM i₀, (congrArg role₀ (Fin.ext rfl)).trans hi₀⟩
      have hGins : ∀ (t : Fin M) (γ : Fin M → Fin (k' + 1)),
          c (evalCube role (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) =
            c (evalCube role (Function.update γ t ⟨k' - 1, by omega⟩)) := fun t γ => by
        have hstep := hGins₀ t γ (fun i => Fin.elim0 (hsufM ▸ i))
        dsimp only at hstep
        exact (congrArg c (joinVec_elim0 _ hprefM _ _)).symm.trans
          (hstep.trans (congrArg c (joinVec_elim0 _ hprefM _ _)))
      obtain ⟨col, L₀, ⟨S, f₀, hSne, hL₀⟩, hmono₀⟩ :=
        ih_c fun w => c (evalCube role fun t => (w t).castSucc)
      refine ⟨col, fun a => evalCube role fun t => if t ∈ S then a else (f₀ t).castSucc,
        evalCube_isCombLine hsurj hSne f₀, fun a => ?_⟩
      have hcast_line : ∀ b : Fin k',
          (fun t => if t ∈ S then b.castSucc else (f₀ t).castSucc) =
            fun t => (L₀ b t).castSucc := fun b => by
        funext t
        rw [hL₀ b t]
        split_ifs <;> rfl
      refine Fin.lastCases ?_ (fun b => ?_) a
      · change (c ∘ evalCube role)
            (fun t => if t ∈ S then ⟨k', Nat.lt_succ_self k'⟩ else (f₀ t).castSucc) = col
        rw [flip_finset_eq (c ∘ evalCube role) hGins S (fun t => (f₀ t).castSucc)]
        have hprev_eq : (⟨k' - 1, by omega⟩ : Fin (k' + 1)) =
            (⟨k' - 1, by omega⟩ : Fin k').castSucc := rfl
        rw [hprev_eq, hcast_line]
        exact hmono₀ ⟨k' - 1, by omega⟩
      · dsimp only
        rw [hcast_line b]
        exact hmono₀ b

/-- Exact Hales–Jewett sharpness: `shelahHJ k 1 = 1` for all `k ≥ 1` (with `N = 0` admitting no
combinatorial line) and `shelahHJ 2 r = r` for all `r ≥ 1`, while `Fin (r - 1) → Fin 2` admits an
explicit Hamming-weight `r`-coloring with zero monochromatic combinatorial lines. -/
theorem hales_jewett_exact_sharpness :
    (∀ k : ℕ, 1 ≤ k → shelahHJ k 1 = 1 ∧ ¬ ∃ L : Fin k → Fin 0 → Fin k, IsCombLine L) ∧
    (∀ r : ℕ, 1 ≤ r →
      shelahHJ 2 r = r ∧
      ∃ c : (Fin (r - 1) → Fin 2) → Fin r,
        ∀ L : Fin 2 → Fin (r - 1) → Fin 2, IsCombLine L → c (L 0) ≠ c (L 1)) := by
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ m' => simp [shelahHJ, ih (Nat.succ_pos m'), shelahSuffixSum]
  · rintro ⟨L, W, _, ⟨i, _⟩, _⟩
    exact Fin.elim0 i
  · simp [shelahHJ, shelahSuffixSum]
  · refine ⟨fun w => ⟨∑ i : Fin (r - 1), (w i).val, by
      calc (∑ i : Fin (r - 1), (w i).val) ≤ ∑ _ : Fin (r - 1), 1 :=
            Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (w i).isLt
        _ = r - 1 := by simp
        _ < r := by omega⟩, fun L hL heq => ?_⟩
    obtain ⟨W, f, hWne, hsum⟩ := hL.sum_comp
    have hval := congrArg Fin.val heq
    have h0 := hsum Fin.val 0
    have h1 := hsum Fin.val 1
    have hpos : 0 < W.card := hWne.card_pos
    simp only [Fin.val_zero, Fin.val_one, Nat.nsmul_eq_mul, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at h0 h1
    dsimp only at hval
    omega

end Cslib.Combinatorics.RamseyAdditive
