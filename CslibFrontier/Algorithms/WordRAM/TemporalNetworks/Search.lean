/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.ResumableSearch
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Routines
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Correctness and cost of one search

`exec_searchCode`: a search takes `O(n²)` instructions. It ends either with no negative distance
left or at a time-point that is not finished.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encode_ne_one encodeDist_top encodeDist_coe)

variable {n m w B : ℕ}

/-- The two routines for one step do what `SearchExtend` asks for. -/
private theorem searchExtend {N : STNU (Fin n) (Fin m) ℤ} (hN : Function.Injective N.tgt)
    {O : Fin n → Fin n → WithTop ℤ} {s : Option (Fin m)} {u : Fin n}
    {E E' : Fin n → WithTop ℤ} {d : ℤ} (hd : E u = d)
    (h : (E' = extendDist E (fun v => O v u) d ∧ ∀ j, N.tgt j = u → s = some j) ∨
      ∃ j, N.tgt j = u ∧ s ≠ some j ∧ E' = Function.update (extendDist E (fun v => O v u) d)
        (N.act j) (min (extendDist E (fun v => O v u) d (N.act j)) (d + N.lower j))) :
    N.SearchExtend O s u E E' := by
  have le₁ : ∀ v, extendDist E (fun v => O v u) d v ≤ E v := fun v => by
    unfold extendDist
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have eq₁ : ∀ v, extendDist E (fun v => O v u) d v = E v ∨
      (0 ≤ O v u ∧ extendDist E (fun v => O v u) d v = E u + O v u) := fun v => by
    unfold extendDist
    split_ifs with h0
    · rcases min_choice (E v) (d + O v u) with h | h
      · exact .inl h
      · exact .inr ⟨h0, by rw [h, hd]⟩
    · exact .inl rfl
  have ext₁ : ∀ {v}, 0 ≤ O v u → extendDist E (fun v => O v u) d v ≤ E u + O v u := fun {v} h0 => by
    unfold extendDist
    rw [ite_eq_left h0, hd]
    exact min_le_right _ _
  rcases h with ⟨rfl, hj⟩ | ⟨j, hj, hs, rfl⟩
  · exact ⟨le₁, fun v => (eq₁ v).imp id .inl, ext₁, fun h hn => absurd (hj _ h) hn⟩
  · have le₂ : ∀ v, Function.update (extendDist E (fun v => O v u) d)
        (N.act j) (min (extendDist E (fun v => O v u) d (N.act j)) (d + N.lower j)) v ≤
          extendDist E (fun v => O v u) d v := fun v => by
      by_cases hv : v = N.act j
      · subst hv
        rw [Function.update_self]
        exact min_le_left _ _
      · rw [Function.update_of_ne hv]
    refine ⟨fun v => (le₂ v).trans (le₁ v), fun v => ?_, fun h => (le₂ _).trans (ext₁ h),
      fun {i} hi _ => ?_⟩
    · by_cases hv : v = N.act j
      · subst hv
        rw [Function.update_self]
        rcases min_choice (extendDist E (fun v => O v u) d (N.act j)) (d + N.lower j) with h | h
        · rw [h]
          exact (eq₁ _).imp id .inl
        · exact .inr (.inr ⟨j, rfl, hj, hs, by rw [h, hd]⟩)
      · rw [Function.update_of_ne hv]
        exact (eq₁ v).imp id .inl
    · obtain rfl := hN (hi.trans hj.symm)
      rw [Function.update_self, hd]
      exact min_le_right _ _

private theorem encodeDist_add_le {d : ℤ} (hd : d < 0) {o : WithTop ℤ} (ho : 0 ≤ o) (h1 : 1 ≤ B)
    (h₁ : encode d ≤ B) (h₂ : encodeDist o ≤ B) : encodeDist (d + o) ≤ B := by
  cases o with
  | top => simpa using h1
  | coe o => exact encode_add_le hd (by exact_mod_cast ho) h₁ h₂

theorem encodeDist_min_le {a b : WithTop ℤ} (ha : encodeDist a ≤ B) (hb : encodeDist b ≤ B) :
    encodeDist (min a b) ≤ B := by
  rcases min_choice a b with h | h <;> rwa [h]

/-- The memory holds the states `st` of the time-points. -/
@[expose] def StatAt (n m : ℕ) (st : Fin n → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, mem (aStat n m + v) = st v

/-- What holds in memory during a search. `m₀` is the memory before it. -/
structure SearchState (I : Instance) (B : ℕ) (O : Fin I.n → Fin I.n → WithTop ℤ)
    (st : Fin I.n → ℕ) (x : Fin I.n) (s : Option (Fin I.m)) (m₀ mem : ℕ → ℕ)
    (E : Fin I.n → WithTop ℤ) (S : Fin I.n → Bool) : Prop where
  frame (a) : a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → mem a = m₀ a
  dist : DistAt I.n I.m E mem
  seen : SeenAt I.n I.m S mem
  bound (v) : encodeDist (E v) ≤ B
  scan : I.net.SearchScan O (fun v => st v = 2) x s E (fun v => S v = true)

theorem ReqAt.congr {O : Fin n → Fin n → WithTop ℤ} {m₁ m₂ : ℕ → ℕ} (h : ReqAt n O m₁)
    (he : ∀ a, a < n * n + 3 → m₂ a = m₁ a) : ReqAt n O m₂ := fun i j => by
  rw [he _ (by have := List.mul_add_lt_sq i.isLt j.isLt; omega)]; exact h i j

private theorem encodeDist_extendDist_le {E O : Fin n → WithTop ℤ} {d : ℤ} (hd : d < 0)
    (h1 : 1 ≤ B) (hdB : encode d ≤ B) (hE : ∀ v, encodeDist (E v) ≤ B)
    (hO : ∀ v, encodeDist (O v) ≤ B) (v : Fin n) : encodeDist (extendDist E O d v) ≤ B := by
  unfold extendDist
  split_ifs with h0
  · exact encodeDist_min_le (hE v) (encodeDist_add_le hd h0 h1 hdB (hO v))
  · exact hE v

/-- Writing the mark of `u` marks it. -/
private theorem SeenAt.mark {S : Fin n → Bool} {mem : ℕ → ℕ} (h : SeenAt n m S mem) (u : Fin n) :
    SeenAt n m (Function.update S u true) (Function.update mem (aSeen n m + u) 1) := fun v => by
  have hi : Function.Injective fun v : Fin n => aSeen n m + v.val := fun _ _ e =>
    Fin.ext (Nat.add_left_cancel e)
  rw [Function.apply_update (fun _ => Bool.toNat) S u true v, ← funext h]
  exact Function.update_apply_of_injective mem hi u 1 v

/-- One step of a search goes on through the nearest time-point or ends the search. -/
private theorem exec_stepCode (I : Instance) (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) {m₀ : ℕ → ℕ} (hN : NetAt I m₀)
    (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    {O : Fin I.n → Fin I.n → WithTop ℤ} (hO : ReqAt I.n O m₀)
    (hOB : ∀ i j, encodeDist (O i j) ≤ B) {st : Fin I.n → ℕ} (hst : StatAt I.n I.m st m₀)
    {fin : Fin I.n → Option (Fin I.m) → Prop} {D : Fin I.n → Option (Fin I.m) → Fin I.n → WithTop ℤ}
    {rank : Fin I.n → ℕ} (hP : I.net.SearchProgress O (fun v => st v = 2) fin D rank)
    {x : Fin I.n} {s : Option (Fin I.m)} (z : Data (27 + 9)) (hz : Regs I.n I.m z)
    (hp : z.regs Reg.p = startWord s) (hgo : z.regs Reg.go = 1) {E : Fin I.n → WithTop ℤ}
    {S : Fin I.n → Bool} (hS : SearchState I B O st x s m₀ z.mem E S) :
    ∃ y, ExecWithin w stepCode z y (52 * I.n + 64) ∧
      ((y.regs Reg.go = 1 ∧ ∃ E' u, S u = false ∧
          SearchState I B O st x s m₀ y.mem E' (Function.update S u true)) ∨
        (y.regs Reg.go = 0 ∧ SearchState I B O st x s m₀ y.mem E S ∧
          ((y.regs Reg.u = I.n ∧ ∀ v, S v = false → 0 ≤ E v) ∨
            ∃ u : Fin I.n, y.regs Reg.u = u ∧ E u < 0 ∧ st u ≠ 2))) := by
  refine WP.exists_execWithin ?_
  unfold stepCode
  wram_call (exec_nearestCode hA z hz h2 hS.dist hS.seen) framed with v₁ m₁ ⟨hm₁, hr⟩
  rcases hr with ⟨hb, hall⟩ | ⟨u, hu, hb, hsu, hneg, hmin⟩
  · wram_exec * [hz.h_one, hz.h_zero, hz.h_n, hb]
    refine .inr ⟨by wram_simp, ?_, .inl ⟨by wram_simp, hall⟩⟩
    wram_simp [hm₁]
    exact hS
  · have hb1 : ¬ encodeDist (E u) = 1 := by
      have := (encodeDist_neg_iff.mp hneg).2
      omega
    have hun : u.val < I.n := u.isLt
    have hs1 : m₁ (aStat I.n I.m + u) = st u := by
      rw [hm₁, hS.frame _ (.inr (by omega))]
      exact hst u
    have hA1 : Fits w (aStat I.n I.m + u) := hA.of_le (by
      simp only [aLink, aStack, aNext]
      omega)
    have hA2 : Fits w (aSeen I.n I.m + u) := hA1.of_le (by
      simp only [aStat]
      omega)
    by_cases h2' : st u = 2
    · obtain ⟨d, hd⟩ : ∃ d : ℤ, E u = d := by
        obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (hneg.trans (WithTop.coe_lt_top 0)).ne
        exact ⟨d, hd.symm⟩
      have hd0 : d < 0 := by
        rw [hd] at hneg
        exact_mod_cast hneg
      have hdB : encode d ≤ B := by
        have := hS.bound u
        rwa [hd] at this
      wram_exec * [hz.h_one, hz.h_two, hz.h_stat, hz.h_seen, hu, hb, hb1, hs1, h2']
      have hne : ∀ a, a < aDist I.n I.m + I.n ∨ aStat I.n I.m ≤ a → a ≠ aSeen I.n I.m + u :=
        fun a ha => by
          simp only [aStat, aSeen] at ha ⊢
          omega
      wram_call (exec_extendCode (B := B) hA h2 hB _ (by struct_frame hz) (O := O) (E := E) (u := u)
        (hO.congr fun a ha => by
          have ha' : a < aDist I.n I.m := by
            simp only [aDist]
            omega
          wram_simp [hne a (.inl (by omega)), hm₁, hS.frame a (.inl ha')]) hOB
        (fun v => by wram_simp [hne (aDist I.n I.m + v) (.inl (by omega)), hm₁, hS.dist v])
        (by wram_simp [hu]) hd0 (by wram_simp [hb, hd]; rfl) hdB) framed with v₂ m₂ ⟨f₂, D₂⟩
      have F₂ : ∀ a, a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → m₂ a = m₀ a := fun a ha => by
        rw [f₂ a (ha.imp id (Nat.le_add_right _ _).trans)]
        wram_simp [hne a (ha.imp_left (by omega)), hm₁, hS.frame a ha]
      have S₂ : SeenAt I.n I.m (Function.update S u true) m₂ := fun v => by
        rw [f₂ _ (.inr (Nat.le_add_right _ _)), ← hS.seen.mark u v]
        wram_simp [Data.write_mem, hm₁]
      wram_call (exec_lowerCode (B := B) I hA h2 hB _ (by struct_frame hz)
        (hN.congr fun a _ ha => by
          wram_simp [F₂ a (ha.imp id fun h => by
            simp only [aLink, aStack, aNext] at h
            omega)]) hLB
        (E := extendDist E (fun v => O v u) d) (u := u) (fun v => by wram_simp [D₂ v])
        (by wram_simp [hu]) hd0 (by wram_simp [hb, hd]; rfl) hdB (s := s) (by wram_simp [hp]))
        framed with v₃ m₃ ⟨f₃, E', D₃, hE'⟩
      have b₁ := encodeDist_extendDist_le hd0 h1 hdB hS.bound (hOB · u)
      refine ⟨by omega, .inl ⟨by wram_simp [hgo], E', u, hsu, ⟨fun a ha => ?_, fun v => ?_,
        fun v => ?_, fun v => ?_, ?_⟩⟩⟩
      · wram_simp [f₃ a (ha.imp id (Nat.le_add_right _ _).trans), F₂ a ha]
      · wram_simp [D₃ v]
      · wram_simp [f₃ _ (.inr (Nat.le_add_right _ _)), S₂ v]
      · rcases hE' with ⟨rfl, -⟩ | ⟨j, -, -, rfl⟩
        · exact b₁ v
        · by_cases hv : v = I.net.act j
          · subst hv
            rw [Function.update_self]
            exact encodeDist_min_le (b₁ _) (encodeDist_add_le (o := (I.net.lower j : WithTop ℤ)) hd0
              (by exact_mod_cast I.wellFormed.lower_nonneg j) h1 hdB (hLB j))
          · rw [Function.update_of_ne hv]
            exact b₁ v
      · have := hS.scan.step I.wellFormed.lower_nonneg I.wellFormed.tgt_injective hP (u := u)
          (by simp [hsu]) hneg (fun v hv => hmin v (by simpa using hv)) h2'
          (searchExtend I.wellFormed.tgt_injective hd hE')
        convert this using 2 with v
        by_cases hv : v = u
        · subst hv
          simp
        · simp [hv]
    · wram_exec * [hz.h_one, hz.h_zero, hz.h_two, hz.h_stat, hu, hb, hb1, hs1, h2']
      refine .inr ⟨by wram_simp, ?_, .inr ⟨u, by wram_simp [hu], hneg, h2'⟩⟩
      wram_simp [hm₁]
      exact hS

/-- The number of time-points that the search has not gone through. -/
private def unseen (n m : ℕ) (mem : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n => mem (aSeen n m + v) = 0).card

private theorem unseen_le (mem : ℕ → ℕ) : unseen n m mem ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin n).le

private theorem unseen_update {S : Fin n → Bool} {u : Fin n} {m₁ m₂ : ℕ → ℕ} (h₁ : SeenAt n m S m₁)
    (h₂ : SeenAt n m (Function.update S u true) m₂) (hu : S u = false) :
    unseen n m m₂ + 1 = unseen n m m₁ := by
  simp only [unseen, h₁ _, h₂ _]
  exact Finset.card_filter_apply_update_of_neg_of_pos (Finset.mem_univ u)
    (fun _ b => b.toNat = 0) S true (by simp) (by simp [hu])

/-- A search takes quadratically many instructions. It ends without negative distances left, or at a
time-point that is not finished. -/
theorem exec_searchCode (I : Instance) (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (h1 : 1 ≤ B) (hB : Fits w (B + 1)) (hLB : ∀ k, encode (I.net.lower k) ≤ B)
    (hUB : ∀ k, encode (I.net.upper k) + 1 ≤ B)
    {O : Fin I.n → Fin I.n → WithTop ℤ}
    (hOB : ∀ i j, encodeDist (O i j) ≤ B) {st : Fin I.n → ℕ}
    {fin : Fin I.n → Option (Fin I.m) → Prop} {D : Fin I.n → Option (Fin I.m) → Fin I.n → WithTop ℤ}
    {rank : Fin I.n → ℕ} (hP : I.net.SearchProgress O (fun v => st v = 2) fin D rank)
    {x : Fin I.n} {s : Option (Fin I.m)} (hs : ∀ k, s = some k → I.net.act k = x)
    (z : Data (27 + 9)) (hz : Regs I.n I.m z) (hN : NetAt I z.mem) (hO : ReqAt I.n O z.mem)
    (hst : StatAt I.n I.m st z.mem) (hx : z.regs Reg.x = x) (hp : z.regs Reg.p = startWord s) :
    ∃ y, ExecWithin w searchCode z y ((I.n + 1) * (52 * I.n + 66) + 24 * I.n + 17) ∧
      ∃ E S, SearchState I B O st x s z.mem y.mem E S ∧
        ((y.regs Reg.u = I.n ∧ ∀ v, S v = false → 0 ≤ E v) ∨
          ∃ u : Fin I.n, y.regs Reg.u = u ∧ E u < 0 ∧ st u ≠ 2) := by
  refine WP.exists_execWithin ?_
  unfold searchCode
  wram_call (exec_seedCode I hA hB z hz hN (fun k => (Nat.le_succ _).trans (hUB k)) hO hx hp)
    framed with v₀ m₀ ⟨f₀, D₀, S₀⟩
  have h₀ : SearchState I B O st x s z.mem m₀ (startDist I.net O x s) fun _ => false := by
    refine ⟨f₀, D₀, S₀, fun v => ?_, ?_⟩
    · cases s with
      | none =>
        simp only [startDist]
        split_ifs
        · exact hOB _ _
        · simpa using h1
      | some k =>
        simp only [startDist]
        split_ifs
        · rw [encodeDist_coe, encode_neg_upper (I.wellFormed.upper_pos k)]
          exact hUB k
        · simpa using h1
    · cases s with
      | none => simpa using hP.scan_none (x := x) (E := startDist I.net O x none) fun u => rfl
      | some k =>
        simpa using STNU.SearchScan.some (O := O) (done := fun v => st v = 2) (hs k rfl)
          (E := startDist I.net O x (some k)) fun u => rfl
  wram_exec *
  wram_loop_potential (fun y => (y.regs Reg.go = 1 ∧ ∃ E S, SearchState I B O st x s z.mem y.mem E
    S) ∨
      (y.regs Reg.go = 0 ∧ ∃ E S, SearchState I B O st x s z.mem y.mem E S ∧
        ((y.regs Reg.u = I.n ∧ ∀ v, S v = false → 0 ≤ E v) ∨
          ∃ u : Fin I.n, y.regs Reg.u = u ∧ E u < 0 ∧ st u ≠ 2)))
    potential (fun y => if y.regs Reg.go = 1 then
      (unseen I.n I.m y.mem + 1) * (52 * I.n + 66) else 0)
  · exact .inl ⟨_, _, h₀⟩
  · intro v m' hI hgo
    rw [hz.h_one] at hgo
    rcases hI with ⟨-, E, S, hES⟩ | ⟨h, -⟩
    · wram_call (exec_stepCode I hA h2 h1 hB hN hLB hO hOB hst hP (x := x) (s := s) _
        (by struct_frame hz) (by wram_simp [hp]) (by wram_simp [hgo]) (E := E) (S := S)
        (by
          wram_simp
          exact hES)) with y hy
      rcases hy with ⟨hg, E', u, hu, hS'⟩ | ⟨hg, hS', hr⟩
      · refine ⟨.inl ⟨hg, E', _, hS'⟩, ?_⟩
        have := unseen_update hES.seen hS'.seen hu
        rw [ite_eq_left hg, ite_eq_left hgo, ← this]
        ring_nf
        omega
      · refine ⟨.inr ⟨hg, E, S, hS', hr⟩, ?_⟩
        rw [ite_eq_right (by omega), ite_eq_left hgo]
        have := Nat.le_mul_of_pos_left (52 * I.n + 66) (Nat.succ_pos (unseen I.n I.m m'))
        simp only [Nat.succ_eq_add_one] at this
        omega
    · omega
  · intro v m' hI hgo
    rw [hz.h_one] at hgo
    refine ⟨?_, ?_⟩
    · have := Nat.mul_le_mul_right (52 * I.n + 66) (Nat.succ_le_succ (unseen_le (n := I.n)
        (m := I.m) m₀))
      simp only [Nat.succ_eq_add_one] at this
      omega
    · rcases hI with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hgo
      · exact h

end Cslib.Algorithms.WordRAM.TemporalNetworks
