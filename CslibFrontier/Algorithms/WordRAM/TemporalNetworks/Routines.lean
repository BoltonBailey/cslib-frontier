/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Instance
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Correctness of the routines of the program for dynamic controllability

The specifications of the inner loops: the nearest time-point, one step backwards over ordinary and
lower-case edges, the first distances of a search, and saving the distances at its end. Each takes
`O(n)` instructions.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encode_ne_one encodeDist_top encodeDist_coe)

/-- The code of the sum of a negative and a nonnegative number, as `addCode` computes it. -/
private theorem encode_add {d o : ℤ} (hd : d < 0) (ho : 0 ≤ o) :
    encode (d + o) = if encode o + 1 < encode d then encode d - encode o
      else encode o + 1 - encode d := by
  unfold encode
  split_ifs <;> omega

/-- The codes of negative numbers are the odd ones but `1`. -/
theorem encodeDist_neg_iff {a : WithTop ℤ} : a < 0 ↔ encodeDist a % 2 = 1 ∧ 1 < encodeDist a := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe, show ((z : ℤ) : WithTop ℤ) < 0 ↔ z < 0 by exact_mod_cast Iff.rfl]
    unfold encode
    split_ifs <;> omega

/-- Among negative numbers, the smaller one has the larger code. -/
private theorem lt_iff {a b : WithTop ℤ} (ha : a < 0) (hb : b < 0) :
    encodeDist a < encodeDist b ↔ b < a := by
  cases a with
  | top => simp at ha
  | coe y =>
    cases b with
    | top => simp at hb
    | coe z =>
      have ha : y < 0 := by exact_mod_cast ha
      have hb : z < 0 := by exact_mod_cast hb
      rw [encodeDist_coe, encodeDist_coe, WithTop.coe_lt_coe]
      unfold encode
      split_ifs
      omega

/-- The even codes are those of the finite nonnegative numbers. -/
private theorem nonneg_iff {a : WithTop ℤ} : encodeDist a % 2 = 0 ↔ ∃ z : ℤ, 0 ≤ z ∧ a = z := by
  cases a with
  | top => simp
  | coe z =>
    rw [encodeDist_coe, encode_mod_two]
    split_ifs with h
    · simp [h]
    · simpa using h

/-- `minCode` replaces a number in memory by the minimum of it and another. -/
private theorem exec_minCode {w : ℕ} (h2 : Fits w 2) (z : Data (27 + 9)) {a : WithTop ℤ} {c : ℤ}
    (h1 : z.regs Reg.cOne = 1) (h0 : z.regs Reg.cZero = 0)
    (ha : z.mem (z.regs Reg.addr) = encodeDist a) (hc : z.regs left = encode c) :
    ∃ y, ExecWithin w minCode z y 17 ∧
      y.mem = Function.update z.mem (z.regs Reg.addr) (encodeDist (min a c)) := by
  cases a with
  | top =>
    wram_exec * [minCode, ha, hc, h1, h0, encodeDist_top]
    wram_simp [hc, top_inf_eq]
    rfl
  | coe b =>
    wram_exec * [minCode, ha, hc, h1, h0, encodeDist_coe, encode_ne_one b]
    wram_call (Signed.exec_less (a := c) (b := b) h2 _ (by wram_simp [hc]) (by wram_simp [ha]))
      framed [Signed.Frame] with v m ⟨hres, rfl, -⟩
    by_cases h : c < b
    · wram_exec * [hres, h]
      wram_simp [hc, ← WithTop.coe_min, min_eq_right h.le]
      rw [encodeDist_coe]
    · wram_exec * [hres, h]
      wram_simp [← WithTop.coe_min, min_eq_left (not_lt.mp h)]
      rw [← ha, Function.update_eq_self]

/-- `addCode` adds a negative and a nonnegative number. -/
private theorem exec_addCode {w : ℕ} (z : Data (27 + 9)) {d o : ℤ} (hd : d < 0) (ho : 0 ≤ o)
    (h1 : z.regs Reg.cOne = 1) (hb : z.regs Reg.best = encode d) (hv : z.regs Reg.val = encode o)
    (hf : Fits w (encode o + 1)) (hf' : Fits w (encode d)) :
    ∃ y, ExecWithin w addCode z y 4 ∧ y.mem = z.mem ∧ y.regs left = encode (d + o) := by
  have he := encode_add hd ho
  by_cases h : encode o + 1 < encode d
  · wram_exec * [addCode, h1, hb, hv, h]
    exact ⟨by wram_simp, by wram_simp [he, h]⟩
  · wram_exec * [addCode, h1, hb, hv, h]
    exact ⟨by wram_simp, by wram_simp [he, h]⟩

section
variable (n m : ℕ)
/-- The address of the distances. -/
@[wram_arith] abbrev aDist : ℕ := n * n + 3 + m + m + m + m
/-- The address of the marks. -/
@[wram_arith] abbrev aSeen : ℕ := aDist n m + n
/-- The address of the states of the time-points. -/
@[wram_arith] abbrev aStat : ℕ := aSeen n m + n
/-- The address of the pointers. -/
@[wram_arith] abbrev aNext : ℕ := aStat n m + n
/-- The address of the stack. -/
@[wram_arith] abbrev aStack : ℕ := aNext n m + n
/-- The address of the table of links. -/
@[wram_arith] abbrev aLink : ℕ := aStack n m + n

/-- The registers with constants and addresses, which only `setupCode` changes. -/
structure Regs (z : Data (27 + 9)) : Prop where
  h_zero : z.regs Reg.cZero = 0
  h_one : z.regs Reg.cOne = 1
  h_two : z.regs Reg.cTwo = 2
  h_three : z.regs Reg.cThree = 3
  h_n : z.regs Reg.rn = n
  h_m : z.regs Reg.rm = m
  h_act : z.regs Reg.bAct = n * n + 3
  h_tgt : z.regs Reg.bTgt = n * n + 3 + m
  h_low : z.regs Reg.bLow = n * n + 3 + m + m
  h_upp : z.regs Reg.bUpp = n * n + 3 + m + m + m
  h_dist : z.regs Reg.bDist = aDist n m
  h_seen : z.regs Reg.bSeen = aSeen n m
  h_stat : z.regs Reg.bStat = aStat n m
  h_next : z.regs Reg.bNext = aNext n m
  h_stack : z.regs Reg.bStack = aStack n m
  h_link : z.regs Reg.bLink = aLink n m
end
variable {n m w B : ℕ}

/-- The memory holds the distances `E`. -/
@[expose] def DistAt (n m : ℕ) (E : Fin n → WithTop ℤ) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, mem (aDist n m + v) = encodeDist (E v)
/-- The memory holds the marks `S`. -/
@[expose] def SeenAt (n m : ℕ) (S : Fin n → Bool) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, mem (aSeen n m + v) = (S v).toNat

/-- What the registers `best` and `u` say about the first `k` time-points. -/
private def Nearest (E : Fin n → WithTop ℤ) (S : Fin n → Bool) (k b i : ℕ) : Prop :=
  (b = 1 ∧ ∀ v : Fin n, v.val < k → S v = false → 0 ≤ E v) ∨
    ∃ u : Fin n, i = u ∧ b = encodeDist (E u) ∧ S u = false ∧ E u < 0 ∧
      ∀ v : Fin n, v.val < k → S v = false → E u ≤ E v

private theorem scan_succ {E : Fin n → WithTop ℤ} {S : Fin n → Bool} {x : Fin n} {a : WithTop ℤ}
    (h : ∀ v : Fin n, v.val < x.val → S v = false → a ≤ E v) (hx : S x = false → a ≤ E x)
    (v : Fin n) (hv : v.val < x.val + 1) (hs : S v = false) : a ≤ E v := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
  · exact h v hv hs
  · obtain rfl := Fin.ext hv
    exact hx hs

/-- A time-point that is marked or not at a negative distance is passed over. -/
private theorem Nearest.skip {E : Fin n → WithTop ℤ} {S : Fin n → Bool} {x : Fin n} {b i : ℕ}
    (h : Nearest E S x b i) (hx : S x = false → 0 ≤ E x) : Nearest E S (x + 1) b i := by
  rcases h with ⟨hb, h⟩ | ⟨u, hu, hb, hsu, hn, h⟩
  · exact .inl ⟨hb, scan_succ h hx⟩
  · exact .inr ⟨u, hu, hb, hsu, hn, scan_succ h fun hs => hn.le.trans (hx hs)⟩

/-- `nearestCode` finds the nearest unmarked time-point at a negative distance, if there is one. -/
theorem exec_nearestCode (hA : Fits w (aLink n m + n)) (z : Data (27 + 9)) (hz : Regs n m z)
    (h2 : Fits w 2) {E : Fin n → WithTop ℤ} {S : Fin n → Bool} (hE : DistAt n m E z.mem) (hS :
        SeenAt n m S z.mem) :
    ∃ y, ExecWithin w nearestCode z y (14 * n + 4) ∧ y.mem = z.mem ∧
      (y.regs Reg.best = 1 ∧ (∀ v, S v = false → 0 ≤ E v) ∨
        ∃ u : Fin n, y.regs Reg.u = u ∧ y.regs Reg.best = encodeDist (E u) ∧ S u = false ∧
          E u < 0 ∧ ∀ v, S v = false → E u ≤ E v) := by
  wram_exec * [nearestCode]
  wram_loop_count (fun k y => y.mem = z.mem ∧ Nearest E S k (y.regs Reg.best) (y.regs Reg.u))
    limit n cost 12
  · exact .inl ⟨by wram_simp, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · intro k hk v m' hi ⟨hmem, hI⟩
    subst hmem
    obtain ⟨x, rfl⟩ : ∃ x : Fin n, x.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hSx := hS x
    have hEx := hE x
    have hlt : x.val < n := x.isLt
    have hA' : Fits w (aSeen n m + x) := hA.of_le (by
      simp only [aLink, aStack, aNext, aStat]
      omega)
    have hD' : Fits w (aDist n m + x) := hA'.of_le (by
      simp only [aSeen]
      omega)
    cases hs : S x with
    | true =>
      rw [hs] at hSx
      wram_exec * [hz.h_seen, hz.h_zero, hz.h_one, hi, hSx]
      refine ⟨by wram_simp [hz.h_one, hi], by wram_simp, ?_⟩
      wram_simp
      exact hI.skip (by simp [hs])
    | false =>
      rw [hs] at hSx
      by_cases hneg : E x < 0
      · obtain ⟨hodd, hgt⟩ := encodeDist_neg_iff.mp hneg
        rcases hI with ⟨hb, h⟩ | ⟨u, hu, hb, hsu, hn, h⟩
        · wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hi, hSx, hEx, hodd, hb,
            hgt]
          exact ⟨by wram_simp [hz.h_one, hi], by wram_simp,
            .inr ⟨x, by wram_simp [hi], by wram_simp [hEx], hs, hneg,
              scan_succ (fun v hv hsv => hneg.le.trans (h v hv hsv)) fun _ => le_rfl⟩⟩
        · by_cases hc : E x < E u
          · have hc' := (lt_iff hn hneg).mpr hc
            wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hi, hSx, hEx, hodd,
              hb, hc']
            exact ⟨by wram_simp [hz.h_one, hi], by wram_simp,
              .inr ⟨x, by wram_simp [hi], by wram_simp [hEx], hs, hneg,
                scan_succ (fun v hv hsv => hc.le.trans (h v hv hsv)) fun _ => le_rfl⟩⟩
          · have hc' := mt (lt_iff hn hneg).mp hc
            wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hi, hSx, hEx, hodd,
              hb, hc']
            exact ⟨by wram_simp [hz.h_one, hi], by wram_simp,
              .inr ⟨u, by wram_simp [hu], by wram_simp [hb], hsu, hn,
                scan_succ h fun _ => not_lt.mp hc⟩⟩
      · have hskip := hI.skip fun _ => not_lt.mp hneg
        rcases Nat.mod_two_eq_zero_or_one (encodeDist (E x)) with ho | ho
        · wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hi, hSx, hEx, ho]
          refine ⟨by wram_simp [hz.h_one, hi], by wram_simp, ?_⟩
          wram_simp
          exact hskip
        · have h1 : encodeDist (E x) = 1 := by
            by_contra h1
            exact hneg (encodeDist_neg_iff.mpr ⟨ho, by omega⟩)
          have hb1 : ¬ v Reg.best < 1 := by
            rcases hI with ⟨hb, -⟩ | ⟨u, -, hb, -, hn, -⟩
            · omega
            · have := (encodeDist_neg_iff.mp hn).2
              omega
          wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hi, hSx, hEx, h1, hb1]
          refine ⟨by wram_simp [hz.h_one, hi], by wram_simp, ?_⟩
          wram_simp
          exact hskip
  · intro v m' hi ⟨hmem, hI⟩
    refine ⟨by omega, hmem, hI.imp ?_ ?_⟩
    · exact fun ⟨hb, h⟩ => ⟨hb, fun v => h v v.isLt⟩
    · exact fun ⟨u, hu, hb, hsu, hn, h⟩ => ⟨u, hu, hb, hsu, hn, fun v => h v v.isLt⟩

/-- The addresses for row `u` of the ordinary edges fit into a word. -/
private theorem fits_row (hA : Fits w (aLink n m + n)) (u x : Fin n) :
    Fits w (aDist n m + u) ∧ Fits w (u * n + x + 3) ∧ Fits w (u * n + x) ∧ Fits w (u * n) ∧
      Fits w (u + 1) := by
  have hux := List.mul_add_lt_sq u.isLt x.isLt
  have hun := u.isLt
  refine ⟨hA.of_le ?_, hA.of_le ?_, hA.of_le ?_, hA.of_le ?_, hA.of_le ?_⟩ <;>
  · simp only [aLink, aStack, aNext, aStat, aSeen, aDist]
    omega

/-- The memory holds the ordinary edges `O`. -/
@[expose] def ReqAt (n : ℕ) (O : Fin n → Fin n → WithTop ℤ) (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, mem (i * n + j + 3) = encodeDist (O i j)

/-- Sums in a search need no larger codes than their parts. -/
theorem encode_add_le {d o : ℤ} (hd : d < 0) (ho : 0 ≤ o) (h₁ : encode d ≤ B) (h₂ : encode o ≤ B) :
    encode (d + o) ≤ B := by
  unfold encode at *
  split_ifs at * <;> omega

/-- The distances after one step over the ordinary edges with lengths `O`. -/
@[expose] def extendDist (E O : Fin n → WithTop ℤ) (d : ℤ) (v : Fin n) : WithTop ℤ :=
  if 0 ≤ O v then min (E v) (d + O v) else E v

/-- `extendCode` goes backwards from `u` over the ordinary edges. -/
theorem exec_extendCode (hA : Fits w (aLink n m + n)) (h2 : Fits w 2) (hB : Fits w (B + 1))
    (z : Data (27 + 9)) (hz : Regs n m z) {O : Fin n → Fin n → WithTop ℤ} (hO : ReqAt n O z.mem)
    (hOB : ∀ i j, encodeDist (O i j) ≤ B) {E : Fin n → WithTop ℤ} (hE : DistAt n m E z.mem)
    {u : Fin n} (hu : z.regs Reg.u = u) {d : ℤ} (hd : d < 0) (hb : z.regs Reg.best = encode d)
    (hdB : encode d ≤ B) :
    ∃ y, ExecWithin w extendCode z y (38 * n + 4) ∧
      (∀ a, a < aDist n m ∨ aSeen n m ≤ a → y.mem a = z.mem a) ∧
      DistAt n m (extendDist E (fun v => O v u) d) y.mem := by
  wram_exec * [extendCode]
  wram_loop_count (fun k y => (∀ a, a < aDist n m ∨ aSeen n m ≤ a → y.mem a = z.mem a) ∧
      DistAt n m (fun v => if v.val < k then extendDist E (fun v => O v u) d v else E v) y.mem)
      limit n cost 36
  · intro k hk v m' hi ⟨hmem, hI⟩
    obtain ⟨x, rfl⟩ : ∃ x : Fin n, x.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hlt : x.val < n := x.isLt
    have hult : u.val < n := u.isLt
    have hxu := List.mul_add_lt_sq x.isLt u.isLt
    have hr : m' (x * n + u + 3) = encodeDist (O x u) := by
      rw [← hO x u]; exact hmem _ (.inl (by simp only [aDist]; omega))
    have hEx := hI x
    simp only [lt_irrefl, ite_false] at hEx
    obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := fits_row hA x u
    have other : ∀ v : Fin n, v ≠ x → (v.val < x.val + 1 ↔ v.val < x.val) := fun v hv => by
      have := Fin.val_ne_of_ne hv; omega
    rcases Nat.mod_two_eq_zero_or_one (encodeDist (O x u)) with ho | ho
    · obtain ⟨o, ho0, hoe⟩ := nonneg_iff.mp ho
      rw [hoe, encodeDist_coe] at ho hr
      have hoB := hOB x u
      rw [hoe, encodeDist_coe] at hoB
      wram_exec * [hz.h_n, hz.h_three, hz.h_zero, hz.h_two, hi, hu, hr, ho]
      wram_call (exec_addCode _ hd ho0 (by wram_simp [hz.h_one]) (by wram_simp [hb])
        (by wram_simp [hz.h_n, hz.h_three, hi, hu, hr]) (hB.of_le (by omega)) (hB.of_le (by omega)))
        framed with v₁ m₁ ⟨hm₁, hl₁⟩
      wram_exec * [hz.h_dist, hi]
      wram_call (exec_minCode h2 _ (a := E x) (c := d + o) (by wram_simp [hz.h_one])
        (by wram_simp [hz.h_zero]) (by wram_simp [hm₁, hEx]) (by wram_simp [hl₁]))
        framed with v₂ m₂ hm₂
      wram_exec *
      have hv : extendDist E (fun v => O v u) d x = min (E x) ((d + o : ℤ) : WithTop ℤ) := by
        simp only [extendDist, hoe]
        rw [ite_eq_left (by exact_mod_cast ho0)]; rfl
      refine ⟨by wram_simp [hi], fun a ha => ?_, fun v => ?_⟩
      · have hne : a ≠ aDist n m + x := by
          simp only [aSeen] at ha; omega
        have h : m₂ a = z.mem a := by rw [hm₂, hm₁, Function.update_of_ne hne, hmem a ha]
        wram_simp [h]
      · by_cases hvx : v = x
        · subst hvx
          have h : m₂ (aDist n m + v) = encodeDist (min (E v) ((d + o : ℤ) : WithTop ℤ)) := by
            rw [hm₂, Function.update_self]
          wram_simp [h, hv]
          simp
        · have hne : aDist n m + v.val ≠ aDist n m + x.val := by
            have := Fin.val_ne_of_ne hvx; omega
          have h := hI v
          rw [← hm₁, ← Function.update_of_ne hne (encodeDist (min (E x) ((d + o : ℤ) : WithTop ℤ)))
            m₁,
            ← hm₂] at h
          simp only [other v hvx]
          wram_simp [h]
    · wram_exec * [hz.h_n, hz.h_three, hz.h_zero, hz.h_two, hi, hu, hr, ho]
      have hv : extendDist E (fun v => O v u) d x = E x := by
        simp only [extendDist]
        split_ifs with h0
        · cases hoe : O x u with
          | top => simp
          | coe o =>
            rw [hoe] at h0
            have := nonneg_iff.mpr ⟨o, by exact_mod_cast h0, hoe⟩
            omega
        · rfl
      refine ⟨by wram_simp, fun a ha => by wram_simp [hmem a ha], fun v => ?_⟩
      by_cases hvx : v = x
      · subst hvx
        wram_simp [hv, hEx]
        simp
      · have := hI v
        simp only [other v hvx]
        wram_simp [this]
  · intro v m' hi ⟨hmem, hI⟩
    exact ⟨by omega, hmem, fun v => by simpa using hI v⟩

/-- The memory holds the links of the network and the table of links. -/
structure NetAt (I : Instance) (mem : ℕ → ℕ) : Prop where
  act (k : Fin I.m) : mem (I.n * I.n + 3 + k) = I.net.act k
  tgt (k : Fin I.m) : mem (I.n * I.n + 3 + I.m + k) = I.net.tgt k
  lower (k : Fin I.m) : mem (I.n * I.n + 3 + I.m + I.m + k) = encode (I.net.lower k)
  upper (k : Fin I.m) : mem (I.n * I.n + 3 + I.m + I.m + I.m + k) = encode (I.net.upper k)
  link (k : Fin I.m) : mem (aLink I.n I.m + I.net.tgt k) = k + 1
  noLink (v : Fin I.n) : (∀ k, I.net.tgt k ≠ v) → mem (aLink I.n I.m + v) = 0

/-- The number of a start: that of the link, or `m` for the ordinary edges. -/
@[expose] def startWord {m : ℕ} (s : Option (Fin m)) : ℕ := s.elim m Fin.val

theorem startWord_eq {m : ℕ} {s : Option (Fin m)} {k : Fin m} : startWord s = k ↔ s = some k := by
  cases s with
  | none => simp [startWord, k.isLt.ne']
  | some j => simp [startWord, Fin.ext_iff]

/-- `lowerCode` goes backwards from `u` over its lower-case edge, if the start allows it. -/
theorem exec_lowerCode (I : Instance) (hA : Fits w (aLink I.n I.m + I.n)) (h2 : Fits w 2)
    (hB : Fits w (B + 1)) (z : Data (27 + 9)) (hz : Regs I.n I.m z) (hN : NetAt I z.mem)
    (hLB : ∀ k, encode (I.net.lower k) ≤ B) {E : Fin I.n → WithTop ℤ}
    (hE : DistAt I.n I.m E z.mem) {u : Fin I.n} (hu : z.regs Reg.u = u) {d : ℤ} (hd : d < 0)
    (hb : z.regs Reg.best = encode d) (hdB : encode d ≤ B) {s : Option (Fin I.m)}
    (hp : z.regs Reg.p = startWord s) :
    ∃ y, ExecWithin w lowerCode z y 40 ∧
      (∀ a, a < aDist I.n I.m ∨ aSeen I.n I.m ≤ a → y.mem a = z.mem a) ∧
      ∃ E', DistAt I.n I.m E' y.mem ∧ ((E' = E ∧ ∀ j, I.net.tgt j = u → s = some j) ∨
        ∃ j, I.net.tgt j = u ∧ s ≠ some j ∧
          E' = Function.update E (I.net.act j) (min (E (I.net.act j)) (d + I.net.lower j))) := by
  have hult : u.val < I.n := u.isLt
  by_cases hex : ∃ k, I.net.tgt k = u
  · obtain ⟨k, hk⟩ := hex
    have hl : z.mem (aLink I.n I.m + u) = k + 1 := by rw [← hk]; exact hN.link k
    have hkm : k.val < I.m := k.isLt
    have hA1 : Fits w (aLink I.n I.m + u) := hA.of_le (by omega)
    by_cases hs : s = some k
    · have hpk := hp.trans (startWord_eq.mpr hs)
      wram_exec * [lowerCode, hz.h_link, hz.h_zero, hz.h_one, hu, hl, hpk]
      refine ⟨fun _ _ => by wram_simp, E, fun v => by wram_simp [hE v], .inl ⟨rfl, fun j hj => ?_⟩⟩
      rw [hs, I.wellFormed.tgt_injective (hk.trans hj.symm)]
    · have hpk : ¬ (k.val = z.regs Reg.p) := fun h => hs (startWord_eq.mp (hp.symm.trans h.symm))
      have hac : (I.net.act k).val < I.n := (I.net.act k).isLt
      have hr1 := hN.lower k
      have hr2 := hN.act k
      have hA2 : Fits w (I.n * I.n + 3 + I.m + I.m + k) :=
        hA1.of_le (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
      have hA3 : Fits w (I.n * I.n + 3 + k) := hA2.of_le (by omega)
      have hA4 : Fits w (aDist I.n I.m + I.net.act k) :=
        hA.of_le (by simp only [aLink, aStack, aNext, aStat, aSeen]; omega)
      wram_exec * [lowerCode, hz.h_link, hz.h_zero, hz.h_one, hz.h_low, hu, hl, hpk, hr1]
      wram_call (exec_addCode _ hd (I.wellFormed.lower_nonneg k) (by wram_simp [hz.h_one])
        (by wram_simp [hb]) (by wram_simp [hr1]) (hB.of_le (by have := hLB k; omega))
        (hB.of_le (by omega))) framed with v₁ m₁ ⟨hm₁, hl₁⟩
      have hr3 : m₁ (I.n * I.n + 3 + k) = I.net.act k := by rw [hm₁]; wram_simp [hr2]
      wram_exec * [hz.h_act, hz.h_dist, hr3]
      wram_call (exec_minCode h2 _ (a := E (I.net.act k)) (c := d + I.net.lower k)
        (by wram_simp [hz.h_one]) (by wram_simp [hz.h_zero])
        (by wram_simp [hm₁, hE (I.net.act k)]) (by wram_simp [hl₁])) framed with v₂ m₂ hm₂
      refine ⟨fun a ha => ?_, _, fun v => ?_, .inr ⟨k, hk, hs, rfl⟩⟩
      · have hne : a ≠ aDist I.n I.m + I.net.act k := by
          simp only [aSeen] at ha; omega
        have h : m₂ a = z.mem a := by
          rw [hm₂, hm₁, Function.update_of_ne hne]
        wram_simp [h]
      · by_cases hvx : v = I.net.act k
        · subst hvx
          have h := congrFun hm₂ (aDist I.n I.m + I.net.act k)
          rw [Function.update_self] at h
          rw [Function.update_self]
          wram_simp [h]
          rfl
        · have hne : aDist I.n I.m + v.val ≠ aDist I.n I.m + (I.net.act k).val := by
            have := Fin.val_ne_of_ne hvx; omega
          rw [Function.update_of_ne hvx]
          have h : m₂ (aDist I.n I.m + v) = encodeDist (E v) := by
            rw [hm₂, hm₁, Function.update_of_ne hne]; wram_simp [hE v]
          wram_simp [h]
  · push Not at hex
    have hl := hN.noLink u hex
    have hA1 : Fits w (aLink I.n I.m + u) := hA.of_le (by omega)
    wram_exec * [lowerCode, hz.h_link, hz.h_zero, hu, hl]
    exact ⟨fun _ _ => by wram_simp, E, fun v => by wram_simp [hE v],
      .inl ⟨rfl, fun j hj => absurd hj (hex j)⟩⟩

/-- The ordinary edges with the nonnegative distances `E` to `x` added. -/
@[expose] def saveReq (O : Fin n → Fin n → WithTop ℤ) (E : Fin n → WithTop ℤ) (x u y : Fin n) :
    WithTop ℤ :=
  if y = x ∧ 0 ≤ E u then min (O u y) (E u) else O u y

/-- `saveCode` saves the nonnegative distances as ordinary edges into `x`. -/
theorem exec_saveCode (hA : Fits w (aLink n m + n)) (h2 : Fits w 2)
    (z : Data (27 + 9)) (hz : Regs n m z) {O : Fin n → Fin n → WithTop ℤ} (hO : ReqAt n O z.mem)
    {E : Fin n → WithTop ℤ} (hE : DistAt n m E z.mem) {x : Fin n} (hx : z.regs Reg.x = x) :
    ∃ y, ExecWithin w saveCode z y (30 * n + 4) ∧
      (∀ a, n * n + 3 ≤ a → y.mem a = z.mem a) ∧ ReqAt n (saveReq O E x) y.mem := by
  wram_exec * [saveCode]
  wram_loop_count (fun k y => (∀ a, n * n + 3 ≤ a → y.mem a = z.mem a) ∧
      ReqAt n (fun u y => if u.val < k then saveReq O E x u y else O u y) y.mem) limit n cost 28
  · intro k hk v m' hi ⟨hmem, hI⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin n, u.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hlt : u.val < n := u.isLt
    have hlt' : x.val < n := x.isLt
    have hux := List.mul_add_lt_sq u.isLt x.isLt
    obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := fits_row hA u x
    have hEu : m' (aDist n m + u) = encodeDist (E u) := by
      rw [← hE u]; exact hmem _ (by simp only [aDist]; omega)
    have hOu := hI u x
    simp only [lt_irrefl, ite_false] at hOu
    have other : ∀ v : Fin n, v ≠ u → (v.val < u.val + 1 ↔ v.val < u.val) := fun v hv => by
      have := Fin.val_ne_of_ne hv; omega
    rcases Nat.mod_two_eq_zero_or_one (encodeDist (E u)) with ho | ho
    · obtain ⟨e, he0, hee⟩ := nonneg_iff.mp ho
      rw [hee, encodeDist_coe] at ho hEu
      wram_exec * [hz.h_n, hz.h_three, hz.h_zero, hz.h_two, hz.h_dist, hi, hx, hEu, ho]
      wram_call (exec_minCode h2 _ (a := O u x) (c := e) (by wram_simp [hz.h_one])
        (by wram_simp [hz.h_zero]) (by wram_simp [hOu]) (by wram_simp)) framed with v₂ m₂ hm₂
      wram_exec * [hz.h_one, hi]
      refine ⟨by wram_simp [hi], fun a ha => ?_, fun i j => ?_⟩
      · have h : m₂ a = z.mem a := by
          rw [hm₂, Function.update_of_ne (by omega)]; wram_simp [hmem a ha]
        wram_simp [h]
      · by_cases hij : i = u ∧ j = x
        · obtain ⟨rfl, rfl⟩ := hij
          have h := congrFun hm₂ (i * n + j + 3)
          rw [Function.update_self] at h
          have hs : saveReq O E j i j = min (O i j) (e : WithTop ℤ) := by
            have : (0 : WithTop ℤ) ≤ E i := by rw [hee]; exact_mod_cast he0
            rw [saveReq, ite_eq_left ⟨rfl, this⟩, hee]
          wram_simp [h, hs]
          simp
        · have hne : i.val * n + j.val + 3 ≠ u.val * n + x.val + 3 := fun h =>
            hij (List.fin_mul_add_inj.mp (by omega))
          have h := hI i j
          have h' : m₂ (i * n + j + 3) = m' (i * n + j + 3) := by
            rw [hm₂, Function.update_of_ne hne]
          rw [← h'] at h
          by_cases hiu : i = u
          · subst hiu
            have hjx : j ≠ x := fun h => hij ⟨rfl, h⟩
            wram_simp [h, saveReq, hjx]
            simp
          · simp only [other i hiu]
            wram_simp [h]
    · wram_exec * [hz.h_n, hz.h_three, hz.h_zero, hz.h_one, hz.h_two, hz.h_dist, hi, hx, hEu, ho]
      refine ⟨by wram_simp, fun a ha => by wram_simp [hmem a ha], fun i j => ?_⟩
      have h := hI i j
      by_cases hiu : i = u
      · subst hiu
        have hs : saveReq O E x i j = O i j := by
          unfold saveReq
          split_ifs with h0
          · cases hoe : E i with
            | top => simp
            | coe e =>
              rw [hoe] at h0
              have := nonneg_iff.mpr ⟨e, by exact_mod_cast h0.2, hoe⟩
              omega
          · rfl
        simp only [lt_irrefl, ite_false] at h
        wram_simp [h, hs]
        simp
      · simp only [other i hiu]
        wram_simp [h]
  · intro v m' hi ⟨hmem, hI⟩
    exact ⟨by omega, hmem, fun i j => by simpa using hI i j⟩

/-- The first distances of a search to `x`. -/
@[expose] def startDist (N : STNU (Fin n) (Fin m) ℤ) (O : Fin n → Fin n → WithTop ℤ) (x : Fin n) :
    Option (Fin m) → Fin n → WithTop ℤ
  | none, u => if O u x < 0 then O u x else ⊤
  | some k, u => if u = N.tgt k then ((-N.upper k : ℤ) : WithTop ℤ) else ⊤

theorem encode_neg_upper {z : ℤ} (hz : 0 < z) : encode (-z) = encode z + 1 := by
  unfold encode; split_ifs <;> omega

/-- `NetAt` depends only on the addresses of the links and of their table. -/
theorem NetAt.congr {I : Instance} {m₁ m₂ : ℕ → ℕ} (h : NetAt I m₁)
    (he : ∀ a, I.n * I.n + 3 ≤ a → a < aDist I.n I.m ∨ aLink I.n I.m ≤ a → m₂ a = m₁ a) :
    NetAt I m₂ where
  act k := by rw [he _ (by omega) (.inl (by simp only [aDist]; omega))]; exact h.act k
  tgt k := by rw [he _ (by omega) (.inl (by simp only [aDist]; omega))]; exact h.tgt k
  lower k := by rw [he _ (by omega) (.inl (by simp only [aDist]; omega))]; exact h.lower k
  upper k := by rw [he _ (by omega) (.inl (by simp only [aDist]; omega))]; exact h.upper k
  link k := by
    rw [he _ (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
      (.inr (by omega))]; exact h.link k
  noLink v hv := by
    rw [he _ (by simp only [aLink, aStack, aNext, aStat, aSeen, aDist]; omega)
      (.inr (by omega))]; exact h.noLink v hv

/-- The distances and marks after one round of the loop in `seedCode`. -/
private theorem seed_update {m₀ mem : ℕ → ℕ} {E : Fin n → WithTop ℤ} {u : Fin n}
    (hmem : ∀ a, a < aDist n m ∨ aStat n m ≤ a → mem a = m₀ a)
    (hI : ∀ v : Fin n, v.val < u.val →
      mem (aSeen n m + v) = 0 ∧ mem (aDist n m + v) = encodeDist (E v)) {mem' : ℕ → ℕ}
    (hy : mem' = Function.update (Function.update mem (aSeen n m + u) 0) (aDist n m + u)
      (encodeDist (E u))) :
    (∀ a, a < aDist n m ∨ aStat n m ≤ a → mem' a = m₀ a) ∧
      ∀ v : Fin n, v.val < u.val + 1 →
        mem' (aSeen n m + v) = 0 ∧ mem' (aDist n m + v) = encodeDist (E v) := by
  have hlt := u.isLt
  subst hy
  refine ⟨fun a ha => ?_, fun v hv => ?_⟩
  · rw [Function.update_of_ne (by simp only [aStat, aSeen] at ha; omega),
      Function.update_of_ne (by simp only [aStat, aSeen] at ha ⊢; omega), hmem a ha]
  · have hvn := v.isLt
    by_cases hvu : v = u
    · subst hvu
      rw [Function.update_of_ne (by simp only [aSeen]; omega), Function.update_self,
        Function.update_self]
      exact ⟨rfl, rfl⟩
    · have hvu' := Fin.val_ne_of_ne hvu
      rw [Function.update_of_ne (by simp only [aSeen]; omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by simp only [aSeen]; omega)]
      exact hI v (by omega)

/-- `seedUpperCode` adds the length of the upper-case edge of the start to the distances. -/
private theorem exec_seedUpperCode (I : Instance) (hA : Fits w (aLink I.n I.m + I.n))
    (hB : Fits w (B + 1)) (z : Data (27 + 9)) (hz : Regs I.n I.m z) (hN : NetAt I z.mem)
    (hUB : ∀ k, encode (I.net.upper k) ≤ B) {O : Fin I.n → Fin I.n → WithTop ℤ} {x : Fin I.n}
    {s : Option (Fin I.m)} (hp : z.regs Reg.p = startWord s)
    (hD : DistAt I.n I.m (fun v => if s = none ∧ O v x < 0 then O v x else ⊤) z.mem)
    (hS : SeenAt I.n I.m (fun _ => false) z.mem) :
    ∃ y, ExecWithin w seedUpperCode z y 9 ∧
      (∀ a, a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → y.mem a = z.mem a) ∧
      DistAt I.n I.m (startDist I.net O x s) y.mem ∧ SeenAt I.n I.m (fun _ => false) y.mem := by
  obtain hs | ⟨k, hs⟩ : s = none ∨ ∃ k, s = some k := by cases s <;> simp
  · have hpm : z.regs Reg.p = I.m := by rw [hp, hs]; rfl
    wram_exec * [seedUpperCode, hz.h_m, hpm]
    refine ⟨fun a ha => by wram_simp, fun v => ?_, fun v => ?_⟩
    · have := hD v
      wram_simp [this, hs, startDist]
    · have := hS v
      wram_simp [this]
  · have hkm : k.val < I.m := k.isLt
    have hpk : z.regs Reg.p = k := by rw [hp, hs]; rfl
    have hpm : ¬ k.val = I.m := hkm.ne
    have htn : (I.net.tgt k).val < I.n := (I.net.tgt k).isLt
    have hr1 : z.mem (I.n * I.n + 3 + I.m + I.m + I.m + k) = encode (I.net.upper k) := by
      exact hN.upper k
    have hr2 : z.mem (I.n * I.n + 3 + I.m + k) = I.net.tgt k := by
      exact hN.tgt k
    have hA0 : Fits w (aDist I.n I.m + I.net.tgt k) :=
      hA.of_le (by simp only [aLink, aStack, aNext, aStat, aSeen]; omega)
    have hA1 : Fits w (I.n * I.n + 3 + I.m + I.m + I.m + k) :=
      hA0.of_le (by simp only [aDist]; omega)
    have hA2 : Fits w (I.n * I.n + 3 + I.m + k) := hA1.of_le (by omega)
    have hU : Fits w (encode (I.net.upper k) + 1) := hB.of_le (by have := hUB k; omega)
    have hneg := encode_neg_upper (I.wellFormed.upper_pos k)
    wram_exec * [seedUpperCode, hz.h_m, hz.h_one, hz.h_upp, hz.h_tgt, hz.h_dist, hpk, hpm, hr1, hr2]
    refine ⟨fun a ha => ?_, fun v => ?_, fun v => ?_⟩
    · have hne : a ≠ aDist I.n I.m + I.net.tgt k := by
        simp only [aStat, aSeen] at ha; omega
      wram_simp [hne]
    · by_cases hv : v = I.net.tgt k
      · subst hv
        rw [hs]
        simp only [startDist, ite_true, encodeDist_coe, hneg]
        wram_simp
      · have hne : aDist I.n I.m + v.val ≠ aDist I.n I.m + (I.net.tgt k).val := by
          have := Fin.val_ne_of_ne hv; omega
        have := hD v
        rw [hs]
        simp only [startDist, hv, ite_false]
        wram_simp [hne, this, hs]
        simp
    · have hne : aSeen I.n I.m + v.val ≠ aDist I.n I.m + (I.net.tgt k).val := by
        simp only [aSeen]; omega
      have := hS v
      wram_simp [this, hne]

/-- `seedCode` writes the first distances and clears the marks. -/
theorem exec_seedCode (I : Instance) (hA : Fits w (aLink I.n I.m + I.n))
    (hB : Fits w (B + 1)) (z : Data (27 + 9)) (hz : Regs I.n I.m z) (hN : NetAt I z.mem)
    (hUB : ∀ k, encode (I.net.upper k) ≤ B)
    {O : Fin I.n → Fin I.n → WithTop ℤ} (hO : ReqAt I.n O z.mem) {x : Fin I.n}
    (hx : z.regs Reg.x = x) {s : Option (Fin I.m)} (hp : z.regs Reg.p = startWord s) :
    ∃ y, ExecWithin w seedCode z y (24 * I.n + 14) ∧
      (∀ a, a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → y.mem a = z.mem a) ∧
      DistAt I.n I.m (startDist I.net O x s) y.mem ∧ SeenAt I.n I.m (fun _ => false) y.mem := by
  wram_exec * [seedCode]
  wram_loop_count (fun k y => (∀ a, a < aDist I.n I.m ∨ aStat I.n I.m ≤ a → y.mem a = z.mem a) ∧
      ∀ v : Fin I.n, v.val < k → y.mem (aSeen I.n I.m + v) = 0 ∧ y.mem (aDist I.n I.m + v) =
        encodeDist (if s = none ∧ O v x < 0 then O v x else ⊤)) limit I.n cost 22
  · intro k hk v m' hi ⟨hmem, hI⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin I.n, u.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hlt : u.val < I.n := u.isLt
    have hlt' : x.val < I.n := x.isLt
    have hux := List.mul_add_lt_sq u.isLt x.isLt
    have hS0 : Fits w (aSeen I.n I.m + u) := hA.of_le (by
      simp only [aLink, aStack, aNext, aStat]
      omega)
    obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := fits_row hA u x
    have hOu : m' (u * I.n + x + 3) = encodeDist (O u x) := by
      rw [← hO u x]
      exact hmem _ (.inl (by
        simp only [aDist]
        omega))
    obtain ⟨k, hs⟩ | hs : (∃ k, s = some k) ∨ s = none := by cases s <;> simp
    · have hpm : ¬ z.regs Reg.p = I.m := by
        rw [hp, hs]
        exact k.isLt.ne
      wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_m, hi, hpm]
      refine ⟨by wram_simp,
          seed_update (E := fun v => if s = none ∧ O v x < 0 then O v x else ⊤) hmem hI ?_⟩
      wram_simp [hs]
      rfl
    · have hpm : z.regs Reg.p = I.m := by
        rw [hp, hs]
        rfl
      rcases Nat.mod_two_eq_zero_or_one (encodeDist (O u x)) with ho | ho
      · have hn : ¬ O u x < 0 := fun h => by
          have := (encodeDist_neg_iff.mp h).1
          omega
        wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hz.h_three, hz.h_n,
          hz.h_m, hi, hx, hpm, hOu, ho]
        refine ⟨by wram_simp,
          seed_update (E := fun v => if s = none ∧ O v x < 0 then O v x else ⊤) hmem hI ?_⟩
        wram_simp [hs, hn]
        rfl
      · have hn : encodeDist (if O u x < 0 then O u x else ⊤) = encodeDist (O u x) := by
          split_ifs with h
          · rfl
          · by_contra h1
            rw [encodeDist_top] at h1
            exact h (encodeDist_neg_iff.mpr ⟨ho, by omega⟩)
        wram_exec * [hz.h_seen, hz.h_dist, hz.h_zero, hz.h_one, hz.h_two, hz.h_three, hz.h_n,
          hz.h_m, hi, hx, hpm, hOu, ho]
        refine ⟨by wram_simp,
          seed_update (E := fun v => if s = none ∧ O v x < 0 then O v x else ⊤) hmem hI ?_⟩
        wram_simp [hs, hn]
  · intro v m' hi ⟨hmem, hI⟩
    wram_call (exec_seedUpperCode I hA hB _ (by struct_frame hz) (O := O) (x := x) (s := s)
      (hN.congr fun a _ ha => by
        wram_simp [hmem a (ha.imp id fun h => by
          simp only [aLink, aStack, aNext] at h
          omega)])
      hUB (by wram_simp [hp]) (fun v => by wram_simp [(hI v v.isLt).2])
      (fun v => by
        wram_simp [(hI v v.isLt).1]
        rfl)) with y ⟨h₁, h₂, h₃⟩
    refine ⟨by omega, fun a ha => ?_, h₂, h₃⟩
    have := h₁ a ha
    wram_simp at this
    rw [this, hmem a ha]

end Cslib.Algorithms.WordRAM.TemporalNetworks
