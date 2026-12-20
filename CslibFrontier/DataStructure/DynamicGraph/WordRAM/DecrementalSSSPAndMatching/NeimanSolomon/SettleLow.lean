/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.NeimanSolomon.FreeToggleAndEpoch
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Neiman–Solomon Dynamic Matching: Markov Degree Bound and Low-Degree Vertex Settling

This module proves the Markov/pigeonhole low-degree mate lemma (`nsMarkov_low_deg`), matching
update invariants (`nsUnmatch_mateInv`, `nsSwap_mateInv`, `nsAugment_mateInv`), and full Word-RAM
execution correctness for `nsSettleLowCode` (`nsSettleLowCode_exec`), which settles a low-degree
pending vertex in `O(deg(u) + degB)` instructions by matching directly with a free neighbor,
matching a pending neighbor, executing a length-3 augmenting path, or marking the vertex free.

## Main results

* `Cslib.DataStructure.DynamicGraph.nsMarkov_low_deg`: any high-degree vertex (`deg(u) > 2 * delta`)
  whose neighbors are all matched has a neighbor `a` within its first `2 * delta + 1` adjacency
  entries whose mate `b` satisfies `deg(b) < delta`.
* `Cslib.DataStructure.DynamicGraph.nsUnmatch_mateInv`, `nsSwap_mateInv`: matching-array invariant
  preservation under unmatching and surrogate swaps.
* `Cslib.DataStructure.DynamicGraph.nsSettleLow_posFree_exec`, `nsSettleLowCode_exec`: settling
  a pending vertex while maintaining `NSActiveInv` and `NSFrame`.

## Implementation notes

* The adjacency scan inside `nsSettleLowCode` is verified via `NSSettleLowScanInv`, separating the
  three loop outcomes (match pending neighbor, length-3 augmentation, advance scan cursor) into
  dedicated step lemmas (`nsSettleLowBody_matchPend_step`, `nsSettleLowBody_augment_step`,
  `nsSettleLowBody_advance_step`).
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ### Markov Low-Degree Mate Lemma and Matching Transitions -/

/-- Local `simp` equation peeling a single `base + a.val` memory update queried at `base + b.val`
without invoking `omega` on surrounding Word-RAM state. -/
@[local simp]
private theorem update_add_finVal {n : ℕ} {f : ℕ → ℕ} {base : ℕ}
    {a b : Fin n} {v : ℕ} :
    Function.update f (base + a.val) v (base + b.val) = if b = a then v else f (base + b.val) := by
  simp [Function.update_apply, Fin.val_inj]

/-- Markov/pigeonhole lemma on vertex degrees: if `mCur ≤ 2 * mEpoch`, `delta = √(2 * mEpoch) + 1`,
`deg(u) > 2 * delta`, and every neighbor `a` of `u` is matched (`mate a = some b`), then within the
first `2 * delta + 1` entries of `adjLists u` there is a neighbor `a` with `deg(mate a) < delta`. -/
theorem nsMarkov_low_deg {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {mate : Fin n → Option (Fin n)} {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (hM : NSMateInv n mCap base handles mate x)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hDeg : ∀ v, nsDegOf n base x v = (adjLists v).length)
    (hdel : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle : x.regs nsMCur ≤ 2 * x.regs nsMEpoch)
    {u : Fin n} (hhigh : 2 * x.regs nsDelta < nsDegOf n base x u)
    (hall_m : ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
    w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome) :
    ∃ h ∈ (adjLists u).take (2 * x.regs nsDelta + 1),
    ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧ w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
    mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta := by
  let k := 2 * x.regs nsDelta + 1
  let L := (adjLists u).take k
  have hLlen : L.length = k := List.length_take_of_le (by
    rw [← hDeg u]
    omega)
  have hLnd : L.Nodup := (hDll.ind u).nodup.take
  let tgt (h : Fin (2 * mCap)) : Fin n :=
    match handles ⟨h.val / 2, by omega⟩ with
    | none => u
    | some e => if h.val % 2 = 0 then e.hi else e.lo
  let bOf (h : Fin (2 * mCap)) : Fin n := (mate (tgt h)).getD u
  have hmate_of {h} (hm : h ∈ L) : ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧
      w = (if h.val % 2 = 0 then e.hi else e.lo) ∧ mate w = some b ∧ bOf h = b := by
    have hm' := List.mem_of_mem_take hm
    obtain ⟨e, w, hopt, hw, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ((hDll.mem_iff u h).mp hm')
    obtain ⟨b, hmw⟩ := Option.isSome_iff_exists.mp (hall_m h hm' e w hopt hw)
    exact ⟨e, w, b, hopt, hw, hmw, by simp [bOf, tgt, hopt, ← hw, hmw]⟩
  -- Distinct half-edges in `L` yield distinct neighbors and hence distinct mates.
  have hb_inj : ∀ h₁ ∈ L, ∀ h₂ ∈ L, bOf h₁ = bOf h₂ → h₁ = h₂ := by
    intro h₁ hm₁ h₂ hm₂ heq
    obtain ⟨e₁, w₁, b₁, hopt1, hw1, hmw1, hb1⟩ := hmate_of hm₁
    obtain ⟨e₂, w₂, b₂, hopt2, hw2, hmw2, hb2⟩ := hmate_of hm₂
    rw [hb1, hb2] at heq
    subst heq
    have hw_eq : w₁ = w₂ := Option.some.inj
      ((hM.mate_symm w₁ b₁ hmw1).symm.trans (hM.mate_symm w₂ b₁ hmw2))
    exact nsAdjHalfEdge_tgt_inj hG hDll (List.mem_of_mem_take hm₁) (List.mem_of_mem_take hm₂)
      (by simp [hopt1, hopt2, ← hw1, ← hw2, hw_eq])
  by_contra hno
  push Not at hno
  let B : Finset (Fin n) := L.toFinset.image bOf
  have hBcard : B.card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h =>
      hb_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h),
      List.toFinset_card_of_nodup hLnd, hLlen]
  have hBdeg : ∀ b ∈ B, x.regs nsDelta ≤ nsDegOf n base x b := by
    intro b hb
    obtain ⟨h, hm, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e, w, b₀, hopt, hw, hmw, hb0⟩ := hmate_of (List.mem_toFinset.mp hm)
    rw [hb0]
    exact hno h (List.mem_toFinset.mp hm) e w b₀ hopt hw hmw
  have hsum_ge : k * x.regs nsDelta ≤ ∑ v : Fin n, nsDegOf n base x v := by
    calc k * x.regs nsDelta
        = ∑ _b ∈ B, x.regs nsDelta := by rw [Finset.sum_const, hBcard, smul_eq_mul]
      _ ≤ ∑ b ∈ B, nsDegOf n base x b := Finset.sum_le_sum hBdeg
      _ ≤ ∑ v : Fin n, nsDegOf n base x v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [nsGraphInv_sum_deg hG] at hsum_ge
  have hsq : 2 * x.regs nsMEpoch < x.regs nsDelta * x.regs nsDelta := by
    rw [hdel]
    exact Nat.lt_succ_sqrt (2 * x.regs nsMEpoch)
  dsimp only [k] at hsum_ge
  nlinarith only [hsum_ge, hsq, hle]

theorem nsUnmatch_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} (hab : mate a = some b)
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt - 1)
    (hma : y.mem (base + a.val) = 0) (hmb : y.mem (base + b.val) = 0)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles (Function.update (Function.update mate a none) b none) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  let m' := Function.update (Function.update mate a none) b none
  have hm'_some {u v} (huv : m' u = some v) : u ≠ a ∧ u ≠ b ∧ mate u = some v := by
    rcases eq_or_ne u b with rfl | hub
    · simp [m'] at huv
    · rcases eq_or_ne u a with rfl | hua
      · simp [m', hub] at huv
      · exact ⟨hua, hub, by simpa [m', hub, hua] using huv⟩
  refine ⟨nsMateOf_update_pair hM.mate_eq hma hmb hmo, ?_, ?_, ?_, ?_⟩
  · have hrestore : Function.update (Function.update m' a (some b)) b (some a) = mate := by
      dsimp only [m']
      rw [Function.update_comm hab_ne.symm, Function.update_idem, Function.update_idem,
        ← hab, Function.update_eq_self, ← hba, Function.update_eq_self]
    have hfilt := hrestore ▸ filter_isSome_update_pair m' (some b) (some a) rfl rfl
    have hna : a ∉ Finset.univ.filter fun u : Fin n => (m' u).isSome := by simp [m', hab_ne]
    have hnb : b ∉ Finset.univ.filter fun u : Fin n => (m' u).isSome := by simp [m']
    have hm0 := hM.matchCnt_eq
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hab_ne.symm, hnb]),
      Finset.card_insert_of_notMem hna] at hm0
    change 2 * y.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (m' u).isSome).card
    rw [hmc, Nat.mul_sub, hm0]
    exact Nat.add_sub_cancel _ 2
  · intro u v huv
    obtain ⟨hua, hub, huv'⟩ := hm'_some huv
    have hvu := hM.mate_symm u v huv'
    have hv1 : v ≠ b := fun e => hua (Option.some.inj ((e ▸ hvu).symm.trans hba))
    have hv2 : v ≠ a := fun e => hub (Option.some.inj ((e ▸ hvu).symm.trans hab))
    update_simp using hvu
  · exact fun u hu => hM.mate_irrefl u (hm'_some hu).2.2
  · exact fun u v hlt huv => hM.mate_mem u v hlt (hm'_some huv).2.2

theorem nsSwap_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {u a b : Fin n} (hua : u ≠ a) (hu : mate u = none) (hab : mate a = some b)
    (he1 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a hua))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt)
    (hmu : y.mem (base + u.val) = a.val + 1) (hma : y.mem (base + a.val) = u.val + 1)
    (hmb : y.mem (base + b.val) = 0)
    (hmo : ∀ v : Fin n, v ≠ u → v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update (Function.update mate u (some a)) a (some u)) b none) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  have hub_ne : u ≠ b := fun e => by simp [e, hba] at hu
  have hmt_pos : 0 < x.regs nsMatchCnt := by
    have hmem : a ∈ Finset.univ.filter fun v : Fin n => (mate v).isSome := by simp [hab]
    have := Finset.card_pos.mpr ⟨a, hmem⟩
    have := hM.matchCnt_eq
    omega
  -- Factor the swap as unmatching `(a, b)` followed by matching `(u, a)`.
  let xm : Data rNS :=
    ((x.write (base + a.val) 0).write (base + b.val) 0).set nsMatchCnt (x.regs nsMatchCnt - 1)
  have hMm := nsUnmatch_mateInv (y := xm) hab hM (by simp [xm])
    (by simp [xm, Data.write_mem, hab_ne])
    (by simp [xm, Data.write_mem])
    (fun v hva hvb => by simp [xm, Data.write_mem, hva, hvb])
  have hM2 := nsMatchPair_mateInv (y := y) hua (by simp [hub_ne, hua, hu]) (by simp [hab_ne]) he1
    hMm
    (by
      simp only [xm, Data.set_regs_self]
      omega)
    hmu hma (fun v hvu hva => by
      by_cases hvb : v = b
      · subst hvb
        simp [xm, Data.write_mem, hmb]
      · simp [xm, Data.write_mem, hva, hvb, hmo v hvu hva hvb])
  rw [Function.update_comm hub_ne.symm, Function.update_comm hab_ne.symm,
    Function.update_comm hua.symm, Function.update_idem] at hM2
  exact hM2

private theorem nsAugment_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {u a b fb : Fin n} (hua : u ≠ a) (hbf : b ≠ fb) (huf : u ≠ fb)
    (hu : mate u = none) (hab : mate a = some b) (hfb : mate fb = none)
    (he1 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a hua))
    (he2 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered b fb hbf))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt + 1)
    (hmu : y.mem (base + u.val) = a.val + 1) (hma : y.mem (base + a.val) = u.val + 1)
    (hmb : y.mem (base + b.val) = fb.val + 1) (hmf : y.mem (base + fb.val) = b.val + 1)
    (hmo : ∀ v : Fin n,
    v ≠ u → v ≠ a → v ≠ b → v ≠ fb → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update (Function.update (Function.update mate
    u (some a)) a (some u)) b (some fb)) fb (some b)) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  have hub_ne : u ≠ b := fun e => by simp [e, hba] at hu
  have haf_ne : a ≠ fb := fun e => by simp [← e, hab] at hfb
  let xm : Data rNS :=
    ((x.write (base + u.val) (a.val + 1)).write (base + a.val) (u.val + 1)).write (base + b.val) 0
  have hMs := nsSwap_mateInv (y := xm) hua hu hab he1 hM rfl
    (by simp [xm, Data.write_mem, hua, hub_ne])
    (by simp [xm, Data.write_mem, hab_ne])
    (by simp [xm, Data.write_mem])
    (fun v hvu hva hvb => by simp [xm, Data.write_mem, hvu, hva, hvb])
  have hM2 := nsMatchPair_mateInv (y := y) hbf
    (by simp) (by simp [hbf.symm, haf_ne.symm, huf.symm, hfb]) he2 hMs
    hmc hmb hmf (fun v hvb hvf => by
      by_cases hva : v = a
      · subst hva
        simp [xm, Data.write_mem, hab_ne, hma]
      · by_cases hvu : v = u
        · subst hvu
          simp [xm, Data.write_mem, hua, hub_ne, hmu]
        · simp [xm, Data.write_mem, hvu, hva, hvb, hmo v hvu hva hvb hvf])
  rw [Function.update_idem] at hM2
  exact hM2

theorem nsActive_no_len3_of_zero_free {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} (h0 : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (_ : Fin n) (fu : Fin n) (_ : Fin n) (hfu : vfree fu = true) (h1 : min fu u < max fu u)
    (hm1 : ∃ eid, handles eid = some ⟨min fu u, max fu u, h1⟩) : False := by
  have hne : fu ≠ u := fun e => by
    subst e
    simp at h1
  refine h0 fu hne hfu ?_
  rw [UndirectedEdge.mkUnordered_eq_minmax hne h1]
  exact hm1

/-- Matching a pair `(a, b)` where at least one endpoint has no `vfree`-neighbor cannot introduce a
length-3 augmenting path among `vfree` vertices. -/
private theorem nsActive_no_len3_update_pair {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {a b : Fin n}
    (hno3 : ∀ c d, mate c = some d → ∀ fu fv, fu ≠ fv → vfree fu = true → vfree fv = true →
      ∀ h1 : min fu c < max fu c, (∃ eid, handles eid = some ⟨min fu c, max fu c, h1⟩) →
      ∀ h2 : min fv d < max fv d, ¬∃ eid, handles eid = some ⟨min fv d, max fv d, h2⟩)
    (h0 : (∀ (f : Fin n) (hne : f ≠ a), vfree f = true →
        ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f a hne)) ∨
      (∀ (f : Fin n) (hne : f ≠ b), vfree f = true →
        ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f b hne)))
    (c d : Fin n)
    (hcd : Function.update (Function.update mate a (some b)) b (some a) c = some d)
    (fu fv : Fin n) (hne : fu ≠ fv) (hfu : vfree fu = true) (hfv : vfree fv = true)
    (h1 : min fu c < max fu c) (hm1 : ∃ eid, handles eid = some ⟨min fu c, max fu c, h1⟩)
    (h2 : min fv d < max fv d) : ¬∃ eid, handles eid = some ⟨min fv d, max fv d, h2⟩ := by
  intro hm2
  by_cases hcb : c = b
  · subst hcb
    simp only [Function.update_self, Option.some.injEq] at hcd
    subst hcd
    rcases h0 with ha0 | hb0
    · exact nsActive_no_len3_of_zero_free ha0 c fv fu hfv h2 hm2
    · exact nsActive_no_len3_of_zero_free hb0 a fu fv hfu h1 hm1
  · by_cases hca : c = a
    · subst hca
      simp only [Function.update_of_ne hcb, Function.update_self, Option.some.injEq] at hcd
      subst hcd
      rcases h0 with ha0 | hb0
      · exact nsActive_no_len3_of_zero_free ha0 b fu fv hfu h1 hm1
      · exact nsActive_no_len3_of_zero_free hb0 c fv fu hfv h2 hm2
    · update_simp at hcd
      exact hno3 c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2

private theorem nsActive_mem_adjLists_of_edge {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS}
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    {u a : Fin n} (hne : u ≠ a) {eid : Fin mCap}
    (heid : handles eid = some (UndirectedEdge.mkUnordered u a hne)) :
    ∃ h ∈ adjLists u, handles ⟨h.val / 2, by omega⟩ = some (UndirectedEdge.mkUnordered u a hne) ∧
    a = (if h.val % 2 = 0 then (UndirectedEdge.mkUnordered u a hne).hi
    else (UndirectedEdge.mkUnordered u a hne).lo) := by
  by_cases hlt : u < a
  · have hdiv : (⟨(2 * eid.val) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by simp)
    exact ⟨⟨2 * eid.val, by omega⟩, (hDll.mem_iff u _).mpr (by
      simp [nsAdjOwner, heid, UndirectedEdge.mkUnordered, hlt]),
      hdiv ▸ heid, by simp [UndirectedEdge.mkUnordered, hlt]⟩
  · have hdiv : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
      change (2 * eid.val + 1) / 2 = eid.val
      omega)
    exact ⟨⟨2 * eid.val + 1, by omega⟩, (hDll.mem_iff u _).mpr (by
      simp [nsAdjOwner, hdiv, heid, UndirectedEdge.mkUnordered, hlt]),
      hdiv ▸ heid, by simp [UndirectedEdge.mkUnordered, hlt]⟩

/-! ### Direct Free-Neighbor Match and Low-Degree Adjacency Scan -/

private theorem NSActiveInv.matchWithFree {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u w₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (hvf_w : vfree w₀ = true) (hby : y.Bounded w)
    (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles (Function.update vfree w₀ false) y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update mate u (some w₀)) w₀ (some u)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update mate u (some w₀)) w₀ (some u))
      (Function.update vfree w₀ false) restP y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_)
    (fun a b hab ha hb =>
      hlen1 a b hab (nsUpdate_false_true ha).left (nsUpdate_false_true hb).left)
    (nsActive_no_len3_update_pair
      (fun c d hcd fu fv hne hfu hfv =>
        hlen3 c d hcd fu fv hne (nsUpdate_false_true hfu).left (nsUpdate_false_true hfv).left)
      (Or.inr fun f hne hf => hlen1 f w₀ hne (nsUpdate_false_true hf).left hvf_w))
  · rcases eq_or_ne v w₀ with rfl | hvw
    · simp
    · rcases eq_or_ne v u with rfl | hvu
      · simp [hvw, hu_vf]
      · simp [hvw, hvu, hvf v]
  · have hpu : p ≠ u := fun e => hun (e ▸ hp)
    have hpw : p ≠ w₀ := fun e => ((hvf w₀).mp hvf_w).right (Finset.mem_insert_of_mem (e ▸ hp))
    simp [hpw, hpu, hpm p (Finset.mem_insert_of_mem hp)]

theorem nsSettleLow_posFree_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hfh_pos : 0 < nsFreeHeadOf n base x u) :
    ∃ y mate' vfree', ExecWithin w nsSettleLowCode x y (28 * degB + 40) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP y ∧
    NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true) := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨hb, hbr, _, _, hG, hM, hvf, _, _, _⟩ := hA
  have hu_lt := u.isLt
  obtain ⟨h₀, w₀, hw_ne, hfh_eq, hto_eq, hvf_w, hedge⟩ := nsFreeHead_pos_spec hG hfh_pos
  have hw_lt := w₀.isLt
  have hh0_lt := h₀.isLt
  have hw_mate : mate w₀ = none := ((hvf w₀).mp hvf_w).left
  suffices hwp : WP w nsSettleLowCode x fun y t =>
      ∃ mate' vfree', t ≤ 28 * degB + 40 ∧ NSActiveInv n mCap w base handles mate' vfree' restP y ∧
        NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true) by
    obtain ⟨y, t, he, mate', vfree', ht, rest⟩ := hwp
    exact ⟨y, mate', vfree', he.mono ht, rest⟩
  refine WP.bounded hb ?_
  wram_exec [nsSettleLowCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_oneP,
    hbr.regs_heToBase, ht0, show x.mem (base + 3 * n + u.val) = h₀.val + 1 from hfh_eq,
    show x.mem (base + 5 * n + 2 * mCap + h₀.val) = w₀.val from hto_eq]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      wram_bounded
      all_goals wram_omega
    subst hz₁
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_rt, h2_m, h2_G⟩ :=
      nsFreeToggle_of_eq false nsT1 (Or.inr rfl) hSpace hVal (u := w₀) hbr hG hvf_w hbz1
        (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt])
        rfl (by wram_simp)
    have hbr2 : NSBaseRegs n mCap base z₂ := nsBaseRegs_of_eq hbr (fun i hi => h2_r i (by omega))
    have hM2 : NSMateInv n mCap base handles mate z₂ :=
      nsMateInv_of_mem (h2_r nsMatchCnt (by decide)) (fun a _ _ => h2_m a (Or.inl (by omega))) hM
    have hedge' : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u w₀ hw_ne.symm) := by
      rw [UndirectedEdge.mkUnordered_symm hw_ne.symm]
      exact hedge
    obtain ⟨y, h3_ex, h3_b, h3_r, _, h3_m, h3_M⟩ :=
      nsMatchPairCode_exec nsT0 nsT1 (Or.inl ⟨rfl, rfl⟩) hSpace hVal h2_b hbr2
        ((h2_rt nsT0 (Or.inl rfl)).trans (by wram_simp [ht0]))
        ((h2_rt nsT1 (Or.inr rfl)).trans (by wram_simp)) hw_ne.symm hu_mate hw_mate hedge' hM2
    have hdeg_w : nsDegOf n base x w₀ ≤ degB := hFreeDeg w₀ hvf_w
    refine WP.of_execWithin h2_ex (WP.of_execWithin h3_ex fun _ => ?_)
    have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : y.regs i = x.regs i :=
      (h3_r i hne (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))).trans (h2_r i hi)
    have hGy : NSGraphInv n mCap base handles (Function.update vfree w₀ false) y :=
      nsGraphInv_of_mem (h3_r nsMCur (by decide) (by decide) (by decide))
        (fun a h1 _ => h3_m a (Or.inr h1)) h2_G
    exact ⟨_, Function.update vfree w₀ false, by omega,
      hA.matchWithFree hun hvf_w h3_b
        (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide))) hGy h3_M,
      NSFrame.of_reg_mem hreg_p
        (fun v => (h3_m _ (Or.inr (by omega))).trans (h2_m _ (Or.inl (by
          have := v.isLt
          omega))))
        (fun a h1 h2 => (h3_m a (Or.inr (by omega))).trans (h2_m a (Or.inr (Or.inl (by omega)))))
        (esModifies_trans (nsMod_free h2_m) (fun a ha => h3_m a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega))),
      fun f hf => (nsUpdate_false_true hf).left⟩

private structure NSSettleLowScanInv (n mCap w base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (mate : Fin n → Option (Fin n))
    (adjLists : Fin n → List (Fin (2 * mCap))) (u : Fin n) (x : Data rNS)
    (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  mem : z.mem = x.mem
  regs : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i
  t0 : z.regs nsT0 = u.val
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT1) rem
  done : ∀ h ∈ adjLists u, h ∉ rem → ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
    a = (if h.val % 2 = 0 then e.hi else e.lo) →
    ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0

private theorem NSActiveInv.matchPending {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_vf : vfree a₀ = false)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update mate u (some a₀)) a₀ (some u)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update mate u (some a₀)) a₀ (some u))
      vfree (restP.erase a₀) y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_) hlen1
    (nsActive_no_len3_update_pair hlen3 (Or.inl hu_no_free))
  · rcases eq_or_ne v a₀ with rfl | hv1
    · simp [ha0_vf]
    · rcases eq_or_ne v u with rfl | hv2
      · simp [hv1, hu_vf]
      · simp [hv1, hv2, hvf v]
  · have hp1 : p ≠ a₀ := (Finset.mem_erase.mp hp).left
    have hp2 : p ≠ u := fun e => hun (e ▸ (Finset.mem_erase.mp hp).right)
    simp [hp1, hp2, hpm p (Finset.mem_insert_of_mem (Finset.mem_erase.mp hp).right)]

theorem NSMateInv.mem_ne_zero_of_some {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x : Data rNS} {u w : Fin n} (hM : NSMateInv n mCap base handles mate x)
    (hm : mate u = some w) : x.mem (base + u.val) ≠ 0 := by
  have h := hM.mate_eq u
  rw [hm] at h
  change x.mem (base + u.val) = w.val + 1 at h
  omega

private theorem nsSetT1Zero_exec {n mCap w base : ℕ} {x z₂ : Data rNS}
    (hb2 : z₂.Bounded w) (hbr2 : NSBaseRegs n mCap base z₂)
    (hr2 : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → z₂.regs i = x.regs i) :
    ExecWithin w (ram_exact[ nsT1 ← nsZeroP ] : Code .exact rNS) z₂ (z₂.set nsT1 0) 1 ∧
      (z₂.set nsT1 0).Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → (z₂.set nsT1 0).regs i = x.regs i) :=
  ⟨⟨1, le_rfl, Exec.op (by simp [Op.eval_copy, hbr2.regs_zeroP])⟩,
   ⟨fun i => by
     by_cases h : i = nsT1
     · subst h
       simp [Data.set_regs_self]
     · simpa [Data.set_regs_of_ne h] using hb2.left i, hb2.right⟩,
   fun i hi hne => (Data.set_regs_of_ne (nsReg_ne hi (by decide)) _).trans (hr2 i hi hne)⟩

theorem nsScratch3_props {w : ℕ} {x z : Data rNS} {r₁ r₂ r₃ : Fin rNS} {v₁ v₂ v₃ : ℕ}
    (hb : x.Bounded w) (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (hz : z = ((x.set r₁ v₁).set r₂ v₂).set r₃ v₃)
    (hr₁ : 27 < r₁.val := by decide) (hr₂ : 27 < r₂.val := by decide)
    (hr₃ : 27 < r₃.val := by decide) :
    z.Bounded w ∧ z.mem = x.mem ∧ ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i := by
  subst hz
  refine ⟨?_, rfl, fun i hi => by
    rw [Data.set_regs_of_ne (nsReg_ne hi hr₃), Data.set_regs_of_ne (nsReg_ne hi hr₂),
      Data.set_regs_of_ne (nsReg_ne hi hr₁)]⟩
  wram_bounded

theorem nsScratch5_props {w : ℕ} {x z : Data rNS}
    {r₁ r₂ r₃ r₄ r₅ : Fin rNS} {v₁ v₂ v₃ v₄ v₅ : ℕ}
    (hb : x.Bounded w) (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (hv₄ : Fits w v₄) (hv₅ : Fits w v₅)
    (hz : z = ((((x.set r₁ v₁).set r₂ v₂).set r₃ v₃).set r₄ v₄).set r₅ v₅)
    (hr₁ : 32 < r₁.val := by decide) (hr₂ : 32 < r₂.val := by decide)
    (hr₃ : 32 < r₃.val := by decide) (hr₄ : 32 < r₄.val := by decide)
    (hr₅ : 32 < r₅.val := by decide) :
    z.Bounded w ∧ z.mem = x.mem ∧ ∀ i : Fin rNS, i.val ≤ 32 → z.regs i = x.regs i := by
  subst hz
  refine ⟨?_, rfl, fun i hi => by
    rw [Data.set_regs_of_ne (nsReg_ne hi hr₅), Data.set_regs_of_ne (nsReg_ne hi hr₄),
      Data.set_regs_of_ne (nsReg_ne hi hr₃), Data.set_regs_of_ne (nsReg_ne hi hr₂),
      Data.set_regs_of_ne (nsReg_ne hi hr₁)]⟩
  wram_bounded

private theorem nsSettleLowBody_matchPend_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = none)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ y, ExecWithin w nsSettleLowBody z y 15 ∧ y.regs nsT1 = 0 ∧ y.regs nsT0 = u.val ∧
      NSBaseRegs n mCap base y ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update mate u (some a₀)) a₀ (some u))
        vfree (restP.erase a₀) y ∧ NSFrame n mCap base x y := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have hh0_lt := h₀.isLt
  have ha0_lt := a₀.isLt
  have hma0_m : z.mem (base + a₀.val) = 0 := by
    simpa [nsMateOf, hma0, hS.mem] using hM.mate_eq a₀
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, ht1_eq, show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from
      (congrFun hS.mem _).trans hto0, hma0_m]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      have := hS.bnd
      wram_bounded
      all_goals wram_omega
    have hreg1 (i : Fin rNS) (hi : i.val ≤ 27) : z₁.regs i = x.regs i := by
      subst hz₁
      simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      exact hS.regs i hi
    have hm1_x : z₁.mem = x.mem := by
      simp only [hz₁, Data.set_mem, hS.mem]
    have hbr1 : NSBaseRegs n mCap base z₁ := nsBaseRegs_of_eq hbr (fun i hi => hreg1 i (by omega))
    have hM1 : NSMateInv n mCap base handles mate z₁ :=
      nsMateInv_of_mem (hreg1 nsMatchCnt (by decide)) (fun a _ _ => congrFun hm1_x a) hM
    have ht0_1 : z₁.regs nsT0 = u.val := hz₁.symm ▸ by wram_simp [hS.t0]
    obtain ⟨z₂, h2_ex, hb2, h2_r, _, h2_m, h2_M⟩ :=
      nsMatchPairCode_exec nsT0 nsT2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hSpace hVal hbz1 hbr1
        ht0_1 (hz₁.symm ▸ by wram_simp) ha0_ne.symm hu_mate hma0 hedge_ua hM1
    have hbr2 : NSBaseRegs n mCap base z₂ :=
      nsBaseRegs_of_eq hbr1 (fun i hi =>
        h2_r i (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide)))
    obtain ⟨h0_ex, hby, hreg_p⟩ := nsSetT1Zero_exec hb2 hbr2 fun i hi hne =>
      (h2_r i hne (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))).trans (hreg1 i hi)
    refine WP.of_execWithin h2_ex (WP.of_execWithin h0_ex fun _ => ?_)
    have hbr_y : NSBaseRegs n mCap base (z₂.set nsT1 0) :=
      nsBaseRegs_of_eq hbr (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide)))
    have hm2_x (a : ℕ) (ha : base + n ≤ a) : z₂.mem a = x.mem a :=
      (h2_m a (Or.inr ha)).trans (congrFun hm1_x a)
    have hGy : NSGraphInv n mCap base handles vfree (z₂.set nsT1 0) :=
      nsGraphInv_of_mem (hreg_p nsMCur (by decide) (by decide)) (fun a h1 _ => hm2_x a h1) hG
    have hMy := nsMateInv_of_mem (x := z₂) (y := z₂.set nsT1 0) (by wram_simp)
      (fun _ _ _ => rfl) h2_M
    exact ⟨by omega, by wram_simp,
      (Data.set_regs_of_ne (by decide) _).trans
        ((h2_r nsT0 (by decide) (by decide) (by decide)).trans ht0_1),
      hbr_y,
      hA.matchPending hun ha0_vf hu_no_free hby
        (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide))) hGy hMy,
      NSFrame.of_reg_mem hreg_p (fun v => hm2_x _ (by omega)) (fun a h1 _ => hm2_x a (by omega))
        (fun a ha => (h2_m a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega)).trans (congrFun hm1_x a))⟩

private theorem NSActiveInv.augmentLen3 {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ b₀ fb : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = some b₀)
    (hvf_fb : vfree fb = true)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles (Function.update vfree fb false) y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update (Function.update (Function.update mate
        u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update (Function.update (Function.update mate
        u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀))
      (Function.update vfree fb false) restP y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  have hba0 := hM.mate_symm a₀ b₀ hma0
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_)
    (fun c d hcd hc hd =>
      hlen1 c d hcd (nsUpdate_false_true hc).left (nsUpdate_false_true hd).left)
    (nsActive_no_len3_update_pair
      (nsActive_no_len3_update_pair
        (fun c d hcd fu fv hne hfu hfv =>
          hlen3 c d hcd fu fv hne (nsUpdate_false_true hfu).left (nsUpdate_false_true hfv).left)
        (Or.inl fun f hne hf => hu_no_free f hne (nsUpdate_false_true hf).left))
      (Or.inr fun f hne hf => hlen1 f fb hne (nsUpdate_false_true hf).left hvf_fb))
  · rcases eq_or_ne v fb with rfl | h1
    · simp
    · rcases eq_or_ne v b₀ with rfl | h2
      · simpa [h1, hba0] using hvf v
      · rcases eq_or_ne v a₀ with rfl | h3
        · simp [h1, h2, ha0_vf]
        · rcases eq_or_ne v u with rfl | h4
          · simp [h1, h2, h3, hu_vf]
          · simp [h1, h2, h3, h4, hvf v]
  · have hpm0 : mate p = none := hpm p (Finset.mem_insert_of_mem hp)
    have hpu : p ≠ u := fun e => hun (e ▸ hp)
    have hpa : p ≠ a₀ := fun e => by simp [e, hma0] at hpm0
    have hpb : p ≠ b₀ := fun e => by simp [e, hba0] at hpm0
    have hpf : p ≠ fb := fun e => ((hvf fb).mp hvf_fb).right (Finset.mem_insert_of_mem (e ▸ hp))
    simp [hpf, hpb, hpa, hpu, hpm0]

private theorem nsSettleLowBody_augment_step {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ fb : Fin n} {h₀ hf : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = some b₀)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hfb_ne : fb ≠ b₀) (hfh_b : nsFreeHeadOf n base x b₀ = hf.val + 1)
    (hto_fb : nsHeToOf n mCap base x hf = fb.val) (hvf_fb : vfree fb = true)
    (hedge_bf : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered fb b₀ hfb_ne))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ y, ExecWithin w nsSettleLowBody z y (27 * degB + 46) ∧ y.regs nsT1 = 0 ∧
      y.regs nsT0 = u.val ∧ NSBaseRegs n mCap base y ∧
      NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update (Function.update mate
          u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀))
        (Function.update vfree fb false) restP y ∧ NSFrame n mCap base x y := by
  obtain ⟨hu_mate, hu_vf⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, hvf, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have ⟨hh0_lt, ha0_lt, hb0_lt, hfb_lt, hhf_lt, hu_lt⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨h₀.isLt, a₀.isLt, b₀.isLt, fb.isLt, hf.isLt, u.isLt⟩
  have hfb_mate : mate fb = none := ((hvf fb).mp hvf_fb).left
  have huf_ne : u ≠ fb := fun e => by simp [← e, hu_vf] at hvf_fb
  have hmt_le : x.regs nsMatchCnt ≤ n := by
    have := hM.matchCnt_eq
    have : (Finset.univ.filter fun v : Fin n => (mate v).isSome).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    simpa [nsMateOf, hma0, hS.mem] using hM.mate_eq a₀
  have hz_mt : z.regs nsMatchCnt = x.regs nsMatchCnt := hS.regs nsMatchCnt (by decide)
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, hbrz.regs_freeHeadBase, ht1_eq, hS.t0,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m,
    show z.mem (base + 3 * n + b₀.val) = hf.val + 1 from (congrFun hS.mem _).trans hfh_b,
    show z.mem (base + 5 * n + 2 * mCap + hf.val) = fb.val from (congrFun hS.mem _).trans hto_fb]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      have := hS.bnd
      wram_bounded
      all_goals wram_omega
    have hreg1 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : z₁.regs i = x.regs i := by
      subst hz₁
      simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
        nsSet_regs_of_gt]
      exact hS.regs i hi
    have hbr1 : NSBaseRegs n mCap base z₁ :=
      nsBaseRegs_of_eq hbr (fun i hi => hreg1 i (by omega) (nsReg_ne hi (by decide)))
    have hz₁_m : z₁.mem = Function.update (Function.update (Function.update (Function.update
        x.mem (base + u.val) (a₀.val + 1)) (base + a₀.val) (u.val + 1))
        (base + b₀.val) (fb.val + 1)) (base + fb.val) (b₀.val + 1) := by
      simp only [hz₁, Data.set_mem, Data.write_mem, hS.mem]
    have hmt_1 : z₁.regs nsMatchCnt = x.regs nsMatchCnt + 1 := by
      simp only [hz₁, Data.set_regs_self, hz_mt]
    have ht0_1 : z₁.regs nsT0 = u.val := hz₁.symm ▸ by wram_simp [hS.t0]
    have ht1_1 : z₁.regs nsT1 = fb.val := hz₁.symm ▸ by wram_simp
    clear hz₁
    have hm1_out (a : ℕ) (ha : a < base ∨ base + n ≤ a) : z₁.mem a = x.mem a := by
      rcases ha with h1 | h2 <;> update_simp [hz₁_m]
    have hG1 : NSGraphInv n mCap base handles vfree z₁ :=
      nsGraphInv_of_mem (hreg1 nsMCur (by decide) (by decide))
        (fun a h1 _ => hm1_out a (Or.inr h1)) hG
    have hba0 := hM.mate_symm a₀ b₀ hma0
    have hab_ne : a₀ ≠ b₀ := fun e => hM.mate_irrefl a₀ (e ▸ hma0)
    have hub_ne : u ≠ b₀ := fun e => by simp [e, hba0] at hu_mate
    have haf_ne : a₀ ≠ fb := fun e => by simp [← e, hma0] at hfb_mate
    have hM1 := nsAugment_mateInv (y := z₁) ha0_ne.symm hfb_ne.symm huf_ne hu_mate hma0 hfb_mate
      hedge_ua ((UndirectedEdge.mkUnordered_symm hfb_ne.symm).symm ▸ hedge_bf) hM hmt_1
      (by simp [hz₁_m, ha0_ne.symm, hub_ne, huf_ne])
      (by simp [hz₁_m, hab_ne, haf_ne])
      (by simp [hz₁_m, hfb_ne.symm])
      (by simp [hz₁_m])
      (fun v hv1 hv2 hv3 hv4 => by simp [hz₁_m, hv1, hv2, hv3, hv4])
    -- Remove `fb` from its neighbors' free lists after augmenting along `u - a₀ - b₀ - fb`.
    obtain ⟨z₂, h2_ex, hb2, h2_r, h2_m, h2_G⟩ :=
      nsFreeToggle_exec false nsT1 (Or.inr rfl) hSpace hVal (u := fb) hbz1 hbr1 ht1_1 hG1 hvf_fb
    have hbr2 : NSBaseRegs n mCap base z₂ :=
      nsBaseRegs_of_eq hbr1 (fun i hi => h2_r i (Or.inl (by omega)))
    obtain ⟨h0_ex, hby, hreg_y⟩ := nsSetT1Zero_exec hb2 hbr2 fun i hi hne =>
      (h2_r i (Or.inl (by omega))).trans (hreg1 i hi hne)
    refine WP.of_execWithin h2_ex (WP.of_execWithin h0_ex fun _ => ?_)
    have hGy := nsGraphInv_of_mem (x := z₂) (y := z₂.set nsT1 0) (by wram_simp)
      (fun _ _ _ => rfl) h2_G
    have hMy := nsMateInv_of_mem (x := z₁) (y := z₂.set nsT1 0)
      ((Data.set_regs_of_ne (by decide) _).trans (h2_r nsMatchCnt (Or.inl (by decide))))
      (fun a _ h2 => h2_m a (Or.inl (by omega))) hM1
    have hdeg_fb : nsDegOf n base z₁ fb ≤ degB :=
      (hm1_out _ (Or.inr (by omega))).trans_le (hFreeDeg fb hvf_fb)
    exact ⟨by omega, by wram_simp,
      (Data.set_regs_of_ne (by decide) _).trans ((h2_r nsT0 (Or.inr (Or.inl rfl))).trans ht0_1),
      nsBaseRegs_of_eq hbr (fun i hi => hreg_y i (by omega) (nsReg_ne hi (by decide))),
      hA.augmentLen3 hun ha0_vf hma0 hvf_fb hu_no_free hby
        (fun i hi => hreg_y i (by omega) (nsReg_ne hi (by decide))) hGy hMy,
      NSFrame.of_reg_mem hreg_y
        (fun v => (h2_m _ (Or.inl (by
          have := v.isLt
          omega))).trans (hm1_out _ (Or.inr (by omega))))
        (fun a h1 h2 => (h2_m a (Or.inr (Or.inl (by omega)))).trans (hm1_out a (Or.inr (by omega))))
        (esModifies_trans (fun a ha => hm1_out a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega)) (nsMod_free h2_m))⟩

private theorem nsSettleLowBody_advance_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ : Fin n} {e₀ : UndirectedEdge n} {h₀ : Fin (2 * mCap)}
    {rest : List (Fin (2 * mCap))} {x z : Data rNS}
    (hbr : NSBaseRegs n mCap base x) (hM : NSMateInv n mCap base handles mate x)
    (hopt0 : handles ⟨h₀.val / 2, by omega⟩ = some e₀)
    (ha0_def : a₀ = if h₀.val % 2 = 0 then e₀.hi else e₀.lo)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val) (hma0 : mate a₀ = some b₀)
    (hfb0 : nsFreeHeadOf n base x b₀ = 0)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ z₁, ExecWithin w nsSettleLowBody z z₁ 15 ∧
      NSSettleLowScanInv n mCap w base handles mate adjLists u x rest z₁ := by
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, hind_r⟩ := hS.ind.cons_inv
  have hh0_lt := h₀.isLt
  have ha0_lt := a₀.isLt
  have hb0_lt := b₀.isLt
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    simpa [nsMateOf, hma0, hS.mem] using hM.mate_eq a₀
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, hbrz.regs_freeHeadBase, hbrz.regs_adjNextBase, ht1_eq,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m, show z.mem (base + 3 * n + b₀.val) = 0 from (congrFun hS.mem _).trans hfb0]
  · intro hby
    refine ⟨by omega, hby, hS.mem, fun i hi => by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
        exact hS.regs i hi,
      by wram_simp [hS.t0],
      by
        wram_simp [hS.mem, nsAdjNextOf]
        exact hind_r,
      fun h hh hnr e a hopt ha => ?_⟩
    by_cases hhe : h = h₀
    · subst hhe
      simp only [hopt0, Option.some.injEq] at hopt
      subst hopt
      exact ⟨b₀, ha ▸ ha0_def ▸ hma0, hfb0⟩
    · exact hS.done h hh (by simp [hhe, hnr]) e a hopt ha

private theorem nsSettleLow_loop_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x rem z)
    (hrem_sub : ∀ h ∈ rem, h ∈ adjLists u) :
    ∃ y, ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) z y
        (17 * rem.length + 28 * degB + 46) ∧
      ((y.mem = x.mem ∧ y.Bounded w ∧ (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) ∧
        y.regs nsT0 = u.val ∧
        (∀ h ∈ adjLists u, ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
          a = (if h.val % 2 = 0 then e.hi else e.lo) →
          ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0)) ∨
      (∃ mate' vfree' restP', restP' ⊆ restP ∧ (mate' u).isSome ∧ y.regs nsT0 = u.val ∧
        NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
        NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true))) := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  induction rem generalizing z with
  | nil =>
    have ht10 : z.regs nsT1 = 0 := by
      have hind := hS.ind
      generalize h : z.regs nsT1 = t at hind
      cases hind
      rfl
    have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
    exact ⟨z, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hbrz.regs_zeroP, ht10])).mono
      (by omega), Or.inl ⟨hS.mem, hS.bnd, hS.regs, hS.t0, fun h hh => hS.done h hh (by simp)⟩⟩
  | cons h₀ rest ih =>
    have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
    obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
    have hown0 : nsAdjOwner handles h₀ = some u :=
      (hAdjDll.mem_iff u h₀).mp (hrem_sub h₀ (List.mem_cons_self ..))
    obtain ⟨e₀, a₀, hopt0, ha0_def, ha0_ne, hto0, _, _⟩ := nsHeTo_of_adjOwner hG hown0
    have hcond : (Cond.lt nsZeroP nsT1).Holds z := by
      simp [Cond.holds_lt, hbrz.regs_zeroP, ht1_eq]
    have hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm) := by
      refine ⟨⟨h₀.val / 2, by omega⟩, hopt0.trans (congrArg some ?_)⟩
      rw [← UndirectedEdge.mkUnordered_symm ha0_ne]
      exact nsAdjOwner_mkUnordered hopt0 hown0 ha0_def ha0_ne
    have ha0_vf : vfree a₀ = false := by
      cases hv : vfree a₀ with
      | false => rfl
      | true =>
        exact absurd (UndirectedEdge.mkUnordered_symm ha0_ne ▸ hedge_ua) (hu_no_free a₀ ha0_ne hv)
    cases hma0 : mate a₀ with
    | none =>
      obtain ⟨y, hy_ex, hyt1, hyt0, hbry, hAy, hFr⟩ :=
        nsSettleLowBody_matchPend_step hSpace hVal hA hun ha0_ne ha0_vf hma0 hto0 hedge_ua
          hu_no_free hS
      have hexit : ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) y y 2 :=
        .loop_exit (by simp [Cond.holds_lt, hbry.regs_zeroP, hyt1])
      exact ⟨y, (ExecWithin.loop_iter hcond hy_ex hexit).mono (by omega),
        Or.inr ⟨_, vfree, restP.erase a₀, Finset.erase_subset .., by simp [ha0_ne.symm], hyt0,
          hAy, hFr, fun _ h => h⟩⟩
    | some b₀ =>
      by_cases hfb_pos : 0 < nsFreeHeadOf n base x b₀
      · obtain ⟨hf, fb, hfb_ne, hfh_b, hto_fb, hvf_fb, hedge_bf⟩ :=
          nsFreeHead_pos_spec hG hfb_pos
        obtain ⟨y, hy_ex, hyt1, hyt0, hbry, hAy, hFr⟩ :=
          nsSettleLowBody_augment_step hSpace hVal hA hun ha0_ne ha0_vf hma0 hto0 hedge_ua hfb_ne
            hfh_b hto_fb hvf_fb hedge_bf hu_no_free hFreeDeg hS
        have hexit : ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) y y 2 :=
          .loop_exit (by simp [Cond.holds_lt, hbry.regs_zeroP, hyt1])
        have huf_ne : u ≠ fb := fun e => by
          simp [← e, (nsActiveInv_insert_head hA).right] at hvf_fb
        have hub_ne : u ≠ b₀ := fun e => by
          simp [e, hM.mate_symm a₀ b₀ hma0] at hu_mate
        exact ⟨y,
          (ExecWithin.loop_iter hcond hy_ex hexit).mono (by
            simp only [List.length_cons]
            omega),
          Or.inr ⟨_, Function.update vfree fb false, restP, Finset.Subset.refl _,
            by simp [huf_ne, hub_ne, ha0_ne.symm], hyt0, hAy, hFr,
            fun f hf => (nsUpdate_false_true hf).left⟩⟩
      · obtain ⟨z₁, hz₁_ex, hI₁⟩ :=
          nsSettleLowBody_advance_step hSpace hbr hM hopt0 ha0_def hto0 hma0 (by omega) hS
        obtain ⟨y, hy_ex, hres⟩ := ih z₁ hI₁ (fun h hh => hrem_sub h (List.mem_cons_of_mem h₀ hh))
        exact ⟨y, (ExecWithin.loop_iter hcond hz₁_ex hy_ex).mono (by
          simp
          omega), hres⟩

private theorem NSActiveInv.markFree {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hall_done : ∀ h ∈ adjLists u, ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
      a = (if h.val % 2 = 0 then e.hi else e.lo) →
      ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0)
    (hyb : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hyG : NSGraphInv n mCap base handles (Function.update vfree u true) y)
    (hMy : NSMateInv n mCap base handles mate y) :
    NSActiveInv n mCap w base handles mate (Function.update vfree u true) restP y := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, hG, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hyb hbr hdel hle1 hreg hyG hMy (fun v => ?_)
    (fun p hp => hpm p (Finset.mem_insert_of_mem hp))
    (fun a b hab ha hb => ?_) (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · rcases eq_or_ne v u with rfl | hv
    · simp [hu_mate, hun]
    · simp [hv, hvf v]
  · rcases eq_or_ne a u with rfl | hau
    · update_simp at hb
      exact fun h => hu_no_free b hab.symm hb (UndirectedEdge.mkUnordered_symm hab ▸ h)
    · rcases eq_or_ne b u with rfl | hbu
      · update_simp at ha
        exact hu_no_free a hab ha
      · update_simp at ha hb
        exact hlen1 a b hab ha hb
  · -- Any potential length-3 path with `u` as a free endpoint contradicts `hall_done`.
    have hno3 : ∀ (a' b' f : Fin n), mate a' = some b' → vfree f = true →
        ∀ (hu' : min u a' < max u a'), (∃ eid, handles eid = some ⟨min u a', max u a', hu'⟩) →
        ∀ (hf' : min f b' < max f b'), ¬∃ eid, handles eid = some ⟨min f b', max f b', hf'⟩ := by
      intro a' b' f hma' hff hu' hmu' hf' hmf'
      have hua : u ≠ a' := fun e => by simp [e] at hu'
      obtain ⟨eid, heid⟩ : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a' hua) :=
        (UndirectedEdge.mkUnordered_eq_minmax hua hu').symm ▸ hmu'
      obtain ⟨h, hh, hopt, ha_def⟩ := nsActive_mem_adjLists_of_edge hAdjDll hua heid
      obtain ⟨b'', hmb'', hfb0⟩ := hall_done h hh _ a' hopt ha_def
      have hb_eq : b'' = b' := Option.some.inj (hmb''.symm.trans hma')
      subst hb_eq
      have hfb : f ≠ b'' := fun e => by simp [e] at hf'
      exact (nsFreeHead_zero_iff hG b'').mp hfb0 f hfb hff
        ((UndirectedEdge.mkUnordered_eq_minmax hfb hf').symm ▸ hmf')
    rcases eq_or_ne fu u with rfl | hfu_u
    · update_simp at hfv
      exact hno3 a b fv hab hfv h1 hm1 h2 hm2
    · rcases eq_or_ne fv u with rfl | hfv_u
      · update_simp at hfu
        exact hno3 b a fu (hM.mate_symm a b hab) hfu h2 hm2 h1 hm1
      · update_simp at hfu hfv
        exact hlen3 a b hab fu fv hne hfu hfv h1 hm1 h2 hm2

theorem nsSettleLowCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB) :
    ∃ y mate' vfree' restP', restP' ⊆ restP ∧
    ExecWithin w nsSettleLowCode x y (46 * nsDegOf n base x u + 28 * degB + 70) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
    NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → f = u ∨ vfree f = true) := by
  by_cases hfh_pos : 0 < nsFreeHeadOf n base x u
  · obtain ⟨y, m', vf', he, hAy, hFr, hvf_y⟩ :=
      nsSettleLow_posFree_exec hSpace hVal hA hun ht0 hFreeDeg hfh_pos
    exact ⟨y, m', vf', restP, Finset.Subset.refl _, he.mono (by omega), hAy, hFr,
      fun f hf => Or.inr (hvf_y f hf)⟩
  · obtain ⟨hu_mate, hu_vf⟩ := nsActiveInv_insert_head hA
    have ⟨hb, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
    have hu_lt := u.isLt
    have hfh0 : nsFreeHeadOf n base x u = 0 := by omega
    have hu_no_free := (nsFreeHead_zero_iff hG u).mp hfh0
    obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
    suffices hwp : WP w nsSettleLowCode x fun y t =>
        ∃ mate' vfree' restP', restP' ⊆ restP ∧ t ≤ 46 * nsDegOf n base x u + 28 * degB + 70 ∧
          NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
          NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → f = u ∨ vfree f = true) by
      obtain ⟨y, t, he, mate', vfree', restP', hsub, ht, rest⟩ := hwp
      exact ⟨y, mate', vfree', restP', hsub, he.mono ht, rest⟩
    refine WP.bounded hb ?_
    wram_exec [nsSettleLowCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_adjHeadBase,
      ht0, show x.mem (base + 3 * n + u.val) = 0 from hfh0]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        all_goals wram_omega
      have hI0 : NSSettleLowScanInv n mCap w base handles mate adjLists u x (adjLists u) z₀ := by
        subst hz₀
        exact ⟨hbz0, rfl,
          fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt],
          by wram_simp [ht0],
          by
            wram_simp [nsAdjHeadOf]
            exact hAdjDll.ind u,
          fun h hh hnr => absurd hh hnr⟩
      obtain ⟨z₁, hl_ex, hres⟩ := nsSettleLow_loop_exec hSpace hVal hA hun hAdjDll hu_no_free
        hFreeDeg (adjLists u) z₀ hI0 (fun _ h => h)
      refine WP.of_execWithin hl_ex ?_
      rcases hres with ⟨hz1m, _, hz1r, hz1t0, hall_done⟩ |
        ⟨mate', vfree', restP', hsub, hum_some, ht0_1, hA1, hFr1, hvf_sub⟩
      · -- No direct match or length-3 augmentation found: mark `u` free across neighbors.
        have hbr1 : NSBaseRegs n mCap base z₁ :=
          nsBaseRegs_of_eq hbr (fun i hi => hz1r i (by omega))
        have hmu0 : z₁.mem (base + u.val) = 0 := by
          simpa [nsMateOf, hu_mate, hz1m] using hM.mate_eq u
        wram_exec [hbr1.regs_mateBase, hbr1.regs_zeroP, hz1t0, hmu0]
        · refine WP.name fun z₂ hz₂ => ?_
          have hbz2 : z₂.Bounded w := by
            subst hz₂
            wram_bounded
            all_goals wram_omega
          have hm2 : z₂.mem = x.mem := by
            simp only [hz₂, Data.set_mem, hz1m]
          have hreg2 (i : Fin rNS) (hi : i.val ≤ 27) : z₂.regs i = x.regs i := by
            subst hz₂
            simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
            exact hz1r i hi
          obtain ⟨y, hy_ex, hyb, hyr, _, hym, hyG⟩ :=
            nsFreeToggle_of_eq true nsT0 (Or.inl rfl) hSpace hVal (u := u) hbr hG hu_vf hbz2
              hreg2 hm2 (hz₂.symm ▸ by wram_simp [hz1t0])
          refine WP.of_execWithin hy_ex fun _ => ?_
          have hMy : NSMateInv n mCap base handles mate y :=
            nsMateInv_of_mem (hyr nsMatchCnt (by decide))
              (fun a _ h2 => hym a (Or.inl (by omega))) hM
          exact ⟨mate, Function.update vfree u true, restP, Finset.Subset.refl _,
            by
              rw [hDeg u]
              omega,
            hA.markFree hun hAdjDll hu_no_free hall_done hyb (fun i hi => hyr i (by omega))
              hyG hMy,
            NSFrame.of_reg_mem (fun i hi _ => hyr i hi)
              (fun v => hym _ (Or.inl (by
                have := v.isLt
                omega)))
              (fun a h1 h2 => hym a (Or.inr (Or.inl (by omega)))) (nsMod_free hym),
            fun f hf => by
              by_cases h : f = u
              · exact Or.inl h
              · exact Or.inr (by simpa [h] using hf)⟩
      · -- `u` became matched inside the loop: skip marking free and preserve `NSActiveInv`.
        have hbr1 := hA1.baseRegs
        have hM1 := hA1.mateInv
        cases hmu1 : mate' u with
        | none => simp [hmu1] at hum_some
        | some w₁ =>
          wram_exec [hbr1.regs_mateBase, hbr1.regs_zeroP, ht0_1, hM1.mem_ne_zero_of_some hmu1]
          · intro hby
            have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) :
                (((z₁.set nsT6 (base + u.val)).set nsT1 (z₁.mem (base + u.val))).set nsT6 0).regs
                  i = z₁.regs i := by
              simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
            exact ⟨mate', vfree', restP', hsub,
              by
                rw [hDeg u]
                omega,
              nsActiveInv_of_mem_eq hA1 hby (fun i hi => hreg_p i (by omega)) rfl,
              hFr1.trans (NSFrame.of_mem_eq hreg_p rfl), fun f hf => Or.inr (hvf_sub f hf)⟩

end Cslib.DataStructure.DynamicGraph
