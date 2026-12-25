/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening.Search
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.WramOmega

/-!
# Correctness and cost of the constraint-tightening program

On a network in memory, `tightenProg` writes the entries of
`IncrementalPathConsistency.tightenLocal` for some order of the vertices, and the vertices visited
in full pay for its memory operations
(`tightenProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.ConstraintTightening
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open TemporalNetworks.IncrementalPathConsistency (localRun tightenLocal)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
open EntryRemoval (HT rd wr cl Bd bd_zero Room cle cadd_eq cle_eq)
open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)

variable {n m w M : ℕ} {g : Arrays n m} {s : Memory.State}

/-- The state before anything was written. -/
def St.blank (g : Arrays n m) (D : Fin n → Fin n → WithTop ℤ) : St n m where
  weight j := D (g.tail j) (g.head j)
  mark _ := false
  cnt _ := 0
  toA _ := ⊤
  fromB _ := ⊤
  lst _ := []
  stk _ := []

private theorem startP_triple {D : Fin n → Fin n → WithTop ℤ} (h : Holds w g (St.blank g D) s)
    (hw : Room w M) {c : WithTop ℤ} (a b : Fin n)
    (h₁ : VisitOk M g c a 1 (St.init g D a b))
    (h₂ : VisitOk M g c b 0 (St.visit g c a 1 (St.init g D a b, 0)).1) :
    HT w s (startP (⟨n, m⟩, encodeDist c, a, b)) (2 + startCost g c a b (St.init g D a b))
      fun r t => r = (St.start g c a b (St.init g D a b)).2 ∧
        Holds w g (St.start g c a b (St.init g D a b)).1 t := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : Fits w 1 := hw.fits.of_le (by omega)
  have h0 : swapTop (encodeDist 0) = 1 := rfl
  have k₁ := h.setToA a (v := 0) (h0 ▸ h1)
  have k₂ := k₁.setFromB b (v := 0) (h0 ▸ h1)
  rw [h0] at k₁ k₂
  have e : ({ St.blank g D with
      toA := Function.update (St.blank g D).toA a 0
      fromB := Function.update (St.blank g D).fromB b 0 } : St n m) = St.init g D a b := by
    simp only [St.blank, St.init, St.mk.injEq, true_and, and_true]
    constructor <;> funext v <;> simp [Function.update_apply]
  unfold startP startCost
  refine wr h.lt h1 <| wr h.lt h1 ?_
  dsimp only at k₂ ⊢
  rw [e] at k₂
  refine cl (visit_triple k₂ hw a 1 0 h₁) fun _ t ⟨hr, ht⟩ => ?_
  subst hr
  exact (visit_triple ht hw b 0 _ h₂).mono (by omega) fun _ _ h => h

variable {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj] {D : Fin n → Fin n → WithTop ℤ}

private theorem searchP_triple (h : Holds w g (St.blank g D) s) (hg : g.Rep Γ)
    (hw : Room w ((2 * n + 1) * M)) {c : ℤ} (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j))
    {a b : Fin n} (hab : a ≠ b) :
    SearchSafe w (⟨n, m⟩, encodeDist (c : WithTop ℤ), a, b) s ∧
    ∃ vs : List (Fin n), (∀ v, v ∈ vs) ∧
      HT w s (searchP (⟨n, m⟩, encodeDist (c : WithTop ℤ), a, b))
        (14 + 45 * g.degSum (localRun Γ vs D a b c).2) fun _ t => ∃ σ, Holds w g σ t ∧
          ∀ j, σ.weight j = (localRun Γ vs D a b c).1.weight (g.tail j) (g.head j) := by
  obtain ⟨h₁, h₂, hI, hle, vs, hvs, hwt, hcost⟩ :=
    search_spec hg hc hD hab (N := rounds ⟨n, m⟩) (by unfold rounds; dsimp only; omega)
  have hs := startP_triple h hw a b h₁ h₂
  obtain ⟨-, -, -, hr, ht⟩ := framedTriple_iff_realization.mp hs
  obtain ⟨hsafe, hrun⟩ := run_triple hw
    (fun q => ∃ p, Rel g Γ D M (fun _ => True) q.1 q.2 p)
    (fun q ⟨p, hp⟩ hlt => ⟨hp.roundOk hg hc,
      let ⟨p', hp', _⟩ := hp.round hg hc hD hlt; ⟨p', hp'⟩⟩) _ _ _ hI ht hle
  refine ⟨⟨hw.fits.of_le (by omega), hr ▸ hsafe⟩, vs, hvs, ?_⟩
  unfold searchP
  refine Memory.FramedTriple.mono (Memory.FramedTriple.seq hs subset_rfl ?_)
    (show _ + (rounds ⟨n, m⟩ * 0 + runCost g c (rounds ⟨n, m⟩)
      (St.start g c a b (St.init g D a b))) ≤ _ by omega) fun _ _ h => h
  rw [hr]
  exact cl hrun (fun _ t ht => .pure ⟨_, ht, hwt⟩) (by omega)

/-- The output words. -/
def outWords (g : Arrays n m) : Option (Fin n → Fin n → WithTop ℤ) → List ℕ
  | none => [0]
  | some D => 1 :: (List.finRange (2 * m)).map fun j => encodeDist (D (g.tail j) (g.head j))

/-- What the program needs before it starts: the network and the new constraint are in memory, and
the memory behind them is empty. -/
structure Input (w : ℕ) (g : Arrays n m) (D : Fin n → Fin n → WithTop ℤ) (c : ℤ)
    (j : Fin (2 * m)) (s : Memory.State) : Prop where
  holds : Holds w g (St.blank g D) ⟨s.mem, s.frontier + Lay.size ⟨n, m⟩⟩
  bound : s.mem (Lay.bound ⟨n, m⟩) = encodeDist (c : WithTop ℤ)
  arc : s.mem (Lay.arc ⟨n, m⟩) = j

/-- Writing the output over the constraint, right before the entries. -/
private theorem output_some {σ : St n m} {t : Memory.State} (ht : Holds w g σ t)
    {D' : Fin n → Fin n → WithTop ℤ} (hD' : ∀ j, σ.weight j = D' (g.tail j) (g.head j)) :
    outputList (Function.update (Function.update t.mem (Lay.bound ⟨n, m⟩) (2 * m + 1))
      (Lay.arc ⟨n, m⟩) 1) (Lay.bound ⟨n, m⟩) = outWords g (some D') := by
  refine outputList_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Function.update_of_ne (by wram_omega), Function.update_self]
    simp [outWords]
  · rintro ⟨i, hi⟩
    have hi' : i < 2 * m + 1 := by simpa [outWords] using hi
    change (Function.update (Function.update t.mem _ _) _ _ : ℕ → ℕ)
      (Lay.bound ⟨n, m⟩ + 1 + i) = (outWords g (some D'))[i]
    cases i with
    | zero => simp [outWords]
    | succ i =>
      have := ht.weight ⟨i, by omega⟩
      dsimp only at this ⊢
      rw [Function.update_of_ne (by wram_omega), Function.update_of_ne (by wram_omega),
        show Lay.bound ⟨n, m⟩ + 1 + (i + 1) = Lay.wt ⟨n, m⟩ + i by wram_omega, this, hD']
      simp [outWords]

/-- The last two writes, if the network is consistent. -/
private theorem writeSome_triple {σ : St n m} {t : Memory.State} (ht : Holds w g σ t)
    (hw : Fits w 8) {D' : Fin n → Fin n → WithTop ℤ}
    (hD' : ∀ j, σ.weight j = D' (g.tail j) (g.head j)) {k : ℕ} (hk : 2 ≤ k) :
    HT w t (Memory.write (Lay.bound ⟨n, m⟩) (2 * m + 1) >>= fun _ =>
      Memory.write (Lay.arc ⟨n, m⟩) 1 >>= fun _ => pure (Lay.bound ⟨n, m⟩)) k fun r t =>
        outputList t.mem r = outWords g (some D') ∧
          Fits w (r + (outWords g (some D')).length) := by
  refine wr ht.lt ht.fits_le <| wr ht.lt (hw.of_le (by omega))
      (.pure ⟨output_some ht hD', ht.fits_le ?_⟩)
  simp only [outWords, List.length_cons, List.length_map, List.length_finRange]
  wram_omega

/-- **Correctness and cost of the program.** -/
theorem tightenProg_triple {c : ℤ} {j : Fin (2 * m)} (h : Input w g D c j s) (hg : g.Rep Γ)
    (hw : Room w ((2 * n + 1) * M)) (hf : Fits w (s.frontier + Lay.size ⟨n, m⟩))
    (hc : Bd M (c : WithTop ℤ)) (hD : ∀ i j, Bd M (D i j)) :
    TightenSafe w (n, m) s ∧ ∃ vs : List (Fin n), (∀ v, v ∈ vs) ∧
      HT w s (tightenProg (n, m)) (24 + 45 *
          if tightenLocal Γ vs D (g.tail j) (g.head j) c = none then 0
          else g.degSum (localRun Γ vs D (g.tail j) (g.head j) c).2) fun r t =>
        outputList t.mem r = outWords g (tightenLocal Γ vs D (g.tail j) (g.head j) c) ∧
          Fits w (r + (outWords g (tightenLocal Γ vs D (g.tail j) (g.head j) c)).length) := by
  obtain ⟨hh, hb, ha⟩ := h
  have hj := j.isLt
  have hbj := pairSwap_lt_two_mul j.isLt
  have hMle : M ≤ (2 * n + 1) * M := Nat.le_mul_of_pos_left _ (by omega)
  have hsum : Fits w (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1) :=
    hw.add (hc.mono hMle) ((hD _ _).mono hMle)
  have hwb := hh.weight (back j)
  simp only [St.blank, Arrays.tail_back, Arrays.head_back] at hwb
  have hwb' : s.mem (Lay.wt ⟨n, m⟩ + pairSwap j) = encodeDist (D (g.head j) (g.tail j)) := hwb
  have h₁ := hh.setScratch hsum
  have hchk : checked ⟨n, m⟩ s = ⟨Function.update s.mem (Lay.scratch ⟨n, m⟩)
      (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1),
        s.frontier + Lay.size ⟨n, m⟩⟩ := by
    rw [checked, hb, ha, hwb']
  have hta := h₁.tail j
  have htb := h₁.tail (back j)
  have hwj : _ = encodeDist (D (g.tail j) (g.head j)) := h₁.weight j
  obtain ⟨hsafe, vs, hvs, hsearch⟩ := searchP_triple (Γ := Γ) h₁ hg hw hc hD (hg.arc j).ne
  refine ⟨⟨hw.fits.of_le (by omega), hf, fun _ _ => ?_⟩, vs, hvs, ?_⟩
  · dsimp only
    rw [hchk, hb, ha]
    dsimp only at hta htb ⊢
    rw [hta]
    have htb' : Function.update s.mem (Lay.scratch ⟨n, m⟩)
      (encodeDist (c : WithTop ℤ) + encodeDist (D (g.head j) (g.tail j)) + 1)
        (Lay.tail ⟨n, m⟩ + pairSwap j) = g.head j := htb
    rw [htb']
    exact hsafe
  unfold tightenProg
  refine Memory.FramedTriple.mono (c := 23 + 45 * (if tightenLocal Γ vs D (g.tail j) (g.head j) c =
    none then 0 else g.degSum (localRun Γ vs D (g.tail j) (g.head j) c).2) + 1)
    (Memory.FramedTriple.allocDirty_bind hf ?_) (by omega) fun _ _ h => h
  refine rd hh.lt hb <|
    rd hh.lt ha ?_
  simp only [revP, pure_bind]
  refine rd hh.lt hwb' ?_
  simp only [EntryRemoval.addP_eq, bind_assoc, pure_bind, EntryRemoval.leP, cadd_eq]
  refine wr hh.lt hsum ?_
  have hz : (0 : ℕ) = encodeDist (0 : WithTop ℤ) := rfl
  have hle (u v : WithTop ℤ) : cle (encodeDist u) (encodeDist v) = 1 ↔ u ≤ v := by
    rw [cle_eq]
  have hcle : cle 0 (encodeDist ((c : WithTop ℤ) + D (g.head j) (g.tail j))) = 1 ↔
      0 ≤ (c : WithTop ℤ) + D (g.head j) (g.tail j) := hz ▸ hle 0 _
  by_cases hcon : 0 ≤ (c : WithTop ℤ) + D (g.head j) (g.tail j)
  · rw [ite_eq_left (hcle.mpr hcon)]
    refine rd hh.lt hwj <|
      rd hh.lt hta <|
      rd hh.lt htb ?_
    by_cases hlt : D (g.tail j) (g.head j) < c
    · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c = some D := by
        rw [tightenLocal, ite_eq_right hcon.not_gt, ite_eq_left hlt]
      rw [e, ite_eq_right ((hle _ _).not.mpr hlt.not_ge)]
      exact writeSome_triple h₁ (hw.fits.of_le (by omega)) (fun _ => rfl) (by omega)
    · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c =
          some (localRun Γ vs D (g.tail j) (g.head j) c).1.weight := by
        rw [tightenLocal, ite_eq_right hcon.not_gt, ite_eq_right hlt]
      rw [e, ite_eq_left ((hle _ _).mpr (not_lt.mp hlt)), ite_eq_right (by simp)]
      exact cl hsearch fun _ t ⟨σ, ht, hσ⟩ =>
        writeSome_triple ht (hw.fits.of_le (by omega)) hσ (by omega)
  · have e : tightenLocal Γ vs D (g.tail j) (g.head j) c = none :=
      ite_eq_left (not_le.mp hcon)
    rw [ite_eq_right (hcle.not.mpr hcon), e]
    refine wr hh.lt (hw.fits.of_le (by omega)) <|
      wr hh.lt (hw.fits.of_le (by omega))
        (.pure ⟨outputList_eq_iff.mpr ⟨?_, ?_⟩, hh.fits_le ?_⟩)
    · dsimp only
      rw [Function.update_of_ne (by wram_omega), Function.update_self, outWords,
        List.length_singleton]
    · rintro ⟨i, hi⟩
      obtain rfl : i = 0 := by simpa [outWords] using hi
      change (Function.update (Function.update _ _ _) _ _ : ℕ → ℕ) (Lay.bound ⟨n, m⟩ + 1 + 0) = 0
      simp
    · simp only [outWords, List.length_singleton]
      wram_omega

end Cslib.Algorithms.WordRAM.ConstraintTightening
