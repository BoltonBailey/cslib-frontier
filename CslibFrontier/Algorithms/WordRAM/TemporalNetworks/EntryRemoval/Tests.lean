/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# The tests of the entry-removal program

The program removes an entry, tests it with the tables, and writes it back if it is needed. Both
kinds of test compute `ExtendedSTNU.quickRemove` (`testReq_triple`, `testWait_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

private theorem leT {a b : WithTop ℤ} {Q : Memory.State → Prop} (h : Q s) :
    HT w s (leP (encodeDist a) (encodeDist b)) 0 fun r t => (r = 1 ↔ a ≤ b) ∧ Q t :=
  .pure ⟨cle_eq a b, h⟩

private theorem maxT0 {a : WithTop ℤ} {Q : Memory.State → Prop} (h : Q s) :
    HT w s (maxP (encodeDist a) 0) 0 fun r t => r = encodeDist (a ⊔ 0) ∧ Q t :=
  maxT (b := 0) h

/-! ### The loops of the tests -/

private theorem testReqStep_loop (h : Holds w ws σ s) (hw : Room w b) (i j : Fin n)
    (hN : ∀ z, Bd b (σ.rN z)) (hP : ∀ z, Bd b (σ.rP z)) (hT : ∀ z, Bd b (σ.T z j)) :
    HT w s (forRangeFoldProg testReqStep (⟨n, m, ws⟩, i, j) n 1) (5 * n) fun r t =>
      r = encodeDist (Finset.univ.inf fun z => if z = i then ⊤ else
        (σ.rN z + σ.T z j) ⊓ (σ.rP z + (σ.T z j ⊔ 0))) ∧ Holds w ws σ t := by
  rw [← pre_all]
  refine foldLoop (fun k r t => r = encodeDist (pre (fun z => if z = i then ⊤ else
      (σ.rN z + σ.T z j) ⊓ (σ.rP z + (σ.T z j ⊔ 0))) k) ∧ Holds w ws σ t)
    ⟨by simp, h⟩ (fun z r t ⟨hr, ht⟩ => ?_) fun _ _ h => h
  subst hr
  unfold testReqStep
  refine rd (ht.lt_rN z) (ht.rN z) <| rd (ht.lt_rP z) (ht.rP z) <| rd (ht.lt_T z j) (ht.T z j) ?_
  refine cl (ht.addT (hw.add (hN z) (hT z))) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT0 h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.addT (hw.add (hP z) ((hT z).sup bd_zero))) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  refine cl (minT h₂) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  refine cl (minT h₂) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  simp only [Fin.val_inj]
  split_ifs with hz
  · exact Memory.FramedTriple.pure ⟨by rw [pre_succ _ z.isLt]; simp [hz], h₂⟩
  · exact Memory.FramedTriple.pure ⟨by rw [pre_succ _ z.isLt]; simp [hz], h₂⟩

private theorem testReqLink_loop (h : Holds w ws σ s) (hw : Room w b) (i j : Fin n) (B : WithTop ℤ)
    (hW : ∀ k, Bd b (σ.net.wait i k)) (hT : ∀ z, Bd b (σ.T z j)) :
    HT w s (forRangeFoldProg testReqLink (⟨n, m, ws⟩, i, j) m (encodeDist B)) (6 * m) fun r t =>
      r = encodeDist (B ⊓ Finset.univ.inf fun k => if σ.net.tgt k = i then ⊤ else
        (σ.T (σ.net.tgt k) j ⊔ 0) ⊔ (σ.net.wait i k + σ.T (σ.net.act k) j)) ∧ Holds w ws σ t := by
  rw [← pre_all]
  refine foldLoop (fun k r t => r = encodeDist (B ⊓ pre (fun k => if σ.net.tgt k = i then ⊤ else
      (σ.T (σ.net.tgt k) j ⊔ 0) ⊔ (σ.net.wait i k + σ.T (σ.net.act k) j)) k) ∧ Holds w ws σ t)
    ⟨by simp, h⟩ (fun k r t ⟨hr, ht⟩ => ?_) fun _ _ h => h
  subst hr
  unfold testReqLink
  refine rd (ht.lt_act k) (ht.act k) <| rd (ht.lt_tgt k) (ht.tgt k) <|
    rd (ht.lt_wait i k) (ht.wait i k) <| rd (ht.lt_T _ j) (ht.T _ j) <|
    rd (ht.lt_T _ j) (ht.T _ j) ?_
  refine cl (maxT0 ht) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.addT (hw.add (hW k) (hT _))) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  refine cl (maxT h₂) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  refine cl (minT h₂) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  simp only [Fin.val_inj]
  split_ifs with hk
  · exact Memory.FramedTriple.pure ⟨by rw [pre_succ _ k.isLt]; simp [hk], h₂⟩
  · exact Memory.FramedTriple.pure ⟨by rw [pre_succ _ k.isLt]; simp [hk, inf_assoc], h₂⟩

private theorem testWaitStep_loop (h : Holds w ws σ s) (hw : Room w b) (k : Fin m) (a : Fin n)
    {c : WithTop ℤ} (hN : ∀ z, Bd b (σ.rN z)) (hT : ∀ z, Bd b (σ.T z a)) (hQ : ∀ z, Bd b (σ.Q z k))
    (hc : Bd b c) :
    HT w s (forRangeFoldProg testWaitStep (⟨n, m, ws⟩, k, a, encodeDist c) n 1) (4 * n) fun r t =>
      r = encodeDist (Finset.univ.inf fun z => σ.rN z + (σ.T z a ⊓ (σ.Q z k ⊔ c))) ∧
        Holds w ws σ t := by
  rw [← pre_all]
  refine foldLoop (fun i r t => r = encodeDist (pre (fun z =>
      σ.rN z + (σ.T z a ⊓ (σ.Q z k ⊔ c))) i) ∧ Holds w ws σ t)
    ⟨by simp, h⟩ (fun z r t ⟨hr, ht⟩ => ?_) fun _ _ h => h
  subst hr
  unfold testWaitStep
  refine rd (ht.lt_rN z) (ht.rN z) <| rd (ht.lt_T z a) (ht.T z a) <| rd (ht.lt_Q z k) (ht.Q z k) ?_
  refine cl (maxT ht) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (minT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.addT (hw.add (hN z) ((hT z).inf ((hQ z).sup hc)))) fun _ _ h₂ => ?_
  obtain ⟨rfl, h₂⟩ := h₂
  exact (minT h₂).mono (by omega) fun _ _ h => ⟨by rw [h.1, pre_succ _ z.isLt], h.2⟩

/-! ### The tests -/

/-- The network after the test of one entry. -/
def step (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (e : Entry (Fin n) (Fin m)) :
    ExtendedSTNU (Fin n) (Fin m) ℤ := if N.quickRemove T Q e then N.without e else N

theorem quickShrink_eq_foldl (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (es : List (Entry (Fin n) (Fin m))) (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    ExtendedSTNU.quickShrink T Q es N = es.foldl (step T Q) N := by
  induction es generalizing N with
  | nil => rfl
  | cons e es ih => exact ih _

private theorem without_inl (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (i j : Fin n) :
    { N with req := set2 N.req i j ⊤ } = N.without (.inl (i, j)) := by
  unfold ExtendedSTNU.without set2
  congr 2
  funext a c
  by_cases h : a = i ∧ c = j
  · rw [ite_eq_left h, h.1, h.2, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right fun he => h (by
      have := Prod.mk.inj (Sum.inl.inj he); exact ⟨this.1.symm, this.2.symm⟩)]

private theorem without_inr (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (x : Fin n) (k : Fin m) :
    { N with wait := set2 N.wait x k ⊤ } = N.without (.inr (x, k)) := by
  unfold ExtendedSTNU.without set2
  congr 1
  funext a c
  by_cases h : a = x ∧ c = k
  · rw [ite_eq_left h, h.1, h.2, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right fun he => h (by
      have := Prod.mk.inj (Sum.inr.inj he); exact ⟨this.1.symm, this.2.symm⟩)]

/-- What stays true of the network and the tables while entries are removed. -/
structure Fine (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (T : Fin n → Fin n → WithTop ℤ)
    (Q : Fin n → Fin m → WithTop ℤ) (M b : ℕ) : Prop where
  bd : NetBd N M
  le : M ≤ b
  bdT i j : Bd b (T i j)
  bdQ i k : Bd b (Q i k)
variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {T : Fin n → Fin n → WithTop ℤ}
  {Q : Fin n → Fin m → WithTop ℤ}

private theorem Fine.without (h : Fine N T Q M b) (e : Entry (Fin n) (Fin m)) :
    Fine (N.without e) T Q M b := { h with bd := h.bd.without e }

theorem Fine.step (h : Fine N T Q M b) (e : Entry (Fin n) (Fin m)) :
    Fine (step T Q N e) T Q M b := by
  unfold EntryRemoval.step; split_ifs; exacts [h.without e, h]

/-- The memory holds the network `N` and the tables `T` and `Q`. -/
def Has (w ws : ℕ) (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (T : Fin n → Fin n → WithTop ℤ)
    (Q : Fin n → Fin m → WithTop ℤ) (t : Memory.State) : Prop :=
  ∃ σ : St n m, σ.net = N ∧ σ.T = T ∧ σ.Q = Q ∧ Holds w ws σ t

private theorem Holds.has (h : Holds w ws σ s) : Has w ws σ.net σ.T σ.Q s := ⟨σ, rfl, rfl, rfl, h⟩

/-- Writing a requirement back undoes its removal. -/
private theorem restore_inl (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (i j : Fin n) :
    { N.without (.inl (i, j)) with
      req := set2 (N.without (.inl (i, j))).req i j (N.req i j) } = N := by
  rw [← without_inl]; simp only [set2_set2, set2_eq_self]

private theorem restore_inr (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (x : Fin n) (k : Fin m) :
    { N.without (.inr (x, k)) with
      wait := set2 (N.without (.inr (x, k))).wait x k (N.wait x k) } = N := by
  rw [← without_inr]; simp only [set2_set2, set2_eq_self]

theorem testReq_triple (h : Has w ws N T Q s) (hw : Room w b) (hF : Fine N T Q M b) (i j : Fin n) :
    HT w s (testReq ((⟨n, m, ws⟩, i), j)) (12 * n + 27 * m + 5) fun _ t =>
      Has w ws (step T Q N (.inl (i, j))) T Q t := by
  obtain ⟨σ, rfl, rfl, rfl, h⟩ := h
  have hF' := hF.without (.inl (i, j))
  have hM : ∀ {v}, Bd M v → Bd b v := fun h => h.mono hF.le
  have hd := hw.code (hM (hF.bd.req i j))
  unfold testReq
  refine rd (h.lt_req i j) (h.req i j) ?_
  refine cl (h.wr_req i j (v := ⊤) (fit_top (hw.fits.of_le (by omega)))) fun _ _ h₁ => ?_
  rw [without_inl] at h₁
  refine cl (rowProg_triple h₁ (hw.mono hF.le) hF'.bd i) fun _ _ h₂ => ?_
  refine cl (testReqStep_loop h₂ hw i j (fun z => hM (bd_negPart hF'.bd))
    (fun z => hM (bd_nonnegPart hF'.bd)) (fun z => hF.bdT z j)) fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  refine cl (testReqLink_loop h₃ hw i j _ (fun k => hM (hF'.bd.wait i k)) (fun z => hF.bdT z j))
    fun _ _ h₄ => ?_
  obtain ⟨rfl, h₄⟩ := h₄
  refine cl (leT h₄) fun e _ ⟨he, h₅⟩ => ?_
  have key : σ.net.quickRemove σ.T σ.Q (.inl (i, j)) = true ↔ i = j ∨ e = 1 := by
    rw [he]; exact decide_eq_true_iff
  simp only [Fin.val_inj]
  by_cases hq : i = j ∨ e = 1
  · have hs : step σ.T σ.Q σ.net (.inl (i, j)) = σ.net.without (.inl (i, j)) :=
      ite_eq_left (key.mpr hq)
    rw [hs]
    have := Memory.FramedTriple.pure (w := w) (S := Set.univ) (c := 1) (a := ())
      (Q := fun _ t => Has w ws (σ.net.without (.inl (i, j))) σ.T σ.Q t) h₅.has
    split_ifs with h₁ h₂
    · exact this.mono (by omega) fun _ _ h => h
    · exact this.mono (by omega) fun _ _ h => h
    · exact absurd hq (by simp [h₁, h₂])
  · have hs : step σ.T σ.Q σ.net (.inl (i, j)) = σ.net := ite_eq_right (mt key.mp hq)
    rw [hs, ite_eq_right fun h => hq (.inl h), ite_eq_right fun h => hq (.inr h)]
    exact (h₅.wr_req i j hd).mono (by omega) fun _ _ h₆ =>
      (congrArg (Has w ws · σ.T σ.Q _) (restore_inl σ.net i j)).mp h₆.has

theorem testWait_triple (h : Has w ws N T Q s) (hw : Room w b) (hF : Fine N T Q M b) (x : Fin n)
    (k : Fin m) :
    HT w s (testWait ((⟨n, m, ws⟩, x), k)) (11 * n + 21 * m + 10) fun _ t =>
      Has w ws (step T Q N (.inr (x, k))) T Q t := by
  obtain ⟨σ, rfl, rfl, rfl, h⟩ := h
  have hF' := hF.without (.inr (x, k))
  have hM : ∀ {v}, Bd M v → Bd b v := fun h => h.mono hF.le
  have hd := hw.code (hM (hF.bd.wait x k))
  have hnt : Bd b (negTime σ.net x k) := hM ((bd_neg (hF.bd.lower k)).inf
    ((bd_neg (hF.bd.upper k)).sup (hF.bd.wait x k)))
  unfold testWait
  refine rd (h.lt_wait x k) (h.wait x k) ?_
  refine cl (h.wr_wait x k (v := ⊤) (fit_top (hw.fits.of_le (by omega)))) fun _ _ h₁ => ?_
  rw [without_inr] at h₁
  refine rd (h₁.lt_act k) (h₁.act k) <| rd (h₁.lt_tgt k) (h₁.tgt k) <|
    rd (h₁.lt_low k) (h₁.low k) <| rd (h₁.lt_upp k) (h₁.upp k) ?_
  refine cl (h₁.negT (hw.succ (hM (hF'.bd.lower k)))) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (h₁.negT (hw.succ (hM (hF'.bd.upper k)))) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (minT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (rowProg_triple h₁ (hw.mono hF.le) hF'.bd x) fun _ _ h₂ => ?_
  refine cl (testWaitStep_loop (c := negTime σ.net x k) h₂ hw k (σ.net.act k)
    (fun z => hM (bd_negPart hF'.bd)) (fun z => hF.bdT z _) (fun z => hF.bdQ z k) hnt)
    fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  refine cl (maxT (a := σ.net.wait x k) (b := negTime σ.net x k) h₃) fun _ _ h₃ => ?_
  obtain ⟨rfl, h₃⟩ := h₃
  refine cl (leT h₃) fun e _ ⟨he, h₅⟩ => ?_
  have key : σ.net.quickRemove σ.T σ.Q (.inr (x, k)) = true ↔
      σ.net.wait x k = ⊤ ∨ σ.net.tgt k = x ∨ e = 1 := by
    rw [he]; exact quickRemove_inr _ _ _ x k
  simp only [BellmanFord.encodeDist_eq_one_iff]
  by_cases hq : σ.net.wait x k = ⊤ ∨ σ.net.tgt k = x ∨ e = 1
  · have hs : step σ.T σ.Q σ.net (.inr (x, k)) = σ.net.without (.inr (x, k)) :=
      ite_eq_left (key.mpr hq)
    rw [hs]
    have := Memory.FramedTriple.pure (w := w) (S := Set.univ) (c := 1) (a := ())
      (Q := fun _ t => Has w ws (σ.net.without (.inr (x, k))) σ.T σ.Q t) h₅.has
    split_ifs with h₁ h₂ h₃
    · exact this.mono (by omega) fun _ _ h => h
    · exact this.mono (by omega) fun _ _ h => h
    · exact this.mono (by omega) fun _ _ h => h
    · exact absurd hq (by simp only [h₁, h₃, or_false, false_or]; exact fun h => h₂ (congrArg _ h))
  · have hs : step σ.T σ.Q σ.net (.inr (x, k)) = σ.net := ite_eq_right (mt key.mp hq)
    push Not at hq
    have ht : ¬ ((σ.net.without (.inr (x, k))).tgt k : ℕ) = x := fun h => hq.2.1 (Fin.ext h)
    rw [hs, ite_eq_right hq.1, ite_eq_right ht, ite_eq_right hq.2.2]
    exact (h₅.wr_wait x k hd).mono (by omega) fun _ _ h₆ =>
      (congrArg (Has w ws · σ.T σ.Q _) (restore_inr σ.net x k)).mp h₆.has
end Cslib.Algorithms.WordRAM.EntryRemoval
