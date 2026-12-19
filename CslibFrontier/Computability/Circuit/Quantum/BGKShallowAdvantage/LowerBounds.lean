/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage.Defs

/-!
# Internal classical lower-bound engine for the 1D magic-square relation

Internal proof engine (privately imported by `BGKShallowAdvantage.lean`) supplying the pairwise
bad-pair counting bound (`card_bgkBadPairs_le`), the magic-square reduction (`card_bgkWins_le`),
and the general light-cone bound for canonical circuits with auxiliary random coins
(`hasLightCone_circuit_eval_append`).

## Main results

* `Cslib.Quantum.Internal.card_bgkBadPairs_le`, `Cslib.Quantum.Internal.card_bgkWins_le`:
  light-cone bad-pair bound and magic-square win count bound.
* `Cslib.Quantum.Internal.hasLightCone_circuit_eval_append`: light-cone bound for circuits with
  auxiliary random bits.
-/

public section

namespace Cslib.Quantum.Internal

open Finset

private def bgkChi (r c : Fin 3) : Bool :=
  decide (r = 2 ∧ (c = 0 ∨ c = 1))

private theorem xor3_shifted_row (a₀ a₁ : Bool) (r : Fin 3) (f : BGKPauliFrame) :
    Cslib.PCP.TwoProverGame.xor₃
      (a₀ ^^ bgkSympInner r 0 f ^^ bgkChi r 0,
       a₁ ^^ bgkSympInner r 1 f ^^ bgkChi r 1,
       (a₀ ^^ a₁) ^^ bgkSympInner r 2 f ^^ bgkChi r 2) = false := by
  have hchi : ((bgkChi r 0 ^^ bgkChi r 1) ^^ bgkChi r 2) = false := by fin_cases r <;> decide
  have hrearr := (by decide : ∀ a b s0 s1 s2 c0 c1 c2 : Bool,
    (((a ^^ s0 ^^ c0) ^^ (b ^^ s1 ^^ c1)) ^^ ((a ^^ b) ^^ s2 ^^ c2)) =
      (((s0 ^^ s1) ^^ s2) ^^ ((c0 ^^ c1) ^^ c2))) a₀ a₁
  simp only [Cslib.PCP.TwoProverGame.xor₃, hrearr, bgkSympInner_row_xor, hchi, Bool.xor_false]

private theorem xor3_shifted_col (b₀ b₁ : Bool) (c : Fin 3) (f : BGKPauliFrame) :
    Cslib.PCP.TwoProverGame.xor₃
      (b₀ ^^ bgkSympInner 0 c f ^^ bgkChi 0 c,
       b₁ ^^ bgkSympInner 1 c f ^^ bgkChi 1 c,
       ((b₀ ^^ b₁) ^^ decide (c = 2)) ^^ bgkSympInner 2 c f ^^ bgkChi 2 c) = true := by
  have hchi : ((bgkChi 0 c ^^ bgkChi 1 c) ^^ bgkChi 2 c) = !decide (c = 2) := by
    fin_cases c <;> decide
  have hrearr := (by decide : ∀ a b s0 s1 s2 c0 c1 c2 k : Bool,
    (((a ^^ s0 ^^ c0) ^^ (b ^^ s1 ^^ c1)) ^^ (((a ^^ b) ^^ k) ^^ s2 ^^ c2)) =
      (k ^^ ((s0 ^^ s1) ^^ s2) ^^ ((c0 ^^ c1) ^^ c2))) b₀ b₁
  simp only [Cslib.PCP.TwoProverGame.xor₃, hrearr, bgkSympInner_col_xor, hchi]
  cases decide (c = 2) <;> rfl

private theorem bgk_good_pair_magicSquare {N : ℕ}
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    {cone : Fin (bgkQubits N) → Finset (Fin N)}
    (hdep : ∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N)))
    {i₁ i₂ : Fin N}
    (hunc : ∀ w, ¬ (i₁ ∈ cone w ∧ i₂ ∈ cone w))
    (hA0 : i₂ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₁)))
    (hA1 : i₂ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₁)))
    (hB0 : i₁ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₂)))
    (hB1 : i₁ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₂))) :
    ∃ (ha hb : Fin 3 → Bool × Bool × Bool), ∀ r c : Fin 3,
      bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true →
      Cslib.PCP.TwoProverGame.magicSquare.accepts r c (ha r) (hb c) := by
  classical
  let zA (r : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then C (bgkInputTag N i₁ i₂ r 0) w else false
  let zB (c : Fin 3) (w : Fin (bgkQubits N)) : Bool :=
    if i₁ ∈ cone w then false else C (bgkInputTag N i₁ i₂ 0 c) w
  have hindep_c (r c : Fin 3) (w : Fin (bgkQubits N)) (hi2 : i₂ ∉ cone w) :
      C (bgkInputTag N i₁ i₂ r c) w = C (bgkInputTag N i₁ i₂ r 0) w :=
    hdep w fun s hs => by simp [bgkInputTag, show s ≠ i₂ from fun h => hi2 (h ▸ hs)]
  have hindep_r (r c : Fin 3) (w : Fin (bgkQubits N)) (hi1 : i₁ ∉ cone w) :
      C (bgkInputTag N i₁ i₂ r c) w = C (bgkInputTag N i₁ i₂ 0 c) w :=
    hdep w fun s hs => by simp [bgkInputTag, show s ≠ i₁ from fun h => hi1 (h ▸ hs)]
  have hsymp_split (r c : Fin 3) :
      bgkSympInner r c (bgkPauliFrame N i₁ i₂ (C (bgkInputTag N i₁ i₂ r c))) =
        (bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) ^^
         bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c))) :=
    bgkSympInner_pauliFrame_xor N i₁ i₂ r c fun w => by
      by_cases hi1 : i₁ ∈ cone w
      · simp only [zA, zB, hi1, ↓reduceIte, Bool.xor_false]
        exact hindep_c r c w fun h2 => hunc w ⟨hi1, h2⟩
      · simp only [zA, zB, hi1, ↓reduceIte, Bool.false_xor]
        exact hindep_r r c w hi1
  let ha (r : Fin 3) : Bool × Bool × Bool :=
    let a := bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0))
    let f := bgkPauliFrame N i₁ i₂ (zA r)
    (a.1 ^^ bgkSympInner r 0 f ^^ bgkChi r 0,
     a.2.1 ^^ bgkSympInner r 1 f ^^ bgkChi r 1,
     a.2.2 ^^ bgkSympInner r 2 f ^^ bgkChi r 2)
  let hb (c : Fin 3) : Bool × Bool × Bool :=
    let b := bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c))
    let f := bgkPauliFrame N i₁ i₂ (zB c)
    (b.1 ^^ bgkSympInner 0 c f ^^ bgkChi 0 c,
     b.2.1 ^^ bgkSympInner 1 c f ^^ bgkChi 1 c,
     b.2.2 ^^ bgkSympInner 2 c f ^^ bgkChi 2 c)
  refine ⟨ha, hb, fun r c hacc => ⟨xor3_shifted_row _ _ r _, xor3_shifted_col _ _ c _, ?_⟩⟩
  simp only [bgkAccepts, decide_eq_true_eq, bgkAliceBits, bgkBobBits,
    hindep_c r c _ hA0, hindep_c r c _ hA1, hindep_r r c _ hB0, hindep_r r c _ hB1,
    hsymp_split r c] at hacc
  have hentA : Cslib.PCP.TwoProverGame.entry₃ (ha r) c =
      (Cslib.PCP.TwoProverGame.entry₃ (bgkAliceBits N i₁ (C (bgkInputTag N i₁ i₂ r 0))) c ^^
        bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zA r)) ^^ bgkChi r c) := by fin_cases c <;> rfl
  have hentB : Cslib.PCP.TwoProverGame.entry₃ (hb c) r =
      (Cslib.PCP.TwoProverGame.entry₃ (bgkBobBits N i₂ c (C (bgkInputTag N i₁ i₂ 0 c))) r ^^
        bgkSympInner r c (bgkPauliFrame N i₁ i₂ (zB c)) ^^ bgkChi r c) := by fin_cases r <;> rfl
  rw [hentA, hentB]
  exact (by decide : ∀ a b s t k : Bool, (a ^^ b) = (s ^^ t) → (a ^^ s ^^ k) = (b ^^ t ^^ k))
    _ _ _ _ _ hacc

private theorem bgk_good_pair_win_le {N : ℕ}
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    {cone : Fin (bgkQubits N) → Finset (Fin N)}
    (hdep : ∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N)))
    {i₁ i₂ : Fin N}
    (hunc : ∀ w, ¬ (i₁ ∈ cone w ∧ i₂ ∈ cone w))
    (hA0 : i₂ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₁)))
    (hA1 : i₂ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₁)))
    (hB0 : i₁ ∉ cone (bgkTrackQubit N 0 (bgkSitePos N i₂)))
    (hB1 : i₁ ∉ cone (bgkTrackQubit N 1 (bgkSitePos N i₂))) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true).card ≤ 8 := by
  obtain ⟨ha, hb, hred⟩ := bgk_good_pair_magicSquare hdep hunc hA0 hA1 hB0 hB1
  obtain ⟨r₀, c₀, hfail⟩ := Cslib.PCP.TwoProverGame.exists_not_accepts_magicSquare ha hb
  have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      bgkAccepts N i₁ i₂ p.1 p.2 (C (bgkInputTag N i₁ i₂ p.1 p.2)) = true) ⊆
      Finset.univ.erase (r₀, c₀) :=
    Finset.subset_erase.2 ⟨Finset.subset_univ _, fun hm => hfail (hred r₀ c₀ (mem_filter.1 hm).2)⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- Predicate marking endpoint pairs coupled by a shared or cross-endpoint light-cone. -/
def bgkIsBadPair (N : ℕ) (cone : Fin (bgkQubits N) → Finset (Fin N))
    (p : Fin N × Fin N) : Prop :=
  (∃ w, p.1 ∈ cone w ∧ p.2 ∈ cone w) ∨
  p.2 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.1)) ∨
  p.2 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.1)) ∨
  p.1 ∈ cone (bgkTrackQubit N 0 (bgkSitePos N p.2)) ∨
  p.1 ∈ cone (bgkTrackQubit N 1 (bgkSitePos N p.2))

open scoped Classical in
/-- Upper bound `2 * N * L ^ 2` on the number of coupled/bad endpoint pairs for light-cone size
at most `L`. -/
theorem card_bgkBadPairs_le {N L : ℕ}
    {cone : Fin (bgkQubits N) → Finset (Fin N)} (hcard : ∀ w, (cone w).card ≤ L) :
    ((bgkValidPairs N).filter (bgkIsBadPair N cone)).card ≤ 2 * N * L ^ 2 := by
  classical
  let badPairs := (bgkValidPairs N).filter (bgkIsBadPair N cone)
  let ordPair (s j : Fin N) : Fin N × Fin N := if s < j then (s, j) else (j, s)
  let bad1 : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun w : Fin (bgkQubits N) => (cone w ×ˢ cone w).filter fun p => p.1 < p.2
  let bad2 : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin 2)).biUnion fun st =>
      (cone (bgkTrackQubit N st.2 (bgkSitePos N st.1))).image (ordPair st.1)
  have hsub : badPairs ⊆ bad1 ∪ bad2 := by
    intro p hp
    have hlt : p.1 < p.2 := (mem_filter.1 (mem_filter.1 hp).1).2
    have hnotlt : ¬ (p.2 < p.1) := lt_asymm hlt
    have h2mem (s j : Fin N) (t : Fin 2) (h : j ∈ cone (bgkTrackQubit N t (bgkSitePos N s)))
        (hord : ordPair s j = p) : p ∈ bad1 ∪ bad2 :=
      mem_union_right _ (mem_biUnion.2 ⟨(s, t), mem_univ _, mem_image.2 ⟨j, h, hord⟩⟩)
    rcases (mem_filter.1 hp).2 with ⟨w, hw1, hw2⟩ | hA0 | hA1 | hB0 | hB1
    · exact mem_union_left _ (mem_biUnion.2 ⟨w, mem_univ _,
        mem_filter.2 ⟨mem_product.2 ⟨hw1, hw2⟩, hlt⟩⟩)
    · exact h2mem p.1 p.2 0 hA0 (by simp [ordPair, hlt])
    · exact h2mem p.1 p.2 1 hA1 (by simp [ordPair, hlt])
    · exact h2mem p.2 p.1 0 hB0 (by simp [ordPair, hnotlt])
    · exact h2mem p.2 p.1 1 hB1 (by simp [ordPair, hnotlt])
  have h1 : 2 * bad1.card ≤ (bgkQubits N) * (L * (L - 1)) :=
    calc 2 * bad1.card
        ≤ 2 * ∑ w : Fin (bgkQubits N), ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
          Nat.mul_le_mul_left 2 Finset.card_biUnion_le
      _ = ∑ w : Fin (bgkQubits N), 2 * ((cone w ×ˢ cone w).filter fun p => p.1 < p.2).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _w : Fin (bgkQubits N), L * (L - 1) := Finset.sum_le_sum fun w _ => by
          rw [Finset.card_product_filter_lt, Nat.choose_two_right,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
          exact Nat.mul_le_mul (hcard w) (Nat.sub_le_sub_right (hcard w) 1)
      _ = (bgkQubits N) * (L * (L - 1)) := by simp
  have h2 : bad2.card ≤ 2 * N * L :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans (hcard _)).trans_eq (by simp [mul_comm])
  have h1' : 2 * bad1.card ≤ 4 * N * (L * (L - 1)) :=
    h1.trans (Nat.mul_le_mul_right _ (by
      unfold bgkQubits
      omega))
  have hu : badPairs.card ≤ bad1.card + bad2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htot : 2 * badPairs.card ≤ 4 * N * (L * (L - 1)) + 4 * N * L := by linarith
  change badPairs.card ≤ _
  cases L with
  | zero =>
    simp only [Nat.zero_sub, mul_zero, add_zero] at htot ⊢
    omega
  | succ k =>
    have h4 : 4 * N * ((k + 1) * (k + 1 - 1)) + 4 * N * (k + 1) = 2 * (2 * N * (k + 1) ^ 2) := by
      rw [Nat.add_sub_cancel]
      ring
    omega

open scoped Classical in
/-- Total winning inputs for `C` are at most `8 * |bgkValidPairs N| + |badPairs|`. -/
theorem card_bgkWins_le {N : ℕ}
    {C : (Fin N → BGKSiteTag) → (Fin (bgkQubits N) → Bool)}
    {cone : Fin (bgkQubits N) → Finset (Fin N)}
    (hdep : ∀ w, DependsOn (fun τ => C τ w) (cone w : Set (Fin N))) :
    ((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
        ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
          bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true).card ≤
      8 * (bgkValidPairs N).card + ((bgkValidPairs N).filter (bgkIsBadPair N cone)).card := by
  have hfib : ((bgkValidPairs N ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
        ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
          bgkAccepts N i₁ i₂ r c (C (bgkInputTag N i₁ i₂ r c)) = true).card =
      ∑ p ∈ bgkValidPairs N,
        (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
          bgkAccepts N p.1 p.2 q.1 q.2 (C (bgkInputTag N p.1 p.2 q.1 q.2)) = true).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := bgkValidPairs N) (f := Prod.fst)
      (fun x hx => (mem_product.1 (mem_filter.1 hx).1).1)]
    refine sum_congr rfl fun p hp => Finset.card_bij (fun x _ => x.2)
      (fun x hx => mem_filter.2 ⟨mem_univ _, by
        rcases x with ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩
        have h1 := (mem_filter.1 (mem_filter.1 hx).1).2
        have h2 : (i₁, i₂) = p := (mem_filter.1 hx).2
        rwa [← h2]⟩)
      (fun x₁ hx₁ x₂ hx₂ h => Prod.ext ((mem_filter.1 hx₁).2.trans (mem_filter.1 hx₂).2.symm) h)
      (fun q hq => ⟨(p, q), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hp, mem_univ q⟩,
        (mem_filter.1 hq).2⟩, rfl⟩, rfl⟩)
  rw [hfib]
  have hsplit : ∑ p ∈ bgkValidPairs N,
      (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
        bgkAccepts N p.1 p.2 q.1 q.2 (C (bgkInputTag N p.1 p.2 q.1 q.2)) = true).card ≤
    ∑ p ∈ bgkValidPairs N, (8 + if bgkIsBadPair N cone p then 1 else 0) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hb : bgkIsBadPair N cone p
    · rw [ite_eq_left hb]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [ite_eq_right hb, add_zero]
      dsimp only [bgkIsBadPair] at hb
      push Not at hb
      rcases hb with ⟨hunc, hA0, hA1, hB0, hB1⟩
      exact bgk_good_pair_win_le hdep (fun w hw => hunc w hw.1 hw.2) hA0 hA1 hB0 hB1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole]
  exact le_rfl

/-- Any canonical circuit of fan-in at most `r` and depth `c.depth` with `3 * N` tag bits and `m`
fixed auxiliary bits `ω` has light-cone size at most `max 1 r ^ c.depth`. -/
theorem hasLightCone_circuit_eval_append {σ : Cslib.Circuits.Signature} {N m r : ℕ}
    (I : Cslib.Circuits.Interpretation σ Bool)
    (c : Cslib.Circuits.Circuit σ (3 * N + m) (bgkQubits N))
    (hr : c.FanInAtMost r) (ω : Fin m → Bool) :
    HasLightCone (max 1 r ^ c.depth)
      (fun τ => c.eval I (Fin.append (bgkEncodeTags N τ) ω)) := by
  let cone (w : Fin (bgkQubits N)) : Finset (Fin N) :=
    ((c.outputSupport w).filter fun k => k.val < 3 * N).attach.image fun k =>
      ⟨k.val.val / 3, by
        have hklt := (mem_filter.1 k.property).2
        omega⟩
  refine ⟨cone, fun w => ?_, fun w τ₁ τ₂ hagree => ?_⟩
  · calc (cone w).card
        ≤ ((c.outputSupport w).filter fun k => k.val < 3 * N).attach.card := Finset.card_image_le
      _ = ((c.outputSupport w).filter fun k => k.val < 3 * N).card := Finset.card_attach
      _ ≤ (c.outputSupport w).card := Finset.card_filter_le _ _
      _ ≤ max 1 r ^ c.program.wireDepths (c.outputs w) :=
          c.program.card_wireSupport_le_pow hr (c.outputs w)
      _ ≤ max 1 r ^ c.depth :=
          Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r))
            (c.outputDepths_le_depth w)
  · exact c.program.trace_congr I (Fin.append (bgkEncodeTags N τ₁) ω)
      (Fin.append (bgkEncodeTags N τ₂) ω) (c.outputs w) fun k hk => by
        by_cases hlt : k.val < 3 * N
        · have hkeq : k = Fin.castAdd m ⟨k.val, hlt⟩ := Fin.ext rfl
          rw [hkeq, Fin.append_left, Fin.append_left]
          simp only [bgkEncodeTags]
          have hmem : (⟨k.val / 3, by omega⟩ : Fin N) ∈ cone w :=
            Finset.mem_image.2 ⟨⟨k, mem_filter.2 ⟨hk, hlt⟩⟩, Finset.mem_attach _ _, rfl⟩
          rw [hagree _ hmem]
        · have hkeq : k = Fin.natAdd (3 * N) ⟨k.val - 3 * N, by omega⟩ := by
            apply Fin.ext
            dsimp only [Fin.natAdd]
            omega
          rw [hkeq, Fin.append_right, Fin.append_right]

end Cslib.Quantum.Internal
