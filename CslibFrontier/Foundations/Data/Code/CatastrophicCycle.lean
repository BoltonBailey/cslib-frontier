/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisLinear
public import CslibFrontier.Foundations.Data.Code.ConvolutionalGenerator
public import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Zero-label cycles and catastrophic encoders

An input is a stream of vector tags. The weight counts nonzero scalar coordinates over
all times. A cycle is any finite closed path, including a self-loop. Zero-length paths
and cycles carrying only zero tags satisfy the cycle condition automatically.

## Main results

* `NoCatastrophicCycle.streamWeight_le` bounds the input weight using the number of
  states and the output weight.
* `noCatastrophicCycle_iff` equates the graph condition with a uniform weight bound
  and with non-catastrophicity of the power series response over a finite commutative ring.
* `lossless_and_noCatastrophicCycle_iff` characterizes the graph condition by ranks
  of a polynomial response at nonzero points of finite extension fields.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §14.8, equation (14.44),
  Theorem 14.7(iii), pp. 495–500, and Problem 14.31, p. 516.
-/

public section

namespace Cslib.Code.LinearStateMachine

open PowerSeries

universe u

variable {F : Type u} {k n m : ℕ} {G : LinearStateMachine F k n m}

/-- [Roth2006], §14.8, p. 496. Every cycle with zero labels has zero tags. -/
@[expose] def NoCatastrophicCycle [Semiring F] (G : LinearStateMachine F k n m) : Prop :=
  ∀ (s : Fin m → F) (u : ℕ → Fin k → F) (l : ℕ), G.state s u l = s →
    (∀ t < l, G.output s u t = 0) → ∀ t < l, u t = 0

/-- Hamming weight, counting nonzero time-coordinate pairs
([Roth2006], pp. 478–479). Unbounded weight is `⊤`. -/
@[expose] noncomputable def streamWeight [Zero F] (u : ℕ → Fin k → F) : ℕ∞ :=
  {p : ℕ × Fin k | u p.1 p.2 ≠ 0}.encard

private theorem weight_lt_top [Zero F] (u : ℕ → Fin k → F) :
    streamWeight u < ⊤ ↔ ∃ l, ∀ t ≥ l, u t = 0 := by
  rw [streamWeight, Set.encard_lt_top_iff]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (h.image Prod.fst).bddAbove
    refine ⟨l + 1, fun t ht => funext fun j => ?_⟩
    by_contra hj
    exact (Nat.not_le_of_gt ht) (hl (Set.mem_image_of_mem Prod.fst
      (show (t, j) ∈ {p : ℕ × Fin k | u p.1 p.2 ≠ 0} from hj)))
  · rintro ⟨l, hl⟩
    refine ((Set.finite_Iio l).prod (Set.finite_univ (α := Fin k))).subset ?_
    rintro ⟨t, j⟩ hj
    exact ⟨lt_of_not_ge fun ht => hj (congrFun (hl t ht) j), Set.mem_univ _⟩

section

variable [Semiring F]

/-- A vector of formal series has finite Hamming weight precisely when each coordinate
is polynomial. -/
theorem streamWeight_lt_top_iff (u : ℕ → Fin k → F) :
    streamWeight u < ⊤ ↔ ∀ j, ∃ p : Polynomial F, (p : PowerSeries F) = series u j := by
  rw [weight_lt_top]
  constructor
  · rintro ⟨l, hl⟩ j
    refine ⟨trunc l (series u j), PowerSeries.ext fun t => ?_⟩
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · rfl
    next ht => rw [coeff_series, hl t (le_of_not_gt ht), Pi.zero_apply]
  · intro h
    choose p hp using h
    refine ⟨(Finset.univ.sup fun j => (p j).natDegree) + 1, fun t ht => funext fun j => ?_⟩
    rw [← coeff_series u t j, ← hp, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ j)) ht)

private theorem state_add (G : LinearStateMachine F k n m) (s : Fin m → F)
    (u : ℕ → Fin k → F) (t i : ℕ) :
    G.state (G.state s u t) (fun j => u (t + j)) i = G.state s u (t + i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state, Nat.add_succ, state, ih]

private theorem NoCatastrophicCycle.zero_of_repeat (h : G.NoCatastrophicCycle)
    {u : ℕ → Fin k → F} {a b : ℕ} (hab : a < b) (hs : G.state 0 u a = G.state 0 u b)
    (hz : ∀ t, a ≤ t → t < b → G.output 0 u t = 0) : u a = 0 := by
  apply h (G.state 0 u a) (fun j => u (a + j)) (b - a) _ _ 0 (by omega)
  · rw [state_add, Nat.add_sub_of_le hab.le, hs]
  · intro i hi
    rw [output, state_add]
    exact hz (a + i) (by omega) (by omega)

/-- No two nonzero input positions can have the same coordinate, state and output
weight so far. This gives a uniform bound on input weight from [Roth2006], Problem
14.31(ii), p. 516, with the explicit bound `(w + 1) |F|^m k`. -/
theorem NoCatastrophicCycle.streamWeight_le [Finite F] (h : G.NoCatastrophicCycle)
    (u : ℕ → Fin k → F) {w : ℕ} (hw : streamWeight (G.output 0 u) ≤ w) :
    streamWeight u ≤ ↑((w + 1) * Nat.card ((Fin m → F) × Fin k)) := by
  classical
  let out := G.output 0 u
  let supp (t : ℕ) := ((Finset.range t) ×ˢ (Finset.univ : Finset (Fin n))).filter
    fun p => out p.1 p.2 ≠ 0
  have hm (t i : ℕ) (j : Fin n) : (i, j) ∈ supp t ↔ i < t ∧ out i j ≠ 0 := by
    simp [supp]
  have ht {a b : ℕ} {j : Fin k} (hj : u a j ≠ 0) (hab : a < b)
      (hs : G.state 0 u a = G.state 0 u b) (hc : (supp a).card = (supp b).card) : False := by
    have he : supp a = supp b := by
      refine Finset.eq_of_subset_of_card_le ?_ hc.ge
      rintro ⟨i, r⟩ hr
      exact (hm b i r).mpr ((hm a i r).mp hr |>.imp_left fun hi => hi.trans hab)
    apply hj
    refine congrFun (h.zero_of_repeat hab hs ?_) j
    intro i hi hib
    funext r
    by_contra hr
    have hb := (hm b i r).mpr ⟨hib, hr⟩
    rw [← he] at hb
    exact hi.not_gt ((hm a i r).mp hb).1
  let f (p : ℕ × Fin k) := ((supp p.1).card, G.state 0 u p.1, p.2)
  let T := (↑(Finset.range (w + 1)) : Set ℕ) ×ˢ (Set.univ : Set ((Fin m → F) × Fin k))
  have hT : T.encard = ↑((w + 1) * Nat.card ((Fin m → F) × Fin k)) := by
    rw [Set.encard_prod, Set.encard_univ, Set.encard_coe_eq_coe_finsetCard, Finset.card_range,
      ENat.card_eq_coe_natCard, Nat.cast_mul]
  rw [← hT]
  refine Set.encard_le_encard_of_injOn (f := f) ?_ ?_
  · rintro ⟨t, j⟩ _
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Set.mem_univ _⟩
    change (supp t).card ≤ w
    rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard]
    refine (Set.encard_le_encard ?_).trans hw
    rintro ⟨i, r⟩ hr
    exact ((hm t i r).mp hr).2
  · rintro ⟨a, j⟩ hj ⟨b, r⟩ hr he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨hc, hs, rfl⟩ := he
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (ht hj hab hs hc).elim
    · rfl
    · exact (ht hr hba hs.symm hc.symm).elim

end

section

variable [CommRing F]

/-- A zero-labelled cycle can be repeated forever after a path from zero to its
starting state. Its tags must all vanish when the response is non-catastrophic. -/
theorem noCatastrophicCycle_of_nonCatastrophic
    (hreach : ∀ s, ∃ v a, G.state 0 v a = s)
    (h : NonCatastrophic G.response) : G.NoCatastrophicCycle := by
  intro s u l hcycle hout t ht
  obtain ⟨v, a, hv⟩ := hreach s
  let x (i : ℕ) := if i < a then v i else u ((i - a) % l)
  have hx (i : ℕ) : x (a + i) = u (i % l) := by simp [x]
  have hl : 0 < l := by omega
  have hs (i : ℕ) : G.state 0 x (a + i) = G.state s u (i % l) := by
    induction i with
    | zero =>
      rw [Nat.add_zero, Nat.zero_mod, state, ← hv]
      exact G.state_congr fun _ hi => ite_eq_left hi
    | succ i ih =>
      rw [Nat.add_succ, state, ih, hx, ← state, ← Nat.mod_add_mod]
      have hlt := Nat.mod_lt i hl
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hi | hi
      · rw [Nat.mod_eq_of_lt hi]
      · rw [hi, show i % l + 1 = l from hi, Nat.mod_self, hcycle, state]
  have hy : streamWeight (G.output 0 x) < ⊤ := by
    refine (weight_lt_top _).mpr ⟨a, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [output, hs, hx]
    exact hout (i % l) (Nat.mod_lt i hl)
  have hp := (streamWeight_lt_top_iff _).mp hy
  rw [G.series_output_zero] at hp
  obtain ⟨N, hN⟩ := (weight_lt_top x).mp ((streamWeight_lt_top_iff x).mpr (h _ hp))
  have hle := Nat.le_mul_of_pos_left N hl
  have he := hN (a + (t + l * N)) (by omega)
  rwa [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht] at he

/-- [Roth2006], Problem 14.31, p. 516. Conditions (i), (ii) and (iii) are equivalent.
Reachability of all states from zero suffices in place of irreducibility, and the proof
does not require losslessness. Streams represent every power series vector by
`series_surjective`, with output given by `series_output_zero`. -/
theorem noCatastrophicCycle_iff [Finite F] (hreach : ∀ s, ∃ v a, G.state 0 v a = s) :
    (G.NoCatastrophicCycle ↔ ∀ w : ℕ, ∃ N : ℕ, ∀ u,
      streamWeight (G.output 0 u) ≤ w → streamWeight u ≤ N) ∧
    (G.NoCatastrophicCycle ↔ NonCatastrophic G.response) := by
  let B := ∀ w : ℕ, ∃ N : ℕ, ∀ u,
    streamWeight (G.output 0 u) ≤ w → streamWeight u ≤ N
  have h₁ : G.NoCatastrophicCycle → B :=
    fun h w => ⟨_, fun u hw => h.streamWeight_le u hw⟩
  have h₂ : B → NonCatastrophic G.response := by
    intro h v hv
    obtain ⟨u, rfl⟩ := series_surjective v
    rw [← series_output_zero] at hv
    have ho := (streamWeight_lt_top_iff _).mpr hv
    obtain ⟨N, hN⟩ := h (streamWeight (G.output 0 u)).toNat
    exact (streamWeight_lt_top_iff u).mp
      ((hN u (ENat.natCast_toNat ho.ne).ge).trans_lt (ENat.natCast_lt_top N))
  have h₃ := noCatastrophicCycle_of_nonCatastrophic hreach
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂ ∘ h₁, h₃⟩⟩

end

open Matrix in
/-- Subtracting two paths with the same endpoints and labels gives a zero-labelled
cycle. The cycle condition therefore implies losslessness. -/
theorem NoCatastrophicCycle.lossless [Ring F] (h : G.NoCatastrophicCycle) :
    G.encoder.Lossless := by
  apply G.encoder_lossless_iff.mpr
  intro s u v l hs hy t ht
  have hd (i : ℕ) : G.state 0 (u - v) i = G.state s u i - G.state s v i := by
    induction i with
    | zero => simp [state]
    | succ i ih =>
      rw [state, state, state, ih, Pi.sub_apply, sub_vecMul, sub_vecMul, sub_add_sub_comm]
  apply sub_eq_zero.mp
  refine h 0 (u - v) l (by rw [hd, hs, sub_self]) ?_ t ht
  intro i hi
  rw [output, hd, Pi.sub_apply, sub_vecMul, sub_vecMul, sub_add_sub_comm]
  exact sub_eq_zero.mpr (hy i hi)

variable [Field F]

/-- [Roth2006], Theorem 14.7(iii), p. 500. For a polynomial response over a finite
field, losslessness and the zero-label cycle condition are equivalent to full row
rank at every nonzero point of every finite extension. Only reachability from zero
is needed from irreducibility. -/
theorem lossless_and_noCatastrophicCycle_iff [Finite F]
    (hreach : ∀ s, ∃ v a, G.state 0 v a = s)
    (A : Matrix (Fin k) (Fin n) (Polynomial F))
    (hA : G.response = A.map Polynomial.coeToPowerSeries.ringHom) :
    G.encoder.Lossless ∧ G.NoCatastrophicCycle ↔
      ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] (x : K), x ≠ 0 →
        (A.map (Polynomial.aeval x)).rank = k := by
  rw [and_iff_right_of_imp NoCatastrophicCycle.lossless, (noCatastrophicCycle_iff hreach).2,
    hA, nonCatastrophic_iff_fullRank_eval]
  simp

-- When each label equals its tag, the zero-labelled loop at zero has only zero tags.
private example : (⟨0, 1, 0, 1⟩ : LinearStateMachine F 1 1 1).NoCatastrophicCycle := by
  intro s u l _ h t ht
  simpa [output] using h t ht

-- With label equal to tag minus state, the loop at state one carries a nonzero tag.
private example : ¬ (⟨0, 1, -1, 1⟩ : LinearStateMachine F 1 1 1).NoCatastrophicCycle := by
  intro h
  have he := h 1 (fun _ => 1) 1 (by simp [state]) (by
    intro i hi
    rw [Nat.lt_one_iff.mp hi]
    simp [output, state, Matrix.vecMul_neg]) 0 (by decide)
  exact one_ne_zero (congrFun he 0)

end Cslib.Code.LinearStateMachine
