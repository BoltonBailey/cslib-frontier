/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankelWitnessTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.WitnessReads
import CslibFrontier.Computability.Circuit.Frontier.Layouts.CappedCompression
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Data.Nat.IntermediateValue
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Explicit shifted Hankel forms against existential circuits

For fixed positive degree `d`, choose the column count so that the visible seed overhead,
even after multiplication by `d`, is a small fraction of the data length. The preliminary
choice `24 + 2 ⌈log₂ d⌉` is an upper bound on the required shift bits. Using that bound
to size the seed lets us round the sufficient column count up to a power of two just once,
reducing it from quadratic to order `d (1 + log d)`. One layout then
works for the entire distribution of visible inputs. The proof pays for the mean binomial
tail of the number of accepting witnesses. A circuit missing many data coordinates is
handled by a cut of unread coordinates, without charging for its witnesses.

If every accepting input has more than `d` witnesses, the same argument applied to the
empty set controls the bias. In the other case, the witness-read bound charges all but
`⌊log₂ d⌋` hidden bits against cycle rank. Only data reads need to be bisected. Mark their vertices
and compress the graph into connected blocks containing at most one mark each.
The quotient has order linear in the data length and cycle rank, even for arbitrarily long
witnesses. Its layout yields the required cut without sweeping the inside of any block.

## Main results

* `Cslib.Circuits.Frontier.eventually_abs_correlation_shiftedHankelWitnessFamily_le_best`
  gives the pointwise best residual bound at every sufficiently large input length for the
  explicit family, with no linear cap on total binary gates.
-/

public section

namespace Cslib.Circuits.Frontier

open Asymptotics Cslib.ForMathlib.Asymptotics Filter Matrix Set

universe v

private theorem eventually_witness_width {d : ℕ} (hd : 1 ≤ d) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      ∀ s N a w : ℕ, G.cycleRank + n + w ≤ s + 1 + Nat.log 2 d + a →
      G.cycleRank + Nat.card V ≤ L * n →
      (d : ℝ) * ((s : ℝ) - w - N) ≤ 90001 / 50000 * N →
      (d : ℝ) * ((N : ℝ) - n) ≤ (n : ℝ) / 600000 →
      (d : ℝ) * a ≤ (n : ℝ) / 600000 →
      ∃ π : Layout V, ((G.width π + 1) * d + d + 3 : ℕ) ≤ (4999989 / 10000000 : ℝ) * n := by
  let η : ℝ := (1 / 1000000000) / d / (L + 1 : ℝ)
  have hη : 0 < η := by positivity
  have hηd : (d : ℝ) * η * (L + 1 : ℝ) = 1 / 1000000000 := by
    have : (d : ℝ) ≠ 0 := by positivity
    dsimp only [η]
    field_simp
  obtain ⟨C, hC⟩ := layoutBound_pairBound η hη
  filter_upwards [eventually_const_le_mul ((d : ℝ) * (C + 1 + (Nat.log 2 d : ℝ)) + 2 * d + 5)
    (show (0 : ℝ) < 1 / 10000000 by norm_num)] with n hbudget
  intro V E _ _ G hconn hloop hdeg s N a w hcycle hV hsize hseed ha
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  have hN : (N : ℝ) ≤ n + (n : ℝ) / 600000 := by
    rcases le_total (N : ℝ) n with h | h
    · linarith
    · cast_nlinarith only [hd, hseed, h]
  have hβ : (d : ℝ) * G.cycleRank ≤
      18000264 / 10000000 * n + d * (1 + (Nat.log 2 d : ℝ)) := by
    cast_linarith only [mul_le_mul_of_nonneg_left (by exact_mod_cast hcycle :
        (G.cycleRank : ℝ) + n + w ≤ s + 1 + (Nat.log 2 d : ℝ) + a) (Nat.cast_nonneg d),
      ha, hseed, hN, hsize]
  unfold Gaussian.PairBound.pairBoundCoefficient at hπ
  cast_linarith only [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d), hβ, hd, hbudget,
    mul_le_mul_of_nonneg_left (by exact_mod_cast hV.trans (Nat.mul_le_mul_right n (Nat.le_succ L)) :
      (G.cycleRank : ℝ) + Nat.card V ≤ (L + 1 : ℝ) * n) (by positivity : 0 ≤ (d : ℝ) * η),
    congrArg (· * (n : ℝ)) hηd,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (Nat.log 2 d))]

private theorem read_count {n : ℕ} {V E : Type} (D : Network Bool (Fin n) V E)
    (S : Finset V) :
    ∑ v ∈ S, (D.readAt v).ncard = (D.readIn S).ncard := by
  classical
  have h := Set.sum_ncard_fiber_mem D.site (S.image some) (toFinite _)
  rw [Finset.sum_image (fun _ _ _ _ => Option.some.inj)] at h
  simpa only [Network.readAt, Network.readIn, Finset.mem_coe, Finset.mem_image, eq_comm] using h

private theorem exists_data_bisection {n r : ℕ} {V E : Type} [Finite V] [Finite E]
    (D : Network Bool (Fin n) V E)
    (Q : D.toMultigraph.CappedCompression (fun v => (D.readAt v).ncard) 3 1)
    (π : Layout Q.blocks) (hr : r ≤ D.read.ncard) :
    ∃ L : Set V, (D.readIn L).ncard = r ∧
      (D.edgeCut L).ncard ≤ Q.quotient.width π := by
  classical
  let _ := Fintype.ofFinite V
  let T := fun t => (π.initial t).toFinset
  let a := fun t => ∑ B ∈ T t, Q.blockWeight B
  have htotal : a (Nat.card Q.blocks) = D.read.ncard := by
    have hT : T (Nat.card Q.blocks) = Finset.univ := by
      simp only [T, π.initial_of_card_le le_rfl, Set.toFinset_univ]
    dsimp only [a]
    rw [hT, Q.sum_blockWeight_univ, read_count D, Finset.coe_univ]
    rfl
  obtain ⟨t, -, ht⟩ := Cslib.ForMathlib.Nat.exists_eq_of_forall_le_add_one (a := a)
    (by simp [a, T]) (hr.trans_eq htotal.symm) fun t ht => by
      have hT : T (t + 1) = insert (π.symm ⟨t, ht⟩) (T t) :=
        Finset.ext fun _ => by simp [T, π.initial_succ ht]
      dsimp only [a]
      rw [hT, Finset.sum_insert (by simp [T, Layout.mem_initial])]
      exact (Nat.add_comm _ _).trans_le (Nat.add_le_add_left (Q.blockWeight_le _) _)
  refine ⟨Q.blockOf ⁻¹' π.initial t, ?_, ?_⟩
  · unfold a at ht
    rw [Q.sum_blockWeight_eq, read_count D] at ht
    simpa only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      preimage] using ht
  · rw [Q.ncard_edgeCut_preimage]
    exact Q.quotient.ncard_frontier_le_width π t

private theorem exists_rows_of_le {b N M : ℕ}
    (hN : (2 ^ b + b + 2) * (M + (2 ^ b + b + 2)) ≤ N) :
    let m := N / (2 ^ b + b + 2)
    let u := N - (m * 2 ^ b + (m * b + (m + m - 1)))
    M ≤ m ∧ u ≤ m := by
  intro m u
  have hp : 0 < 2 ^ b + b + 2 := Nat.succ_pos _
  have hm : M + (2 ^ b + b + 2) ≤ m := (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_comm _ _ ▸ hN)
  have ht := Nat.mod_lt N hp
  have he : m * (2 ^ b + b + 2) + N % (2 ^ b + b + 2) = N := Nat.div_add_mod' _ _
  rw [Nat.mul_add, Nat.mul_add] at he
  omega

private theorem shift_bits_suffice {d p : ℕ} (hd : d ≤ 2 ^ p) :
    600000 * d * ((24 + 2 * p) + 3) ≤ 2 ^ (24 + 2 * p) := by
  have hb : (24 + 2 * p) + 3 ≤ 27 * 2 ^ p := by
    have : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  calc 600000 * d * ((24 + 2 * p) + 3)
      ≤ 600000 * 2 ^ p * (27 * 2 ^ p) := by gcongr
    _ = 600000 * 27 * (2 ^ p * 2 ^ p) := by ring
    _ ≤ 2 ^ 24 * (2 ^ p * 2 ^ p) := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (24 + 2 * p) := by rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]

private theorem witness_rank_budget_split {l m B w : ℕ} (hm : 100000000 ≤ m)
    (hB : 600000 ≤ B) (hl : 3000000 * l ≤ m)
    (hw : (w : ℝ) ≤ 4999989 / 10000000 * ((m * B : ℕ) : ℝ)) :
    w + 2 * l ≤ B * (m / 2 - 3 * l - (m / 100000000 + 1)) := by
  let q := m / 100000000 + 1
  have hq : 100000000 * q ≤ m + 100000000 := by
    unfold q
    have := Nat.div_mul_le_self m 100000000
    omega
  have hr : m ≤ 2 * (m / 2 - 3 * l - q) + 6 * l + 2 * q + 1 := by omega
  have h : 10000000 * w ≤ 4999989 * (m * B) := by
    exact_mod_cast (show (10000000 : ℝ) * w ≤ 4999989 * ((m * B : ℕ) : ℝ) by linarith)
  linarith only [h, Nat.mul_le_mul_right B hr, Nat.mul_le_mul_right B hl,
    Nat.mul_le_mul_right B hm, Nat.mul_le_mul_right l hB,
    Nat.mul_le_mul_right B hq, Nat.zero_le B]

private theorem witness_sizes_aux {m l b q : ℕ} {γ : ℝ}
    (hl : 3000000 * l ≤ m) (hsub : 3 * l + q ≤ m / 2)
    (hu : m * γ ≤ 2 * (l : ℝ) + q) :
    5 * l * 2 ^ b ≤ m * 2 ^ b / 2 ∧
    (↑(m / 2 - 3 * l - q + l) + m * γ) * (2 : ℝ) ^ b ≤
      (↑(m * 2 ^ b / 2 : ℕ) : ℝ) := by
  have hh : m / 2 * 2 ^ b ≤ m * 2 ^ b / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (Nat.mul_right_comm _ _ _ ▸ Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
  refine ⟨(Nat.mul_le_mul_right _ (show 5 * l ≤ m / 2 by omega)).trans hh,
    le_trans ?_ (Nat.cast_le.mpr hh)⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  cast_linarith [show (m / 2 - 3 * l - q + l : ℕ) + 2 * l + q = m / 2 by omega]

private theorem witness_error_of_rate {m b N l : ℕ} {r e : ℝ} (hr : 0 ≤ r)
    (hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m))
    (hinv : 3 / 2 * (r * m) + (b + 2 : ℝ) ≤ l)
    (he : e ≤ -(3 / 2 * (r * m) + (b + 2 : ℝ))) :
    (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp e + (2 ^ l)⁻¹) ≤
      (2 : ℝ) ^ (-(r / 2 ^ b) * N) := by
  let y := -(3 / 2 * (r * m))
  have hy : y ≤ -(r / 2 ^ b) * N := by
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hr, hN]
  have hz : y - (b + 2 : ℝ) ≤ 0 := by
    dsimp only [y]
    nlinarith only [hr, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) b]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let A := (2 : ℝ) ^ (y - (b + 2 : ℝ))
  have ha : (2 ^ l : ℝ)⁻¹ ≤ A := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    · norm_num
    · dsimp only [y]
      linarith
  have he'' : Real.exp e ≤ A := by
    dsimp only [A]
    rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    dsimp only [y] at *
    nlinarith only [he, hz, hlog]
  calc (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp e + (2 ^ l)⁻¹)
      ≤ 2 ^ b * (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp e + (2 ^ l)⁻¹) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    _ ≤ 2 ^ b * (4 * A) := by nlinarith only [ha, he'', show (0 : ℝ) ≤ 2 ^ b by positivity]
    _ = (2 : ℝ) ^ y := by
        dsimp only [A]
        rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast]
        norm_num
        field_simp
    _ ≤ (2 : ℝ) ^ (-(r / 2 ^ b) * N) := by gcongr; norm_num

private theorem witness_error_bounds {m b N l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hsmall : γ ≤ 1 / 3000000)
    (hl : m * γ ≤ 2 * (l : ℝ)) (hm : 2 * (b + 2 : ℝ) ≤ γ ^ 2 * m)
    (hbal : 2 * (b + 2 : ℝ) ≤ (1 / 100000000 : ℝ) ^ 2 * m)
    (hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m)) :
    let E := fun r e : ℝ => (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp e + (2 ^ l)⁻¹) ≤
      (2 : ℝ) ^ (-(r / 2 ^ b) * N)
    E (γ ^ 2) (-2 * m * γ ^ 2) ∧ E (γ / 10000000000) (-(l : ℝ) / 2) ∧
      E (γ / 10000000000) (-2 * m * (1 / 100000000 : ℝ) ^ 2) := by
  intro E
  have hs := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ γ * m by positivity)
  have hsm := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg m)
  have hq := mul_le_mul_of_nonneg_right (hsmall.trans (by norm_num : (1 : ℝ) / 3000000 ≤ 1 / 4))
    (show 0 ≤ γ * m by positivity)
  have hb : 5 * (b + 2 : ℝ) ≤ γ * m := by nlinarith only [hm, hs]
  have hi : 3 / 2 * (γ / 10000000000 * (m : ℝ)) + (b + 2 : ℝ) ≤ l / 2 := by
    nlinarith only [hl, hb]
  exact ⟨witness_error_of_rate (sq_nonneg γ) hN (by nlinarith only [hm, hl, hq]) (by nlinarith),
    witness_error_of_rate (by positivity) hN (by nlinarith [hi, Nat.cast_nonneg (α := ℝ) l])
      (by linarith only [hi]),
    witness_error_of_rate (by positivity) hN (by nlinarith [hi, Nat.cast_nonneg (α := ℝ) l])
      (by nlinarith only [hsm, hbal])⟩

private theorem eventually_witness_cut {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k w a s : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ ((n + k) + w) 1), c.FanInAtMost 2 →
      (Compiler.graph c).cycleRank + (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + w ≤
        s + 1 + Nat.log 2 d →
      (d : ℝ) * ((s : ℝ) - w - ↑(n + k : ℕ)) ≤ 90001 / 50000 * ↑(n + k : ℕ) →
      600000 * d * k ≤ n → (d : ℝ) * a ≤ (n : ℝ) / 600000 → a ≤ n / 2 →
      (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).read)ᶜ.ncard < a →
      ∃ L : Set (Compiler.Vertex c),
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard = n / 2 ∧
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3 : ℕ) ≤
          (4999989 / 10000000 : ℝ) * n := by
  filter_upwards [eventually_witness_width hd 32,
    eventually_ge_atTop (Nat.log 2 d + 4)] with n hw hn
  intro k w a s σ I Acc c hfan hc hs hk ha hhalf hmiss
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  let D : Network Bool (Fin n) (Compiler.Vertex c) (Compiler.Edge c) :=
    (N.reindex finSumFinEquiv.symm).hide
  have hsite (v) : (D.readAt v).ncard ≤ 1 := by
    refine (Network.ncard_readAt_hide_le _ v).trans ?_
    rw [Network.ncard_readAt_reindex]
    exact Compiler.ncard_readAt_hiddenNetwork_le c I (fun _ => Acc) v
  have hi : D.read.ncard ≤ N.read.ncard := Set.ncard_le_ncard_of_injOn (Fin.castAdd k)
    (fun _ h => h) (Fin.castAdd_injective n k).injOn
  have hr : D.read.ncard + D.readᶜ.ncard = n :=
    (ncard_add_ncard_compl D.read).trans (Nat.card_fin _)
  change D.readᶜ.ncard < a at hmiss
  change D.cycleRank + N.read.ncard + w ≤ s + 1 + Nat.log 2 d at hc
  classical
  let _ := Fintype.ofFinite (Compiler.Vertex c)
  have hsum : ∑ v, (D.readAt v).ncard = D.read.ncard := by
    rw [read_count D, Finset.coe_univ]
    rfl
  obtain ⟨Q, hconn, hβ, hcard⟩ := Multigraph.CappedCompression.exists_unit_quotient
    (G := D.toMultigraph) (Compiler.connected c) (Compiler.maxDegreeLE le_rfl hfan) hsite
  rw [hsum] at hcard
  have hV : Q.quotient.cycleRank + Nat.card Q.blocks ≤ 32 * n := by
    have hk0 := Nat.mul_le_mul_right k (show 1 ≤ 600000 * d by omega)
    have hsize : s ≤ w + 3 * (n + k) := by
      suffices (s : ℝ) ≤ w + 3 * (↑(n + k : ℕ) : ℝ) by exact_mod_cast this
      rcases le_or_gt 0 ((s : ℝ) - w - ↑(n + k : ℕ)) with h | h <;>
        cast_nlinarith only [hd, hs, h]
    omega
  have hk' : (d : ℝ) * (↑(n + k : ℕ) - (n : ℝ)) ≤ (n : ℝ) / 600000 := by
    cast_linarith only [hk]
  obtain ⟨π, hπ⟩ := hw _ _ Q.quotient hconn Q.quotient_loopless
    Q.quotient_maxDegreeLE s (n + k) a w (by omega) hV hs hk' ha
  obtain ⟨L, hl, hw'⟩ := exists_data_bisection D Q π (r := n / 2) (by omega)
  exact ⟨L, hl, le_trans (by gcongr; exact hw') hπ⟩

private theorem witness_seed_budget {m b u d : ℕ} (hu : u ≤ m)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) :
    600000 * d * (m * b + (m + m - 1 + u)) ≤ m * 2 ^ b := by
  calc 600000 * d * (m * b + (m + m - 1 + u))
      ≤ 600000 * d * (m * (b + 3)) := by
        gcongr
        rw [Nat.mul_add]
        omega
    _ = m * (600000 * d * (b + 3)) := by ring
    _ ≤ m * 2 ^ b := by gcongr

private theorem witness_gap {w r l : ℕ} (hw : w + 2 * l ≤ r) :
    (2 : ℝ) ^ w ≤ ((2 ^ l : ℝ)⁻¹) ^ 2 * 2 ^ r := by
  rw [inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add, mul_comm l]
  exact pow_le_pow_right₀ one_le_two hw

private theorem witness_row_setup {d b m u N : ℕ} {γ : ℝ} (hd : 1 ≤ d)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) (hu : u ≤ m)
    (hNdef : N = m * 2 ^ b + (m * b + (m + m - 1 + u)))
    (he : (d : ℝ) * γ = 1 / 3000000) (hmγ : 2 ≤ γ * m) :
    let l := ⌊γ * m⌋₊
    let k := m * b + (m + m - 1 + u)
    600000 * d * k ≤ m * 2 ^ b ∧ 600000 ≤ 2 ^ b ∧
      (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m) ∧
      1 ≤ l ∧ 3000000 * l ≤ m ∧ m * γ ≤ 2 * (l : ℝ) ∧
        (d : ℝ) * ↑(5 * l * 2 ^ b : ℕ) ≤ (↑(m * 2 ^ b : ℕ) : ℝ) / 600000 := by
  dsimp only
  let k := m * b + (m + m - 1 + u)
  let l := ⌊γ * m⌋₊
  have hk : 600000 * d * k ≤ m * 2 ^ b := witness_seed_budget hu hb
  have hB : 600000 ≤ 2 ^ b := by
    have := Nat.mul_le_mul_left 600000 hd
    exact le_trans (by omega) ((Nat.le_mul_of_pos_right _ (by omega : 0 < b + 3)).trans hb)
  have hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m) := by
    have hk' : 2 * k ≤ m * 2 ^ b := (Nat.mul_le_mul_right k (by omega)).trans hk
    rw [hNdef]
    change (↑(m * 2 ^ b + k : ℕ) : ℝ) ≤ _
    cast_linarith only [hk']
  have hlo : (l : ℝ) ≤ γ * m := Nat.floor_le (by linarith)
  have hhi : γ * m < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdl : (d : ℝ) * l ≤ (m : ℝ) / 3000000 := by
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg d), congrArg (· * (m : ℝ)) he]
  refine ⟨hk, hB, hN, ?_, ?_, by linarith only [hhi, hmγ], ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ l by linarith only [hhi, hmγ])
  · exact_mod_cast (show (3000000 : ℝ) * l ≤ m by cast_nlinarith only [hdl, hd])
  · cast_linarith only [mul_le_mul_of_nonneg_right hdl (by positivity : 0 ≤ (2 : ℝ) ^ b)]

private theorem witness_unread_best {m b u l : ℕ} {γ : ℝ}
    (T : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool))
    (R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u)))))
    (hdep : DependsOn (· ∈ T) R) (hγ : 0 ≤ γ) (hB : 600000 ≤ 2 ^ b) (hl : 1 ≤ l)
    (hR : 5 * l * 2 ^ b ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ.ncard)
    (hhalf : 5 * l * 2 ^ b ≤ m * 2 ^ b / 2)
    (hu : m * γ ≤ 2 * (l : ℝ))
    (hquad : (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ l)⁻¹) ≤
      (2 : ℝ) ^ (-(γ ^ 2 / 2 ^ b) * (↑(m * 2 ^ b + (m * b + (m + m - 1 + u))) : ℝ)))
    (hsparse : (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹) ≤
      (2 : ℝ) ^ (-((γ / 10000000000) / 2 ^ b) *
        (↑(m * 2 ^ b + (m * b + (m + m - 1 + u))) : ℝ))) :
    |correlation (shiftedHankelTarget m b u) T| ≤ min
      ((2 : ℝ) ^ (-(γ ^ 2 / 2 ^ b) * (↑(m * 2 ^ b + (m * b + (m + m - 1 + u))) : ℝ)))
      ((2 : ℝ) ^ (-((γ / 10000000000) / 2 ^ b) *
        (↑(m * 2 ^ b + (m * b + (m + m - 1 + u))) : ℝ))) := by
  have hq : 0 ≤ (2 ^ l : ℝ)⁻¹ := by positivity
  have hsmall : (↑(2 * l + l) + m * γ) * (2 : ℝ) ^ b ≤
      (↑(5 * l * 2 ^ b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    cast_linarith [hu]
  have hsmall' : (2 * (l + l) : ℝ) * (2 : ℝ) ^ b ≤
      (↑(5 * l * 2 ^ b : ℕ) : ℝ) := by
    cast_nlinarith only [show (0 : ℝ) ≤ (l : ℝ) * (2 : ℝ) ^ b by positivity]
  have hg := witness_gap (w := 1) (l := l) (r := 2 ^ b * (2 * l))
    ((show 1 + 2 * l ≤ 600000 * (2 * l) by omega).trans (Nat.mul_le_mul_right _ hB))
  have hg' := witness_gap (w := 1) (l := l) (r := 2 ^ b * l)
    ((show 1 + 2 * l ≤ 600000 * l by omega).trans (Nat.mul_le_mul_right _ hB))
  have H := abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread
    (m := m) (b := b) (u := u) hdep hγ hq (2 * l) l _ hhalf hR hsmall (by simpa using hg)
  have H' := abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_mul
    (m := m) (b := b) (u := u) hdep hq l l _ hhalf hR hsmall' (by simpa using hg')
  have he : -(↑(l + l) : ℝ) / 4 = -(l : ℝ) / 2 := by push_cast; ring
  exact le_min (H.trans hquad) (H'.trans (by rw [he]; exact hsparse))

private theorem eventually_witness_rows_best {d b : ℕ} (hd : 1 ≤ d)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ m →
      let N := m * 2 ^ b + (m * b + (m + m - 1 + u))
      ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
        (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
        (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
        ∀ δ : ℝ,
        (∑ x : Fin N → Bool,
          (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
            δ * 2 ^ N →
        let A := |correlation (shiftedHankelTarget m b u)
          {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}|
        A ≤ 2 * δ + min
          ((2 : ℝ) ^ (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ b) * N))
          ((2 : ℝ) ^ ((-((((1 / 3000000 : ℝ) / d) / 10000000000) / 2 ^ b)) * N)) := by
  let γ : ℝ := (1 / 3000000) / d
  have hγ : 0 < γ := by positivity
  have he : (d : ℝ) * γ = 1 / 3000000 := by
    have : (d : ℝ) ≠ 0 := by positivity
    dsimp only [γ]
    field_simp
  have hγsmall : γ ≤ 1 / 3000000 := div_le_self (by norm_num) (by exact_mod_cast hd)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_witness_cut.{v} hd)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 100000000,
    eventually_const_le_mul 2 hγ,
    eventually_const_le_mul (2 * (b + 2 : ℝ)) (by positivity : 0 < γ ^ 2),
    eventually_const_le_mul (2 * (b + 2 : ℝ)) (by positivity : 0 < (1 / 100000000 : ℝ) ^ 2)]
      with m hm hm' hmγ hmγ' hmbalanced
  intro u hu N w σ I Acc c hfan hs δ ht
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ =>
    Nat.cast_nonneg _).trans ht) (by positivity)
  let l := ⌊γ * m⌋₊
  let k := m * b + (m + m - 1 + u)
  let q := m / 100000000 + 1
  obtain ⟨hk, hB, hN, hl, hlow, hu', ha⟩ := witness_row_setup hd hb hu rfl he hmγ
  have hsub : 3 * l + q ≤ m / 2 := by
    dsimp only [q]
    omega
  obtain ⟨hhalf, hlarge⟩ := witness_sizes_aux (b := b) (q := q) hlow hsub
    (hu'.trans (le_add_of_nonneg_right (Nat.cast_nonneg q)))
  obtain ⟨-, hlarge'⟩ := witness_sizes_aux (b := b) (q := q)
    (γ := 1 / 100000000) hlow hsub
      (by
        have hq : m < 100000000 * q := by
          dsimp only [q]
          have := Nat.mod_lt m (by omega : 0 < 100000000)
          omega
        cast_linarith only [hq])
  obtain ⟨hquadratic, hsparseError, hbalancedError⟩ :=
    witness_error_bounds hγ hγsmall hu' hmγ' hmbalanced hN
  let A := Compiler.hiddenNetwork c I fun _ => Acc
  rcases correlation_or_cycleRank_of_witnessTail c I Acc hfan (shiftedHankelTarget m b u) d hd ht
    with hbias | hcycle
  · have H := witness_unread_best ∅ ∅ (fun _ _ _ => rfl) hγ.le hB hl
      (by simpa using hhalf.trans (Nat.div_le_self _ _)) hhalf hu' hquadratic hsparseError
    exact hbias.trans (by linarith only [H])
  by_cases hr : 5 * l * 2 ^ b ≤ (Fin.castAdd k ⁻¹' A.read)ᶜ.ncard
  · have H := witness_unread_best A.accepted A.read A.dependsOn_read hγ.le hB hl hr hhalf hu'
      hquadratic hsparseError
    simp only [A, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at H
    exact H.trans (by linarith)
  obtain ⟨L, hL, hw⟩ := hM _ (hm.trans (Nat.le_mul_of_pos_right _ (by positivity))) k w _
    c.multiarySize σ I Acc c hfan hcycle hs hk ha hhalf (lt_of_not_ge hr)
  let D := Fin.castAdd k ⁻¹' A.readIn L
  have hc : D.ncard + Dᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl D).trans (Nat.card_fin _)
  change D.ncard = m * 2 ^ b / 2 at hL
  have hcut (r : ℝ) (hr : 0 ≤ r) (hsize :
      (↑(m / 2 - 3 * l - q + l) + m * r) * (2 : ℝ) ^ b ≤
        (↑(m * 2 ^ b / 2 : ℕ) : ℝ)) :=
    abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut c I Acc L hr (by positivity)
      (m / 2 - 3 * l - q) l hd (hsize.trans (Nat.cast_le.mpr hL.ge))
      (hsize.trans (Nat.cast_le.mpr (show m * 2 ^ b / 2 ≤ Dᶜ.ncard by omega))) ht
      (witness_gap (witness_rank_budget_split hm' hB hlow hw))
  have H := hcut γ hγ.le hlarge
  have H' := hcut (1 / 100000000) (by norm_num) hlarge'
  rw [add_min]
  exact le_min (H.trans (by linarith only [hquadratic])) (H'.trans (by rw [add_assoc]; gcongr))

/-- Number of shift bits per row for the explicit target at witness degree `d`.
The column count rounds `600000 d (27 + 2 ⌈log₂ d⌉)` up to a power of two for positive `d`. -/
@[expose] def witnessShiftBits (d : ℕ) : ℕ :=
  Nat.clog 2 (600000 * d * (24 + 2 * Nat.clog 2 d + 3))

private theorem witnessShiftBits_budget (d : ℕ) :
    600000 * d * (witnessShiftBits d + 3) ≤ 2 ^ witnessShiftBits d := by
  have h : witnessShiftBits d ≤ 24 + 2 * Nat.clog 2 d :=
    Nat.clog_le_of_le_pow (shift_bits_suffice (Nat.le_pow_clog (by decide : 1 < 2) d))
  exact (Nat.mul_le_mul_left (600000 * d) (Nat.add_le_add_right h 3)).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The visible target for degree `d`. Fill every complete row, then pad the suffix. -/
@[expose] def shiftedHankelWitnessFamily (d N : ℕ) : Set (BitString N) :=
  let b := witnessShiftBits d
  let m := N / (2 ^ b + b + 2)
  let u := N - (m * 2 ^ b + (m * b + (m + m - 1)))
  let h : m * 2 ^ b + (m * b + (m + m - 1 + u)) = N := by
    have ht : m * (2 ^ b + b + 2) ≤ N := Nat.div_mul_le_self _ _
    rw [Nat.mul_add, Nat.mul_add] at ht
    omega
  {x | x ∘ Fin.cast h ∈ shiftedHankelTarget m b u}

/-- The pointwise best of the quadratic- and linear-in-`d` residual estimates for the explicit
witness family. Thus the established small-`d` rate is retained while the asymptotic exponent
improves from order `N / (d^3 log d)` to order `N / (d^2 log d)`. At visible length `N` and
hidden length `w`, the binary gate budget is `w + (1 + 1.80002 / d) N`.
There is no bound on hidden length or total size beyond the excess-gate inequality.
Unary gates are free. -/
theorem eventually_abs_correlation_shiftedHankelWitnessFamily_le_best
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
      ∀ δ : ℝ,
      (∑ x : Fin N → Bool,
        (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ N →
      |correlation (shiftedHankelWitnessFamily d N)
        {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        min
          (2 * δ + (2 : ℝ) ^
            (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ witnessShiftBits d) * N))
          (2 * δ + (2 : ℝ) ^
            ((-((((1 / 3000000 : ℝ) / d) / 10000000000) /
              2 ^ witnessShiftBits d)) * N)) := by
  let b := witnessShiftBits d
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (eventually_witness_rows_best hd (witnessShiftBits_budget d))
  filter_upwards [eventually_ge_atTop ((2 ^ b + b + 2) * (M + (2 ^ b + b + 2)))] with N hN
  obtain ⟨hm, hu⟩ := exists_rows_of_le hN
  set m := N / (2 ^ b + b + 2)
  set u := N - (m * 2 ^ b + (m * b + (m + m - 1)))
  have hEq : m * 2 ^ b + (m * b + (m + m - 1 + u)) = N := by
    have ht : m * (2 ^ b + b + 2) ≤ N := Nat.div_mul_le_self _ _
    rw [Nat.mul_add, Nat.mul_add] at ht
    omega
  rw [show shiftedHankelWitnessFamily d N = {x | x ∘ Fin.cast hEq ∈ shiftedHankelTarget m b u}
    from rfl]
  clear_value m u
  clear hN
  subst hEq
  simp only [Fin.cast_refl, Function.comp_id, Set.ofPred_mem_eq]
  intro w σ I Acc c hf hs δ ht
  simpa only [b, add_min] using
    hM m hm u hu w σ I Acc c hf (by simpa only [b] using hs) δ ht

end Cslib.Circuits.Frontier
