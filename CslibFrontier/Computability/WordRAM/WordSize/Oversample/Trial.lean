/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample.Gadget
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Rejection probability bounds and single-trial specification for `oversampleCode`

Pure arithmetic rejection-probability bounds (`oversampleRejectProb_lt_two_pow`,
`sum_oversampleRejectProb_lt`), exact acceptance-set uniformity (`uniform_acceptSet_mod`), and
single-trial execution semantics (`sampleDigitsCode_spec`, `oversampleTrialCode_spec`).

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleRejectProb`, `acceptSet`, `drawObs`.

## Main results

* `oversampleRejectProb_lt_two_pow`, `sum_oversampleRejectProb_lt`, `half_le_accept_prob`,
  `uniform_acceptSet_mod`, `sampleDigitsCode_spec`, `oversampleTrialCode_spec`.
-/

public section

namespace Cslib.WordRAM.WordSize

open scoped ENNReal BigOperators
open Cslib (ProbComp)
open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact

/-- Single-trial rejection probability `(β ^ K % m) / β ^ K` when dividing a uniform sample on
`Fin (β ^ K)` by `m`. -/
noncomputable abbrev oversampleRejectProb (β K m : ℕ) : ℝ≥0∞ :=
  ((β ^ K % m : ℕ) : ℝ≥0∞) / ((β ^ K : ℕ) : ℝ≥0∞)

/-- The set of uniformly drawn `K`-digit values accepted by division modulo `m`. -/
@[expose] def acceptSet (β K m : ℕ) : Finset (Fin (β ^ K)) :=
  Finset.univ.filter fun x : Fin (β ^ K) => x.val / m < β ^ K / m

private theorem two_pow_le_radix_three_mul {w₂ a : ℕ} (hw₂ : 2 ≤ w₂) :
    2 ^ (a * w₂) ≤ radix w₂ ^ (3 * a) :=
  two_pow_le_radix_pow (width_le_three_mul_half hw₂ le_rfl)

private theorem mul_two_pow_le_radix_oversample {w₂ d a b : ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) :
    (b + 1) * 2 ^ (a * w₂) ≤ radix w₂ ^ oversampleDigits d a := by
  rw [oversampleDigits, pow_add]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt hb) (two_pow_le_radix_three_mul hw₂)

/-- Power-of-two moduli divide `radix w₂ ^ oversampleDigits d a` with zero remainder. -/
theorem radix_oversample_mod_eq_zero_of_two_pow {w₂ d a b t : ℕ} (hm : b + 1 = 2 ^ t)
    (hle : 2 ^ t ≤ radix w₂ ^ oversampleDigits d a) :
    radix w₂ ^ oversampleDigits d a % (b + 1) = 0 := by
  rw [hm]
  rw [radix, ← pow_mul] at hle ⊢
  have ht : t ≤ w₂ / 2 * oversampleDigits d a :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hle
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ht)

/-- For any `b < radix w₂ ^ d`, the single-trial rejection probability is strictly below
`1 / 2 ^ (a * w₂)`. -/
theorem oversampleRejectProb_lt_two_pow {w₂ d a b : ℕ} (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) <
      1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  by_cases hw₂ : 2 ≤ w₂
  · set N := radix w₂ ^ oversampleDigits d a
    set P := 2 ^ (a * w₂)
    have hNpos : 0 < N := pow_pos (Nat.two_pow_pos _) _
    have hPpos : 0 < P := Nat.two_pow_pos _
    have hlt : N % (b + 1) * P < N :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt N (Nat.succ_pos b)) hPpos)
        (mul_two_pow_le_radix_oversample hw₂ hb)
    rw [oversampleRejectProb, ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hNpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hPpos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hlt
  · have hr : radix w₂ = 1 := by simp [radix, show w₂ / 2 = 0 by omega]
    rw [hr] at hb ⊢
    rw [one_pow] at hb
    obtain rfl : b = 0 := by omega
    simp [oversampleRejectProb]

private theorem oversampleRejectProb_lt_pow_inv {w₂ d a b M : ℕ}
    (hM : M ≤ 2 ^ w₂) (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) < 1 / (M : ℝ≥0∞) ^ a := by
  refine (oversampleRejectProb_lt_two_pow hb).trans_le ?_
  have hpow : (M : ℝ≥0∞) ^ a ≤ ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
    rw [mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hM a
  exact ENNReal.div_le_div_left hpow 1

/-- Union bound over `k` oversampled draws (`0 < k`, `0 < M`, `M ≤ 2 ^ w₂`): the sum of single-trial
rejection probabilities is strictly less than `k / M ^ a`. -/
theorem sum_oversampleRejectProb_lt {w₂ d a k M : ℕ} (hk : 0 < k) (_hMpos : 0 < M)
    (hM : M ≤ 2 ^ w₂) {bs : Fin k → ℕ} (hbs : ∀ i, bs i < radix w₂ ^ d) :
    ∑ i : Fin k, oversampleRejectProb (radix w₂) (oversampleDigits d a) (bs i + 1) <
      (k : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
  let p (i : Fin k) := oversampleRejectProb (radix w₂) (oversampleDigits d a) (bs i + 1)
  let q : ℝ≥0∞ := 1 / (M : ℝ≥0∞) ^ a
  have hq_lt (i : Fin k) : p i < q := oversampleRejectProb_lt_pow_inv hM (hbs i)
  have hpi_top (i : Fin k) : p i ≠ ⊤ := (hq_lt i).ne_top
  have hsum_lt : ∀ s : Finset (Fin k), s.Nonempty → ∑ i ∈ s, p i < s.card • q := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hq_lt i
    | cons i s hi hs ih =>
      rw [Finset.sum_cons, Finset.card_cons, add_smul, one_smul, add_comm]
      exact ENNReal.add_lt_add_of_le_of_lt (ENNReal.sum_ne_top.mpr fun j _ => hpi_top j) ih.le
        (hq_lt i)
  have hfin := hsum_lt Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simpa [p, q, nsmul_eq_mul, div_eq_mul_inv] using hfin

/-- Every remainder residue in `Fin m` has equal fiber size in `acceptSet`. -/
theorem acceptSet_fiber_card {β K m : ℕ} (hm : 0 < m) (r : Fin m) :
    ((acceptSet β K m).filter fun x : Fin (β ^ K) => x.val % m = r.val).card = β ^ K / m := by
  rw [← Finset.card_range (β ^ K / m)]
  refine Finset.card_bij (fun (x : Fin (β ^ K)) _ => x.val / m) (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ hq => ?_) (fun q hq => ?_)
  · simp only [Finset.mem_filter, acceptSet, Finset.mem_univ, true_and] at hx
    exact Finset.mem_range.mpr hx.1
  · have hd₁ := Nat.div_add_mod x₁.val m
    have hd₂ := Nat.div_add_mod x₂.val m
    have hm₁ := (Finset.mem_filter.mp hx₁).2
    have hm₂ := (Finset.mem_filter.mp hx₂).2
    have hq' : x₁.val / m = x₂.val / m := hq
    exact Fin.ext (by rw [← hd₁, ← hd₂, hq', hm₁, hm₂])
  · have hqlt : q < β ^ K / m := Finset.mem_range.mp hq
    have hlt : m * q + r.val < β ^ K := by nlinarith [Nat.mul_div_le (β ^ K) m, r.isLt]
    refine ⟨⟨m * q + r.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, acceptSet, Finset.mem_univ, true_and,
        Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero, hqlt,
        Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]

/-- Exact cardinality of `acceptSet β K m` for positive modulus `m`: `(β ^ K / m) * m`. -/
theorem acceptSet_card {β K m : ℕ} (hm : 0 < m) :
    (acceptSet β K m).card = (β ^ K / m) * m := by
  have hpart := Finset.card_eq_sum_card_fiberwise (s := acceptSet β K m) (t := Finset.univ)
    (f := fun x : Fin (β ^ K) => (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  have hf (r : Fin m) :
      ((acceptSet β K m).filter fun x : Fin (β ^ K) =>
        (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m) = r).card = β ^ K / m := by
    simpa only [Fin.ext_iff] using acceptSet_fiber_card (β := β) (K := K) hm r
  simp [hf, mul_comm]

/-- Conditioning a uniform `K`-digit draw on `acceptSet` yields a uniform residue in `Fin m`. -/
theorem uniform_acceptSet_mod {β K m : ℕ} (hm : 0 < m) (hle : m ≤ β ^ K)
    (hE : (acceptSet β K m).Nonempty) :
    have : NeZero m := ⟨hm.ne'⟩
    (Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE).map
        (fun x : Fin (β ^ K) => (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hqpos : 0 < β ^ K / m := Nat.div_pos hle hm
  ext r
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
  have hsum : ∑ x : Fin (β ^ K), (if r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ then
      Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE x else 0) =
      ((β ^ K / m : ℕ) : ℝ≥0∞) * (((β ^ K / m) * m : ℕ) : ℝ≥0∞)⁻¹ := by
    have hfc := acceptSet_fiber_card (β := β) (K := K) hm r
    have hac := acceptSet_card (β := β) (K := K) hm
    have hsub : ((acceptSet β K m).filter fun x : Fin (β ^ K) => x.val % m = r.val) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← hfc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_subset (f := fun x : Fin (β ^ K) =>
      if r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ then
        Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE x else 0) hsub
      fun x _ hx => ?_).symm.trans ?_
    · by_cases hr : r = ⟨x.val % m, Nat.mod_lt x.val hm⟩
      · have hnot : x ∉ acceptSet β K m := fun hm' =>
          hx (Finset.mem_filter.mpr ⟨hm', (congrArg Fin.val hr).symm⟩)
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnot]
      · simp only [hr, ↓reduceIte]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hacc, hmod⟩ := Finset.mem_filter.mp hx
      have hr_eq : r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ := Fin.ext hmod.symm
      rw [hfc, ← hac]
      simp only [hr_eq, ↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply, hacc]
  refine (Finset.sum_congr rfl fun _ _ => by congr).trans (hsum.trans ?_)
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Every single oversampling trial accepts with probability strictly exceeding `1 / 2`. -/
theorem half_le_accept_prob {w₂ d a b : ℕ} (hb : b < radix w₂ ^ d) :
    (1 : ℝ≥0∞) / 2 ≤ ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card : ℝ≥0∞) /
      ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞) := by
  set N := radix w₂ ^ oversampleDigits d a
  have hβpos : 0 < radix w₂ := Nat.two_pow_pos _
  have hNpos : 0 < N := pow_pos hβpos _
  have hle : b + 1 ≤ N :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβpos (Nat.le_add_right d _))
  have hqpos : 1 ≤ N / (b + 1) := Nat.div_pos hle (Nat.succ_pos b)
  have hcard_eq : (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card =
      N / (b + 1) * (b + 1) := acceptSet_card (Nat.succ_pos b)
  have hrem_lt : N % (b + 1) < (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card :=
    lt_of_lt_of_le (Nat.mod_lt N (Nat.succ_pos b))
      (hcard_eq ▸ Nat.le_mul_of_pos_left (b + 1) hqpos)
  have hcard : (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card + N % (b + 1) = N := by
    rw [hcard_eq, mul_comm]
    exact Nat.div_add_mod N (b + 1)
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hNpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast
    (by omega : 1 * N ≤ (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card * 2)


/-! ## Section 4: Uniform multi-digit draw and single-trial specification -/

private def consDigitEquiv (β n : ℕ) : Fin β × Fin (β ^ n) ≃ Fin (β ^ (n + 1)) :=
  ((Equiv.prodComm (Fin β) (Fin (β ^ n))).trans finProdFinEquiv).trans
    (finCongr (pow_succ β n).symm)

@[simp] private theorem consDigitEquiv_val (β n : ℕ) (p : Fin β × Fin (β ^ n)) :
    (consDigitEquiv β n p).val = p.1.val + β * p.2.val := by
  simp [consDigitEquiv]

/-- Map a `ds`-limb register slice to its base-`β` value in `Fin (β ^ ds.length)`. -/
@[expose] def sampleDigitsObs {n : ℕ} (β : ℕ) (hβ : 0 < β) (ds : List (Fin n)) (y : Data n) :
    Fin (β ^ ds.length) :=
  ⟨value β y ds % β ^ ds.length, Nat.mod_lt _ (pow_pos hβ _)⟩

/-- Uniform distribution and exact query-count specification for `sampleDigitsCode`. -/
theorem sampleDigitsCode_spec {n w L : ℕ} (hw : 2 ≤ w) (boundReg : Fin n)
    (ds : List (Fin n)) (hnd : ds.Nodup) (hbnot : boundReg ∉ ds) {x : Data n}
    (hbr : x.regs boundReg = radix w - 1) :
    let β := radix w
    have hβ : 0 < β := Nat.two_pow_pos _
    have : NeZero (β ^ ds.length) := ⟨(pow_pos hβ _).ne'⟩
    ∃ m, ExecRandBounded (B := .exact) w L (sampleDigitsCode boundReg ds) x m ∧
      m.IsQueryBounded ds.length ∧
      (∀ z ∈ m.support, z.2 = ds.length ∧ Bounded β z.1 ds ∧ z.1.mem = x.mem ∧
        ∀ i ∉ ds, z.1.regs i = x.regs i) ∧
      (Prod.fst <$> m).eval.map (sampleDigitsObs β hβ ds) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ ds.length)) := by
  set β := radix w
  have hβ : 0 < β := Nat.two_pow_pos _
  have : NeZero β := ⟨hβ.ne'⟩
  have hfit : Fits w (radix w - 1) := (radix_fits hw).of_le (Nat.sub_le _ _)
  induction ds generalizing x with
  | nil =>
    refine ⟨pure (x, 0), ExecRandBounded.skip, .pure _ 0, fun z hz => ?_, ?_⟩
    · supp_cases hz
      exact ⟨rfl, by simp [Bounded], rfl, fun _ _ => rfl⟩
    · ext u
      have hu : u = sampleDigitsObs β hβ [] x :=
        Fin.ext (by simp [sampleDigitsObs, Nat.lt_one_iff.mp u.isLt])
      dsimp only [β] at hu ⊢
      simp only [hu, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply_self,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, List.length_nil, pow_zero,
        Nat.cast_one, inv_one]
  | cons r rs ih =>
    obtain ⟨hrnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : r ≠ boundReg := fun h => hbnot (h ▸ List.mem_cons_self)
    classical
    choose! mTail hmTail hqTail hsupTail hlawTail using fun k : Fin β =>
      ih hnd' (List.not_mem_of_not_mem_cons hbnot) (x := x.set r k.val) (by simp [hne.symm, hbr])
    let m₂ : Data n → ProbComp (Data n × ℕ) := fun d =>
      if h : d.regs r < β then mTail ⟨d.regs r, h⟩ else pure (d, 0)
    have hbr' : x.regs boundReg + 1 = β := by
      rw [hbr]
      exact Nat.sub_add_cancel hβ
    have hm₂_set (k : Fin (x.regs boundReg + 1)) :
        m₂ (x.set r k.val) = mTail ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hbr'⟩ := by
      simp [m₂, Nat.lt_of_lt_of_eq k.isLt hbr']
    refine ⟨_, ExecRandBounded.seq (ExecRandBounded.rand (B := .exact) (w := w) (L := L)
      (dst := r) (x := x) (hbr ▸ hfit)) (m₂ := m₂) fun z hz => ?_, ?_, fun z hz => ?_, ?_⟩
    · supp_cases hz with ⟨k, rfl⟩
      rw [hm₂_set k]
      exact hmTail ⟨k.val, hbr' ▸ k.isLt⟩
    · refine ((ProbComp.isQueryBounded_unifFin (x.regs boundReg)).bind_on_support
        (m := 0) fun _ _ => .pure _ 0).bind_on_support (m := rs.length) (fun z₁ hz₁ => ?_)
        |>.mono (by
            rw [List.length_cons]
            omega)
      supp_cases hz₁ with ⟨k, rfl⟩
      rw [hm₂_set k]
      exact (hqTail ⟨k.val, hbr' ▸ k.isLt⟩).bind_on_support (m := 0) fun _ _ => .pure _ 0
    · supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨k, rfl⟩ := hz₁
      have hlt : k.val < β := hbr' ▸ k.isLt
      obtain ⟨h2len, h2b, h2m, h2f⟩ := hsupTail ⟨k.val, hlt⟩ z₂ (hm₂_set k ▸ hz₂)
      refine ⟨by simp [h2len, Nat.add_comm], fun i hi => ?_, h2m, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · simpa [h2f i hrnot] using hlt
        · exact h2b i hi
      · simp [h2f i (List.not_mem_of_not_mem_cons hi), List.ne_of_not_mem_cons hi]
    · have : NeZero (β ^ rs.length) := ⟨(pow_pos hβ _).ne'⟩
      have : NeZero (β ^ (rs.length + 1)) := ⟨(pow_pos hβ _).ne'⟩
      simp only [map_bind, map_pure, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_unifFin, PMF.map_bind, PMF.pure_map]
      change (Cslib.Probability.PMF.uniformOfFintype (Fin (x.regs boundReg + 1))).bind _ =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ (rs.length + 1)))
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (consDigitEquiv β rs.length),
        ← Cslib.Probability.PMF.uniformOfFintype_bind_map
          (fun a b => consDigitEquiv β rs.length (a, b)),
        ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (finCongr hbr'), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun k => ?_)
      have hlt : k.val < β := hbr' ▸ k.isLt
      rw [hm₂_set k, Function.comp_apply, show (mTail ⟨k.val, hlt⟩).eval.bind
          (fun a => PMF.pure (sampleDigitsObs β hβ (r :: rs) a.1)) =
        (Prod.fst <$> mTail ⟨k.val, hlt⟩).eval.map (sampleDigitsObs β hβ (r :: rs)) by
          rw [ProbComp.eval_map, PMF.map_comp]
          rfl,
        ← hlawTail ⟨k.val, hlt⟩, PMF.map_comp]
      refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
      rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
      obtain ⟨z₂, hz₂, rfl⟩ := hy
      obtain ⟨_, h2b, _, h2f⟩ := hsupTail ⟨k.val, hlt⟩ z₂ hz₂
      have hlt_tail : value β z₂.1 rs < β ^ rs.length := by
        simpa [value] using Nat.ofDigits_lt_base_pow_length_of_pos (rs.map z₂.1.regs)
          (List.forall_mem_map.mpr h2b)
      have hlt_all : k.val + β * value β z₂.1 rs < β ^ (rs.length + 1) := by
        rw [pow_succ']
        nlinarith
      ext
      have hyr : z₂.1.regs r = k.val := (h2f r hrnot).trans (by simp)
      dsimp only [β] at hlt_tail hlt_all ⊢
      simp only [sampleDigitsObs, Function.comp_apply, consDigitEquiv_val, finCongr_apply,
        Fin.val_cast, value_cons, hyr, List.length_cons, Nat.mod_eq_of_lt hlt_tail,
        Nat.mod_eq_of_lt hlt_all]

/-- Extract the `oversampleDigits d a`-digit natural value from `osDraw d a`. -/
@[expose] def drawObs (d a w₂ : ℕ) (y : Data (oversampleRegs d a)) :
    Fin (radix w₂ ^ oversampleDigits d a) :=
  ⟨value (radix w₂) y (osDraw d a) % radix w₂ ^ oversampleDigits d a,
    Nat.mod_lt _ (pow_pos (Nat.two_pow_pos _) _)⟩

/-- Preserve `OversampleInv` when only the draw slice `osDraw d a` changes. -/
theorem oversampleInv_after_draw {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    {z u : Data (oversampleRegs d a)} (hinv : OversampleInv d a w₂ b baseMem z)
    (hm : u.mem = z.mem) (hfr : ∀ i ∉ osDraw d a, u.regs i = z.regs i) :
    OversampleInv d a w₂ b baseMem u :=
  oversampleInv_of_eq hinv hm fun i _ hhi _ =>
    hfr i fun hmem => by
        have := (regSlice_bounds hmem).1
        omega

/-- Probabilistic single-trial specification of `oversampleTrialCode`. -/
theorem oversampleTrialCode_spec {d a w₂ b L : ℕ} {baseMem : ℕ → ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) {z : Data (oversampleRegs d a)}
    (hinv : OversampleInv d a w₂ b baseMem z) :
    have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
    ∃ m, ExecRandBounded w₂ L (oversampleTrialCode d a) z m ∧
      m.IsQueryBounded (oversampleDigits d a) ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleTrialSteps d a ∧
        OversampleInv d a w₂ b baseMem u.1 ∧
        Bounded (radix w₂) u.1 (osDraw d a) ∧
        Bounded (radix w₂) u.1 (oversampleOut d a) ∧
        value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
        u.1.regs (oversampleDone d a) ≤ 1 ∧
        (u.1.regs (oversampleDone d a) = 1 ↔
          drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1))) ∧
      (Prod.fst <$> m).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a)) := by
  set β := radix w₂
  set K := oversampleDigits d a
  have hβ : 0 < β := Nat.two_pow_pos _
  have : NeZero (β ^ K) := ⟨(pow_pos hβ K).ne'⟩
  have hlen : (osDraw d a).length = K := by simp [K]
  have hnot_rp : osRadixPred d a ∉ osDraw d a := fun hm => by
    have := (regSlice_bounds hm).1
    grind
  obtain ⟨m1, hm1, hq1, hsup1, hlaw1⟩ := sampleDigitsCode_spec (L := L) hw₂ (osRadixPred d a)
    (osDraw d a) (regSlice_nodup _) hnot_rp hinv.radixPred_eq
  have hkeep (u) (hu : u ∈ m1.support) : OversampleInv d a w₂ b baseMem u.1 ∧
      Bounded β u.1 (osDraw d a) :=
    let ⟨_, hdb, hmem, hfr⟩ := hsup1 u hu
    ⟨oversampleInv_after_draw hinv hmem hfr, hdb⟩
  classical
  have hchk (d0 : Data (oversampleRegs d a))
      (h : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a)) :=
    oversampleCheckCode_exec hw₂ hb h.1 h.2
  let m₂ (d0 : Data (oversampleRegs d a)) : ProbComp (Data (oversampleRegs d a) × ℕ) :=
    if h : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a) then
      pure ((hchk d0 h).choose, (hchk d0 h).choose_spec.1.choose)
    else pure (d0, 0)
  have hm₂_eq (d0) (h0 : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a)) :
      m₂ d0 = pure ((hchk d0 h0).choose, (hchk d0 h0).choose_spec.1.choose) := by
    dsimp only [m₂]
    split_ifs
    rfl
  refine ⟨do
      let z₁ ← m1
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2),
    ExecRandBounded.seq hm1 fun u hu => ?_, ?_, fun u hu => ?_, ?_⟩
  · have hk := hkeep u hu
    rw [hm₂_eq u.1 hk]
    exact ExecRandBounded.of_execBoundedExact
      (.of_exec_regOnly (oversampleCheckCode_isRegOnly d a)
        (hchk u.1 hk).choose_spec.1.choose_spec.2)
  · have hq2 : (do
        let z₁ ← m1
        let z₂ ← m₂ z₁.1
        pure (z₂.1, z₁.2 + z₂.2)).IsQueryBounded
        (osDraw d a).length :=
      (OracleComp.IsCostBounded.bind_on_support hq1 (m := 0) fun u hu => by
        rw [hm₂_eq u.1 (hkeep u hu), pure_bind]
        exact .pure _ 0).mono (by omega)
    exact (congrArg _ hlen).mp hq2
  · supp_cases hu with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hk := hkeep z₁ hz₁
    rw [hm₂_eq z₁.1 hk] at hz₂
    supp_cases hz₂
    obtain ⟨hinv', hdmap, hob, hov, hdle, hdiff⟩ := (hchk z₁.1 hk).choose_spec.2
    have hlt : value β z₁.1 (osDraw d a) < β ^ K := by
      have h := Nat.ofDigits_lt_base_pow_length_of_pos ((osDraw d a).map z₁.1.regs)
        (List.forall_mem_map.mpr hk.2)
      simpa [value, hlen] using h
    have hov_eq : (drawObs d a w₂ (hchk z₁.1 hk).choose).val = value β z₁.1 (osDraw d a) := by
      dsimp only [drawObs]
      rw [value_of_map_eq hdmap, Nat.mod_eq_of_lt hlt]
    exact ⟨by have := (hsup1 z₁ hz₁).1
              have := (hchk z₁.1 hk).choose_spec.1.choose_spec.1
              grind,
      hinv', bounded_of_map_eq hdmap hk.2, hob, hov_eq.symm ▸ hov, hdle, by
        dsimp only [acceptSet]
        rw [Finset.mem_filter, hov_eq]
        exact hdiff.trans ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩⟩
  · have : NeZero (β ^ (osDraw d a).length) := ⟨(pow_pos hβ _).ne'⟩
    have heq : drawObs d a w₂ =
        (finCongr (congrArg (β ^ ·) hlen)) ∘ sampleDigitsObs β hβ (osDraw d a) := by
      ext y
      simp [drawObs, sampleDigitsObs, β, K]
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (finCongr (congrArg (β ^ ·) hlen)),
      ← hlaw1, PMF.map_comp, ← heq]
    simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, ProbComp.eval_map, PMF.map_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z₁ hz₁ => ?_
    rw [ProbComp.support_eval] at hz₁
    have hk := hkeep z₁ hz₁
    rw [hm₂_eq z₁.1 hk, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg PMF.pure (Fin.ext ?_)
    have hm := value_of_map_eq (β := radix w₂) (hchk z₁.1 hk).choose_spec.2.2.1
    dsimp only [Function.comp_apply, drawObs]
    rw [hm]


end Cslib.WordRAM.WordSize
