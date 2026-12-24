/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.Nat.Totient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Probability.PMF.UniformSubset

/-!
# Sampling units modulo a prime or product of two primes

Paillier and Goldwasser–Micali encryption over a modulus `N = p * q` draw their randomness with
`ProbComp.sampleModNat (n + |N|) N` and use it as a unit modulo `N`, while the security proofs
reason about a uniform unit. The draw is within `N / 2 ^ (n + |N|) ≤ 1 / 2 ^ n` of a uniform
residue modulo `N`, and a uniform residue has statistical distance `(N - φ(N)) / N` from a
uniform unit. When `p` and `q` have at least `n` bits, this fraction is strictly less than
`4 / 2 ^ n`.

A draw `r` that is not a unit is replaced by `1` (`unitOrOne N r`), so the randomness that is used
is always a unit, and the replacement is computable in polynomial time.

## Main definitions

* `Cslib.Crypto.zmodPredEquivUnits`: bijection `ZMod (q - 1) ≃ (ZMod q)ˣ` for prime `q`,
  sending `a ↦ (a.val + 1 : ZMod q)`.
* `Cslib.Crypto.sampleUnitZMod`: fair-coin approximate sampler for `(ZMod q)ˣ` reducing `w` fair
  bits modulo `q - 1` and shifting via `zmodPredEquivUnits`.
* `Cslib.Crypto.unitOrOne`: keep `r` when it is a unit modulo `N`, and use `1` otherwise.

## Main results

* `Cslib.Crypto.coprime_unitOrOne`, `Cslib.Crypto.computableInPolyTime_unitOrOne`: the result is
  a unit modulo `N`, computed in polynomial time.

* `Cslib.Crypto.dist_uniformOfFintype_zmod_units`,
  `Cslib.Crypto.closeTo_uniformOfFintype_zmod_units`: the statistical distance between a uniform
  residue modulo `N` and the image of a uniform unit is `(N - φ(N)) / N` (and `q⁻¹` in `CloseTo`
  for prime `q`).
* `Cslib.Crypto.val_zmodPredEquivUnits`, `Cslib.Crypto.closeTo_uniform_sampleUnitZMod`: value
  equation for `zmodPredEquivUnits` and `(q - 1) / 2 ^ w` statistical-distance bound for
  `sampleUnitZMod q w`.
* `Cslib.Crypto.Game.advantage_bind_units_le`: restricting a uniform residue modulo `N` to the
  units changes the advantage of any continuation by at most `(N - φ(N)) / N`.
* `Cslib.Crypto.sub_totient_div_lt`: for distinct `n`-bit primes `p` and `q`, the non-units modulo
  `p * q` are strictly less than a `4 / 2 ^ n` fraction of the residues.
* `Cslib.Crypto.Game.advantage_sampleModNat_units_le_nonUnits`: for any positive modulus `N`,
  replacing `ProbComp.sampleModNat (n + |N|) N` by a uniform unit changes the advantage of any
  continuation by at most `1 / 2 ^ n + (N - φ(N)) / N`.
* `Cslib.Crypto.Game.advantage_sampleModNat_units_le`: for `N = p * q` with `n`-bit primes,
  replacing `ProbComp.sampleModNat (n + |N|) N` by a uniform unit changes the advantage of any
  continuation by at most `5 / 2 ^ n`.
* `Cslib.Crypto.closeTo_sampleModNat_unitOrOne`: `CloseTo` form of `advantage_sampleModNat_units_le`
  after guarding with `unitOrOne`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- For any positive modulus `N`, the statistical distance between a uniform residue in `ZMod N`
and the image of a uniform unit in `(ZMod N)ˣ` is the fraction `(N - φ(N)) / N` of non-units. -/
theorem dist_uniformOfFintype_zmod_units (N : ℕ) [NeZero N] :
    dist (PMF.uniformOfFintype (ZMod N))
      ((PMF.uniformOfFintype (ZMod N)ˣ).map Units.val) =
      ((N - N.totient : ℕ) : ℝ) / N := by
  classical
  let E : Set (ZMod N) := {x | x.val.Coprime N}
  let S : Finset (ZMod N) := Finset.univ.filter (· ∈ E)
  let e : (ZMod N)ˣ ≃ S := ZMod.unitsEquivCoprime.trans
    (Equiv.subtypeEquivRight fun x => by simp [S, E])
  have hS : S.Nonempty := ⟨_, (e 1).property⟩
  have : Nonempty S := ⟨e 1⟩
  have hev : ∃ a ∈ E, a ∈ (PMF.uniformOfFintype (ZMod N)).support :=
    ⟨((1 : (ZMod N)ˣ) : ZMod N), ZMod.val_coe_unit_coprime 1,
      Probability.PMF.mem_support_uniformOfFintype _⟩
  have hmap : (PMF.uniformOfFintype (ZMod N)ˣ).map Units.val =
      PMF.uniformOfFinset S hS := by
    rw [show (Units.val : (ZMod N)ˣ → ZMod N) = Subtype.val ∘ e from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv e, Probability.PMF.uniformOfFintype_finset_map_val]
  have hfilter : (PMF.uniformOfFintype (ZMod N)).filter E hev = PMF.uniformOfFinset S hS :=
    Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const hS
      (c := (Fintype.card (ZMod N) : ℝ≥0∞)⁻¹ *
        (∑' a, E.indicator (PMF.uniformOfFintype (ZMod N)) a)⁻¹) fun θ => by
      by_cases hθ : θ ∈ E <;>
        simp [PMF.filter_apply, Set.indicator_apply, PMF.uniformOfFintype_apply, S, hθ]
  have hcardS : S.card = N.totient := by
    rw [← Fintype.card_coe S, ← Fintype.card_congr e, ZMod.card_units_eq_totient]
  have hcount : (Finset.univ.filter (· ∈ Eᶜ)).card = N - N.totient := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N))) (· ∈ E)
    rw [Finset.card_univ, ZMod.card, hcardS] at h
    rw [Finset.filter_congr fun _ _ => Set.mem_compl_iff _ _]
    omega
  rw [hmap, ← hfilter, Probability.PMF.dist_filter,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcount, ZMod.card]

/-- For prime `q`, a uniform residue in `ZMod q` and the image of a uniform unit in `(ZMod q)ˣ`
are within statistical distance `q⁻¹` in `CloseTo`. -/
theorem closeTo_uniformOfFintype_zmod_units (q : ℕ) [Fact q.Prime] :
    CloseTo (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (ZMod q)ˣ).map (Units.val : (ZMod q)ˣ → ZMod q))
      ((q : ℝ≥0∞)⁻¹) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [closeTo_iff_ofReal_dist_le, dist_uniformOfFintype_zmod_units q, Nat.totient_prime hq,
    show q - (q - 1) = 1 by have := hq.two_le; omega, Nat.cast_one, one_div,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hq.pos), ENNReal.ofReal_natCast]

private theorem zmodPred_succ_coprime {q : ℕ} [Fact q.Prime] (a : ZMod (q - 1)) :
    (a.val + 1).Coprime q := by
  have hq : q.Prime := Fact.out
  have h2 : 2 ≤ q := hq.two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have hlt : a.val + 1 < q := by have := ZMod.val_lt a; omega
  exact (hq.coprime_iff_not_dvd.mpr fun hdvd =>
    absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)).symm

private theorem zmodPred_leftInv {q : ℕ} [Fact q.Prime] (a : ZMod (q - 1)) :
    ((((ZMod.unitOfCoprime (a.val + 1) (zmodPred_succ_coprime a) : (ZMod q)ˣ) :
        ZMod q).val - 1 : ℕ) : ZMod (q - 1)) = a := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hlt : a.val + 1 < q := by have := ZMod.val_lt a; omega
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel,
    ZMod.natCast_zmod_val]

private theorem zmodPred_rightInv {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    ZMod.unitOfCoprime ((((u : ZMod q).val - 1 : ℕ) : ZMod (q - 1)).val + 1)
      (zmodPred_succ_coprime _) = u := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hu0 : (u : ZMod q).val ≠ 0 := by
    intro h0
    have hcop := ZMod.val_coe_unit_coprime u
    rw [h0, Nat.coprime_zero_left] at hcop
    omega
  have hlt : (u : ZMod q).val < q := ZMod.val_lt _
  have hpred : (u : ZMod q).val - 1 < q - 1 := by omega
  apply Units.ext
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hpred]
  have hadd : (u : ZMod q).val - 1 + 1 = (u : ZMod q).val := by omega
  rw [hadd, ZMod.natCast_zmod_val]

/-- Bijection between `ZMod (q - 1)` and `(ZMod q)ˣ` for prime `q`, sending
`a ↦ (a.val + 1 : ZMod q)`. -/
def zmodPredEquivUnits (q : ℕ) [Fact q.Prime] : ZMod (q - 1) ≃ (ZMod q)ˣ where
  toFun a := ZMod.unitOfCoprime (a.val + 1) (zmodPred_succ_coprime a)
  invFun u := (((u : ZMod q).val - 1 : ℕ) : ZMod (q - 1))
  left_inv := zmodPred_leftInv
  right_inv := zmodPred_rightInv

/-- The underlying residue in `ZMod q` of `zmodPredEquivUnits q a` is `((a.val + 1 : ℕ) : ZMod q)`.
-/
@[simp] theorem val_zmodPredEquivUnits (q : ℕ) [Fact q.Prime] (a : ZMod (q - 1)) :
    ((zmodPredEquivUnits q a : (ZMod q)ˣ) : ZMod q) = ((a.val + 1 : ℕ) : ZMod q) :=
  ZMod.coe_unitOfCoprime (a.val + 1) (zmodPred_succ_coprime a)

/-- Fair-coin approximate sampler for nonzero scalars `(ZMod q)ˣ` for any prime `q`: draws `w`
fair bits, reduces modulo `q - 1` via `ProbComp.sampleModNat`, and shifts by `+ 1` into
`{1, …, q - 1}` via `zmodPredEquivUnits`. -/
@[expose] noncomputable def sampleUnitZMod (q : ℕ) [Fact q.Prime] (w : ℕ) :
    ProbComp (ZMod q)ˣ :=
  (fun r : ℕ => zmodPredEquivUnits q (r : ZMod (q - 1))) <$> ProbComp.sampleModNat w (q - 1)

/-- `sampleUnitZMod q w` lies within statistical distance `(q - 1) / 2 ^ w` of exact uniform on
`(ZMod q)ˣ`. -/
theorem closeTo_uniform_sampleUnitZMod (q : ℕ) [Fact q.Prime] (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod q)ˣ) (ProbComp.eval (sampleUnitZMod q w))
      (((q - 1 : ℕ) : ℝ≥0) / 2 ^ w : ℝ≥0) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have hbase := (closeTo_uniform_sampleModNat w (q - 1)).map (zmodPredEquivUnits q)
  rw [Probability.PMF.uniformOfFintype_map_equiv] at hbase
  have hmap :
      ((ProbComp.eval (ProbComp.sampleModNat w (q - 1))).map (Nat.cast : ℕ → ZMod (q - 1))).map
          (zmodPredEquivUnits q) =
        ProbComp.eval (sampleUnitZMod q w) := by
    rw [sampleUnitZMod, ProbComp.eval_map, PMF.map_comp]
    rfl
  rw [hmap] at hbase
  simpa only [ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using hbase

/-- Restricting a uniform residue modulo `N` to the units changes the advantage of any
continuation by at most the fraction `(N - φ(N)) / N` of non-units. -/
theorem Game.advantage_bind_units_le (N : ℕ) [NeZero N] (k : ZMod N → Game) :
    Game.advantage ((PMF.uniformOfFintype (ZMod N)).bind k)
      ((PMF.uniformOfFintype (ZMod N)ˣ).bind fun u => k u) ≤
      ((N - N.totient : ℕ) : ℝ≥0) / N := by
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist,
    show (PMF.uniformOfFintype (ZMod N)ˣ).bind (fun u => k u) =
      ((PMF.uniformOfFintype (ZMod N)ˣ).map Units.val).bind k from (PMF.bind_map _ _ _).symm]
  exact (PMF.dist_bind_le _ _ k).trans_eq (by
    simp only [dist_uniformOfFintype_zmod_units, NNReal.coe_div, NNReal.coe_natCast])

/-- For distinct primes `p` and `q` of at least `n` bits, the non-units modulo `p * q` are strictly
less than a `4 / 2 ^ n` fraction of the residues. -/
theorem sub_totient_div_lt {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : n ≤ p.size) (hqn : n ≤ q.size) :
    ((p * q - (p * q).totient : ℕ) : ℝ≥0) / (p * q : ℕ) < 4 / 2 ^ n := by
  have hpow {x m : ℕ} (hx : x.Prime) (hm : m ≤ x.size) : 2 ^ m ≤ 2 * x := by
    cases m with
    | zero =>
      have := hx.two_le
      rw [pow_zero]; omega
    | succ m => rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.lt_size.mp hm)
  have h2p := hpow hp hpn
  have h2q := hpow hq hqn
  have hle : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hnat : (p * q - (p - 1) * (q - 1)) * 2 ^ n < 4 * (p * q) := by
    zify [hle, hp.one_le, hq.one_le] at h2p h2q ⊢
    nlinarith [mul_le_mul_of_nonneg_right h2p (Int.natCast_nonneg q),
      mul_le_mul_of_nonneg_right h2q (Int.natCast_nonneg p), pow_pos (two_pos : (0 : ℤ) < 2) n]
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
    Nat.totient_prime hq, div_lt_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hp.pos hq.pos))
      (by positivity)]
  exact_mod_cast hnat

/-- For any positive modulus `N`, drawing `r ← ProbComp.sampleModNat (n + |N|) N` instead of a
uniform unit `u` modulo `N` changes the advantage of any continuation `k` by at most
`1 / 2 ^ n + (N - φ(N)) / N`: at most `1 / 2 ^ n` from the residue sampler and at most
`(N - φ(N)) / N` from the non-units. -/
theorem Game.advantage_sampleModNat_units_le_nonUnits (N n : ℕ) [NeZero N] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).bind k)
      ((PMF.uniformOfFintype (ZMod N)ˣ).bind fun u => k u.val.val) ≤
      1 / 2 ^ n + ((N - N.totient : ℕ) : ℝ≥0) / N :=
  (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod N)).bind fun x => k x.val) _).trans
    (add_le_add (Game.advantage_sampleModNat_zmod_le N n k)
      (Game.advantage_bind_units_le N fun x => k x.val))

/-- For `N = p * q` with distinct primes `p` and `q` of at least `n` bits, drawing
`r ← ProbComp.sampleModNat (n + |N|) N` instead of a uniform unit `u` modulo `N` changes the
advantage of any continuation `k` by at most `5 / 2 ^ n`: at most `1 / 2 ^ n` from the residue
sampler and at most `4 / 2 ^ n` from the non-units. -/
theorem Game.advantage_sampleModNat_units_le {p q n : ℕ} [NeZero (p * q)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpn : n ≤ p.size) (hqn : n ≤ q.size) (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (p * q)).length) (p * q))).bind k)
      ((PMF.uniformOfFintype (ZMod (p * q))ˣ).bind fun u => k u.val.val) ≤ 5 / 2 ^ n := by
  calc _ ≤ 1 / 2 ^ n + ((p * q - (p * q).totient : ℕ) : ℝ≥0) / (p * q : ℕ) :=
        Game.advantage_sampleModNat_units_le_nonUnits (p * q) n k
    _ ≤ (1 : ℝ≥0) / 2 ^ n + 4 / 2 ^ n :=
        add_le_add le_rfl (sub_totient_div_lt hp hq hpq hpn hqn).le
    _ = 5 / 2 ^ n := by ring

/-! ### Replacing a non-unit draw -/

/-- The randomness that is used: `r` itself when it is a unit modulo `N`, and `1` otherwise. -/
@[expose] def unitOrOne (N r : ℕ) : ℕ := if Nat.gcd r N = 1 then r else 1

theorem coprime_unitOrOne (N r : ℕ) : (unitOrOne N r).Coprime N := by
  unfold unitOrOne
  split_ifs with h
  · exact h
  · exact Nat.coprime_one_left N

/-- The residue of a unit modulo `N` is kept. -/
theorem unitOrOne_val_coe_unit {N : ℕ} (u : (ZMod N)ˣ) :
    unitOrOne N (u : ZMod N).val = (u : ZMod N).val :=
  ite_eq_left (ZMod.val_coe_unit_coprime u)

/-- `unitOrOne` is computable in polynomial time. -/
theorem computableInPolyTime_unitOrOne {α : Type} {input : α ↪ List Bool} {N r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => unitOrOne (N a) (r a)) input encNat := by
  have _ := @ComputableInPolyTime.binary_gcd'
  realize_ppt [unitOrOne]

/-- Replacing `unitOrOne (p * q) <$> ProbComp.sampleModNat (n + |N|) N` by a uniform unit in
`(ZMod (p * q))ˣ` changes distributions by at most `5 / 2 ^ n` in `CloseTo` when `p` and `q` are
distinct `n`-bit primes. -/
theorem closeTo_sampleModNat_unitOrOne {p q n : ℕ} [NeZero (p * q)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpn : n ≤ p.size) (hqn : n ≤ q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (p * q)).length)
        (p * q))).map (unitOrOne (p * q)))
      ((PMF.uniformOfFintype (ZMod (p * q))ˣ).map fun u => u.val.val)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  have h := Game.advantage_sampleModNat_units_le hp hq hpq hpn hqn
    fun r => PMF.pure (decide (unitOrOne (p * q) r ∈ E))
  simp only [unitOrOne_val_coe_unit] at h
  rw [PMF.map_comp, PMF.map_comp]
  simpa only [PMF.map, Function.comp_def] using h

end Cslib.Crypto
