/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel -- shake: keep

/-!
# $\mathsf{SPD}\mathbb{Z}_{2^k}$ Authenticated Share Operations and Cheating-Equation Step

This module formalizes the standalone algebraic authentication layer over `ZMod (2 ^ (k + s))`
and the `s`-bit batch cheating-equation soundness step for $\mathsf{SPD}\mathbb{Z}_{2^k}$,
following [CramerDamgardEscuderoSchollXing2018] as background context (tracked in `#5293`;
not a registered headline of Theorem 1).

## Source relation and model mapping

Rather than duplicating `SPDZ.AuthShare` and `SPDZ.macCheckProtocol`, this module lifts
`SPDZ.AuthShare (2 ^ (k + s)) n` and `SPDZ.PartyCheckInput (2 ^ (k + s)) T` over
`ZMod (2 ^ (k + s))` ([DamgardPastroSmartZakarias2012];
[DamgardKellerLarraiaPastroSchollSmart2013]). Model differences relative to
[CramerDamgardEscuderoSchollXing2018] (IACR ePrint `2018/482` / CRYPTO 2018, without direct raw-PDF
page/figure verification here; no `CslibFrontierResults/` registration is claimed):

1. **Representation and key split:** reuses DPSZ12-style `SPDZ.AuthShare` (carrying public modifier
   `delta`) directly over `ZMod (2 ^ (k + s))` and splits the MAC key in
   `eval_ringMacCheck_of_authentic_le` as `alpha.cast + corrKey` (`alpha : ZMod (2 ^ s)` uniform).
2. **Standalone cheating-equation games:** `ringSingleOpeningGame`, `ringMacCheckSoundnessGame`,
   and `ringMacCheckSoundnessAdvGame` model the algebraic checking equations and residual checks
   (`SPDZ.PartyCheckInput.AuthenticFor` / `checkResidual`) as standalone `ProbComp` games, omitting
   coin-flipping of `χ`, commitment binding, offline triple/key generation, UC emulation, and
   upper-`s`-bit carry-privacy masks (corresponding to full `(k + s)`-bit openings).
3. **Original sharp batch bound (`(s + 5) / (4 * 2 ^ s)`):**
   `card_filter_batch_mul_cast_le`, `eval_ringMacCheckSoundnessGame_le`,
   `probability_ringMacCheckSoundnessGame_le`, `eval_ringMacCheckSoundnessAdvGame_le`, and
   `eval_ringMacCheck_of_authentic_le` prove the original bound `(s + 5) / (4 * 2 ^ s)` against
   an arbitrary `χ`-adaptive shift `deltaShift χ` (strictly tighter than
   [CramerDamgardEscuderoSchollXing2018]'s `(s + 1) / 2 ^ s` bound for `s ≥ 1`, and sharp at
   `k = 4, s = 4`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.plaintextHom`: canonical ring homomorphism
  `ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.AuthShare.plaintext`: low `k`-bit plaintext of an
  authenticated share over `ZMod (2 ^ (k + s))`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringSingleOpeningGame`: standalone `ProbComp` single-opening
  cheating game with `s`-bit MAC key `α ← $ᵗ ZMod (2 ^ s)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckSoundnessGame`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckSoundnessAdvGame`: standalone `ProbComp`
  batch `MACCheck` cheating-equation games with `s`-bit weights and key.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.AuthShare.plaintext_mulOnline_eq_mul`: online Beaver
  multiplication over `ZMod (2 ^ (k + s))` reconstructs `AuthShare.plaintext sx *
  AuthShare.plaintext sy` in `ZMod (2 ^ k)` up to arbitrary high-bit congruence.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_le_one`: zero-divisor root bounds
  over `ZMod (2 ^ s)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_mul_cast_eq_half`: sharpness boundary at high-bit
  errors `2 ^ (k + s - 1)`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringSingleOpeningGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.probability_ringSingleOpeningGame_le`: `1 / 2 ^ s`
  single-opening cheating-equation soundness bound.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.card_filter_batch_mul_cast_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.probability_ringMacCheckSoundnessGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheckSoundnessAdvGame_le`: original
  `(s + 5) / (4 * 2 ^ s)` batch `MACCheck` cheating-equation soundness bounds.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.eval_ringMacCheck_of_authentic_le`: reduction from authentic
  `SPDZ.PartyCheckInput` residual checks to `ringMacCheckSoundnessGame`.

## References

* [R. Cramer, I. Damgård, D. Escudero, P. Scholl, C. Xing, *$\mathsf{SPD}\mathbb{Z}_{2^k}$:
  Efficient MPC mod $2^k$ for Dishonest Majority*][CramerDamgardEscuderoSchollXing2018].
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ2k

open Finset Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped BigOperators ENNReal

/-! ### Plaintext projection and `ZMod (2 ^ (k + s))` authenticated operations -/

/-- Canonical ring homomorphism projecting `ZMod (2 ^ (k + s))` onto the low `k`-bit plaintext ring
`ZMod (2 ^ k)`. -/
@[expose] def plaintextHom (k s : ℕ) : ZMod (2 ^ (k + s)) →+* ZMod (2 ^ k) :=
  ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right k s)) (ZMod (2 ^ k))

/-- Low `k`-bit plaintext represented by an authenticated share `sh` over `ZMod (2 ^ (k + s))`. -/
@[expose] def AuthShare.plaintext {k s n : ℕ} (sh : AuthShare (2 ^ (k + s)) n) : ZMod (2 ^ k) :=
  plaintextHom k s sh.secret

@[simp] theorem AuthShare.plaintext_add {k s n : ℕ} (s₁ s₂ : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (s₁ + s₂) =
      AuthShare.plaintext (k := k) (s := s) s₁ +
        AuthShare.plaintext (k := k) (s := s) s₂ := by
  simp [AuthShare.plaintext]

@[simp] theorem AuthShare.plaintext_neg {k s n : ℕ} (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (-sh) =
      -AuthShare.plaintext (k := k) (s := s) sh := by
  simp [AuthShare.plaintext]

@[simp] theorem AuthShare.plaintext_sub {k s n : ℕ} (s₁ s₂ : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (s₁ - s₂) =
      AuthShare.plaintext (k := k) (s := s) s₁ -
        AuthShare.plaintext (k := k) (s := s) s₂ := by
  simp [AuthShare.plaintext]

@[simp] theorem AuthShare.plaintext_smul {k s n : ℕ} (c : ZMod (2 ^ (k + s)))
    (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (c • sh) =
      plaintextHom k s c * AuthShare.plaintext (k := k) (s := s) sh := by
  simp [AuthShare.plaintext]

@[simp] theorem AuthShare.plaintext_addConst {k s n : ℕ} [NeZero n] (e : ZMod (2 ^ (k + s)))
    (sh : AuthShare (2 ^ (k + s)) n) :
    AuthShare.plaintext (k := k) (s := s) (AuthShare.addConst e sh) =
      AuthShare.plaintext (k := k) (s := s) sh + plaintextHom k s e := by
  simp [AuthShare.plaintext]

/-- Online Beaver multiplication over `ZMod (2 ^ (k + s))` projects to the exact product of `k`-bit
plaintexts in `ZMod (2 ^ k)` whenever the opened masks `(d, e)` and triple product `sc` agree with
`sx - sa`, `sy - sb`, and `sa * sb` modulo `2 ^ k`, tolerating arbitrary carries into the upper
`s` bits. -/
theorem AuthShare.plaintext_mulOnline_eq_mul {k s n : ℕ}
    (sx sy sa sb sc : AuthShare (2 ^ (k + s)) n) (d e : ZMod (2 ^ (k + s)))
    (hd : plaintextHom k s d =
      AuthShare.plaintext (k := k) (s := s) sx -
        AuthShare.plaintext (k := k) (s := s) sa)
    (he : plaintextHom k s e =
      AuthShare.plaintext (k := k) (s := s) sy -
        AuthShare.plaintext (k := k) (s := s) sb)
    (hc : AuthShare.plaintext (k := k) (s := s) sc =
      AuthShare.plaintext (k := k) (s := s) sa *
        AuthShare.plaintext (k := k) (s := s) sb) :
    AuthShare.plaintext (k := k) (s := s) (AuthShare.mulOnline sa sb sc d e) =
      AuthShare.plaintext (k := k) (s := s) sx *
        AuthShare.plaintext (k := k) (s := s) sy := by
  cases n with
  | zero => simp [AuthShare.plaintext, AuthShare.secret]
  | succ n => grind [AuthShare.plaintext, AuthShare.secret_mulOnline]

/-! ### Two-adic zero-divisor root bounds over `ZMod (2 ^ (k + s))` -/

/-- A residue `L : ZMod (2 ^ (k + s))` vanishes under `plaintextHom k s` if and only if
`2 ^ k ∣ L.val`. -/
theorem plaintextHom_eq_zero_iff_dvd {k s : ℕ} (L : ZMod (2 ^ (k + s))) :
    plaintextHom k s L = 0 ↔ 2 ^ k ∣ L.val := by
  rw [plaintextHom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- Unified two-adic congruence-cardinality bound in `ZMod (2 ^ s)`: for `M ≤ k + s` and
`e.val ≠ 0`, at most `2 ^ (s - (M - e.val.factorization 2))` elements `x : ZMod (2 ^ s)` satisfy
`2 ^ M ∣ (x.cast * e + R).val`. -/
private theorem card_filter_linear_pow_dvd_le_pow {k s M : ℕ} (hM : M ≤ k + s)
    {e : ZMod (2 ^ (k + s))} (he0 : e.val ≠ 0) (R : ZMod (2 ^ (k + s))) :
    #{x : ZMod (2 ^ s) | 2 ^ M ∣ ((x.cast : ZMod (2 ^ (k + s))) * e + R).val} ≤
      2 ^ (s - (M - e.val.factorization 2)) := by
  let F := Finset.univ.filter fun x : ZMod (2 ^ s) =>
    2 ^ M ∣ ((x.cast : ZMod (2 ^ (k + s))) * e + R).val
  rcases F.eq_empty_or_nonempty with hemp | hne
  · simp [F, hemp]
  · obtain ⟨x₀, hx₀, hmin⟩ := F.exists_min_image ZMod.val hne
    set j := M - e.val.factorization 2
    let proj := ZMod.castHom (Nat.pow_dvd_pow 2 hM) (ZMod (2 ^ M))
    have hproj0 {x : ZMod (2 ^ s)} (hx : x ∈ F) :
        proj ((x.cast : ZMod (2 ^ (k + s))) * e + R) = 0 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact (Finset.mem_filter.mp hx).2
    rw [show s - j = s - min j s by omega, ← Nat.pow_div (Nat.min_le_right j s) (by positivity),
      ← ZMod.card_filter_dvd_val (N := 2 ^ s) (Nat.pow_dvd_pow 2 (Nat.min_le_right j s))]
    refine Finset.card_le_card_of_injOn (· - x₀) (fun x hx => ?_) (fun _ _ _ _ h =>
      sub_left_injective h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.pow_dvd_pow 2 (Nat.min_le_left j s)).trans
      ?_⟩
    have hval : (x - x₀).val = x.val - x₀.val := by
      rw [show x - x₀ = ((x.val - x₀.val : ℕ) : ZMod (2 ^ s)) by
        rw [Nat.cast_sub (hmin x hx), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
        ZMod.val_cast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt x))]
    have hMdvd : 2 ^ M ∣ e.val * (x - x₀).val := by
      rw [hval, ← ZMod.natCast_eq_zero_iff]
      simpa only [proj, map_add, map_mul, ZMod.cast_eq_val x, ZMod.cast_eq_val x₀, map_natCast,
        ZMod.castHom_apply, ZMod.cast_eq_val e, Nat.cast_mul, Nat.cast_sub (hmin x hx),
        add_sub_add_right_eq_sub, ← sub_mul, mul_comm] using
          sub_eq_zero.mpr ((hproj0 hx).trans (hproj0 hx₀).symm)
    rcases eq_or_ne (x - x₀).val 0 with hz | hd
    · exact hz ▸ dvd_zero _
    · have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (mul_ne_zero he0 hd)).mp hMdvd
      rw [Nat.factorization_mul he0 hd, add_apply] at hle
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd).mpr (by omega)

/-- Telescoping binary sum identity: `1 + ∑_{t < m} 2^t = 2^m` inside a `Fin s` window (`m ≤ s`). -/
theorem one_add_sum_fin_pow {s m : ℕ} (hm : m ≤ s) :
    1 + ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit (t : Fin s) :
        (if t.val < m + 1 then 2 ^ t.val else 0) =
          (if t.val < m then 2 ^ t.val else 0) + if t = ⟨m, by omega⟩ then 2 ^ m else 0 := by
      grind [Fin.ext_iff]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← add_assoc, ih (by omega), pow_succ, mul_two]

/-- **Sharp telescoping root bound for `ZMod (2 ^ (k + s))`** over `s`-bit keys `ZMod (2 ^ s)`:
for every `L δ : ZMod (2 ^ (k + s))`, the number of keys `α : ZMod (2 ^ s)` satisfying
`L * α.cast = δ` is bounded by `1 + ∑ t : Fin s, if 2 ^ (k + t + 1) ∣ L.val then 2 ^ t else 0`. -/
theorem card_filter_mul_cast_eq_le (k s : ℕ) (L δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | L * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤
      1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) := by
  by_cases hL0 : L.val = 0
  · rw [show 1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) = 2 ^ s by
      simpa [hL0] using one_add_sum_fin_pow (s := s) (m := s) le_rfl]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card (2 ^ s))
  · rw [show Finset.univ.filter (fun α : ZMod (2 ^ s) => L * (α.cast : ZMod (2 ^ (k + s))) = δ) =
        Finset.univ.filter (fun α : ZMod (2 ^ s) =>
          2 ^ (k + s) ∣ ((α.cast : ZMod (2 ^ (k + s))) * L + -δ).val) from Finset.ext fun α => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_eq_zero, add_neg_eq_zero, mul_comm L]]
    have hw_lt : L.val.factorization 2 < k + s := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      ((Nat.ordProj_le 2 hL0).trans_lt (ZMod.val_lt L))
    refine (card_filter_linear_pow_dvd_le_pow le_rfl hL0 (-δ)).trans ?_
    rw [show s - (k + s - L.val.factorization 2) = L.val.factorization 2 - k by omega,
      ← one_add_sum_fin_pow (s := s) (by omega)]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun t _ => ?_) 1
    split_ifs with ht hdvd
    · exact le_rfl
    · exact absurd ((Nat.pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd L.val 2)) hdvd
    · exact Nat.zero_le _
    · exact le_rfl

/-- **Single-opening SPDZ2k uniqueness over `ZMod (2 ^ s)`** (standalone algebraic step): whenever
`plaintextHom k s err ≠ 0`, i.e., `err` alters the `k`-bit plaintext (`¬ 2 ^ k ∣ err.val`), at most
**one** key `α : ZMod (2 ^ s)` satisfies `err * α.cast = δ` in `ZMod (2 ^ (k + s))`. -/
theorem card_filter_mul_cast_eq_le_one {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | err * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤ 1 := by
  have hnot_k := mt (plaintextHom_eq_zero_iff_dvd err).mpr herr
  have hzero (t : Fin s) : ¬ 2 ^ (k + t.val + 1) ∣ err.val :=
    fun hdvd => hnot_k ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd)
  simpa [hzero] using card_filter_mul_cast_eq_le k s err δ

/-- **Tightness boundary:** an error `e = 2 ^ (k + s - 1)` in `ZMod (2 ^ (k + s))` (`s ≥ 1`)
leaves the `k`-bit plaintext invariant (`plaintextHom k s e = 0`) and is accepted by `2 ^ (s - 1)`
keys (half of `ZMod (2 ^ s)`). -/
theorem card_filter_mul_cast_eq_half {k s : ℕ} (hs : 1 ≤ s) :
    let e : ZMod (2 ^ (k + s)) := ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))
    plaintextHom k s e = 0 ∧
      #{α : ZMod (2 ^ s) | e * (α.cast : ZMod (2 ^ (k + s))) = 0} = 2 ^ (s - 1) := by
  intro e
  have he_val : e.val = 2 ^ (k + s - 1) :=
    ZMod.val_cast_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨(plaintextHom_eq_zero_iff_dvd e).mpr (he_val ▸ Nat.pow_dvd_pow 2 (by omega)), ?_⟩
  rw [← Nat.pow_div hs (by positivity),
    ← ZMod.card_filter_dvd_val (N := 2 ^ s) (dvd_pow_self 2 (by omega))]
  refine congrArg Finset.card (Finset.ext fun α => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
  rw [ZMod.cast_eq_val, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    show k + s = (k + s - 1) + 1 by omega, pow_succ]
  exact Nat.mul_dvd_mul_iff_left (by positivity)

/-! ### Single-opening and batch `MACCheck` standalone soundness games -/

/-- Standalone single-opening SPDZ2k cheating game: samples a uniform `s`-bit MAC key
`α ← $ᵗ ZMod (2 ^ s)` and checks whether `err * α.cast = deltaShift` in `ZMod (2 ^ (k + s))`. -/
@[expose] noncomputable def ringSingleOpeningGame (k s : ℕ)
    (err deltaShift : ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod (2 ^ s)
  return decide (err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift)

/-- Standalone single-opening SPDZ2k cheating-equation soundness (`≤ 1 / 2 ^ s`) in `ℝ≥0∞`:
whenever `err` changes the `k`-bit plaintext (`plaintextHom k s err ≠ 0`), at most one `s`-bit key
accepts the forgery. -/
theorem eval_ringSingleOpeningGame_le {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (deltaShift : ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringSingleOpeningGame k s err deltaShift)) true ≤ (2 ^ s : ℝ≥0∞)⁻¹ := by
  simp only [ringSingleOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    Cslib.Probability.PMF.map_decide_apply_true, ← one_div]
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
    PMF.toOuterMeasure_uniformOfFintype_le_div (A := 1) (B := 2 ^ s) (by positivity) (by
      rw [ZMod.card, mul_comm 1 (2 ^ s)]
      exact Nat.mul_le_mul_left (2 ^ s) (card_filter_mul_cast_eq_le_one herr deltaShift))

/-- Real-valued single-opening SPDZ2k cheating-equation soundness bound (`≤ 1 / 2 ^ s`). -/
theorem probability_ringSingleOpeningGame_le {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (deltaShift : ZMod (2 ^ (k + s))) :
    Pr[ringSingleOpeningGame k s err deltaShift] ≤ 1 / (2 ^ s : ℝ) := by
  rw [one_div]
  ennreal_to_real using eval_ringSingleOpeningGame_le herr deltaShift

/-- Counting `χ₀ : ZMod (2 ^ s)` making `2 ^ (k + t + 1)` divide `(χ₀.cast * e + R).val` when
`plaintextHom k s e ≠ 0`. -/
private theorem card_filter_linear_pow_dvd_le {k s : ℕ} {e : ZMod (2 ^ (k + s))}
    (he : plaintextHom k s e ≠ 0) (R : ZMod (2 ^ (k + s))) (t : Fin s) :
    #{χ₀ : ZMod (2 ^ s) |
        2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R).val} ≤
      2 ^ (s - (t.val + 2)) := by
  have hnot_k := mt (plaintextHom_eq_zero_iff_dvd e).mpr he
  have he0 : e.val ≠ 0 := fun hz => hnot_k (hz ▸ dvd_zero _)
  have hv_lt : e.val.factorization 2 < k := by
    by_contra hge
    exact hnot_k ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two he0).mpr (by omega))
  exact (card_filter_linear_pow_dvd_le_pow (by omega) he0 R).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Original batch `(α, χ₀)` counting bound** for SPDZ2k: when `err₀` alters the `k`-bit
plaintext (`plaintextHom k s err₀ ≠ 0`), at most `(s + 5) / 4 * 2 ^ s` pairs `(α, χ₀) :
ZMod (2 ^ s) × ZMod (2 ^ s)` satisfy `(χ₀.cast * err₀ + R) * α.cast = deltaShift χ₀` for any
residual `R` and any `χ₀`-adaptive shift `deltaShift` (sharper than
[CramerDamgardEscuderoSchollXing2018]'s `(s + 1) / 2 ^ s` bound for `s ≥ 1`). -/
theorem card_filter_batch_mul_cast_le {k s : ℕ} {err₀ : ZMod (2 ^ (k + s))}
    (herr₀ : plaintextHom k s err₀ ≠ 0) (R : ZMod (2 ^ (k + s)))
    (deltaShift : ZMod (2 ^ s) → ZMod (2 ^ (k + s))) :
    4 * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
        ((p.snd.cast : ZMod (2 ^ (k + s))) * err₀ + R) * p.fst.cast = deltaShift p.snd} ≤
      (s + 5) * 2 ^ s := by
  let L : ZMod (2 ^ s) → ZMod (2 ^ (k + s)) := fun χ₀ => (χ₀.cast : ZMod (2 ^ (k + s))) * err₀ + R
  let N : Fin s → ℕ := fun t => #{χ₀ : ZMod (2 ^ s) | 2 ^ (k + t.val + 1) ∣ (L χ₀).val}
  have h1 : #{p : ZMod (2 ^ s) × ZMod (2 ^ s) | L p.snd * p.fst.cast = deltaShift p.snd} ≤
      2 ^ s + ∑ t : Fin s, 2 ^ t.val * N t := by
    calc _ = ∑ χ₀ : ZMod (2 ^ s), #{α : ZMod (2 ^ s) | L χ₀ * α.cast = deltaShift χ₀} := by
          simp only [Finset.card_filter, Fintype.sum_prod_type_right]
      _ ≤ ∑ χ₀ : ZMod (2 ^ s),
            (1 + ∑ t : Fin s, if 2 ^ (k + t.val + 1) ∣ (L χ₀).val then 2 ^ t.val else 0) :=
          Finset.sum_le_sum fun χ₀ _ => card_filter_mul_cast_eq_le k s (L χ₀) (deltaShift χ₀)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp [N, Finset.sum_ite, mul_comm]
  have h4 : 4 * ∑ t : Fin s, 2 ^ t.val * N t ≤ (s + 1) * 2 ^ s := by
    rw [Finset.mul_sum]
    calc ∑ t : Fin s, 4 * (2 ^ t.val * N t)
        ≤ ∑ t : Fin s, 4 * 2 ^ t.val * 2 ^ (s - (t.val + 2)) :=
          Finset.sum_le_sum fun t _ => by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_left _ (card_filter_linear_pow_dvd_le herr₀ R t)
      _ ≤ (s + 1) * 2 ^ s := by
          cases s with
          | zero => simp
          | succ s' =>
            rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_eq_zero_of_le (by omega), pow_zero,
              mul_one, Finset.sum_congr rfl fun (t : Fin s') _ => show
                4 * 2 ^ t.castSucc.val * 2 ^ (s' + 1 - (t.castSucc.val + 2)) = 2 ^ (s' + 1) by
                  rw [Fin.val_castSucc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
                  congr 1
                  omega]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              pow_succ']
            exact le_of_eq (by ring)
  nlinarith [Nat.mul_le_mul_left 4 h1, h4]

/-- Standalone SPDZ2k batch `MACCheck` cheating-equation game: samples an independent `s`-bit MAC
key `α ← $ᵗ ZMod (2 ^ s)` and `s`-bit public linear-combination weights
`χ ← $ᵗ (Fin T → ZMod (2 ^ s))`, and tests whether the adversary's (possibly `χ`-adaptive) shift
`deltaShift χ` satisfies `(α.cast : ZMod (2 ^ (k + s))) * ∑ ℓ, (χ ℓ).cast * err ℓ = deltaShift χ`.
-/
@[expose] noncomputable def ringMacCheckSoundnessGame (k s T : ℕ)
    (err : Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod (2 ^ s)
  let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
  return decide ((alpha.cast : ZMod (2 ^ (k + s))) *
    (∑ l : Fin T, (chi l).cast * err l) = deltaShift chi)

/-- Stateful randomized-adversary SPDZ2k batch `MACCheck` cheating-equation game: an arbitrary prior
computation `adv : ProbComp S` selects state `st` determining the error vector `err st` and
`χ`-adaptive shift `deltaShift st` before the independent key `α` and weights `χ` are sampled,
winning if some `err st l` changes the `k`-bit plaintext and the batch cheating equation holds. -/
@[expose] noncomputable def ringMacCheckSoundnessAdvGame (k s T : ℕ) {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) : ProbComp Bool := do
  let st ← adv
  let alpha ← $ᵗ ZMod (2 ^ s)
  let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
  return decide ((∃ l : Fin T, plaintextHom k s (err st l) ≠ 0) ∧
    (alpha.cast : ZMod (2 ^ (k + s))) *
      (∑ l : Fin T, (chi l).cast * err st l) = deltaShift st chi)

/-- **Original `(s + 5) / (4 * 2 ^ s)` SPDZ2k batch `MACCheck` cheating-equation soundness bound**:
whenever at least one opened error `err l₀` alters the `k`-bit plaintext
(`plaintextHom k s (err l₀) ≠ 0`), even against an adaptive shift `deltaShift`, the cheating
probability over `s`-bit `α` and `s`-bit `χ` is at most `(s + 5) / (4 * 2 ^ s)` (strictly tighter
than [CramerDamgardEscuderoSchollXing2018]'s `(s + 1) / 2 ^ s` bound for `s ≥ 1`). -/
theorem eval_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift)) true ≤
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  obtain ⟨l₀, hl₀⟩ := herr
  let split := (Equiv.piSplitAt l₀ fun _ : Fin T => ZMod (2 ^ s)).trans (Equiv.prodComm _ _)
  let e := (((Equiv.prodCongr (Equiv.refl (ZMod (2 ^ s))) split).trans
    (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  let R (rest : {j : Fin T // j ≠ l₀} → ZMod (2 ^ s)) : ZMod (2 ^ (k + s)) :=
    ∑ l ∈ Finset.univ.erase l₀, ((split.symm (rest, 0) l).cast : ZMod (2 ^ (k + s))) * err l
  have hsplit :
      ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift) =
        (PMF.uniformOfFintype ({j : Fin T // j ≠ l₀} → ZMod (2 ^ s))).bind fun rest =>
          (PMF.uniformOfFintype (ZMod (2 ^ s) × ZMod (2 ^ s))).map fun p =>
            decide (((p.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R rest) * p.fst.cast =
              deltaShift (split.symm (rest, p.snd))) := by
    simp only [ringMacCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    relabel_uniform e with p
    rcases p with ⟨alpha, chi⟩
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply, Prod.map_apply,
      Prod.swap_prod_mk, Function.comp_apply]
    rw [mul_comm, show split.symm ((split chi).1, (split chi).2) = chi from
      split.symm_apply_apply chi]
    congr 4
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
    refine congrArg₂ (· + ·) (by simp [split]) (Finset.sum_congr rfl fun l hl => ?_)
    simp [split, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hl).1]
  rw [hsplit]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun rest _ => ?_
  rw [Cslib.Probability.PMF.map_decide_apply_true]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    PMF.toOuterMeasure_uniformOfFintype_le_div (A := s + 5) (B := 4 * 2 ^ s) (by positivity) (by
      rw [Fintype.card_prod, ZMod.card]
      nlinarith [card_filter_batch_mul_cast_le hl₀ (R rest)
        fun χ₀ => deltaShift (split.symm (rest, χ₀))])

/-- Real-valued original `(s + 5) / (4 * 2 ^ s)` bound for `ringMacCheckSoundnessGame`. -/
theorem probability_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    Pr[ringMacCheckSoundnessGame k s T err deltaShift] ≤ ((s : ℝ) + 5) / (4 * (2 ^ s : ℝ)) := by
  have : (4 : ℝ≥0∞) * (2 ^ s : ℝ≥0∞) ≠ 0 := by positivity
  ennreal_to_real using eval_ringMacCheckSoundnessGame_le herr deltaShift

/-- Stateful randomized-adversary SPDZ2k batch `MACCheck` cheating-equation soundness bound
(`≤ (s + 5) / (4 * 2 ^ s)`): holds against any prior randomized computation `adv : ProbComp S` that
fixes `err st` and `deltaShift st` before the independent `s`-bit key `α` and weights `χ` are
sampled. -/
theorem eval_ringMacCheckSoundnessAdvGame_le {k s T : ℕ} {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T adv err deltaShift)) true ≤
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  rw [ringMacCheckSoundnessAdvGame, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun st _ => ?_
  by_cases herr : ∃ l : Fin T, plaintextHom k s (err st l) ≠ 0
  · simpa only [herr, true_and, ringMacCheckSoundnessGame] using
      eval_ringMacCheckSoundnessGame_le herr (deltaShift st)
  · simp [herr]

/-! ### Protocol residual bridge to `SPDZ.macCheckProtocol` -/

/-- End-to-end statistical soundness reduction for authentic `SPDZ.PartyCheckInput` residual checks
over `ZMod (2 ^ (k + s))`: if any opened value differs from its authenticated secret modulo `2 ^ k`
and the key split is `(alpha.cast + corrKey)` with uniform independent honest key share
`alpha ← $ᵗ ZMod (2 ^ s)` and weights `chi ← $ᵗ (Fin T → ZMod (2 ^ s))` (where the party MAC
shares may depend on `alpha` while keeping the underlying secrets `trueSecrets` fixed), the
residual check accepts under any `chi`-adaptive shift `deltaOpen chi` with probability at most
`(s + 5) / (4 * 2 ^ s)`. -/
theorem eval_ringMacCheck_of_authentic_le {k s n T : ℕ}
    {corrKey : ZMod (2 ^ (k + s))} {trueSecrets : Fin T → ZMod (2 ^ (k + s))}
    (shares : ZMod (2 ^ s) → Fin T → AuthShare (2 ^ (k + s)) n)
    (hsecret : ∀ alpha l, (shares alpha l).secret = trueSecrets l)
    {opened : Fin T → OpenedValue (2 ^ (k + s))}
    (inp : ZMod (2 ^ s) → (Fin T → ZMod (2 ^ s)) → Fin n → PartyCheckInput (2 ^ (k + s)) T)
    (hauth : ∀ alpha chi, PartyCheckInput.AuthenticFor
      ((alpha.cast : ZMod (2 ^ (k + s))) + corrKey) (shares alpha) opened
      (fun l => ((chi l).cast : ZMod (2 ^ (k + s)))) (inp alpha chi))
    (herr : ∃ l : Fin T, plaintextHom k s ((opened l).value - trueSecrets l) ≠ 0)
    (deltaOpen : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval do
        let alpha ← $ᵗ ZMod (2 ^ s)
        let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
        return decide ((∑ i : Fin n, checkResidual (inp alpha chi i)) + deltaOpen chi = 0))
      true ≤ ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  have hbody (alpha : ZMod (2 ^ s)) (chi : Fin T → ZMod (2 ^ s)) :
      ((∑ i : Fin n, checkResidual (inp alpha chi i)) + deltaOpen chi = 0) ↔
        (alpha.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, (chi l).cast * ((opened l).value - trueSecrets l)) =
          deltaOpen chi - corrKey *
            (∑ l : Fin T, (chi l).cast * ((opened l).value - trueSecrets l)) := by
    rw [sum_checkResidual_add_eq_zero_iff (hauth alpha chi) (deltaOpen chi),
      linearCombAddHom_apply]
    simp_rw [hsecret]
    grind
  simpa only [ringMacCheckSoundnessGame, hbody] using
    eval_ringMacCheckSoundnessGame_le herr fun chi =>
      deltaOpen chi - corrKey *
        ∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) * ((opened l).value - trueSecrets l)

end Cslib.Crypto.Protocols.MPC.SPDZ2k
