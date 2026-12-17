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
  | zero =>
    simp [AuthShare.plaintext, AuthShare.secret]
  | succ n =>
    simp only [AuthShare.plaintext, AuthShare.secret_mulOnline, map_add, map_mul] at hd he hc ⊢
    rw [hd, he, hc]
    ring

/-! ### Two-adic zero-divisor root bounds over `ZMod (2 ^ (k + s))` -/

/-- A residue `L : ZMod (2 ^ (k + s))` vanishes under `plaintextHom k s` if and only if
`2 ^ k ∣ L.val`. -/
theorem plaintextHom_eq_zero_iff_dvd {k s : ℕ} (L : ZMod (2 ^ (k + s))) :
    plaintextHom k s L = 0 ↔ 2 ^ k ∣ L.val := by
  rw [plaintextHom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- Divisibility cancellation for `2 ^ m ∣ n * d` using `n.factorization 2` when `n ≠ 0`. -/
private theorem pow_sub_factorization_dvd_of_pow_dvd_mul {m n d : ℕ} (hn : n ≠ 0)
    (hdvd : 2 ^ m ∣ n * d) :
    2 ^ (m - n.factorization 2) ∣ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact dvd_zero _
  · have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (mul_ne_zero hn hd)).mp hdvd
    rw [Nat.factorization_mul hn hd, add_apply] at hle
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd).mpr (by omega)

/-- Shared congruence-cardinality helper in `ZMod (2 ^ s)`: if some `x₀ : ZMod (2 ^ s)` satisfies
`x₀.val ≤ x.val` and `2 ^ M ∣ a * (x.val - x₀.val)` (`a ≠ 0`) for every `x ∈ F`, then
`F.card ≤ 2 ^ (s - (M - a.factorization 2))`. -/
private theorem card_filter_le_pow_sub_of_mul_dvd {s M a : ℕ} (ha : a ≠ 0)
    {F : Finset (ZMod (2 ^ s))}
    (hdvd : ∃ x₀ : ZMod (2 ^ s), ∀ x ∈ F, x₀.val ≤ x.val ∧ 2 ^ M ∣ a * (x.val - x₀.val)) :
    F.card ≤ 2 ^ (s - (M - a.factorization 2)) := by
  obtain ⟨x₀, hx₀⟩ := hdvd
  set j := M - a.factorization 2
  have hinj : ∀ x ∈ F, 2 ^ j ∣ (x - x₀).val := fun x hx => by
    have hsub := pow_sub_factorization_dvd_of_pow_dvd_mul ha (hx₀ x hx).right
    have hlt : x.val - x₀.val < 2 ^ s := by have := ZMod.val_lt x; omega
    have hcast : (x - x₀ : ZMod (2 ^ s)) = ((x.val - x₀.val : ℕ) : ZMod (2 ^ s)) := by
      rw [Nat.cast_sub (hx₀ x hx).left, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rwa [hcast, ZMod.val_cast_of_lt hlt]
  by_cases hjs : j ≤ s
  · have hcard := ZMod.card_filter_dvd_val (N := 2 ^ s) (Nat.pow_dvd_pow 2 hjs)
    rw [Nat.pow_div hjs (by positivity)] at hcard
    rw [← hcard]
    exact Finset.card_le_card_of_injOn (· - x₀)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj x hx⟩)
      (fun _ _ _ _ h => sub_left_injective h)
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    refine Finset.card_le_one.mpr fun x₁ h₁ x₂ h₂ => ?_
    have hltpow : 2 ^ s < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
    have hz : ∀ x ∈ F, x - x₀ = 0 := fun x hx =>
      ZMod.val_injective _
        ((Nat.eq_zero_of_dvd_of_lt (hinj x hx) ((ZMod.val_lt _).trans hltpow)).trans
          ZMod.val_zero.symm)
    exact sub_left_injective ((hz x₁ h₁).trans (hz x₂ h₂).symm)

/-- Telescoping binary sum identity: `1 + ∑_{t < m} 2^t = 2^m` inside a `Fin s` window (`m ≤ s`). -/
theorem one_add_sum_fin_pow {s m : ℕ} (hm : m ≤ s) :
    1 + ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) = 2 ^ m := by
  have hsplit : ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) =
      ∑ i ∈ Finset.range m, 2 ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 2 ^ i else 0) s, ← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsplit, Nat.geomSum_eq (by omega : 2 ≤ 2)]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  simp only [Nat.reduceSub, Nat.div_one]; omega

/-- **Sharp telescoping root bound for `ZMod (2 ^ (k + s))`** over `s`-bit keys `ZMod (2 ^ s)`:
for every `L δ : ZMod (2 ^ (k + s))`, the number of keys `α : ZMod (2 ^ s)` satisfying
`L * α.cast = δ` is bounded by `1 + ∑ t : Fin s, if 2 ^ (k + t + 1) ∣ L.val then 2 ^ t else 0`. -/
theorem card_filter_mul_cast_eq_le (k s : ℕ) (L δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | L * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤
      1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) := by
  let F := Finset.univ.filter fun α : ZMod (2 ^ s) => L * (α.cast : ZMod (2 ^ (k + s))) = δ
  change F.card ≤ _
  by_cases hL0 : L.val = 0
  · rw [show 1 + ∑ t : Fin s, (if 2 ^ (k + t.val + 1) ∣ L.val then 2 ^ t.val else 0) = 2 ^ s by
      simpa [hL0] using one_add_sum_fin_pow (s := s) (m := s) le_rfl]
    exact (Finset.card_le_univ F).trans_eq (ZMod.card (2 ^ s))
  · by_cases hne : F.Nonempty
    · obtain ⟨α₀, hα₀, hmin⟩ := F.exists_min_image ZMod.val hne
      have hF_le : F.card ≤ 2 ^ (s - (k + s - L.val.factorization 2)) := by
        refine card_filter_le_pow_sub_of_mul_dvd hL0 ⟨α₀, fun α hα => ⟨hmin α hα, ?_⟩⟩
        have hdiff : ((L.val * (α.val - α₀.val) : ℕ) : ZMod (2 ^ (k + s))) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_sub (hmin α hα),
            ← ZMod.cast_eq_val α, ← ZMod.cast_eq_val α₀]
          linear_combination (Finset.mem_filter.mp hα).right - (Finset.mem_filter.mp hα₀).right
        exact (ZMod.natCast_eq_zero_iff _ _).mp hdiff
      set w := L.val.factorization 2
      have hw_lt : w < k + s := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        ((Nat.ordProj_le 2 hL0).trans_lt (ZMod.val_lt L))
      set m := w - k
      have hm_le : m ≤ s := by omega
      rw [show s - (k + s - w) = m by omega] at hF_le
      refine hF_le.trans ?_
      rw [← one_add_sum_fin_pow hm_le]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun t _ => ?_) 1
      split_ifs with ht hdvd
      · exact le_rfl
      · exact False.elim (hdvd ((Nat.pow_dvd_pow 2 (by omega : k + t.val + 1 ≤ w)).trans
          (Nat.ordProj_dvd L.val 2)))
      · exact Nat.zero_le _
      · exact le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _

/-- **Single-opening SPDZ2k uniqueness over `ZMod (2 ^ s)`** (standalone algebraic step): whenever
`plaintextHom k s err ≠ 0`, i.e., `err` alters the `k`-bit plaintext (`¬ 2 ^ k ∣ err.val`), at most
**one** key `α : ZMod (2 ^ s)` satisfies `err * α.cast = δ` in `ZMod (2 ^ (k + s))`. -/
theorem card_filter_mul_cast_eq_le_one {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (δ : ZMod (2 ^ (k + s))) :
    #{α : ZMod (2 ^ s) | err * (α.cast : ZMod (2 ^ (k + s))) = δ} ≤ 1 := by
  have hnot_k : ¬ 2 ^ k ∣ err.val := fun hdvd => herr ((plaintextHom_eq_zero_iff_dvd err).mpr hdvd)
  have hle := card_filter_mul_cast_eq_le k s err δ
  have hzero : ∀ t : Fin s, ¬ 2 ^ (k + t.val + 1) ∣ err.val := fun t hdvd =>
    hnot_k ((Nat.pow_dvd_pow 2 (by omega : k ≤ k + t.val + 1)).trans hdvd)
  simpa [hzero] using hle

/-- **Tightness boundary:** an error `e = 2 ^ (k + s - 1)` in `ZMod (2 ^ (k + s))` (`s ≥ 1`)
leaves the `k`-bit plaintext invariant (`plaintextHom k s e = 0`) and is accepted by `2 ^ (s - 1)`
keys (half of `ZMod (2 ^ s)`). -/
theorem card_filter_mul_cast_eq_half {k s : ℕ} (hs : 1 ≤ s) :
    let e : ZMod (2 ^ (k + s)) := ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))
    plaintextHom k s e = 0 ∧
      #{α : ZMod (2 ^ s) | e * (α.cast : ZMod (2 ^ (k + s))) = 0} = 2 ^ (s - 1) := by
  intro e
  have hlt : 2 ^ (k + s - 1) < 2 ^ (k + s) := Nat.pow_lt_pow_right (by omega) (by omega)
  have he_val : e.val = 2 ^ (k + s - 1) := ZMod.val_cast_of_lt hlt
  refine ⟨(plaintextHom_eq_zero_iff_dvd e).mpr ?_, ?_⟩
  · rw [he_val]
    exact Nat.pow_dvd_pow 2 (by omega)
  · have h2dvd : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    have hcard := ZMod.card_filter_dvd_val (N := 2 ^ s) h2dvd
    rw [Nat.pow_div hs (by positivity)] at hcard
    rw [← hcard]
    congr 1
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmul : e * (α.cast : ZMod (2 ^ (k + s))) =
        ((2 ^ (k + s - 1) * α.val : ℕ) : ZMod (2 ^ (k + s))) := by
      rw [Nat.cast_mul, ZMod.cast_eq_val]
    rw [hmul, ZMod.natCast_eq_zero_iff, show k + s = (k + s - 1) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (k + s - 1))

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
    Cslib.Probability.PMF.map_decide_apply_true]
  calc (PMF.uniformOfFintype (ZMod (2 ^ s))).toOuterMeasure
        {alpha : ZMod (2 ^ s) | err * (alpha.cast : ZMod (2 ^ (k + s))) = deltaShift}
      ≤ ((1 : ℕ) : ℝ≥0∞) / (2 ^ s : ℕ) := by
        refine PMF.toOuterMeasure_uniformOfFintype_le_div (by positivity) ?_
        rw [ZMod.card, mul_comm 1 (2 ^ s)]
        exact Nat.mul_le_mul_left (2 ^ s) (card_filter_mul_cast_eq_le_one herr deltaShift)
    _ = (2 ^ s : ℝ≥0∞)⁻¹ := by rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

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
  let F := Finset.univ.filter fun χ₀ : ZMod (2 ^ s) =>
    2 ^ (k + t.val + 1) ∣ ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R).val
  change F.card ≤ _
  by_cases hne : F.Nonempty
  · obtain ⟨χ₀, hχ₀, hmin⟩ := F.exists_min_image ZMod.val hne
    have hnot_k : ¬ 2 ^ k ∣ e.val := fun hd => he ((plaintextHom_eq_zero_iff_dvd e).mpr hd)
    have he0 : e.val ≠ 0 := fun hz => hnot_k (hz ▸ dvd_zero _)
    have hv_lt : e.val.factorization 2 < k := by
      by_contra hge
      exact hnot_k ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two he0).mpr (by omega))
    have hm_dvd_mod : 2 ^ (k + t.val + 1) ∣ 2 ^ (k + s) := Nat.pow_dvd_pow 2 (by omega)
    let proj := ZMod.castHom hm_dvd_mod (ZMod (2 ^ (k + t.val + 1)))
    have hpow_le := card_filter_le_pow_sub_of_mul_dvd (M := k + t.val + 1) he0
      ⟨χ₀, fun χ hχ => ⟨hmin χ hχ, ?_⟩⟩
    · exact hpow_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have h1 : proj ((χ.cast : ZMod (2 ^ (k + s))) * e + R) = 0 := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
        exact (Finset.mem_filter.mp hχ).right
      have h0 : proj ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R) = 0 := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
        exact (Finset.mem_filter.mp hχ₀).right
      have hcast : ((e.val * (χ.val - χ₀.val) : ℕ) : ZMod (2 ^ (k + t.val + 1))) = 0 := by
        calc ((e.val * (χ.val - χ₀.val) : ℕ) : ZMod (2 ^ (k + t.val + 1)))
            = proj (((χ.cast : ZMod (2 ^ (k + s))) - (χ₀.cast : ZMod (2 ^ (k + s)))) * e) := by
              rw [ZMod.cast_eq_val χ, ZMod.cast_eq_val χ₀, map_mul, map_sub, map_natCast,
                map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val e, Nat.cast_mul,
                Nat.cast_sub (hmin χ hχ), mul_comm]
          _ = proj ((χ.cast : ZMod (2 ^ (k + s))) * e + R) -
                proj ((χ₀.cast : ZMod (2 ^ (k + s))) * e + R) := by
              simp only [map_mul, map_sub, map_add]; ring
          _ = 0 := by rw [h1, h0, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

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
  have hsum :
      #{p : ZMod (2 ^ s) × ZMod (2 ^ s) | (L p.snd) * p.fst.cast = deltaShift p.snd} =
        ∑ χ₀ : ZMod (2 ^ s), #{α : ZMod (2 ^ s) | (L χ₀) * α.cast = deltaShift χ₀} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun χ₀ _ => (Finset.card_filter _ _).symm
  have hbound :
      ∑ χ₀ : ZMod (2 ^ s), #{α : ZMod (2 ^ s) | (L χ₀) * α.cast = deltaShift χ₀} ≤
        2 ^ s + ∑ t : Fin s, 2 ^ t.val * N t := by
    calc ∑ χ₀ : ZMod (2 ^ s), #{α : ZMod (2 ^ s) | (L χ₀) * α.cast = deltaShift χ₀}
        ≤ ∑ χ₀ : ZMod (2 ^ s),
            (1 + ∑ t : Fin s, if 2 ^ (k + t.val + 1) ∣ (L χ₀).val then 2 ^ t.val else 0) :=
          Finset.sum_le_sum fun χ₀ _ => card_filter_mul_cast_eq_le k s (L χ₀) (deltaShift χ₀)
      _ = 2 ^ s + ∑ t : Fin s, ∑ χ₀ : ZMod (2 ^ s),
            if 2 ^ (k + t.val + 1) ∣ (L χ₀).val then 2 ^ t.val else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
            mul_one, Finset.sum_comm]
      _ = 2 ^ s + ∑ t : Fin s, 2 ^ t.val * N t := by
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [N]
          rw [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ₀ _ => by split_ifs <;> simp
  have h4 : 4 * ∑ t : Fin s, 2 ^ t.val * N t ≤ (s + 1) * 2 ^ s := by
    rw [Finset.mul_sum]
    calc ∑ t : Fin s, 4 * (2 ^ t.val * N t)
        ≤ ∑ t : Fin s, 4 * 2 ^ t.val * 2 ^ (s - (t.val + 2)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← mul_assoc]
          exact Nat.mul_le_mul_left _ (card_filter_linear_pow_dvd_le herr₀ R t)
      _ ≤ (s + 1) * 2 ^ s := by
          cases s with
          | zero => simp
          | succ s' =>
            rw [Fin.sum_univ_castSucc]
            have hprefix :
                ∑ t : Fin s', 4 * 2 ^ t.castSucc.val * 2 ^ (s' + 1 - (t.castSucc.val + 2)) =
                  s' * 2 ^ (s' + 1) := by
              calc ∑ t : Fin s', 4 * 2 ^ t.castSucc.val * 2 ^ (s' + 1 - (t.castSucc.val + 2))
                  = ∑ _ : Fin s', 2 ^ (s' + 1) := Finset.sum_congr rfl fun t _ => by
                    rw [Fin.val_castSucc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
                    congr 1; omega
                _ = s' * 2 ^ (s' + 1) := by simp
            have hlast : 4 * 2 ^ (Fin.last s').val * 2 ^ (s' + 1 - ((Fin.last s').val + 2)) =
                2 * 2 ^ (s' + 1) := by
              rw [Fin.val_last, Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one,
                show 4 * 2 ^ s' = 2 * 2 ^ (s' + 1) by rw [pow_succ']; ring]
            rw [hprefix, hlast, ← Nat.add_mul]
  calc 4 * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
          ((p.snd.cast : ZMod (2 ^ (k + s))) * err₀ + R) * p.fst.cast = deltaShift p.snd}
      = 4 * ∑ χ₀ : ZMod (2 ^ s), #{α : ZMod (2 ^ s) | (L χ₀) * α.cast = deltaShift χ₀} := by
        rw [hsum]
    _ ≤ 4 * (2 ^ s + ∑ t : Fin s, 2 ^ t.val * N t) := Nat.mul_le_mul_left 4 hbound
    _ ≤ 4 * 2 ^ s + (s + 1) * 2 ^ s := by rw [Nat.mul_add]; exact Nat.add_le_add_left h4 _
    _ = (s + 5) * 2 ^ s := by ring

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
  let e : (({j : Fin T // j ≠ l₀} → ZMod (2 ^ s)) × (ZMod (2 ^ s) × ZMod (2 ^ s))) ≃
      ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)) :=
    { toFun := fun ⟨rest, alpha, chi0⟩ => (alpha, split.symm (rest, chi0))
      invFun := fun ⟨alpha, chi⟩ => ((split chi).fst, alpha, (split chi).snd)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  have hgame :
      ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift) =
        (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).map fun p =>
          decide ((p.fst.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, (p.snd l).cast * err l) = deltaShift p.snd) := by
    simp only [ringMacCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    exact PMF.uniformOfFintype_bind_map _
  rw [hgame, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.uniformOfFintype_prod,
    PMF.map_bind]
  simp only [PMF.map_comp]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun rest _ => ?_
  let R : ZMod (2 ^ (k + s)) :=
    ∑ l ∈ Finset.univ.erase l₀, ((split.symm (rest, 0) l).cast : ZMod (2 ^ (k + s))) * err l
  let δ : ZMod (2 ^ s) → ZMod (2 ^ (k + s)) := fun χ₀ => deltaShift (split.symm (rest, χ₀))
  have hsum (χ₀ : ZMod (2 ^ s)) :
      (∑ l : Fin T, (split.symm (rest, χ₀) l).cast * err l) =
        (χ₀.cast : ZMod (2 ^ (k + s))) * err l₀ + R := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l hl => ?_)
    · simp [split, Equiv.piSplitAt_symm_apply]
    · simp [split, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hl).left]
  rw [PMF.map_apply_eq_toOuterMeasure]
  dsimp only [Function.comp_apply]
  have hpre :
      {p : ZMod (2 ^ s) × ZMod (2 ^ s) |
          decide ((((e (rest, p)).1.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, ((e (rest, p)).2 l).cast * err l)) = deltaShift (e (rest, p)).2) = true} =
        {p : ZMod (2 ^ s) × ZMod (2 ^ s) |
          ((p.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * p.fst.cast = δ p.snd} := by
    ext p
    simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq, Set.mem_ofPred_eq]
    rw [hsum p.snd, mul_comm]
  rw [hpre]
  have hdiv := PMF.toOuterMeasure_uniformOfFintype_le_div
    (α := ZMod (2 ^ s) × ZMod (2 ^ s))
    (P := fun p : ZMod (2 ^ s) × ZMod (2 ^ s) =>
      ((p.snd.cast : ZMod (2 ^ (k + s))) * err l₀ + R) * p.fst.cast = δ p.snd)
    (A := s + 5) (B := 4 * 2 ^ s) (by positivity) (by
      rw [Fintype.card_prod, ZMod.card,
        show 4 * 2 ^ s * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) | _} =
          2 ^ s * (4 * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) | _}) by ring]
      exact (Nat.mul_le_mul_left _ (card_filter_batch_mul_cast_le hl₀ R δ)).trans_eq (by ring))
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hdiv

/-- Real-valued original `(s + 5) / (4 * 2 ^ s)` bound for `ringMacCheckSoundnessGame`. -/
theorem probability_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    Pr[ringMacCheckSoundnessGame k s T err deltaShift] ≤ ((s : ℝ) + 5) / (4 * (2 ^ s : ℝ)) := by
  have h := eval_ringMacCheckSoundnessGame_le herr deltaShift
  have hne_top : ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) ≠ ⊤ := by
    rw [div_eq_mul_inv]
    refine ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr ?_)
    exact mul_ne_zero (by norm_num) (pow_ne_zero s (by norm_num))
  ennreal_to_real using h

/-- Stateful randomized-adversary SPDZ2k batch `MACCheck` cheating-equation soundness bound
(`≤ (s + 5) / (4 * 2 ^ s)`): holds against any prior randomized computation `adv : ProbComp S` that
fixes `err st` and `deltaShift st` before the independent `s`-bit key `α` and weights `χ` are
sampled. -/
theorem eval_ringMacCheckSoundnessAdvGame_le {k s T : ℕ} {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T adv err deltaShift)) true ≤
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  unfold ringMacCheckSoundnessAdvGame
  rw [ProbComp.eval_bind]
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro st _
  by_cases herr : ∃ l : Fin T, plaintextHom k s (err st l) ≠ 0
  · have heq :
        (ProbComp.eval do
          let alpha ← $ᵗ ZMod (2 ^ s)
          let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
          return decide ((∃ l : Fin T, plaintextHom k s (err st l) ≠ 0) ∧
            (alpha.cast : ZMod (2 ^ (k + s))) *
              (∑ l : Fin T, (chi l).cast * err st l) = deltaShift st chi)) =
          ProbComp.eval (ringMacCheckSoundnessGame k s T (err st) (deltaShift st)) := by
      simp only [herr, true_and, ringMacCheckSoundnessGame]
    rw [heq]
    exact eval_ringMacCheckSoundnessGame_le herr (deltaShift st)
  · simp [herr]

/-! ### Protocol residual bridge to `SPDZ.macCheckProtocol` -/

/-- Under an honest/corrupt global MAC-key split `(alpha.cast : ZMod (2 ^ (k + s))) + corrKey`,
an authentic `SPDZ.PartyCheckInput (2 ^ (k + s)) T` batch with lifted `s`-bit weights
`fun l => (chi l).cast` and adversarial residual shift `deltaOpen` cancels to `0` if and only if
`alpha` and `chi` satisfy the SPDZ2k cheating equation against `deltaOpen - corrKey * L`. -/
private theorem ringCheckResidual_add_eq_zero_iff {k s n T : ℕ} {alpha : ZMod (2 ^ s)}
    {corrKey : ZMod (2 ^ (k + s))} {shares : Fin T → AuthShare (2 ^ (k + s)) n}
    {opened : Fin T → OpenedValue (2 ^ (k + s))} {chi : Fin T → ZMod (2 ^ s)}
    {inp : Fin n → PartyCheckInput (2 ^ (k + s)) T}
    (hauth : PartyCheckInput.AuthenticFor
      ((alpha.cast : ZMod (2 ^ (k + s))) + corrKey) shares opened
      (fun l => ((chi l).cast : ZMod (2 ^ (k + s)))) inp)
    (deltaOpen : ZMod (2 ^ (k + s))) :
    (∑ i : Fin n, checkResidual (inp i)) + deltaOpen = 0 ↔
      (alpha.cast : ZMod (2 ^ (k + s))) *
          (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
            ((opened l).value - (shares l).secret)) =
        deltaOpen - corrKey * (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
            ((opened l).value - (shares l).secret)) := by
  rw [sum_checkResidual_add_eq_zero_iff hauth deltaOpen, linearCombAddHom_apply]
  constructor <;> intro h <;> linear_combination h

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
  have heq :
      (do
          let alpha ← $ᵗ ZMod (2 ^ s)
          let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
          return decide ((∑ i : Fin n, checkResidual (inp alpha chi i)) + deltaOpen chi = 0)) =
        ringMacCheckSoundnessGame k s T
          (fun l => (opened l).value - trueSecrets l)
          (fun chi => deltaOpen chi - corrKey *
            (∑ l : Fin T, ((chi l).cast : ZMod (2 ^ (k + s))) *
              ((opened l).value - trueSecrets l))) := by
    refine congrArg (fun f => ($ᵗ ZMod (2 ^ s)) >>= f) (funext fun alpha => ?_)
    refine congrArg (fun f => ($ᵗ (Fin T → ZMod (2 ^ s))) >>= f) (funext fun chi => ?_)
    simp only [ringCheckResidual_add_eq_zero_iff (hauth alpha chi) (deltaOpen chi), hsecret]
  rw [heq]
  exact eval_ringMacCheckSoundnessGame_le herr _

end Cslib.Crypto.Protocols.MPC.SPDZ2k
