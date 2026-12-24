/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.NybergRueppelSig

/-!
# Concrete Tests for Nyberg–Rueppel Message-Recovery Signatures

Non-vacuous concrete evaluations and boundary checks for `Cslib.Crypto.Protocols.NybergRueppelSig`
over `ZMod 7` and degenerate/composite boundaries over `ZMod 7` (`g = 0`, `f = id`) and `ZMod 6`:

1. **Positive `ZMod 7` and `ZMod 7 × ZMod 7` checks:** `DecidableEq`/`Fintype`/`Nonempty` on
   `Signature 7` (`card = 49`), concrete `sign`/`recover` and `r ≠ 0`-guarded `sign?`/`recover?`
   evaluation with nonlinear mask `u ↦ u ^ 5 + 1`, non-honest two-fork extraction (`forkSig7`),
   and `map_sign_r_uniform` over `ZMod 7 × ZMod 7` (`|G| = 49 > 7`) via subgroup `Set.InjOn`.
2. **Degenerate, zero-`r`, and composite boundaries:** `r = 0` public-key independence of raw
   `recover`, `r = 0` nonce exposure of raw `sign`, unconditional rejection by `sign?`/`recover?`,
   non-uniform `r` under the 2-to-1 even mask `u ↦ u ^ 2`, fixed-message `s` collapse at `f = id`
   (`PMF.pure 0 ≠ uniformOfFintype (ZMod 7)`), `g = 0` concrete key-blindness checks, and
   composite `ZMod 6` where recovery still holds, distinct keys `4 ≠ 1` collide on `pk = 1 • 2`,
   and `extractSK` fails on zero-divisor difference `2`.
-/

public section

namespace CslibFrontierTests.Crypto.NybergRueppelSig

open Cslib.Crypto.Protocols.NybergRueppelSig Cslib.Probability

/-! ### 1. Positive Prime-Order Checks (`ZMod 7`) -/

/-- Nonlinear injective mask `u ↦ u ^ 5 + 1` on `ZMod 7`. -/
@[expose] def mask7 (u : ZMod 7) : ZMod 7 := u ^ 5 + 1

/-- Concrete signature fixture over `ZMod 7` (`g = 2`, `sk = 3`, `m = 4`, `k = 5`). -/
@[expose] def sig7 : Signature 7 := sign (2 : ZMod 7) mask7 3 4 5

/-- Distinct forked signature sharing the reconstructed commitment of `sig7`. -/
@[expose] def forkSig7 : Signature 7 := ⟨1, 2⟩

/-- `DecidableEq`, `Nonempty`, and `Fintype` on `Signature 7` (`card = 49`). -/
example : sig7 = ⟨3, 3⟩ ∧ sig7 ≠ forkSig7 ∧
    Fintype.card (Signature 7) = 49 ∧ Nonempty (Signature 7) := by
  refine ⟨by decide, by decide, ?_, inferInstance⟩
  rw [Fintype.card_congr
    { toFun := fun sig => (sig.r, sig.s)
      invFun := fun p => match p with | (r₀, s₀) => ⟨r₀, s₀⟩
      left_inv := fun sig => by cases sig; rfl
      right_inv := fun p => by cases p; rfl }]
  simp

/-- Concrete commitment reconstruction, exact recovery, and non-honest two-fork extraction on
`ZMod 7`. -/
example :
    sig7.s • (2 : ZMod 7) + sig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) = (5 : ZMod 7) • (2 : ZMod 7) ∧
      recover (2 : ZMod 7) mask7 ((3 : ZMod 7) • (2 : ZMod 7)) sig7 = 4 ∧
      sig7.s • (2 : ZMod 7) + sig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) =
        forkSig7.s • (2 : ZMod 7) + forkSig7.r • ((3 : ZMod 7) • (2 : ZMod 7)) ∧
      sig7.r ≠ forkSig7.r ∧
      extractSK sig7 forkSig7 • (2 : ZMod 7) = (3 : ZMod 7) • (2 : ZMod 7) ∧
      extractSK sig7 forkSig7 = 3 := by
  have hinv : (sig7.r - forkSig7.r)⁻¹ = 4 := by
    have hr : sig7.r - forkSig7.r = ((2 : ℕ) : ZMod 7) := by decide
    have hmul : ((2 : ℕ) : ZMod 7) * 4 = 1 := by decide
    rw [hr]
    calc
      ((2 : ℕ) : ZMod 7)⁻¹ = ((2 : ℕ) : ZMod 7)⁻¹ * (((2 : ℕ) : ZMod 7) * 4) := by
        rw [hmul, mul_one]
      _ = (((2 : ℕ) : ZMod 7) * ((2 : ℕ) : ZMod 7)⁻¹) * 4 := by
        rw [← mul_assoc, mul_comm ((2 : ℕ) : ZMod 7)⁻¹]
      _ = 4 := by rw [ZMod.coe_mul_inv_eq_one 2 (by decide), one_mul]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals
    simp only [extractSK, hinv]
    decide

/-- Positive `r ≠ 0` guarded signing and recovery on `ZMod 7`. -/
example :
    sig7.r ≠ 0 ∧
      sign? (2 : ZMod 7) mask7 3 4 5 = some sig7 ∧
      recover? (2 : ZMod 7) mask7 ((3 : ZMod 7) • (2 : ZMod 7)) sig7 = some 4 ∧
      (sign? (2 : ZMod 7) mask7 3 4 5).bind
        (recover? (2 : ZMod 7) mask7 ((3 : ZMod 7) • (2 : ZMod 7))) = some 4 := by
  decide

/-- Positive `Set.InjOn` witness for `map_sign_r_uniform` in `G = ZMod 7 × ZMod 7` (`|G| = 49 > 7`),
where global `Function.Injective Prod.fst` fails yet `Prod.fst` is injective on `⟨(1, 0)⟩`. -/
example :
    ¬ Function.Injective (Prod.fst : ZMod 7 × ZMod 7 → ZMod 7) ∧
      (PMF.uniformOfFintype (ZMod 7)).map
          (fun k => (sign ((1 : ZMod 7), (0 : ZMod 7)) Prod.fst 3 4 k).r) =
        PMF.uniformOfFintype (ZMod 7) := by
  have hg : ((1 : ZMod 7), (0 : ZMod 7)) ≠ 0 := by decide
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨fun hinj => h01 (congrArg Prod.snd (hinj (a₁ := (0, 0)) (a₂ := (0, 1)) rfl)), ?_⟩
  refine map_sign_r_uniform hg Prod.fst ?_ 3 4
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ h
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h ⊢
  exact Prod.ext h rfl

/-! ### 2. Degenerate, Zero-`r`, and Composite-Modulus Boundaries -/

/-- Zero-`r` public-key independence and guarded rejection: `⟨0, 0⟩` recovers `6` under every
`pk : ZMod 7` (including distinct `0 ≠ (3 : ZMod 7) • 2`) without knowing `sk`, whereas `recover?`
rejects it with `none`. -/
example :
    ((0 : ZMod 7) ≠ (3 : ZMod 7) • (2 : ZMod 7)) ∧
      (∀ pk : ZMod 7, recover (2 : ZMod 7) mask7 pk ⟨0, 0⟩ = 6) ∧
      (∀ pk : ZMod 7, recover? (2 : ZMod 7) mask7 pk ⟨0, 0⟩ = none) := by
  decide

/-- Zero-`r` nonce exposure and guarded rejection: since `mask7 (1 • 2) = 5` and `2 + 5 = 0` in
`ZMod 7`, raw `sign` returns `⟨0, 1⟩` exposing `k = 1` for every `sk : ZMod 7`, whereas `sign?`
rejects with `none`. -/
example :
    mask7 ((1 : ZMod 7) • (2 : ZMod 7)) = 5 ∧
      (∀ sk : ZMod 7, sign (2 : ZMod 7) mask7 sk 2 1 = ⟨0, 1⟩) ∧
      (∀ sk : ZMod 7, sign? (2 : ZMod 7) mask7 sk 2 1 = none) := by
  decide

/-- Negative `Set.InjOn` witness: the 2-to-1 even mask `u ↦ u ^ 2` (modeling `f (-P) = f P`) is
not injective on `⟨2⟩` in `ZMod 7` and yields a non-uniform `r` distribution (`mass 0` at `3`). -/
example :
    ¬ Set.InjOn (fun u : ZMod 7 => u ^ 2) (Set.range fun k : ZMod 7 => k • (2 : ZMod 7)) ∧
      (PMF.uniformOfFintype (ZMod 7)).map
          (fun k => (sign (2 : ZMod 7) (fun u : ZMod 7 => u ^ 2) 3 0 k).r) ≠
        PMF.uniformOfFintype (ZMod 7) := by
  refine ⟨fun hinj => ?_, fun heq => ?_⟩
  · have h := hinj ⟨1, rfl⟩ ⟨6, rfl⟩ (by decide)
    exact absurd h (by decide)
  · have hnone : ∀ k : ZMod 7, (sign (2 : ZMod 7) (fun u : ZMod 7 => u ^ 2) 3 0 k).r ≠ 3 := by
      decide
    have hnot : (3 : ZMod 7) ∉
        ((PMF.uniformOfFintype (ZMod 7)).map
          (fun k => (sign (2 : ZMod 7) (fun u : ZMod 7 => u ^ 2) 3 0 k).r)).support := by
      simp only [PMF.mem_support_map_iff, not_exists, not_and]
      intro k _ h
      exact hnone k h
    have hmem : (3 : ZMod 7) ∈ (PMF.uniformOfFintype (ZMod 7)).support := by
      simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    rw [heq] at hnot
    exact hnot hmem

/-- Fixed-message `s` collapses to point mass `0` (distinct from uniform on `ZMod 7`) when
`f = id`, `g = 1`, `sk = 1`, `m = 0`. -/
example :
    (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) =
        _root_.PMF.pure (0 : ZMod 7) ∧
      (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) ≠
        PMF.uniformOfFintype (ZMod 7) := by
  have hconst : (fun k : ZMod 7 => (sign (1 : ZMod 7) id 1 0 k).s) = fun _ => 0 := by
    ext k
    simp [sign]
  have hcol :
      (PMF.uniformOfFintype (ZMod 7)).map (fun k => (sign (1 : ZMod 7) id 1 0 k).s) =
        _root_.PMF.pure (0 : ZMod 7) := by
    rw [hconst]
    exact PMF.map_const _ 0
  refine ⟨hcol, ?_⟩
  intro heq
  have hval := congrArg (fun d : PMF (ZMod 7) => d 0) (hcol.symm.trans heq)
  simp only [PMF.pure_apply, ite_true, PMF.uniformOfFintype_apply, ZMod.card,
    Nat.cast_ofNat] at hval
  have hmul := congrArg (· * (7 : ENNReal)) hval
  rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top] at hmul
  norm_num at hmul

/-- With `g = 0`, `r` ignores the nonce and every candidate `sk'` matches `pk = 0` and recovers
the signed message. -/
example :
    (sign (0 : ZMod 7) mask7 3 4 5).r = 4 + mask7 0 ∧
      (sign (0 : ZMod 7) mask7 3 4 5).r = (sign (0 : ZMod 7) mask7 3 4 2).r ∧
      recover (0 : ZMod 7) mask7 ((5 : ZMod 7) • 0) (sign 0 mask7 3 4 2) = 4 := by
  decide

/-- Over composite `ZMod 6`, recovery still holds, distinct key `4 ≠ 1` shares `pk = 1 • 2`
and also recovers `5`, and same-nonce extraction fails on the zero divisor `r₁ - r₂ = 2`. -/
example :
    recover (2 : ZMod 6) id ((1 : ZMod 6) • 2) (sign (2 : ZMod 6) id 1 5 3) = 5 ∧
      (∃ sk' : ZMod 6, sk' ≠ 1 ∧ sk' • (2 : ZMod 6) = (1 : ZMod 6) • 2 ∧
        recover (2 : ZMod 6) id (sk' • 2) (sign (2 : ZMod 6) id 1 5 3) = 5) ∧
      (sign (1 : ZMod 6) id 5 3 2).r - (sign (1 : ZMod 6) id 5 1 2).r = 2 ∧
      extractSK (sign (1 : ZMod 6) id 5 3 2) (sign (1 : ZMod 6) id 5 1 2) ≠ 5 := by
  refine ⟨by decide, ⟨4, by decide, by decide, by decide⟩, by decide, ?_⟩
  · intro h
    have hmul := congrArg ((2 : ZMod 6) * ·) h
    have hg : (2 : ZMod 6) * (2 : ZMod 6)⁻¹ = 2 := by
      rw [ZMod.mul_inv_eq_gcd]
      decide
    have hr : (sign (1 : ZMod 6) id 5 3 2).r - (sign (1 : ZMod 6) id 5 1 2).r = 2 := by decide
    have hs : (sign (1 : ZMod 6) id 5 1 2).s - (sign (1 : ZMod 6) id 5 3 2).s = 4 := by decide
    rw [extractSK, hr, hs, ← mul_assoc, hg] at hmul
    exact absurd hmul (by decide)

end CslibFrontierTests.Crypto.NybergRueppelSig
