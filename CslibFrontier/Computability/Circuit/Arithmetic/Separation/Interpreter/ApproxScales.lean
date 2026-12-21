/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.ApproxRound
public import Mathlib.RingTheory.FiniteType
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Approximate
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Next
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.NoAcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No small approximate accelerators

Proposition N.4 of *VP ≠ VNP over every field* [AnthropicVPVNP2026]: Theorem K.6
(`Interpreter.thm_noacc`) holds for approximate accelerators (`Interpreter.HasAccA`), whose
constants are Laurent polynomials in `ε` and whose values are only required to lie in
`pv z + ε E[ε]`.

The proof follows the paper. A first round (`prop_approx_acc_next`) takes a small approximate
accelerator at the scale `v` to the scale `v ^ α` with a time to spare; repeated rounds from a scale
to its fifth power keep it small at arbitrarily large scales, with exponents of its constants at
most `2` to a power polylogarithmic in the scale. At a scale large against the numbers of the first
program, the coefficient of `ε⁰` gives an exact accelerator (`prop_approx_acc_exact`) of size a
fixed power of the scale, which Theorem K.6 rules out.

## Main definitions

* `Interpreter.HasAccA`: an approximate accelerator of a given size at a scale.

## Main results

* `Interpreter.prop_approx_acc`: Proposition N.4.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Appendix N (Proposition N.4) of the paper; modules `NS1.ApproxMain` and `Paper.ApproxScales`
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree LaurentPolynomial
open Cslib.ForMathlib.LaurentPolynomial

variable {A : Type} [CommRing A] {θ : List Bool → A} {E : Type} [CommRing E] [Algebra A E]

/-- **Paper: the definition of an approximate accelerator, with its size.** An approximate
accelerator of size `s` at the scale `V = v ^ H` over `E`: a trie of at most `s` nodes with
constants in `E[ε, ε⁻¹]`, and a program of size at most `s` whose values lie in the universal
plain sums plus `ε E[ε]`. -/
@[expose] def HasAccA (θ : List Bool → A) (E : Type) [CommRing E] [Algebra A E] (H v s : ℕ) :
    Prop :=
  ∃ (K : KT E[T;T⁻¹]) (B : ℕ) (D : Tree), IsAccA θ H v (v ^ (H - 16)) K B D ∧ K.nds ≤ s ∧
    D.size ≤ s ∧ K.ht ≤ lg (max (v ^ H) s) ^ 2 ∧ B ≤ lg (max (v ^ H) s) ^ 3

/-- **Paper: proof of Proposition N.4, the invariant.** An approximate program at the scale `u`,
small; the exponents of its constants are at most `2` to a power that is polylogarithmic in the
scale; the numbers `b₀`, `Δ` and `cΔ` may depend on the first program, not on the scale. -/
private structure InvA (θ : List Bool → A) (h cB U Δ cΔ b₀ : ℕ) (u : ℕ) (K : KT E[T;T⁻¹])
    (B : ℕ) (D : Tree) : Prop where
  acc : IsAccA θ (16 * h) u (u ^ (16 * h - 16)) K B D
  big : U ≤ u
  nds : K.nds ≤ u
  size : D.size ≤ u ^ (4 * h)
  ht : K.ht ≤ cB * lg u ^ 3
  B_le : B ≤ cB * lg u ^ 3
  ht_lin : K.ht ≤ b₀ + 2000 * h * lg u
  B_lin : B ≤ b₀ + 2000 * h * lg u
  span : K.All (Span (2 ^ (cΔ * lg u ^ 3)))
  thin : K.All (Thin Δ)

/-- The scales that are large enough. -/
private structure LargeScale (cB U : ℕ) : Prop where
  cst_le : cst ≤ U
  poly : ∀ u, U ≤ u → 1000 * (3 * cB) ^ 3 * lg u ^ 9 ≤ u

/-- **Paper: proof of Proposition N.4, one round, repeated from a scale to its fifth power.** "The
time again has a factor `u` to spare." -/
private theorem prop_approx_acc_step {h cB U Δ cΔ b₀ : ℕ} (hh : 17 ≤ h)
    (hC : ∀ u, U ≤ u → CutAt θ (16 * h) u 10) (hL : LargeScale (2 * cB) U)
    (hcB : 2000 * h ≤ cB) (hcΔ : 4 * cB ≤ cΔ) {u : ℕ} {K : KT E[T;T⁻¹]} {B : ℕ} {D : Tree}
    (hI : InvA θ h cB U Δ cΔ b₀ u K B D) :
    ∃ (K' : KT E[T;T⁻¹]) (B' : ℕ) (D' : Tree), InvA θ h cB U Δ cΔ b₀ (u ^ 5) K' B' D' ∧
      IsAccA θ (16 * h) (u ^ 5) ((u ^ 5) ^ (16 * h - 17)) K' B' D' := by
  have hu := hI.big
  have hcs : cst ≤ u := hL.cst_le.trans hu
  obtain ⟨_, _, -, -, hu2000⟩ := cst_bounds hcs
  set l := lg u
  have hl2 : 2 ≤ l := lg_ge_two (by omega)
  have hcl : 2000 * (h * l) ≤ cB * l ^ 3 := by
    nlinarith [Nat.le_self_pow (n := 3) (by decide) l]
  have hcl8 : 34000 * 8 ≤ cB * l ^ 3 := by nlinarith [Nat.pow_le_pow_left hl2 3]
  set J := (80 * h + 1) * l with hJdef
  have hX6 : B + (2 * 5 + 2) * (J + 1) + K.ht + K.ht + 10 ≤ 3 * (2 * cB) * l ^ 3 := by
    nlinarith [hI.B_le, hI.ht]
  have hXu : 1000 * (B + (2 * 5 + 2) * (J + 1) + K.ht + K.ht + 10) ^ 3 ≤ u :=
    calc _ ≤ 1000 * (3 * (2 * cB) * l ^ 3) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX6 3)
      _ = 1000 * (3 * (2 * cB)) ^ 3 * l ^ 9 := by ring
      _ ≤ u := hL.poly u hu
  obtain ⟨K', D', hD', hs', hn', hh', hsp, hth⟩ := prop_approx_acc_next hh (α := 5) le_rfl
    (hC u hu) hcs hI.acc ((Nat.mul_le_mul hI.nds (by omega)).trans
      ((pow_two u).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))
    (hI.size.trans (Nat.pow_le_pow_right (by omega) (by omega))) hI.span (Nat.two_pow_pos _)
    hI.thin (J := J) (by
      dsimp only [J]
      rw [show 16 * h * 5 + 1 = 80 * h + 1 by ring, Nat.mul_comm (80 * h + 1), pow_mul]
      exact Nat.pow_lt_pow_left (lt_two_pow_lg u) (by omega)) le_rfl hXu
  have h1l : 4 ≤ l := le_lg_of_two_pow_le (k := 3) (by omega)
  have h4l : 4 * l ≤ lg (u ^ 5) := by
    have := le_lg_pow (n := u) (k := 5) (by omega)
    omega
  have hc64 (c : ℕ) : 64 * (c * l ^ 3) ≤ c * lg (u ^ 5) ^ 3 :=
    calc 64 * (c * l ^ 3) = c * (4 * l) ^ 3 := by ring
      _ ≤ c * lg (u ^ 5) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4l 3)
  have h2000 := Nat.mul_le_mul_left (2000 * h) (show 2 * l ≤ lg (u ^ 5) by omega)
  have h17 : IsAccA θ (16 * h) (u ^ 5) ((u ^ 5) ^ (16 * h - 17)) K' (B + (2 * 5 + 1) * J) D' :=
    hD'.mono ((show u ^ _ ≤ u ^ (5 * (16 * h - 17)) from
      Nat.pow_le_pow_right (by omega) (by omega)).trans_eq (pow_mul u 5 _)) le_rfl
  refine ⟨K', _, D', ⟨h17.mono (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega)) le_rfl,
    hu.trans (Nat.le_self_pow (by decide) u), ?_, hs',
    by nlinarith [hc64 cB, hI.ht], by nlinarith [hc64 cB, hI.B_le],
    by nlinarith [hI.ht_lin], by nlinarith [hI.B_lin], ?_, hth⟩, h17⟩
  · exact hn'.trans ((Nat.mul_le_mul hI.nds (le_trans (by omega)
      (Nat.le_self_pow (n := 4) (by decide) u))).trans_eq (by ring))
  · refine hsp.imp fun _ hc => hc.mono ?_
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (by nlinarith [hc64 cΔ, Nat.mul_le_mul_right (l ^ 3) hcΔ])

/-- Arbitrarily large scales, with one power of time to spare. -/
private theorem prop_approx_acc_all_scales {h cB U Δ cΔ b₀ : ℕ} (hh : 17 ≤ h)
    (hC : ∀ u, U ≤ u → CutAt θ (16 * h) u 10) (hL : LargeScale (2 * cB) U)
    (hcB : 2000 * h ≤ cB) (hcΔ : 4 * cB ≤ cΔ) {u : ℕ} {K : KT E[T;T⁻¹]} {B : ℕ} {D : Tree}
    (hI : InvA θ h cB U Δ cΔ b₀ u K B D) (n : ℕ) :
    ∃ (u' : ℕ) (K' : KT E[T;T⁻¹]) (B' : ℕ) (D' : Tree), n ≤ u' ∧
      InvA θ h cB U Δ cΔ b₀ u' K' B' D' ∧ IsAccA θ (16 * h) u' (u' ^ (16 * h - 17)) K' B' D' := by
  induction n with
  | zero =>
    obtain ⟨K', B', D', hI', hA⟩ := prop_approx_acc_step (hI := hI) hh hC hL hcB hcΔ
    exact ⟨_, K', B', D', Nat.zero_le _, hI', hA⟩
  | succ n ih =>
    obtain ⟨u', K', B', D', hn, hI', -⟩ := ih
    obtain ⟨K'', B'', D'', hI'', hA⟩ := prop_approx_acc_step (hI := hI') hh hC hL hcB hcΔ
    refine ⟨u' ^ 5, K'', B'', D'', ?_, hI'', hA⟩
    obtain ⟨_, _, -, -, h2000⟩ := cst_bounds (hL.cst_le.trans hI'.big)
    have : u' * 4 ≤ u' ^ 5 := (Nat.mul_le_mul_left _
      ((show 4 ≤ u' by omega).trans (Nat.le_self_pow (n := 4) (by decide) u'))).trans_eq (by ring)
    omega

/-- **Paper: proof of Proposition N.4, back to exact values, with the sizes.** At a scale that is
large against the numbers of the invariant there is an exact accelerator of size a fixed power of
the scale. -/
private theorem prop_approx_acc_hasAcc {h cB U Δ cΔ b₀ : ℕ} (hh : 17 ≤ h) {u : ℕ}
    {K : KT E[T;T⁻¹]} {B : ℕ} {D : Tree} (hI : InvA θ h cB U Δ cΔ b₀ u K B D)
    (hA : IsAccA θ (16 * h) u (u ^ (16 * h - 17)) K B D) (hb : b₀ ≤ lg u) (hΔ : Δ ≤ lg u)
    (hu : 2000 ≤ u) (hsmall : 1000 * ((cΔ + 20000 * h + xcst + 1000) * lg u ^ 3) ^ 3 ≤ u) :
    HasAcc θ E (16 * h) u (u ^ (4400 * h + 6)) := by
  have ⟨hBlin, hHlin⟩ := And.intro hI.B_lin hI.ht_lin
  set Y := lg (max (u ^ (16 * h)) (u ^ (4400 * h + 6)))
  set l := lg u
  set Z := (cΔ + 20000 * h + xcst + 1000) * l ^ 3 with hZdef
  set J := 16 * h * l with hJdef
  set m := B + J + l + 2 with hmdef
  set W := 2 * l + J + B + cΔ * l ^ 3 with hWdef
  have hl2 : 2 ≤ l := lg_ge_two (by omega)
  have hY2 : 2200 * (h * l) ≤ Y := by
    nlinarith [(le_lg_pow (n := u) (k := 4400 * h + 6) (by omega)).trans
      (lg_mono (le_max_right (u ^ (16 * h)) (u ^ (4400 * h + 6)))), show l ≤ 2 * (l - 1) by omega]
  have hZ : cΔ * l ^ 3 + 20000 * (h * l) + xcst + 1000 ≤ Z := by
    nlinarith [Nat.mul_le_mul_left h (Nat.le_self_pow (n := 3) (by decide) l),
      Nat.le_mul_of_pos_right xcst (Nat.pow_pos (n := 3) (show 0 < l by omega)),
      Nat.pow_le_pow_left hl2 3]
  have hZu : 1000 * Z ≤ u :=
    (Nat.mul_le_mul_left 1000 (Nat.le_self_pow (by decide) Z)).trans hsmall
  have hlhl : l ≤ h * l := Nat.le_mul_of_pos_left _ (by omega)
  have hJpow : u ^ (16 * h - 17) < 2 ^ J := ((Nat.pow_le_pow_right (by omega) (by omega)).trans_lt
    (Nat.pow_lt_pow_left (lt_two_pow_lg u) (by omega))).trans_eq
    ((pow_mul 2 l (16 * h)).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm l (16 * h))))
  have hnB2 : (K.expand B).nds ≤ u ^ 2 := (KT.nds_expand B K).trans
    ((Nat.mul_le_mul hI.nds (show 2 * B + 1 ≤ u by linarith)).trans_eq (pow_two u).symm)
  obtain ⟨K', D', hacc, hn', hh', hs'⟩ := prop_approx_acc_exact hA (t' := u ^ (16 * h - 16))
    hJpow hI.thin hI.span (m := m) (W := W) (by
      have h3 := Nat.mul_le_mul_left (2 ^ (B + J))
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hΔ))
      have h4 : 1 ≤ 2 ^ (B + J) * 2 ^ l := Nat.one_le_iff_ne_zero.2 (by positivity)
      have e : 2 ^ m = 2 ^ (B + J) * 2 ^ l * 2 ^ 2 := by rw [hmdef, pow_add, pow_add]
      omega)
    ((Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (hnB2.trans_lt
      ((Nat.pow_lt_pow_left (lt_two_pow_lg u) (by decide)).trans_eq
        ((pow_mul 2 l 2).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm l 2)))))
      (Nat.two_pow_pos _)) (by positivity)).trans_eq
      (by rw [hWdef, pow_add, pow_add, pow_add, ← mul_assoc])) (by
      have h12 := (Nat.mul_le_mul hnB2 (show 60 * W + 3 * (J + m) + 100 + 40 * (J + 1) ≤ u by
        linarith)).trans_eq (by ring : u ^ 2 * u = u ^ 3)
      have h3 : 2000 * u ^ 3 ≤ u ^ (16 * h - 17) :=
        ((scale_bounds hu).1 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
      calc _ ≤ (MM (K.ht + B + J + 1) + 1) * u ^ (16 * h - 17) := by
            nlinarith [(by linarith : 40 * (W + 1) + 120 ≤ u).trans
              (Nat.le_self_pow (n := 3) (by decide) u)]
        _ ≤ u * u ^ (16 * h - 17) :=
            Nat.mul_le_mul_right _ (show 1000 + 100 * (K.ht + B + J + 1) + 1 ≤ u by linarith)
        _ = u ^ (16 * h - 16) := by rw [← pow_succ', show 16 * h - 17 + 1 = 16 * h - 16 by omega])
  have hJm : 2 ^ (J + m + 1) ≤ u ^ (4400 * h) :=
    ((Nat.pow_le_pow_right (by decide) (by linarith : J + m + 1 ≤ 2200 * h * l)).trans
      (two_pow_mul_lg_le (by omega) (2200 * h))).trans_eq (congrArg (u ^ ·) (by ring))
  refine ⟨K', 1, D', hacc, hn'.trans (((Nat.mul_le_mul hnB2 hJm).trans_eq
    (pow_add u 2 (4400 * h)).symm).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    hs'.trans ?_, (pow_two Y).symm ▸ hh'.trans ((show K.ht + B + J + m ≤ 9 * Y by linarith).trans
      (Nat.mul_le_mul_right Y (by nlinarith))), Nat.one_le_pow _ _ (by omega)⟩
  have h1 := (Nat.mul_le_mul hnB2 (Nat.mul_le_mul
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans hJm)
    (by linarith : 8 * (K.ht + B + J + m + W) + xcst + 31 ≤ u))).trans_eq
    (by ring : u ^ 2 * (u ^ (4400 * h) * u) = u ^ (4400 * h + 3))
  have h2 := hI.size.trans (Nat.pow_le_pow_right (by omega) (show 4 * h ≤ 4400 * h + 3 by omega))
  have h3 := (by linarith : xcst ≤ u).trans (Nat.le_self_pow (show 4400 * h + 3 ≠ 0 by omega) u)
  have h4 : 2000 * u ^ (4400 * h + 3) ≤ u ^ (4400 * h + 6) :=
    ((scale_bounds hu).1 (4400 * h + 3)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- **Paper: proof of Proposition N.4, the first step**, to a scale at which everything is
small. -/
private theorem prop_approx_acc_first {h : ℕ} (hh : 17 ≤ h) {v a α U : ℕ}
    (hcut : CutAt θ (16 * h) v (2 * α)) (hα5 : 5 ≤ α) (haα : a + 1 ≤ α) (hcs : cst ≤ v)
    (hU : U ≤ v) (hbig : 1000 * (7000 * (h * α * lg v) ^ 3) ^ 3 ≤ v)
    (hacc : HasAccA θ E (16 * h) v (v ^ a)) :
    ∃ (Δ cΔ b₀ : ℕ) (K : KT E[T;T⁻¹]) (B : ℕ) (D : Tree),
      4 * (100000 * h ^ 3) ≤ cΔ ∧ InvA θ h (100000 * h ^ 3) U Δ cΔ b₀ (v ^ α) K B D := by
  obtain ⟨K, B, D, hD, hKn, hDs, hKh, hB⟩ := hacc
  obtain ⟨Δ, hΔ⟩ := KT.exists_bound (P := Span) exists_span (fun _ _ _ hnm hc => hc.mono hnm) K
  obtain ⟨_, _, -, -, hcs'⟩ := cst_bounds hcs
  set P := h * α * lg v with hPdef
  set J := (16 * h * α + 1) * lg v with hJdef
  set X := B + (2 * α + 2) * (J + 1) + K.ht + K.ht + 10 with hXdef
  have hl2 : 2 ≤ lg v := lg_ge_two (by omega)
  have hhα : 17 * α ≤ h * α := Nat.mul_le_mul_right _ hh
  have hαP : 17 * α ≤ P := hhα.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hJP : J ≤ 17 * P := (Nat.mul_le_mul_right (lg v)
    (show 16 * h * α + 1 ≤ 17 * (h * α) by nlinarith)).trans_eq (by ring)
  have hVs : lg (max (v ^ (16 * h)) (v ^ a)) ≤ 16 * P :=
    (lg_max_pow_le (k := 16 * h * α) (by omega) (by nlinarith) (by nlinarith)
      (by nlinarith)).trans_eq (by ring)
  have hP2 : P ≤ P ^ 2 := Nat.le_self_pow (by decide) P
  have hP3 : P ^ 2 ≤ P ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB3 : B ≤ 4096 * P ^ 3 := (hB.trans (Nat.pow_le_pow_left hVs 3)).trans_eq (by ring)
  have hK3 : K.ht ≤ 256 * P ^ 3 := by
    have := hKh.trans (Nat.pow_le_pow_left hVs 2)
    nlinarith
  have hαP3 : α ≤ P ^ 3 := by nlinarith
  have hX7 : X ≤ 7000 * P ^ 3 := by nlinarith
  have hXv : 1000 * X ^ 3 ≤ v := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX7 3)).trans hbig
  have hXv' : 1000 * X ≤ v :=
    (Nat.mul_le_mul_left 1000 (Nat.le_self_pow (by decide) X)).trans hXv
  have hJ1 : 2 * α + 2 ≤ (2 * α + 2) * (J + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hK4 : K.nds * (4 * α + 5) ≤ v ^ α := (Nat.mul_le_mul hKn
    (show 4 * α + 5 ≤ v by omega)).trans ((pow_succ v a).symm.le.trans
      (Nat.pow_le_pow_right (by omega) haα))
  obtain ⟨K', D', hacc', hs', hn', hh', hsp, hth⟩ := prop_approx_acc_next hh hα5 hcut hcs hD
    (hK4.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (hDs.trans (Nat.pow_le_pow_right (by omega) (by omega))) (M' := 2 ^ Δ)
    (hΔ.imp fun _ hc => hc.mono Nat.lt_two_pow_self.le) (Nat.two_pow_pos _)
    (hΔ.imp fun _ hc => hc.thin) (J := J)
    ((Nat.pow_lt_pow_left (lt_two_pow_lg v) (by omega)).trans_eq
      ((pow_mul 2 (lg v) _).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm _ _)))) le_rfl hXv
  have hcBP : 12500 * P ^ 3 ≤ 100000 * h ^ 3 * lg (v ^ α) ^ 3 :=
    calc 12500 * P ^ 3 = 12500 * h ^ 3 * (α * lg v) ^ 3 := by ring
      _ ≤ 12500 * h ^ 3 * (2 * lg (v ^ α)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mul_lg_le_two_lg_pow (by omega)) 3)
      _ = 100000 * h ^ 3 * lg (v ^ α) ^ 3 := by ring
  have hJ3 : (2 * α + 1) * J ≤ (2 * α + 2) * (J + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hexp : 16 * h * α + 1 - 8 * (2 * α + 1) ≤ α * (16 * h - 16) := by
    have e1 : α * (16 * h - 16) = 16 * (h * α) - 16 * α := by
      rw [Nat.mul_sub]
      congr 1 <;> ring
    have e2 : 16 * h * α = 16 * (h * α) := by ring
    have : 17 * α ≤ h * α := Nat.mul_le_mul_right _ hh
    omega
  refine ⟨Δ, 4 * (100000 * h ^ 3) + (3 * X + Δ) * (2 * α + 1),
    B + (2 * α + 1) * J + (K.ht + (2 * α + 1)), K', B + (2 * α + 1) * J, D', by omega,
    ⟨hacc'.mono ((Nat.pow_le_pow_right (by omega) hexp).trans_eq (pow_mul v α _)) le_rfl,
      hU.trans (Nat.le_self_pow (by omega) v), hn'.trans hK4, hs', by omega, by omega,
      by omega, by omega, hsp.imp fun _ hc => hc.mono ?_, hth⟩⟩
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 1 ≤ lg (v ^ α) by simp [lg]))))

/-- **Proposition N.4 of [AnthropicVPVNP2026]** ("Theorem K.6 holds for approximate
accelerators"). Under the hypotheses of Theorem K.6 (`thm_noacc`), there are `C` and `v₁` such
that for `v ≥ v₁` and `(lg v) ^ (C a) ≤ v` no nonzero commutative `A`-algebra `R` has an
approximate accelerator of size `v ^ a` at the scale `v`: one with constants in `R[ε, ε⁻¹]` and
values in `pv z + ε R[ε]`. -/
theorem prop_approx_acc [Algebra.FiniteType ℤ A] {h : ℕ} (hh : 17 ≤ h)
    {C₀ v₀ : ℕ} (hcut : CutHyp θ (16 * h) C₀ v₀) :
    ∃ C v₁ : ℕ, ∀ v, v₁ ≤ v → ∀ a, lg v ^ (C * a) ≤ v →
      ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra A R], ¬ HasAccA θ R (16 * h) v (v ^ a) := by
  obtain ⟨Ce, v₂, hexact⟩ := thm_noacc hh hcut
  set cB := 100000 * h ^ 3 with hcBdef
  obtain ⟨n1, hn1⟩ := poly_lg 1 (C₀ * 10)
  obtain ⟨n2, hn2⟩ := poly_lg (1000 * (3 * (2 * cB)) ^ 3) 9
  obtain ⟨n3, hn3⟩ := poly_lg 1 ((2 * C₀ + 40) * 10)
  set U := v₀ + n1 + n2 + cst + 4 with hUdef
  have hcB : 2000 * h ≤ cB := by nlinarith [Nat.le_self_pow (n := 3) (by decide) h]
  have hL : LargeScale (2 * cB) U := ⟨by omega, fun u hu => hn2 u (by omega)⟩
  refine ⟨2 * (2 * C₀ + 40), U + n3 + 2 ^ (1000 * (7000 * h ^ 3) ^ 3),
    fun v hv a ha E _ _ _ hacc => ?_⟩
  have hpc : 1 ≤ 2 ^ (1000 * (7000 * h ^ 3) ^ 3) := Nat.one_le_two_pow
  set l := lg v
  have hl2 : 2 ≤ l := lg_ge_two (by omega)
  have hlog : l ^ ((2 * C₀ + 40) * (a + 5)) ≤ v := by
    refine (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).1 ?_
    calc (l ^ ((2 * C₀ + 40) * (a + 5))) ^ 2 = l ^ (2 * (2 * C₀ + 40) * a) *
          l ^ ((2 * C₀ + 40) * 10) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg (l ^ ·) (by ring)
      _ ≤ v * v := Nat.mul_le_mul ha (by simpa using hn3 v (by omega))
      _ = v ^ 2 := (pow_two v).symm
  have hbig : 1000 * (7000 * (h * (a + 5) * l) ^ 3) ^ 3 ≤ v := by
    have hcc : 1000 * (7000 * h ^ 3) ^ 3 ≤ l :=
      (Nat.le_succ _).trans (le_lg_of_two_pow_le (by omega))
    have hαl : a + 5 ≤ l ^ (a + 5) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hl2 (a + 5))
    calc 1000 * (7000 * (h * (a + 5) * l) ^ 3) ^ 3
        = 1000 * (7000 * h ^ 3) ^ 3 * ((a + 5) ^ 9 * l ^ 9) := by ring
      _ ≤ l ^ (a + 5) * ((l ^ (a + 5)) ^ 9 * l ^ (9 * (a + 5))) :=
          Nat.mul_le_mul (hcc.trans (Nat.le_self_pow (by omega) l))
            (Nat.mul_le_mul (Nat.pow_le_pow_left hαl 9)
              (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = l ^ (19 * (a + 5)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          exact congrArg (l ^ ·) (by ring)
      _ ≤ l ^ ((2 * C₀ + 40) * (a + 5)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ v := hlog
  obtain ⟨Δ, cΔ, b₀, K, B, D, hcΔ, hI⟩ := prop_approx_acc_first (U := U) hh
    (hcut v (by omega) (2 * (a + 5)) ((Nat.pow_le_pow_right (by omega) (by nlinarith)).trans hlog))
    (by omega) (by omega) (hL.cst_le.trans (by omega)) (by omega) hbig hacc
  obtain ⟨n4, hn4⟩ := poly_lg 1 (Ce * (4400 * h + 6))
  obtain ⟨n5, hn5⟩ := poly_lg (1000 * (cΔ + 20000 * h + xcst + 1000) ^ 3) 9
  obtain ⟨u, K', B', D', hn, hI', hA⟩ := prop_approx_acc_all_scales (hI := hI) hh
    (fun u hu => hcut u (by omega) 10 (by simpa using hn1 u (by omega))) hL hcB hcΔ
    (v₂ + n4 + n5 + 2 ^ (Δ + b₀) + 2000)
  have hp2 : 1 ≤ 2 ^ (Δ + b₀) := Nat.one_le_two_pow
  have hlu : Δ + b₀ ≤ lg u := (Nat.le_succ _).trans (le_lg_of_two_pow_le (by omega))
  exact hexact u (by omega) (4400 * h + 6) (by simpa using hn4 u (by omega)) E
    (prop_approx_acc_hasAcc (hI := hI') hh hA (by omega) (by omega) (by omega)
      (le_trans (le_of_eq (by ring)) (hn5 u (by omega))))

end Cslib.Circuits.Arithmetic.Separation.Interpreter
