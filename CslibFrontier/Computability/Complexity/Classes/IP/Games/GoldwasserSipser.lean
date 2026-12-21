/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP.Games.Emulation
public import CslibFrontier.Computability.Complexity.Classes.IP.Games.Repetition
public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.RoundCollapse

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Advice
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime

/-!
# Private coins versus public coins: `IP[k] ⊆ AM[k + 2]`

The theorem of [Goldwasser and Sipser][GoldwasserSipser1986] that private coins can be replaced
by public coins with two extra moves, [Arora and Barak, Theorem 8.8][AroraBarak07]. A private-coin
game verifier of `IPGameClass enc π` becomes a public-coin game verifier of
`AMGameClass enc (Emulation.pattern (π ++ [.verifier]))`: every verifier move becomes a verifier
move and a prover move, and the coins are revealed by a last verifier move.

With round collapse [Babai and Moran][BabaiMoran1988] (`Cslib.Complexity.AMk_eq_AM`) this gives
`IP[k] ⊆ AM[k + 2]` and `IP[k] = AM` for every constant `k ≥ 2`.

## Main definitions

* `Cslib.Complexity.Emulation.threshold`: the threshold `K` of the emulation.
* `Cslib.Complexity.Emulation.revealPayoff`: the payoff of a private-coin verifier that reveals
  its coins.
* `Cslib.Complexity.Emulation.amVerifier`: the public-coin verifier.

## Main results

* `Cslib.Complexity.Emulation.two_le_three_mul_value`,
  `Cslib.Complexity.Emulation.three_mul_value_le_one`: completeness and soundness of the
  emulation with the default threshold.
* `Cslib.Complexity.Emulation.countFrom_revealPayoff`: revealing the coins.
* `Cslib.Complexity.Emulation.computableInPolyTime_revealPayoff`: `revealPayoff` on dynamic shapes
  is polynomial-time.
* `Cslib.Complexity.IPGameClass_subset_AMGameClass`: **private coins versus public coins**.
* `Cslib.Complexity.IPk_subset_AMk`: `IP[k] ⊆ AM[k + 2]`.
* `Cslib.Complexity.IPk_eq_AM`: `IP[k] = AM` for `k ≥ 2`.
* `Cslib.Complexity.IPGameClass_subset_NPPoly`: private-coin games are in `NP/poly`.

## References

* [L. Babai, S. Moran, *Arthur-Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07]
-/

@[expose] public section

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM Filter GameShape

variable {α : Type}

namespace Emulation

open IPGame

/-! ### The default threshold -/

/-- The threshold `K = B + ⌈log₂ (6 c (B + 1))⌉` of the emulation of a shape with `c` verifier
moves and `B` bits of claims: the completeness error `c (B + 1) 2 ^ B / 2 ^ K` is at most `1 / 6`
and the factor `μ = 6 c (B + 1) 2 ^ (K - B)` of the soundness error is polynomial. -/
def threshold (c B : ℕ) : ℕ := B + Nat.clog 2 (6 * c * (B + 1))

private theorem one_lt_six_mul (c B : ℕ) (hc : 0 < c) : 1 < 6 * c * (B + 1) := by
  have : 1 ≤ c * (B + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hc.ne' (Nat.succ_ne_zero B))
  rw [Nat.mul_assoc]
  omega

private theorem clog_bounds (X : ℕ) (hX : 1 < X) :
    X ≤ 2 ^ Nat.clog 2 X ∧ 2 ^ Nat.clog 2 X < 2 * X ∧ Nat.clog 2 X < 2 * X := by
  have h1 := Nat.le_pow_clog one_lt_two X
  have h2 := Nat.pow_clog_lt_mul one_lt_two (by omega : X ≠ 0)
  have h4 := Nat.lt_two_pow_self (n := Nat.clog 2 X)
  omega

theorem threshold_le (c B : ℕ) (hc : 0 < c) : threshold c B < B + 2 * (6 * c * (B + 1)) := by
  obtain ⟨-, -, h⟩ := clog_bounds _ (one_lt_six_mul c B hc)
  exact Nat.add_lt_add_left h B

private theorem complete_arith (c B : ℕ) (hc : 0 < c) :
    (c : ℚ) * ((B + 1) * 2 ^ B / 2 ^ threshold c B) ≤ 1 / 6 := by
  have h1 : (6 : ℚ) * c * (B + 1) ≤ 2 ^ Nat.clog 2 (6 * c * (B + 1)) :=
    mod_cast (clog_bounds _ (one_lt_six_mul c B hc)).1
  rw [threshold, pow_add, mul_comm (2 ^ B) (2 ^ _), mul_div_mul_right _ _ (by positivity),
    mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

private theorem sound_arith (c B N κ : ℕ) (hc : 0 < c)
    (hN : 6 * (72 * c ^ 2 * (B + 1) ^ 2) ^ c * N ≤ 2 ^ κ) :
    (c : ℚ) * ((B + 1) * 2 ^ threshold c B / ((6 * c * (B + 1) * 2 ^ (threshold c B - B) : ℕ) *
        2 ^ B)) + ((6 * c * (B + 1) * 2 ^ (threshold c B - B) : ℕ) : ℚ) ^ c * N / 2 ^ κ ≤
      1 / 3 := by
  obtain ⟨-, h2, -⟩ := clog_bounds _ (one_lt_six_mul c B hc)
  rw [threshold, Nat.add_sub_cancel_left]
  generalize Nat.clog 2 (6 * c * (B + 1)) = e at h2 ⊢
  have hμ : 6 * c * (B + 1) * 2 ^ e ≤ 72 * c ^ 2 * (B + 1) ^ 2 := by
    calc 6 * c * (B + 1) * 2 ^ e ≤ 6 * c * (B + 1) * (2 * (6 * c * (B + 1))) := by gcongr
      _ = 72 * c ^ 2 * (B + 1) ^ 2 := by ring
  have hN' : (6 : ℚ) * (((6 * c * (B + 1) * 2 ^ e : ℕ) : ℚ) ^ c * N) ≤ 2 ^ κ := mod_cast
    calc 6 * ((6 * c * (B + 1) * 2 ^ e) ^ c * N) ≤ 6 * ((72 * c ^ 2 * (B + 1) ^ 2) ^ c * N) := by
          gcongr
      _ = 6 * (72 * c ^ 2 * (B + 1) ^ 2) ^ c * N := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ κ := hN
  have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have h1 : (c : ℚ) * ((B + 1) * 2 ^ (B + e) / ((6 * c * (B + 1) * 2 ^ e : ℕ) * 2 ^ B)) =
      1 / 6 := by
    push_cast
    rw [pow_add]; field_simp
  rw [h1, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

/-- **Completeness with the default threshold**: with `c > 0` verifier moves of at most `B` bits
in total, the padding `Z ≥ 2 (B + 6 c (B + 1))` and an initial claim `κ ≤ B` with `2 ^ κ` at most
the count, the prover wins the public-coin game with probability at least `2 / 3`. -/
theorem two_le_three_mul_value (B Z : ℕ) (V : List Bool → Bool) (g : GameShape)
    (hc : 0 < verifierMoves g) (hZ : 2 * (B + 6 * verifierMoves g * (B + 1)) ≤ Z)
    (hg : verifierBits g ≤ B) (κ : ℕ) (hκ : κ ≤ B) (hN : 2 ^ κ ≤ countFrom g V []) :
    2 ≤ 3 * evalRat true (shape B Z g)
      (fun t => ((check B Z (threshold (verifierMoves g) B) V g κ [] t).toNat : ℚ)) := by
  have hK := threshold_le (verifierMoves g) B hc
  linarith [one_sub_le_value B Z (threshold (verifierMoves g) B) (Nat.le_add_right B _)
    (by omega) V g hg κ hκ [] hN, complete_arith (verifierMoves g) B hc]

/-- **Soundness with the default threshold**: with `c > 0` verifier moves, an initial claim
`κ ≤ B` and a count `N` with `6 (72 c² (B + 1)²) ^ c N ≤ 2 ^ κ`, the prover wins the public-coin
game with probability at most `1 / 3`. -/
theorem three_mul_value_le_one (B Z : ℕ) (V : List Bool → Bool) (g : GameShape)
    (hc : 0 < verifierMoves g) (κ : ℕ) (hκ : κ ≤ B)
    (hN : 6 * (72 * verifierMoves g ^ 2 * (B + 1) ^ 2) ^ verifierMoves g * countFrom g V [] ≤
      2 ^ κ) :
    3 * evalRat true (shape B Z g)
      (fun t => ((check B Z (threshold (verifierMoves g) B) V g κ [] t).toNat : ℚ)) ≤ 1 := by
  linarith [value_le B Z (threshold (verifierMoves g) B)
    (6 * verifierMoves g * (B + 1) * 2 ^ (threshold (verifierMoves g) B - B)) (Nat.le_add_right B _)
    (by positivity) V g κ (Nat.le_add_right_of_le hκ) [],
    sound_arith (verifierMoves g) B (countFrom g V []) κ hc hN]

theorem computableInPolyTime_threshold {γ : Type} {encIn : γ ↪ List Bool} (c : ℕ) {B : γ → ℕ}
    (hB : ComputableInPolyTime B encIn encUnary) :
    ComputableInPolyTime (fun x => threshold c (B x)) encIn encUnary := by
  polytime [threshold]

/-! ### Revealing the coins -/

/-- The payoff of a private-coin verifier `msg`, `dec` on the shape `g` followed by a verifier
move that reveals its coins: the transcript `t` of `L` bits followed by the coins `c` is accepted
when the coins agree with `t` and accept it. -/
def revealPayoff (msg : List Bool → ℕ → List Bool → List Bool) (dec : List Bool → List Bool → Bool)
    (g : GameShape) (L : ℕ) (w : List Bool) : Bool :=
  agrees (msg (w.drop L)) g 0 [] (w.take L) && dec (w.drop L) (w.take L)

/-- **Revealing the coins**: the count of the shape followed by a verifier move of `ρ` bits, on
the payoff `Cslib.Complexity.Emulation.revealPayoff`, is the number of coins accepted against an
optimal prover. -/
theorem countFrom_revealPayoff (msg : List Bool → ℕ → List Bool → List Bool)
    (dec : List Bool → List Bool → Bool) (g : GameShape) {L : ℕ}
    (hL : transcriptLength g = L) (ρ : ℕ) :
    countFrom (g ++ [(.verifier, ρ)]) (revealPayoff msg dec g L) [] =
      bestCount (ρ := ρ) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g := by
  simp only [countFrom, bestCount, evalNat_append]
  refine evalNat_congr_of_length g fun t ht => ?_
  rw [evalNat_verifier, acceptedCoins, card_filter]
  refine sum_congr rfl fun c _ => ?_
  simp only [evalNat_nil, List.nil_append, List.append_nil, revealPayoff,
    List.take_left' (ht.trans hL), List.drop_left' (ht.trans hL)]
  cases agrees (msg (List.ofFn c)) g 0 [] t && dec (List.ofFn c) t <;> rfl

/-- `revealPayoff` on a dynamic shape `g` is polynomial-time. -/
theorem computableInPolyTime_revealPayoff {γ : Type} {enc : α ↪ List Bool}
    {encIn : γ ↪ List Bool}
    {a : γ → α} {g : γ → GameShape} {L : γ → ℕ}
    {msg : α × List Bool × ℕ × List Bool → List Bool} {dec : α × List Bool × List Bool → Bool}
    {w : γ → List Bool}
    (ha : ComputableInPolyTime a encIn enc)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits)
    (hdec : ComputableInPolyTime dec (encDecInput enc) encBool)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun x => revealPayoff (fun c j p => msg (a x, c, j, p)) (fun c t => dec (a x, c, t))
        (g x) (L x) (w x))
      encIn encBool := by
  have hc : ComputableInPolyTime (fun x => (w x).drop (L x)) encIn encBits := by polytime
  have ht : ComputableInPolyTime (fun x => (w x).take (L x)) encIn encBits := by polytime
  have hag := IPGame.computableInPolyTime_agrees ha hc hg
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const []) ht hmsg
  polytime [revealPayoff]

/-! ### The public-coin verifier -/

/-- The count of the shape `G` followed by a verifier move revealing `ρ(n)` coins, on the payoff
`Cslib.Complexity.Emulation.revealPayoff`, is the count of the private-coin verifier. -/
theorem countFrom_revealPayoff_eq_countAt (enc : α ↪ List Bool)
    (G : List (GamePlayer × Polynomial ℕ)) (ρ : Polynomial ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (a : α) :
    countFrom (evalShape (G ++ [(.verifier, ρ)]) (enc a).length)
        (revealPayoff (fun c j p => msg (a, c, j, p)) (fun c t => dec (a, c, t))
          (evalShape G (enc a).length) (transcriptLength (evalShape G (enc a).length))) [] =
      countAt enc G ρ msg dec a := by
  rw [evalShape_append, evalShape_cons, evalShape_nil]
  exact countFrom_revealPayoff _ _ _ rfl _

/-- The public-coin verifier emulating the private-coin verifier `msg`, `dec` of shape `G` with
`ρ(n)` coins, where `n` is the length of the encoded instance. -/
def amVerifier (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ)) (ρ B Z T : Polynomial ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  check (B.eval (enc x.1).length) (Z.eval (enc x.1).length)
    (threshold ((G.map Prod.fst).count .verifier + 1) (B.eval (enc x.1).length))
    (revealPayoff (fun c j p => msg (x.1, c, j, p)) (fun c t => dec (x.1, c, t))
      (evalShape G (enc x.1).length) (transcriptLength (evalShape G (enc x.1).length)))
    (evalShape (G ++ [(.verifier, ρ)]) (enc x.1).length)
    (ρ.eval (enc x.1).length - T.eval (enc x.1).length) [] x.2

theorem computableInPolyTime_amVerifier {enc : α ↪ List Bool}
    (G : List (GamePlayer × Polynomial ℕ)) (ρ B Z T : Polynomial ℕ)
    {msg : α × List Bool × ℕ × List Bool → List Bool} {dec : α × List Bool × List Bool → Bool}
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits)
    (hdec : ComputableInPolyTime dec (encDecInput enc) encBool) :
    ComputableInPolyTime (amVerifier enc G ρ B Z T msg dec) (encProd enc encBits) encBool := by
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length) (encProd enc encBits)
      encUnary := by polytime
  have hG := (computableInPolyTime_evalShape G).comp hn
  have hG' := (computableInPolyTime_evalShape (G ++ [(GamePlayer.verifier, ρ)])).comp hn
  have hL := computableInPolyTime_transcriptLength hG
  exact computableInPolyTime_check (by polytime) (by polytime)
    (computableInPolyTime_threshold _ (by polytime)) hG'
    (fun hq => computableInPolyTime_revealPayoff (by polytime) hG hL hmsg hdec hq)
    (by polytime) (by polytime) (by polytime)

end Emulation

/-! ### Private coins versus public coins -/

open IPGame Emulation

/-- Bound `x ≤ 2 ^ (ρ - r)` from `x * 2 ^ r ≤ 2 ^ ρ`. -/
theorem le_two_pow_sub {x r ρ : ℕ} (h : x * 2 ^ r ≤ 2 ^ ρ) : x ≤ 2 ^ (ρ - r) := by
  rcases le_or_gt r ρ with hr | hr
  · exact Nat.le_of_mul_le_mul_right (by rwa [← pow_add, Nat.sub_add_cancel hr]) (Nat.two_pow_pos r)
  · exact (Nat.lt_of_mul_lt_mul_right ((h.trans_lt (Nat.pow_lt_pow_right one_lt_two hr)).trans_eq
      (one_mul _).symm)).le.trans Nat.one_le_two_pow

/-- Bound `2 ^ (ρ - r) ≤ N` from `2 ^ r * 2 ^ ρ ≤ 3 ^ r * N`. -/
theorem two_pow_sub_le {N r ρ : ℕ} (h : 2 ^ r * 2 ^ ρ ≤ 3 ^ r * N) :
    2 ^ (ρ - r) ≤ N := by
  rcases le_or_gt r ρ with hr | hr
  · have h3 : 3 ^ r ≤ 2 ^ r * 2 ^ r := by nat_log
    have hmul : 2 ^ r * (2 ^ r * 2 ^ (ρ - r)) ≤ 2 ^ r * (2 ^ r * N) := by
      have : 2 ^ r * (2 ^ r * 2 ^ (ρ - r)) ≤ 2 ^ r * 2 ^ ρ := by nat_log
      nlinarith [Nat.mul_le_mul_right N h3]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos r))
      (Nat.two_pow_pos r)
  · rw [Nat.sub_eq_zero_of_le hr.le, pow_zero]
    exact Nat.pos_of_ne_zero fun hN => by simp [hN] at h

/-- `D r ^ d 2 ^ r ≤ 3 ^ r` for all large `r`. -/
private theorem eventually_mul_pow_mul_two_pow_le (D d : ℕ) :
    ∀ᶠ r : ℕ in atTop, D * r ^ d * 2 ^ r ≤ 3 ^ r := by
  filter_upwards [eventually_mul_add_one_pow_lt_pow (D : ℝ) d (by norm_num : (1 : ℝ) < 3 / 2)]
    with r hr
  have h1 : (D : ℝ) * (r : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ r :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) (by linarith) d)
      (Nat.cast_nonneg D)).trans hr.le
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ r)
  rw [div_pow, div_mul_cancel₀ _ (by positivity)] at h2
  exact_mod_cast h2

/-- **Private coins versus public coins** [Goldwasser and Sipser][GoldwasserSipser1986],
[Arora and Barak, Theorem 8.8][AroraBarak07]: a problem with a polynomial-time private-coin game
verifier of pattern `π` has a polynomial-time public-coin game verifier of pattern
`Emulation.pattern (π ++ [.verifier])`. -/
theorem IPGameClass_subset_AMGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    IPGameClass enc π ⊆ AMGameClass enc (pattern (π ++ [.verifier])) := by
  rintro A ⟨G₀, ρ₀, msg₀, dec₀, hG₀, hmsg₀, hdec₀, hA⟩
  let c := (G₀.map Prod.fst).count .verifier + 1
  let W : Polynomial ℕ := transcriptLengthPoly G₀ + ρ₀ + 1
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1
    (eventually_mul_pow_mul_two_pow_le (6 * (288 * c ^ 2) ^ c) (4 * c))
  let R : Polynomial ℕ := Polynomial.C (max A₀ 1) * W
  let B : Polynomial ℕ := R * W
  let Z : Polynomial ℕ := 2 * (B + 6 * Polynomial.C c * (B + 1))
  have hGfst : (repeatShapePoly R G₀).map Prod.fst = G₀.map Prod.fst := by simp [repeatShapePoly]
  refine ⟨shapePoly B Z (repeatShapePoly R G₀ ++ [(.verifier, R * ρ₀)]),
    amVerifier enc (repeatShapePoly R G₀) (R * ρ₀) B Z R (repeatVerifierMsg enc G₀ R ρ₀ msg₀)
      (repeatVerifierDec enc G₀ R ρ₀ dec₀),
    by rw [map_fst_shapePoly, List.map_append, hGfst, hG₀]; rfl,
    computableInPolyTime_amVerifier _ _ _ _ _ (computableInPolyTime_repeatVerifierMsg G₀ R ρ₀ hmsg₀)
      (computableInPolyTime_repeatVerifierDec G₀ R ρ₀ hdec₀), ?_⟩
  rw [isAMGameVerifier_iff_value]
  intro a
  obtain ⟨h1, h2⟩ := hA a
  simp only [amVerifier, evalShape_shapePoly, hGfst]
  have hN := countFrom_revealPayoff_eq_countAt enc (repeatShapePoly R G₀) (R * ρ₀)
    (repeatVerifierMsg enc G₀ R ρ₀ msg₀) (repeatVerifierDec enc G₀ R ρ₀ dec₀) a
  rw [countAt_repeat] at hN
  generalize countAt enc G₀ ρ₀ msg₀ dec₀ a = N₀ at hN h1 h2
  generalize (enc a).length = n at hN h1 h2 ⊢
  have hc' : verifierMoves (evalShape (repeatShapePoly R G₀ ++ [(.verifier, R * ρ₀)]) n) = c := by
    simp [verifierMoves_evalShape, hGfst, c]
  have hRn : R.eval n = max A₀ 1 * W.eval n := by simp [R]
  have hBn : B.eval n = R.eval n * W.eval n := by simp [B]
  have hZn : Z.eval n = 2 * (B.eval n + 6 * c * (B.eval n + 1)) := by simp [Z]
  have hWn : W.eval n = transcriptLength (evalShape G₀ n) + ρ₀.eval n + 1 := by
    simp only [W, Polynomial.eval_add, Polynomial.eval_one, ← transcriptLength_evalShape]
  have hκ : (R * ρ₀).eval n - R.eval n ≤ B.eval n := by
    rw [Polynomial.eval_mul, hBn]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have hg : verifierBits (evalShape (repeatShapePoly R G₀ ++ [(.verifier, R * ρ₀)]) n) ≤
      B.eval n := by
    simp only [evalShape_append, verifierBits_append, evalShape_repeatShapePoly,
      verifierBits_repeatShape, evalShape_cons, evalShape_nil, verifierBits_verifier,
      verifierBits_nil, Polynomial.eval_mul, hBn, Nat.add_zero, ← Nat.mul_add]
    have := verifierBits_le_transcriptLength (evalShape G₀ n)
    exact Nat.mul_le_mul_left _ (by omega)
  have hgap : 6 * (72 * c ^ 2 * (B.eval n + 1) ^ 2) ^ c * 2 ^ R.eval n ≤ 3 ^ R.eval n := by
    have hWr : W.eval n ≤ R.eval n := hRn ▸ Nat.le_mul_of_pos_left _ (by omega)
    have hAr : A₀ ≤ R.eval n :=
      hRn ▸ (le_max_left A₀ 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hr1 : 1 ≤ R.eval n := hRn ▸ Nat.mul_pos (by omega) (by omega)
    have hb : B.eval n + 1 ≤ 2 * R.eval n ^ 2 := by
      rw [hBn]
      nlinarith [Nat.mul_le_mul_left (R.eval n) hWr, Nat.mul_le_mul hr1 hr1]
    have hM : 72 * c ^ 2 * (B.eval n + 1) ^ 2 ≤ 288 * c ^ 2 * R.eval n ^ 4 := by
      nlinarith [Nat.pow_le_pow_left hb 2]
    calc 6 * (72 * c ^ 2 * (B.eval n + 1) ^ 2) ^ c * 2 ^ R.eval n
        ≤ 6 * (288 * c ^ 2 * R.eval n ^ 4) ^ c * 2 ^ R.eval n := by gcongr
      _ = 6 * (288 * c ^ 2) ^ c * R.eval n ^ (4 * c) * 2 ^ R.eval n := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ 3 ^ R.eval n := hA₀ _ hAr
  have hc_def : (G₀.map Prod.fst).count .verifier + 1 = c := rfl
  have hRρ : (R * ρ₀).eval n = R.eval n * ρ₀.eval n := Polynomial.eval_mul
  rw [hc_def, ← hc']
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · refine two_le_three_mul_value _ _ _ _ (by omega) (by rw [hc', hZn]) hg _ hκ ?_
    rw [hN]
    exact two_pow_sub_le <| calc
      2 ^ R.eval n * 2 ^ (R * ρ₀).eval n = (2 * 2 ^ ρ₀.eval n) ^ R.eval n := by
        rw [hRρ, mul_pow, ← pow_mul, mul_comm (ρ₀.eval n)]
      _ ≤ (3 * N₀) ^ R.eval n := Nat.pow_le_pow_left (h1 ha) _
      _ = 3 ^ R.eval n * N₀ ^ R.eval n := mul_pow _ _ _
  · refine three_mul_value_le_one _ _ _ _ (by omega) _ hκ ?_
    rw [hN, hc']
    exact le_two_pow_sub <| calc
      6 * (72 * c ^ 2 * (B.eval n + 1) ^ 2) ^ c * N₀ ^ R.eval n * 2 ^ R.eval n
        = 6 * (72 * c ^ 2 * (B.eval n + 1) ^ 2) ^ c * 2 ^ R.eval n * N₀ ^ R.eval n := by ring
      _ ≤ 3 ^ R.eval n * N₀ ^ R.eval n := Nat.mul_le_mul_right _ hgap
      _ = (3 * N₀) ^ R.eval n := (mul_pow _ _ _).symm
      _ ≤ (2 ^ ρ₀.eval n) ^ R.eval n := Nat.pow_le_pow_left (h2 ha) _
      _ = 2 ^ (R * ρ₀).eval n := by rw [hRρ, ← pow_mul, mul_comm]

/-- **Private coins versus public coins** in terms of `AM`: every fixed-pattern private-coin game
is in `AM`. -/
theorem IPGameClass_subset_AM {enc : α ↪ List Bool} (π : List GamePlayer) :
    IPGameClass enc π ⊆ AM enc :=
  (IPGameClass_subset_AMGameClass π).trans (AMGameClass_subset_AM _)

/-- **`IP[k] ⊆ AM[k + 2]`** [Goldwasser and Sipser][GoldwasserSipser1986], [Arora and
Barak, Theorem 8.8][AroraBarak07], for every constant `k`. -/
theorem IPk_subset_AMk {enc : α ↪ List Bool} (k : ℕ) : IPk enc k ⊆ AMk enc (k + 2) := by
  rw [AMk_eq_AM (by omega)]
  exact IPGameClass_subset_AM _

/-- **`IP[k] = AM`** for every constant `k ≥ 2` [Goldwasser and Sipser][GoldwasserSipser1986],
[Babai and Moran][BabaiMoran1988]. -/
theorem IPk_eq_AM {enc : α ↪ List Bool} {k : ℕ} (hk : 2 ≤ k) : IPk enc k = AM enc :=
  le_antisymm (IPGameClass_subset_AM _) (by rw [← AMk_eq_AM hk]; exact AMk_subset_IPk k)

/-- **Private-coin games are in `NP/poly`**. -/
theorem IPGameClass_subset_NPPoly {enc : α ↪ List Bool} (π : List GamePlayer) :
    IPGameClass enc π ⊆ NPPoly enc :=
  (IPGameClass_subset_AM π).trans AM_subset_NPPoly

end Cslib.Complexity
