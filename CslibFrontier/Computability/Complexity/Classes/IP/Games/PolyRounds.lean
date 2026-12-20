/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
public import CslibFrontier.Computability.Complexity.Classes.IP.Games.GoldwasserSipser
import CslibFrontier.Tactic.PolyTime

/-!
# Private-coin games with polynomially many rounds and `IP[k(n)] ⊆ AM[k(n) + 2]`

Private-coin interactive games (`Cslib.Complexity.IPPolyGameClass`, `Cslib.Complexity.IPPolyRounds`)
whose move patterns, move lengths, and coin counts vary polynomially with the input length
`n = (enc a).length`, computed in polynomial time from `n` in unary, built on
`Cslib.Complexity.GameShape`. For any constant pattern `π`, padding each move and coin string to
uniform polynomial bounds shows that `IPGameClass enc π = IPPolyGameClass enc (fun _ => π)` and
`IPk enc k = IPPolyRounds enc (fun _ => k)`.

The main theorem is Goldwasser–Sipser [GoldwasserSipser1986] for polynomially many rounds
(`Cslib.Complexity.IPPolyRounds_subset_AMPolyRounds`): `IP[k(n)] ⊆ AM[k(n) + 2]`, without relying
on round collapse (`AMk_eq_AM`, which is unavailable when `k(n)` grows with `n`).

**Source mapping to [GoldwasserSipser1986] (paraphrase):**
* In §3, printed p. 63, a round is a pair of messages, one from each participant. The full proof
  in §4.2, printed p. 65, uses `g(n) = Q(n) / 2` such pairs. We follow that proof's total-message
  convention: its `Q(n)` is Lean's `k(n)` individual moves, and `q(n)` oracle query/reply exchanges
  give `Q(n) = k(n) = 2 * q(n)`. The last paragraph of §3 instead bounds messages sent by the
  verifier; that convention is not used to identify `Q` here. The theorem/proof is in §4.2,
  printed pp. 64–67.
* On members, some prover achieves acceptance at least `2/3`; on nonmembers, every prover's
  acceptance is at most `1/3`. Uniformity means polynomial-time shape and coin-count maps from
  unary input length
  (`encUnary` to `encGameShape` and `encUnary`, respectively), together with polynomial-time
  message and decision maps in their displayed encodings.
* The parallel repetition count `R(n) = 72 * c(n) * W(n)` and its arithmetic are original to this
  implementation. They beat the `μ ^ c(n)` soundness factor of `Emulation.three_mul_value_le_one`
  uniformly in `n`.

Proof sketch:
1. When `k(n)` is odd, the prover never sees the trailing verifier move, so folding that move into
   the verifier's final decision preserves `IPGame.bestCount`
   (`Cslib.Complexity.IPGame.bestCount_append_verifier`) and reduces the pattern to even length.
2. Emulating the even-length game appended with a final coin-revealing verifier move and merging
   adjacent prover moves (`Cslib.Complexity.GameShape.mergeProver`), plus a dummy zero-bit verifier
   move in the odd case, gives `GamePlayer.alternating .verifier (k(n) + 2)` directly.
3. Dynamic `agrees`, `repeatMsg`, `repeatDec`, `Emulation.check`, and `revealPayoff` run in
   polynomial time via the dynamic certificates in `GameShape` and the `IP/Games` modules.

## Main definitions

* `Cslib.Complexity.IsIPPolyGameVerifier`, `Cslib.Complexity.IPPolyGameClass`,
  `Cslib.Complexity.IPPolyRounds`: private-coin game verifiers with input-length-dependent shapes.

## Main results

* `Cslib.Complexity.IPGameClass_eq_IPPolyGameClass`, `Cslib.Complexity.IPk_eq_IPPolyRounds`:
  constant-pattern dynamic private-coin games coincide with fixed-polynomial-shape games.
* `Cslib.Complexity.IPk_two_mul_add_one_eq`: dropping a trailing verifier move preserves `IP[2 q]`.
* `Cslib.Complexity.IPPolyRounds_subset_AMPolyRounds`: `IP[k(n)] ⊆ AM[k(n) + 2]`.
* `Cslib.Complexity.AMPolyGameClass_subset_IPPolyGameClass`,
  `Cslib.Complexity.AMPolyRounds_subset_IPPolyRounds`: public coins embed into private coins.

## References

* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07] (locators unverified)
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

namespace Emulation

/-- **Uniform soundness arithmetic for polynomial round counts:** for `1 ≤ c ≤ W` and
`R = 72 * c * W`, `B = R * W`, the soundness factor of `Emulation.three_mul_value_le_one` is
strictly dominated by `(3 / 2) ^ R` for all `n`. -/
private theorem six_mul_pow_mul_two_pow_le_three_pow {c W : ℕ} (hc : 1 ≤ c) (hcW : c ≤ W) :
    6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) ^ c * 2 ^ (72 * c * W) ≤
      3 ^ (72 * c * W) := by
  have hsingle : 6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) * 2 ^ (72 * W) ≤ 3 ^ (72 * W) := calc
    _ ≤ 6 * (72 * W ^ 2 * (2 * (72 * W * W * W)) ^ 2) * 2 ^ (72 * W) := by
        gcongr
        nlinarith [Nat.mul_le_mul (hc.trans hcW) (hc.trans hcW)]
    _ = 6 * (288 * 72 ^ 2) * W ^ 8 * 2 ^ (72 * W) := by ring
    _ ≤ 2 ^ 24 * (2 ^ W) ^ 8 * 2 ^ (72 * W) :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8))
    _ = 2 ^ (24 + W * 8 + 72 * W) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ (2 ^ 28) ^ (4 * W) :=
        (pow_mul 2 28 (4 * W)).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ (3 ^ 18) ^ (4 * W) := Nat.pow_le_pow_left (by norm_num) _
    _ = 3 ^ (72 * W) := (pow_mul 3 18 (4 * W)).symm ▸ congrArg (3 ^ ·) (by omega)
  calc _ ≤ (6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) * 2 ^ (72 * W)) ^ c := by
        simp only [mul_pow, ← pow_mul, mul_right_comm 72 W c]
        gcongr
        exact Nat.le_self_pow (by omega) 6
    _ ≤ (3 ^ (72 * W)) ^ c := Nat.pow_le_pow_left hsingle c
    _ = 3 ^ (72 * c * W) := by rw [← pow_mul, mul_right_comm]

end Emulation

/-! ### Dynamic private-coin game classes -/

open IPGame Emulation

/-- `(msg, dec)` is a dynamic private-coin game verifier for `A` with polynomial-time shape `g`
and `ρ(n)` coins evaluated at `n = (enc a).length`. -/
@[expose] def IsIPPolyGameVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (ρ : ℕ → ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ ρ (enc a).length ≤
      3 * bestCount (fun (c : BitString (ρ (enc a).length)) j p => msg (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ (enc a).length)) t => dec (a, List.ofFn c, t))
        (g (enc a).length)) ∧
    (a ∉ A → 3 * bestCount (fun (c : BitString (ρ (enc a).length)) j p =>
        msg (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ (enc a).length)) t => dec (a, List.ofFn c, t))
        (g (enc a).length) ≤
      2 ^ ρ (enc a).length)

/-- Problems decided by polynomial-time private-coin game verifiers whose move pattern at input
length `n` is `π n`. -/
@[expose] def IPPolyGameClass (enc : α ↪ List Bool) (π : ℕ → List GamePlayer) : Set (Set α) :=
  {A | ∃ (g : ℕ → GameShape) (ρ : ℕ → ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool),
    (∀ n, (g n).map Prod.fst = π n) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime ρ encUnary encUnary ∧
      ComputableInPolyTime msg (encMsgInput enc) encBits ∧
      ComputableInPolyTime dec (encDecInput enc) encBool ∧
      IsIPPolyGameVerifier enc g ρ msg dec A}

/-- `IP[k(n)]` for input-length-dependent alternating move count `k : ℕ → ℕ`, verifier first. -/
@[expose] def IPPolyRounds (enc : α ↪ List Bool) (k : ℕ → ℕ) : Set (Set α) :=
  IPPolyGameClass enc (fun n => GamePlayer.alternating .verifier (k n))

/-! ### Constant-pattern dynamic games equal `IPGameClass` -/

private theorem agrees_padMsg (P : ℕ) (msg : ℕ → List Bool → List Bool) (g : GameShape)
    (hg : ∀ x ∈ g, x.2 ≤ P) :
    ∀ (pre suf : GameShape), g = pre ++ suf →
      ∀ (p w : List Bool), p.length = pre.length * P → w.length = suf.length * P →
        agrees (fun j q => BitString.listRow (moveLength g j) 0 (msg j (stripPad P (g.take j) q)))
          (suf.map fun x => (x.1, P)) pre.length p w =
        (isPadded P suf w && agrees msg suf pre.length (stripPad P pre p) (stripPad P suf w)) := by
  intro pre suf
  induction suf generalizing pre with
  | nil => exact fun _ _ _ _ _ => rfl
  | cons x suf ih =>
    rcases x with ⟨m, k⟩
    rintro hsplit p w hp hw
    have hk : k ≤ P := hg (m, k) (hsplit ▸ List.mem_append_right pre List.mem_cons_self)
    have hPw : P ≤ w.length := by simp only [List.length_cons, Nat.succ_mul] at hw; omega
    have ih' := ih (pre ++ [(m, k)]) (by simpa [List.append_assoc] using hsplit)
      (p ++ w.take P) (w.drop P) (by simp [hp, hPw, Nat.add_mul]) (by simp [hw, Nat.succ_mul])
    rw [List.length_append, List.length_singleton,
      stripPad_append P pre [(m, k)] (fun y hy => hg y (hsplit ▸ List.mem_append_left _ hy)) p
        (w.take P) hp, stripPad, stripPad, List.append_nil, List.take_take,
        Nat.min_eq_left hk] at ih'
    cases m
    · set v := List.ofFn (BitString.ofList k (msg pre.length (stripPad P pre p)))
      rw [List.map_cons, agrees, isPadded, ih']
      simp only [agrees, hsplit, List.take_left, moveLength_append_cons, stripPad,
        List.take_left' (List.length_take_of_le (hk.trans hPw)),
        List.drop_left' (List.length_take_of_le (hk.trans hPw))]
      have hof : List.ofFn (BitString.ofList P (BitString.listRow k 0
            (msg pre.length (stripPad P pre p)))) = v ++ List.replicate (P - k) false := by
        rw [BitString.ofFn_ofList_eq_take, BitString.listRow_zero, List.take_append,
          List.length_ofFn, List.take_of_length_le (by simpa using hk), List.take_replicate,
          Nat.min_eq_left (Nat.sub_le P k)]
      rw [hof, show decide (w.take P = v ++ List.replicate (P - k) false) =
          (decide ((w.take P).drop k = List.replicate (P - k) false) && decide (w.take k = v)) by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
            decide_eq_true_eq]
          conv_lhs => rw [← List.take_append_drop k (w.take P), List.take_take, Nat.min_eq_left hk]
          exact ⟨fun h => (List.append_inj h (by simp [v, hk.trans hPw])).symm,
            fun ⟨hd, ht⟩ => by rw [ht, hd]⟩,
        Bool.and_assoc, Bool.and_assoc, Bool.and_left_comm (decide (w.take k = v))]
    · simp only [List.map_cons, agrees, isPadded, ih', stripPad,
        List.take_left' (List.length_take_of_le (hk.trans hPw)),
        List.drop_left' (List.length_take_of_le (hk.trans hPw))]

private theorem bestCount_padMsg {P ρ R : ℕ} (hρ : ρ ≤ R) (g : GameShape)
    (hg : ∀ x ∈ g, x.2 ≤ P)
    (msg : List Bool → ℕ → List Bool → List Bool) (dec : List Bool → List Bool → Bool) :
    bestCount (ρ := R)
        (fun c j q => BitString.listRow (moveLength g j) 0
          (msg ((List.ofFn c).take ρ) j (stripPad P (g.take j) q)))
        (fun c w => dec ((List.ofFn c).take ρ) (stripPad P g w))
        (g.map fun x => (x.1, P)) =
      2 ^ (R - ρ) *
        bestCount (ρ := ρ) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g := by
  rw [bestCount, bestCount, ← evalNat_mul, ← evalNat_stripPad_isPadded P g hg]
  refine evalNat_congr_of_length _ fun w hw => ?_
  have hw' : w.length = g.length * P := by
    simpa [transcriptLength, List.map_map, Function.comp_def] using hw
  simp only [acceptedCoins]
  simp_rw [fun c : BitString R =>
    show agrees _ (g.map fun x => (x.1, P)) 0 [] w = _ from
      agrees_padMsg P (msg ((List.ofFn c).take ρ)) g hg [] g rfl [] w (by simp) hw']
  cases isPadded P g w
  · simp
  · simpa only [Bool.true_and, ↓reduceIte, List.length_nil, stripPad] using
      BitString.card_filter_take hρ
        (fun u => (agrees (msg u) g 0 [] (stripPad P g w) && dec u (stripPad P g w)) = true)

/-- **Constant-pattern dynamic private-coin games coincide with `IPGameClass`**: polynomial-time
fixed-pattern shapes and coin counts embed into uniform polynomial-length shapes and coin strings
by right-padding each move and ignoring trailing coin bits. -/
theorem IPGameClass_eq_IPPolyGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    IPGameClass enc π = IPPolyGameClass enc (fun _ => π) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    exact ⟨evalShape G, fun n => ρ.eval n, msg, dec, fun _ => by simp [evalShape, ← hG],
      computableInPolyTime_evalShape G, ComputableInPolyTime.unary_eval ρ, hmsg, hdec,
      fun a => by simpa [IsIPGameVerifier, countAt] using hA a⟩
  · rintro A ⟨g, ρ, msg, dec, hg, hgp, hρp, hmsg, hdec, hA⟩
    obtain ⟨P, hP_ge, hev⟩ := exists_poly_uniform_bound hg hgp
    obtain ⟨c', d', hρlen⟩ := hρp.polyBounded_length.exists_le
    let R : Polynomial ℕ := Polynomial.C c' * (Polynomial.X + 1) ^ d'
    have hρ_le (n : ℕ) : ρ n ≤ R.eval n := by simpa [R, encUnary_apply] using hρlen n
    refine ⟨π.map (·, P), R,
      fun x => BitString.listRow (moveLength (g (enc x.1).length) x.2.2.1) 0
        (msg (x.1, x.2.1.take (ρ (enc x.1).length), x.2.2.1,
          stripPad (P.eval (enc x.1).length) ((g (enc x.1).length).take x.2.2.1) x.2.2.2)),
      fun x => dec (x.1, x.2.1.take (ρ (enc x.1).length),
        stripPad (P.eval (enc x.1).length) (g (enc x.1).length) x.2.2),
      by simp [Function.comp_def], by fun_prop, by fun_prop, fun a => ?_⟩
    set n := (enc a).length
    dsimp only [countAt]
    rw [hev n, bestCount_padMsg (hρ_le n) (g n) (hP_ge n)
        (fun c j p => msg (a, c, j, p)) (fun c t => dec (a, c, t)),
      show 2 ^ R.eval n = 2 ^ (R.eval n - ρ n) * 2 ^ ρ n by
        rw [← pow_add, Nat.sub_add_cancel (hρ_le n)]]
    exact ⟨fun ha => by linarith [Nat.mul_le_mul_left (2 ^ (R.eval n - ρ n)) ((hA a).1 ha)],
      fun ha => by linarith [Nat.mul_le_mul_left (2 ^ (R.eval n - ρ n)) ((hA a).2 ha)]⟩

/-- Every constant-round `IP[k]` coincides with `IPPolyRounds enc (fun _ => k)`. -/
theorem IPk_eq_IPPolyRounds {enc : α ↪ List Bool} (k : ℕ) :
    IPk enc k = IPPolyRounds enc (fun _ => k) :=
  IPGameClass_eq_IPPolyGameClass _

/-- Public-coin dynamic games embed into private-coin dynamic games with the same move patterns. -/
theorem AMPolyGameClass_subset_IPPolyGameClass {enc : α ↪ List Bool} (π : ℕ → List GamePlayer) :
    AMPolyGameClass enc π ⊆ IPPolyGameClass enc π := by
  rintro A ⟨g, V, hg, hgp, hV, hA⟩
  refine ⟨g, fun n => transcriptLength (g n),
    fun x => x.2.1.drop x.2.2.2.length, fun x => V (x.1, x.2.2), hg,
    hgp, computableInPolyTime_transcriptLength hgp, by polytime, by polytime, fun a => ?_⟩
  dsimp only
  rw [bestCount_reveal (g _) (fun t => V (a, t)) rfl,
    transcriptLength_eq_verifierBits_add_proverBits, pow_add]
  exact ⟨fun ha => by
      linarith [Nat.mul_le_mul_right (2 ^ proverBits (g (enc a).length)) ((hA a).1 ha)],
    fun ha => by linarith [Nat.mul_le_mul_right (2 ^ proverBits (g (enc a).length)) ((hA a).2 ha)]⟩

/-- `AM[k(n)] ⊆ IP[k(n)]`. -/
theorem AMPolyRounds_subset_IPPolyRounds {enc : α ↪ List Bool} (k : ℕ → ℕ) :
    AMPolyRounds enc k ⊆ IPPolyRounds enc k :=
  AMPolyGameClass_subset_IPPolyGameClass _

/-! ### Dropping a trailing verifier move and `IP[k(n)] ⊆ AM[k(n) + 2]` -/

/-- For constant `q`, dropping the trailing verifier move gives `IP[2 * q + 1] = IP[2 * q]`. -/
theorem IPk_two_mul_add_one_eq {enc : α ↪ List Bool} (q : ℕ) :
    IPk enc (2 * q + 1) = IPk enc (2 * q) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    obtain ⟨G', Gtail, rfl, hG', htail⟩ := List.map_eq_append_iff.1
      (hG.trans (GamePlayer.alternating_two_mul_add_one .verifier q))
    obtain ⟨⟨_, L⟩, Gnil, rfl, rfl, hnil⟩ := List.map_eq_cons_iff.1 htail
    obtain rfl : Gnil = [] := List.map_eq_nil_iff.1 hnil
    refine ⟨G', ρ, msg,
      fun x => dec (x.1, x.2.1, x.2.2 ++ BitString.listRow (L.eval (enc x.1).length) 0
        (msg (x.1, x.2.1, G'.length, x.2.2))), hG', hmsg, by polytime, fun a => ?_⟩
    simpa [countAt, evalShape, evalShape_append, evalShape_cons, evalShape_nil,
      bestCount_append_verifier, BitString.listRow_zero] using hA a
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    exact ⟨G ++ [(.verifier, 0)], ρ, msg, dec,
      by simp [hG, GamePlayer.alternating_two_mul_add_one], hmsg, hdec,
      fun a => by simpa [countAt, evalShape_append, evalShape_cons, evalShape_nil,
        bestCount_append_verifier] using hA a⟩

private theorem map_fst_mergeProver_emulation (B Z ρ : ℕ) :
    ∀ (m : ℕ) (g : GameShape),
      g.map Prod.fst = GamePlayer.alternating .verifier (2 * m) →
      (mergeProver (shape B Z (g ++ [(.verifier, ρ)]))).map Prod.fst =
        GamePlayer.alternating .verifier (2 * m + 2)
  | 0, g, hg => (List.map_eq_nil_iff.1 hg).symm ▸ rfl
  | m + 1, g, hg => by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, GamePlayer.alternating_add_two] at hg ⊢
    obtain ⟨⟨_, nV⟩, g₁, rfl, rfl, hg₁⟩ := List.map_eq_cons_iff.1 hg
    obtain ⟨⟨_, nP⟩, g', rfl, rfl, hg'⟩ := List.map_eq_cons_iff.1 hg₁
    have ih := map_fst_mergeProver_emulation B Z ρ m g' hg'
    rcases h : mergeProver (shape B Z (g' ++ [(.verifier, ρ)])) with _ | ⟨⟨_ | _, _⟩, _⟩ <;>
      simp_all [shape, mergeProver, GamePlayer.alternating, GamePlayer.other]

private def truncShape (g₀ : ℕ → GameShape) (n : ℕ) : GameShape :=
  if (g₀ n).length % 2 = 1 then (g₀ n).take ((g₀ n).length - 1) else g₀ n

private theorem computableInPolyTime_truncShape {g₀ : ℕ → GameShape}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape) :
    ComputableInPolyTime (truncShape g₀) encUnary encGameShape := by polytime [truncShape]

private def truncDec (enc : α ↪ List Bool) (g₀ : ℕ → GameShape)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool) (x : α × List Bool × List Bool) : Bool :=
  let n := (enc x.1).length
  if (g₀ n).length % 2 = 1 then
    dec₀ (x.1, x.2.1, x.2.2 ++ BitString.listRow ((g₀ n).getLastD (.verifier, 0)).2 0
      (msg₀ (x.1, x.2.1, (g₀ n).length - 1, x.2.2)))
  else dec₀ x

private theorem computableInPolyTime_truncDec {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {msg₀ : α × List Bool × ℕ × List Bool → List Bool} {dec₀ : α × List Bool × List Bool → Bool}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hmsg₀ : ComputableInPolyTime msg₀ (encMsgInput enc) encBits)
    (hdec₀ : ComputableInPolyTime dec₀ (encDecInput enc) encBool) :
    ComputableInPolyTime (truncDec enc g₀ msg₀ dec₀) (encDecInput enc) encBool := by
  have hg₀n : ComputableInPolyTime (fun x : α × List Bool × List Bool => g₀ (enc x.1).length)
      (encDecInput enc) encGameShape := by polytime
  have hlast : ComputableInPolyTime (fun x : α × List Bool × List Bool =>
      ((g₀ (enc x.1).length).getLastD (.verifier, 0)).2) (encDecInput enc) encUnary :=
    (ComputableInPolyTime.listGetDWithInput hg₀n
        (((ComputableInPolyTime.length_list _).comp hg₀n).unary_sub' (.const 1))
        (.verifier, 0)).snd'.of_enc_eq
      fun x => congrArg encUnary (by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
        rfl)
  have hbranch : ∀ L : α × List Bool × List Bool → ℕ,
      ComputableInPolyTime L (encDecInput enc) encUnary →
      ComputableInPolyTime (fun x => dec₀ (x.1, x.2.1, x.2.2 ++ BitString.listRow (L x) 0
        (msg₀ (x.1, x.2.1, (g₀ (enc x.1).length).length - 1, x.2.2))))
        (encDecInput enc) encBool := fun _ _ => by polytime
  have := hbranch _ hlast
  polytime [truncDec]

private def gsC (g₁ : ℕ → GameShape) (n : ℕ) : ℕ := verifierMoves (g₁ n) + 1

private def gsW (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  transcriptLength (g₁ n) + (g₁ n).length + ρ₀ n + 1

private def gsR (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  72 * gsC g₁ n * gsW g₁ ρ₀ n

private def gsB (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  gsR g₁ ρ₀ n * gsW g₁ ρ₀ n

private def gsZ (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * (gsB g₁ ρ₀ n + 6 * gsC g₁ n * (gsB g₁ ρ₀ n + 1))

private def gsK (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  Emulation.threshold (gsC g₁ n) (gsB g₁ ρ₀ n)

private def gsRep (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : GameShape :=
  repeatShape (gsR g₁ ρ₀ n) (g₁ n) ++ [(.verifier, gsR g₁ ρ₀ n * ρ₀ n)]

private def gsAM (g₀ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : GameShape :=
  let g₁ := truncShape g₀
  let base := mergeProver (shape (gsB g₁ ρ₀ n) (gsZ g₁ ρ₀ n) (gsRep g₁ ρ₀ n))
  if (g₀ n).length % 2 = 1 then base ++ [(.verifier, 0)] else base

private def gsMsgRep (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool) (R : ℕ → ℕ)
    (a : α) (c' : List Bool) (j : ℕ) (p : List Bool) : List Bool :=
  repeatMsg (R (enc a).length) (g₁ (enc a).length)
    (fun i j' p' => msg₀ (a, BitString.listRow (ρ₀ (enc a).length) i c', j', p')) j p

private def gsDecRep (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (dec₁ : α × List Bool × List Bool → Bool) (R : ℕ → ℕ)
    (a : α) (c' : List Bool) (t : List Bool) : Bool :=
  repeatDec (R (enc a).length) (g₁ (enc a).length)
    (fun i t' => dec₁ (a, BitString.listRow (ρ₀ (enc a).length) i c', t')) t

private def gsReveal (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₁ : α × List Bool × List Bool → Bool) (R : ℕ → ℕ) (a : α) (w : List Bool) : Bool :=
  revealPayoff (gsMsgRep enc g₁ ρ₀ msg₀ R a) (gsDecRep enc g₁ ρ₀ dec₁ R a)
    (repeatShape (R (enc a).length) (g₁ (enc a).length))
    (transcriptLength (repeatShape (R (enc a).length) (g₁ (enc a).length))) w

private def gsVAM (enc : α ↪ List Bool) (g₀ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  check
    (gsB (truncShape g₀) ρ₀ (enc x.1).length)
    (gsZ (truncShape g₀) ρ₀ (enc x.1).length)
    (gsK (truncShape g₀) ρ₀ (enc x.1).length)
    (gsReveal enc (truncShape g₀) ρ₀ msg₀ (truncDec enc g₀ msg₀ dec₀)
      (gsR (truncShape g₀) ρ₀) x.1)
    (gsRep (truncShape g₀) ρ₀ (enc x.1).length)
    (gsR (truncShape g₀) ρ₀ (enc x.1).length * ρ₀ (enc x.1).length -
      gsR (truncShape g₀) ρ₀ (enc x.1).length)
    [] x.2

@[local fun_prop]
private theorem computableInPolyTime_gsC {g₁ : ℕ → GameShape}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape) :
    ComputableInPolyTime (gsC g₁) encUnary encUnary :=
  (computableInPolyTime_verifierMoves hg₁).unary_add' (.const 1)

@[local fun_prop]
private theorem computableInPolyTime_gsW {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsW g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_transcriptLength hg₁
  polytime [gsW]

@[local fun_prop]
private theorem computableInPolyTime_gsR {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsR g₁ ρ₀) encUnary encUnary := by polytime [gsR]

@[local fun_prop]
private theorem computableInPolyTime_gsB {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsB g₁ ρ₀) encUnary encUnary := by polytime [gsB]

@[local fun_prop]
private theorem computableInPolyTime_gsZ {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsZ g₁ ρ₀) encUnary encUnary := by polytime [gsZ]

@[local fun_prop]
private theorem computableInPolyTime_gsK {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsK g₁ ρ₀) encUnary encUnary := by polytime [gsK, Emulation.threshold]

@[local fun_prop]
private theorem computableInPolyTime_gsRep {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsRep g₁ ρ₀) encUnary encGameShape := by
  have := computableInPolyTime_repeatShape (computableInPolyTime_gsR hg₁ hρ) hg₁
  polytime [gsRep]

private theorem computableInPolyTime_gsAM {g₀ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsAM g₀ ρ₀) encUnary encGameShape := by
  have hg₁ := computableInPolyTime_truncShape hgp₀
  have := computableInPolyTime_mergeProver
    (computableInPolyTime_shape (computableInPolyTime_gsB hg₁ hρ)
      (computableInPolyTime_gsZ hg₁ hρ) (computableInPolyTime_gsRep hg₁ hρ))
  polytime [gsAM]

private theorem computableInPolyTime_gsVAM {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {ρ₀ : ℕ → ℕ} {msg₀ : α × List Bool × ℕ × List Bool → List Bool}
    {dec₀ : α × List Bool × List Bool → Bool}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary)
    (hmsg₀ : ComputableInPolyTime msg₀ (encMsgInput enc) encBits)
    (hdec₀ : ComputableInPolyTime dec₀ (encDecInput enc) encBool) :
    ComputableInPolyTime (gsVAM enc g₀ ρ₀ msg₀ dec₀) (encProd enc encBits) encBool := by
  have hg₁ := computableInPolyTime_truncShape hgp₀
  have hdec₁ := computableInPolyTime_truncDec hgp₀ hmsg₀ hdec₀
  have hmsgRep : ComputableInPolyTime
      (fun y : α × List Bool × ℕ × List Bool =>
        gsMsgRep enc (truncShape g₀) ρ₀ msg₀ (gsR (truncShape g₀) ρ₀) y.1 y.2.1 y.2.2.1 y.2.2.2)
      (encMsgInput enc) encBits :=
    computableInPolyTime_repeatMsg (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) hmsg₀
  have hdecRep : ComputableInPolyTime
      (fun y : α × List Bool × List Bool =>
        gsDecRep enc (truncShape g₀) ρ₀ (truncDec enc g₀ msg₀ dec₀) (gsR (truncShape g₀) ρ₀)
          y.1 y.2.1 y.2.2)
      (encDecInput enc) encBool :=
    computableInPolyTime_repeatDec (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) hdec₁
  have hgrepx := computableInPolyTime_repeatShape
    (by polytime : ComputableInPolyTime
      (fun x : α × List Bool => gsR (truncShape g₀) ρ₀ (enc x.1).length)
      (encProd enc encBits) encUnary)
    (by polytime : ComputableInPolyTime
      (fun x : α × List Bool => truncShape g₀ (enc x.1).length) (encProd enc encBits) encGameShape)
  exact computableInPolyTime_check (by polytime) (by polytime) (by polytime) (by polytime)
    (fun hq => computableInPolyTime_revealPayoff (by polytime) hgrepx
      (computableInPolyTime_transcriptLength hgrepx) hmsgRep hdecRep hq)
    (by polytime) (by polytime) (by polytime)

private theorem truncShape_map_fst {g₀ : ℕ → GameShape} {k : ℕ → ℕ}
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (n : ℕ) :
    (truncShape g₀ n).map Prod.fst = GamePlayer.alternating .verifier (2 * (k n / 2)) := by
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  dsimp only [truncShape]
  split_ifs with hodd
  · set q := k n / 2
    rw [List.map_take, hg₀ n, show k n = 2 * q + 1 by omega, GamePlayer.alternating_two_mul_add_one,
      show (g₀ n).length - 1 = 2 * q by omega,
      List.take_left' (by simp [GamePlayer.length_alternating])]
  · exact (hg₀ n).trans (congrArg _ (by omega))

private theorem bestCount_truncDec {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {k ρ₀ : ℕ → ℕ} (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool)
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (a : α) :
    bestCount (fun (c : BitString (ρ₀ (enc a).length)) j p => msg₀ (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ₀ (enc a).length)) t =>
          truncDec enc g₀ msg₀ dec₀ (a, List.ofFn c, t)) (truncShape g₀ (enc a).length) =
      bestCount (fun (c : BitString (ρ₀ (enc a).length)) j p => msg₀ (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ₀ (enc a).length)) t => dec₀ (a, List.ofFn c, t))
        (g₀ (enc a).length) := by
  set n := (enc a).length
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  by_cases hodd : (g₀ n).length % 2 = 1
  · have hne : g₀ n ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : ((g₀ n).getLast hne).1 = .verifier := by
      set q := k n / 2
      rw [(List.getLast_map (f := Prod.fst) (l := g₀ n) (by simp [hne])).symm]
      simp only [hg₀ n, show k n = 2 * q + 1 by omega, GamePlayer.alternating_two_mul_add_one,
        List.getLast_append_singleton]
    conv_rhs =>
      rw [show g₀ n = truncShape g₀ n ++ [(.verifier, ((g₀ n).getLast hne).2)] by
          rw [truncShape, ite_eq_left hodd, ← List.dropLast_eq_take, ← hlast, Prod.mk.eta,
            List.dropLast_append_getLast hne],
        bestCount_append_verifier]
    exact congrArg (fun f => bestCount _ f _) (funext₂ fun _ _ => by
      simp [truncDec, truncShape, n, hodd, BitString.listRow_zero, List.getLastD_eq_getLast?,
        List.getLast?_eq_getLast_of_ne_nil hne])
  · simp only [truncShape, truncDec, n, hodd, ↓reduceIte]

private theorem gsAM_map_fst {g₀ : ℕ → GameShape} {k : ℕ → ℕ} (ρ₀ : ℕ → ℕ)
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (n : ℕ) :
    (gsAM g₀ ρ₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n + 2) := by
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  have hbase := map_fst_mergeProver_emulation (gsB (truncShape g₀) ρ₀ n) (gsZ (truncShape g₀) ρ₀ n)
    (gsR (truncShape g₀) ρ₀ n * ρ₀ n) (k n / 2)
    (repeatShape (gsR (truncShape g₀) ρ₀ n) (truncShape g₀ n))
    (by simp [repeatShape, List.map_map, Function.comp_def, truncShape_map_fst hg₀ n])
  dsimp only [gsAM, gsRep]
  split_ifs with hodd
  · rw [List.map_append, List.map_singleton, hbase, show k n + 2 = 2 * (k n / 2 + 1) + 1 by omega,
      GamePlayer.alternating_two_mul_add_one, show 2 * (k n / 2 + 1) = 2 * (k n / 2) + 2 by omega]
  · rw [hbase, show k n + 2 = 2 * (k n / 2) + 2 by omega]

/-- **Goldwasser–Sipser for polynomially many rounds (`IP[k(n)] ⊆ AM[k(n) + 2]`)** without
round collapse: odd-length patterns drop their trailing verifier move into `dec`, while parallel
repetition of `R(n) = 72 * c(n) * W(n)` copies beats `μ ^ c(n)` uniformly for all `n`. -/
theorem IPPolyRounds_subset_AMPolyRounds {enc : α ↪ List Bool} (k : ℕ → ℕ) :
    IPPolyRounds enc k ⊆ AMPolyRounds enc (fun n => k n + 2) := by
  rintro A ⟨g₀, ρ₀, msg₀, dec₀, hg₀, hgp₀, hρp₀, hmsg₀, hdec₀, hA⟩
  refine ⟨gsAM g₀ ρ₀, gsVAM enc g₀ ρ₀ msg₀ dec₀, gsAM_map_fst ρ₀ hg₀,
    computableInPolyTime_gsAM hgp₀ hρp₀, computableInPolyTime_gsVAM hgp₀ hρp₀ hmsg₀ hdec₀,
    isAMPolyGameVerifier_iff_value.mpr fun a => ?_⟩
  set g₁ := truncShape g₀
  set n := (enc a).length
  set R := gsR g₁ ρ₀ n
  set B := gsB g₁ ρ₀ n
  set rep := gsRep g₁ ρ₀ n
  set rev := gsReveal enc g₁ ρ₀ msg₀ (truncDec enc g₀ msg₀ dec₀) (gsR g₁ ρ₀) a
  have hc_eq : verifierMoves rep = gsC g₁ n := by
    simp [rep, gsRep, gsC, verifierMoves, repeatShape, List.map_map, Function.comp_def]
  have hg_bits : verifierBits rep ≤ B := by
    simp only [rep, gsRep, B, gsB, verifierBits_append, verifierBits_repeatShape, verifierBits,
      Nat.add_zero, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _
      ((Nat.add_le_add_right (verifierBits_le_transcriptLength (g₁ n)) _).trans
        (by dsimp only [gsW]; omega))
  have hκ_le : R * ρ₀ n - R ≤ B :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by dsimp only [gsB, gsW]; omega))
  set N₀ := bestCount (fun (c' : BitString (ρ₀ n)) j p => msg₀ (a, List.ofFn c', j, p))
    (fun (c' : BitString (ρ₀ n)) t => truncDec enc g₀ msg₀ dec₀ (a, List.ofFn c', t)) (g₁ n)
  have hN_eq : countFrom rep rev [] = N₀ ^ R :=
    (countFrom_revealPayoff _ _ _ rfl _).trans
      (bestCount_repeat R (ρ₀ n) (fun c' j p => msg₀ (a, c', j, p))
        (fun c' t => truncDec enc g₀ msg₀ dec₀ (a, c', t)) (g₁ n))
  obtain ⟨h1, h2⟩ := hA a
  rw [← bestCount_truncDec msg₀ dec₀ hg₀ a] at h1 h2
  dsimp only [gsVAM]
  rw [show evalRat true (gsAM g₀ ρ₀ n) _ = evalRat true (shape B (gsZ g₁ ρ₀ n) rep) _ by
      dsimp only [gsAM]
      split_ifs
      · rw [← List.append_nil (mergeProver (shape B (gsZ g₁ ρ₀ n) rep) ++ _), List.append_assoc,
          List.singleton_append, evalRat_insert_zero, List.append_nil, evalRat_mergeProver]
      · exact evalRat_mergeProver true _ _,
    gsK, ← hc_eq]
  refine ⟨fun ha => two_le_three_mul_value B (gsZ g₁ ρ₀ n) rev rep (hc_eq ▸ Nat.succ_pos _)
      (by simp [gsZ, hc_eq, B]) hg_bits (R * ρ₀ n - R) hκ_le ?_,
    fun ha => three_mul_value_le_one B (gsZ g₁ ρ₀ n) rev rep (hc_eq ▸ Nat.succ_pos _)
      (R * ρ₀ n - R) hκ_le ?_⟩
  · rw [hN_eq]
    refine two_pow_sub_le ?_
    rw [pow_mul', ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (h1 ha) R
  · rw [hN_eq]
    refine le_two_pow_sub ?_
    have hgap : 6 * (72 * verifierMoves rep ^ 2 * (B + 1) ^ 2) ^ verifierMoves rep * 2 ^ R ≤
        3 ^ R := hc_eq ▸ six_mul_pow_mul_two_pow_le_three_pow (by dsimp only [gsC]; omega)
      ((Nat.succ_le_succ ((List.length_map (f := Prod.fst)).symm ▸
        List.count_le_length (a := GamePlayer.verifier) (l := (g₁ n).map Prod.fst))).trans
        (by dsimp only [gsW]; omega))
    rw [mul_right_comm _ (N₀ ^ R), mul_comm R (ρ₀ n), pow_mul]
    refine (Nat.mul_le_mul_right _ hgap).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (h2 ha) R

end Cslib.Complexity
