/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Two-player extensive-form bit-block games

Unified combinatorial and polynomial-time infrastructure for two-player extensive-form bit-block
games, shared by public-coin Arthur–Merlin games
(`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games`) and private-coin interactive
proof games (`CslibFrontier.Computability.Complexity.Classes.IP.Games`).

A move belongs either to `GamePlayer.verifier` (Arthur's public coins or the private-coin
verifier's messages, summed or averaged over) or to `GamePlayer.prover` (Merlin's or the
interactive prover's adversarial messages, maximized or minimized over). A *game shape*
`GameShape := List (GamePlayer × ℕ)` records the sequence of moves and their bit lengths.

A single generic evaluator `Cslib.Complexity.GameShape.eval` captures both the unnormalized
natural-number count `Cslib.Complexity.GameShape.evalNat` (summing over verifier moves and taking
`Finset.sup` over prover moves) and the normalized rational value
`Cslib.Complexity.GameShape.evalRat` (averaging over verifier moves and taking `Finset.sup'` or
`Finset.inf'` over prover moves). Structural laws—append composition, monotonicity, map
equivariance, zero-length move elimination, consecutive same-player move merging, uniform
right-padding removal, optimal deterministic prover strategy attainment, and parallel-repetition
multiplicativity—are proved once at the generic level and specialized to `ℕ` and `ℚ`.

## Main definitions

* `Cslib.Complexity.GamePlayer`, `Cslib.Complexity.GamePlayer.other`,
  `Cslib.Complexity.GamePlayer.alternating`.
* `Cslib.Complexity.encGamePlayer`, `Cslib.Complexity.GameShape`,
  `Cslib.Complexity.encGameShape`: game shapes and their explicit binary encodings.
* `Cslib.Complexity.GameShape.transcriptLength`, `Cslib.Complexity.GameShape.verifierBits`,
  `Cslib.Complexity.GameShape.proverBits`, `Cslib.Complexity.GameShape.verifierMoves`,
  `Cslib.Complexity.GameShape.moveLength`, `Cslib.Complexity.GameShape.evalShape`,
  `Cslib.Complexity.GameShape.transcriptLengthPoly`.
* `Cslib.Complexity.GameShape.repeatShape`, `Cslib.Complexity.GameShape.repeatShapePoly`,
  `Cslib.Complexity.GameShape.copyTranscript`, `Cslib.Complexity.GameShape.mergeProver`,
  `Cslib.Complexity.GameShape.stripPad`, `Cslib.Complexity.GameShape.isPadded`.
* `Cslib.Complexity.GameShape.eval`, `Cslib.Complexity.GameShape.evalWithProver`,
  `Cslib.Complexity.GameShape.evalNat`, `Cslib.Complexity.GameShape.evalNatWithProver`,
  `Cslib.Complexity.GameShape.evalRat`.

## Main results

* `Cslib.Complexity.GameShape.eval_append`, `Cslib.Complexity.GameShape.eval_mono_of_length`,
  `Cslib.Complexity.GameShape.eval_map`, `Cslib.Complexity.GameShape.eval_insert_zero`,
  `Cslib.Complexity.GameShape.eval_merge_verifier`, `Cslib.Complexity.GameShape.eval_merge_prover`,
  `Cslib.Complexity.GameShape.eval_mergeProver`.
* `Cslib.Complexity.GameShape.evalWithProver_le`,
  `Cslib.Complexity.GameShape.exists_evalWithProver_eq`: optimal deterministic prover attainment.
* `Cslib.Complexity.GameShape.eval_repeatShape_prod`,
  `Cslib.Complexity.GameShape.evalRat_repeatShape_prod`,
  `Cslib.Complexity.GameShape.evalNat_repeatShape_prod`: parallel repetition is multiplicative.
* `Cslib.Complexity.GameShape.evalNat_eq_two_pow_mul_evalRat`,
  `Cslib.Complexity.GameShape.evalNat_le_two_pow`, `Cslib.Complexity.GameShape.evalRat_affine`,
  `Cslib.Complexity.GameShape.evalRat_one_sub`, `Cslib.Complexity.GameShape.evalRat_stripPad`,
  `Cslib.Complexity.GameShape.evalNat_stripPad_isPadded`.
* Polynomial-time certificates for dynamic shape operations:
  `Cslib.Complexity.GameShape.computableInPolyTime_evalShape`,
  `Cslib.Complexity.GameShape.computableInPolyTime_transcriptLength`,
  `Cslib.Complexity.GameShape.computableInPolyTime_verifierMoves`,
  `Cslib.Complexity.GameShape.computableInPolyTime_moveLength`,
  `Cslib.Complexity.GameShape.computableInPolyTime_repeatShape`,
  `Cslib.Complexity.GameShape.computableInPolyTime_copyTranscript`,
  `Cslib.Complexity.GameShape.computableInPolyTime_mergeProver`,
  `Cslib.Complexity.GameShape.computableInPolyTime_stripPad`.

## References

* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

/-- A player in a two-player extensive-form bit-block game. -/
inductive GamePlayer where
  /-- The verifier (Arthur in public-coin games, the verifier in private-coin games). -/
  | verifier
  /-- The prover (Merlin in public-coin games, the prover in private-coin games). -/
  | prover
  deriving DecidableEq, Repr

namespace GamePlayer

/-- The opposite player. -/
@[expose] def other : GamePlayer → GamePlayer
  | .verifier => .prover
  | .prover => .verifier

/-- The alternating player sequence of length `k` starting with `p`. -/
@[expose] def alternating : GamePlayer → ℕ → List GamePlayer
  | _, 0 => []
  | p, k + 1 => p :: alternating p.other k

theorem alternating_add_two (p : GamePlayer) (k : ℕ) :
    alternating p (k + 2) = p :: p.other :: alternating p k := by
  cases p <;> rfl

theorem alternating_two_mul_add_one (p : GamePlayer) (m : ℕ) :
    alternating p (2 * m + 1) = alternating p (2 * m) ++ [p] := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.mul_succ, Nat.add_right_comm (2 * m) 2 1, alternating_add_two, ih,
      List.cons_append]

@[simp] theorem length_alternating (p : GamePlayer) (k : ℕ) :
    (alternating p k).length = k := by
  induction k generalizing p <;> simp [alternating, *]

/-- Boolean tag of a player: `false` for `.verifier`, `true` for `.prover`. -/
private def toBool : GamePlayer → Bool
  | .verifier => false
  | .prover => true

end GamePlayer

/-- Binary encoding of a game player (`[false]` for `.verifier`, `[true]` for `.prover`). -/
def encGamePlayer : GamePlayer ↪ List Bool :=
  ⟨fun p => encBool p.toBool, fun x y h => by
    have hb := encBool.injective h
    cases x <;> cases y <;> simp_all [GamePlayer.toBool]⟩

/-- A two-player extensive-form bit-block game shape: an ordered list of `(player, bitLength)`
moves. -/
abbrev GameShape := List (GamePlayer × ℕ)

/-- Binary encoding of a game shape as a framed list of `(player, unary move length)` pairs, where
each player is encoded by `encGamePlayer` (`[false]` for `.verifier`, `[true]` for `.prover`) and
each move length in unary by `encUnary`. -/
abbrev encGameShape : GameShape ↪ List Bool :=
  encList (encProd encGamePlayer encUnary)

/-- Case analysis on a polynomial-time `GamePlayer` is polynomial-time. -/
theorem GamePlayer.computableInPolyTime_cases {γ β : Type} {encIn : γ ↪ List Bool}
    {encOut : β ↪ List Bool} {m : γ → GamePlayer} {f : γ → GamePlayer → β}
    (hm : ComputableInPolyTime m encIn encGamePlayer)
    (hv : ComputableInPolyTime (fun x => f x .verifier) encIn encOut)
    (hp : ComputableInPolyTime (fun x => f x .prover) encIn encOut) :
    ComputableInPolyTime (fun x => f x (m x)) encIn encOut :=
  have hb : ComputableInPolyTime (fun x => (m x).toBool) encIn encBool :=
    hm.of_enc_eq fun _ => rfl
  (hb.ite hp hv).of_enc_eq fun x => by cases m x <;> rfl

namespace GameShape

/-! ### Shape bookkeeping and transformations -/

/-- Total length in bits of a complete transcript of a game shape. -/
@[expose] def transcriptLength (g : GameShape) : ℕ := (g.map Prod.snd).sum

theorem transcriptLength_le_of_prefix {pre g : GameShape} (h : pre <+: g) :
    transcriptLength pre ≤ transcriptLength g := by
  let ⟨t, ht⟩ := h
  unfold transcriptLength
  rw [← ht, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem le_transcriptLength_of_mem {g : GameShape} {x : GamePlayer × ℕ} (hx : x ∈ g) :
    x.2 ≤ transcriptLength g :=
  List.le_sum_of_mem (List.mem_map_of_mem hx)

/-- Total number of bits sent by the verifier in a game shape. -/
@[expose] def verifierBits : GameShape → ℕ
  | [] => 0
  | (.verifier, n) :: g => n + verifierBits g
  | (.prover, _) :: g => verifierBits g

@[simp] theorem verifierBits_nil : verifierBits [] = 0 := rfl

@[simp] theorem verifierBits_verifier (n : ℕ) (g : GameShape) :
    verifierBits ((.verifier, n) :: g) = n + verifierBits g := rfl

@[simp] theorem verifierBits_prover (n : ℕ) (g : GameShape) :
    verifierBits ((.prover, n) :: g) = verifierBits g := rfl

theorem verifierBits_append (g h : GameShape) :
    verifierBits (g ++ h) = verifierBits g + verifierBits h := by
  induction g with
  | nil => simp
  | cons p g ih => rcases p with ⟨_ | _, n⟩ <;> simp [ih, Nat.add_assoc]

/-- Total number of bits sent by the prover in a game shape. -/
@[expose] def proverBits : GameShape → ℕ
  | [] => 0
  | (.verifier, _) :: g => proverBits g
  | (.prover, n) :: g => n + proverBits g

theorem transcriptLength_eq_verifierBits_add_proverBits (g : GameShape) :
    transcriptLength g = verifierBits g + proverBits g := by
  fun_induction proverBits g <;> simp only [transcriptLength, List.map_nil, List.map_cons,
    List.sum_nil, List.sum_cons, verifierBits] at * <;> omega

theorem verifierBits_le_transcriptLength (g : GameShape) :
    verifierBits g ≤ transcriptLength g :=
  transcriptLength_eq_verifierBits_add_proverBits g ▸ Nat.le_add_right _ _

/-- Number of verifier moves in a game shape. -/
@[expose] def verifierMoves (g : GameShape) : ℕ := (g.map Prod.fst).count .verifier

@[simp] theorem verifierMoves_nil : verifierMoves [] = 0 := rfl

@[simp] theorem verifierMoves_verifier (n : ℕ) (g : GameShape) :
    verifierMoves ((.verifier, n) :: g) = verifierMoves g + 1 := by
  simp [verifierMoves]

@[simp] theorem verifierMoves_prover (n : ℕ) (g : GameShape) :
    verifierMoves ((.prover, n) :: g) = verifierMoves g := by
  simp [verifierMoves]

/-- Bit length of move `j` of a game shape, or `0` past its end. -/
@[expose] def moveLength (g : GameShape) (j : ℕ) : ℕ := (g.map Prod.snd).getD j 0

theorem moveLength_append_cons (pre g : GameShape) (x : GamePlayer × ℕ) :
    moveLength (pre ++ x :: g) pre.length = x.2 := by
  simp [moveLength, List.getD_eq_getElem?_getD]

/-- Evaluate the move lengths of a polynomial game shape at `n`. -/
@[expose] def evalShape (G : List (GamePlayer × Polynomial ℕ)) (n : ℕ) : GameShape :=
  G.map fun x => (x.1, x.2.eval n)

@[simp] theorem evalShape_nil (n : ℕ) : evalShape [] n = [] := rfl

theorem evalShape_cons (x : GamePlayer × Polynomial ℕ) (G : List (GamePlayer × Polynomial ℕ))
    (n : ℕ) : evalShape (x :: G) n = (x.1, x.2.eval n) :: evalShape G n := rfl

theorem evalShape_append (G H : List (GamePlayer × Polynomial ℕ)) (n : ℕ) :
    evalShape (G ++ H) n = evalShape G n ++ evalShape H n := by
  simp [evalShape]

theorem verifierMoves_evalShape (G : List (GamePlayer × Polynomial ℕ)) (n : ℕ) :
    verifierMoves (evalShape G n) = (G.map Prod.fst).count .verifier := by
  simp [verifierMoves, evalShape, Function.comp_def]

/-- Total transcript length of a polynomial game shape. -/
@[expose] noncomputable def transcriptLengthPoly (G : List (GamePlayer × Polynomial ℕ)) :
    Polynomial ℕ :=
  (G.map Prod.snd).sum

theorem transcriptLength_evalShape (G : List (GamePlayer × Polynomial ℕ)) (n : ℕ) :
    transcriptLength (evalShape G n) = (transcriptLengthPoly G).eval n := by
  simpa [transcriptLength, transcriptLengthPoly, evalShape, Function.comp_def] using
    (map_list_sum (Polynomial.evalRingHom n) (G.map Prod.snd)).symm

/-- The `m`-fold parallel repetition of a game shape: each move carries `m` copies concatenated. -/
@[expose] def repeatShape (m : ℕ) (g : GameShape) : GameShape :=
  g.map fun x => (x.1, m * x.2)

theorem repeatShape_cons (m : ℕ) (x : GamePlayer × ℕ) (g : GameShape) :
    repeatShape m (x :: g) = (x.1, m * x.2) :: repeatShape m g := rfl

theorem verifierBits_repeatShape (m : ℕ) (g : GameShape) :
    verifierBits (repeatShape m g) = m * verifierBits g := by
  induction g with
  | nil => simp [repeatShape]
  | cons x g ih => rcases x with ⟨_ | _, n⟩ <;> simp [repeatShape_cons, Nat.mul_add, ih]

/-- Parallel repetition of a polynomial game shape, `M(n)` copies. -/
@[expose] noncomputable def repeatShapePoly (M : Polynomial ℕ)
    (G : List (GamePlayer × Polynomial ℕ)) : List (GamePlayer × Polynomial ℕ) :=
  G.map fun x => (x.1, M * x.2)

theorem evalShape_repeatShapePoly (M : Polynomial ℕ) (G : List (GamePlayer × Polynomial ℕ))
    (n : ℕ) : evalShape (repeatShapePoly M G) n = repeatShape (M.eval n) (evalShape G n) := by
  simp [evalShape, repeatShapePoly, repeatShape]

theorem map_fst_repeatShapePoly (M : Polynomial ℕ) (G : List (GamePlayer × Polynomial ℕ)) :
    (repeatShapePoly M G).map Prod.fst = G.map Prod.fst := by
  simp [repeatShapePoly]

/-- Extract the transcript of copy `i` from a transcript of the `m`-fold parallel repetition. -/
@[expose] def copyTranscript (m i : ℕ) : GameShape → List Bool → List Bool
  | [], _ => []
  | (_, n) :: g, w => BitString.listRow n i w ++ copyTranscript m i g (w.drop (m * n))

/-- Copy `i` of a transcript starting with an `(m * n)`-bit move starts with block `i`. -/
theorem copyTranscript_ofFn_append {m n : ℕ} (i : Fin m) (p : GamePlayer) (g : GameShape)
    (r : Fin (m * n) → Bool) (t : List Bool) :
    copyTranscript m i ((p, n) :: g) (List.ofFn r ++ t) =
      List.ofFn (BitString.block r i) ++ copyTranscript m i g t := by
  rw [copyTranscript, List.drop_left' List.length_ofFn, BitString.listRow_eq_ofFn,
    BitString.ofList_ofFn_append]

/-- Split a bit list of length `k + L` into a `k`-bit prefix represented as `List.ofFn r` and a
suffix of length `L`. -/
theorem exists_eq_ofFn_append {k L : ℕ} {u : List Bool} (hu : u.length = k + L) :
    ∃ (r : BitString k) (v : List Bool), u = List.ofFn r ++ v ∧ v.length = L :=
  ⟨BitString.ofList k u, u.drop k, by
    rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by omega),
      List.take_append_drop], by simp [hu]⟩

/-- Copy `i` of a transcript of `repeatShape m (pre ++ [(p, n)])` is copy `i` of `pre` followed by
block `i` of the last move. -/
theorem copyTranscript_append_ofFn (m : ℕ) {pre : GameShape} {u : List Bool}
    (hu : u.length = transcriptLength (repeatShape m pre)) (p : GamePlayer) (n : ℕ)
    (i : Fin m) (r : BitString (m * n)) :
    copyTranscript m i (pre ++ [(p, n)]) (u ++ List.ofFn r) =
      copyTranscript m i pre u ++ List.ofFn (BitString.block r i) :=
  match pre with
  | [] => List.eq_nil_of_length_eq_zero hu ▸ by
      simpa [copyTranscript] using copyTranscript_ofFn_append i p [] r []
  | (_, _) :: pre =>
    let ⟨_, _, hu', hv⟩ := exists_eq_ofFn_append hu
    hu' ▸ by simp only [List.cons_append, List.append_assoc, copyTranscript_ofFn_append,
      copyTranscript_append_ofFn m hv p n i r]

/-- Merge consecutive prover moves into single moves with summed bit lengths. -/
@[expose] def mergeProver : GameShape → GameShape
  | [] => []
  | (.verifier, n) :: g => (.verifier, n) :: mergeProver g
  | (.prover, n) :: g =>
    match mergeProver g with
    | (.prover, n') :: g' => (.prover, n + n') :: g'
    | g' => (.prover, n) :: g'

/-- Remove uniform per-move right-padding of width `P` from a transcript of `g.map (·.1, P)`,
retaining the first `k` bits of each move of original length `k`. -/
@[expose] def stripPad (P : ℕ) : GameShape → List Bool → List Bool
  | [], _ => []
  | (_, k) :: g, w => w.take k ++ stripPad P g (w.drop P)

theorem stripPad_append (P : ℕ) (pre suf : GameShape) (hpre : ∀ x ∈ pre, x.2 ≤ P)
    (u v : List Bool) (hu : u.length = pre.length * P) :
    stripPad P (pre ++ suf) (u ++ v) = stripPad P pre u ++ stripPad P suf v := by
  induction pre generalizing u with
  | nil => exact List.eq_nil_of_length_eq_zero (l := u) (by simpa using hu) ▸ rfl
  | cons x pre ih =>
    have hP : P ≤ u.length := by simp only [List.length_cons, Nat.succ_mul] at hu; omega
    simp only [List.cons_append, stripPad,
      List.take_append_of_le_length ((hpre x List.mem_cons_self).trans hP),
      List.drop_append_of_le_length hP, List.append_assoc,
      ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) (u.drop P)
        (by simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hu ⊢; omega)]

/-- Whether every verifier move of a transcript padded to uniform block width `P` has `false` in
its `P - k` trailing padding bits. -/
@[expose] def isPadded (P : ℕ) : GameShape → List Bool → Bool
  | [], _ => true
  | (.verifier, k) :: g, w =>
      decide ((w.take P).drop k = List.replicate (P - k) false) && isPadded P g (w.drop P)
  | (.prover, _) :: g, w => isPadded P g (w.drop P)

/-! ### Generic extensive-form evaluators -/

/-- Extensive-form evaluation of a game shape `g` on a transcript payoff `f`, combining verifier
moves with `onVerifier` and prover moves with `onProver`. -/
@[expose] def eval {R : Type*}
    (onVerifier : ∀ n, ((Fin n → Bool) → R) → R)
    (onProver : ∀ n, ((Fin n → Bool) → R) → R) :
    GameShape → (List Bool → R) → R
  | [], f => f []
  | (.verifier, n) :: g, f =>
      onVerifier n fun r => eval onVerifier onProver g fun t => f (List.ofFn r ++ t)
  | (.prover, n) :: g, f =>
      onProver n fun y => eval onVerifier onProver g fun t => f (List.ofFn y ++ t)

theorem eval_append {R : Type*} (onV onP : ∀ n, ((Fin n → Bool) → R) → R)
    (g h : GameShape) (f : List Bool → R) :
    eval onV onP (g ++ h) f = eval onV onP g fun s => eval onV onP h fun t => f (s ++ t) :=
  match g with
  | [] => rfl
  | (.verifier, _) :: g | (.prover, _) :: g => by
    simp only [List.cons_append, eval, eval_append onV onP g h, List.append_assoc]

theorem eval_mono_of_length {R : Type*} [Preorder R]
    {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hV : ∀ n, Monotone (onV n)) (hP : ∀ n, Monotone (onP n))
    (g : GameShape) {f f' : List Bool → R}
    (h : ∀ t : List Bool, t.length = transcriptLength g → f t ≤ f' t) :
    eval onV onP g f ≤ eval onV onP g f' :=
  match g with
  | [] => h [] rfl
  | (.verifier, n) :: g => hV n fun r =>
      eval_mono_of_length hV hP g fun t ht => h _ (by simp [transcriptLength, ht])
  | (.prover, n) :: g => hP n fun r =>
      eval_mono_of_length hV hP g fun t ht => h _ (by simp [transcriptLength, ht])

theorem eval_congr_of_length {R : Type*} (onV onP : ∀ n, ((Fin n → Bool) → R) → R)
    (g : GameShape) {f f' : List Bool → R}
    (h : ∀ t : List Bool, t.length = transcriptLength g → f t = f' t) :
    eval onV onP g f = eval onV onP g f' :=
  match g with
  | [] => h [] rfl
  | (.verifier, n) :: g => congrArg (onV n) (funext fun r =>
      eval_congr_of_length onV onP g fun t ht => h _ (by simp [transcriptLength, ht]))
  | (.prover, n) :: g => congrArg (onP n) (funext fun r =>
      eval_congr_of_length onV onP g fun t ht => h _ (by simp [transcriptLength, ht]))

/-- Equivariance of `eval` under a map commuting with both move combinators. -/
theorem eval_map {R S : Type*} (φ : R → S)
    {onV₁ onP₁ : ∀ n, ((Fin n → Bool) → R) → R}
    {onV₂ onP₂ : ∀ n, ((Fin n → Bool) → S) → S}
    (hV : ∀ n ψ, φ (onV₁ n ψ) = onV₂ n fun r => φ (ψ r))
    (hP : ∀ n ψ, φ (onP₁ n ψ) = onP₂ n fun y => φ (ψ y))
    (g : GameShape) (f : List Bool → R) :
    φ (eval onV₁ onP₁ g f) = eval onV₂ onP₂ g fun t => φ (f t) :=
  match g with
  | [] => rfl
  | (.verifier, _) :: g | (.prover, _) :: g => by simp only [eval, hV, hP, eval_map φ hV hP g]

theorem eval_insert_zero {R : Type*} {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hV : ∀ c : R, onV 0 (fun _ => c) = c) (hP : ∀ c : R, onP 0 (fun _ => c) = c)
    (σ τ : GameShape) (p : GamePlayer) (f : List Bool → R) :
    eval onV onP (σ ++ (p, 0) :: τ) f = eval onV onP (σ ++ τ) f := by
  rw [eval_append, eval_append]
  congr 1 with s : 1
  cases p <;> simp only [eval, List.ofFn_zero, List.nil_append, hV, hP]

theorem eval_merge_verifier {R : Type*} {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hV : ∀ n₁ n₂ (ψ : (Fin (n₁ + n₂) → Bool) → R),
      onV n₁ (fun r₁ => onV n₂ fun r₂ => ψ (Fin.append r₁ r₂)) = onV (n₁ + n₂) ψ)
    (σ τ : GameShape) (n₁ n₂ : ℕ) (f : List Bool → R) :
    eval onV onP (σ ++ (.verifier, n₁) :: (.verifier, n₂) :: τ) f =
      eval onV onP (σ ++ (.verifier, n₁ + n₂) :: τ) f := by
  rw [eval_append, eval_append]
  congr 1 with s : 1
  simpa only [eval, List.ofFn_fin_append, List.append_assoc] using
    hV n₁ n₂ fun r => eval onV onP τ fun t => f (s ++ (List.ofFn r ++ t))

theorem eval_merge_prover {R : Type*} {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hP : ∀ n₁ n₂ (ψ : (Fin (n₁ + n₂) → Bool) → R),
      onP n₁ (fun y₁ => onP n₂ fun y₂ => ψ (Fin.append y₁ y₂)) = onP (n₁ + n₂) ψ)
    (σ τ : GameShape) (n₁ n₂ : ℕ) (f : List Bool → R) :
    eval onV onP (σ ++ (.prover, n₁) :: (.prover, n₂) :: τ) f =
      eval onV onP (σ ++ (.prover, n₁ + n₂) :: τ) f := by
  rw [eval_append, eval_append]
  congr 1 with s : 1
  simpa only [eval, List.ofFn_fin_append, List.append_assoc] using
    hP n₁ n₂ fun y => eval onV onP τ fun t => f (s ++ (List.ofFn y ++ t))

theorem eval_mergeProver {R : Type*} {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hP : ∀ n₁ n₂ (ψ : (Fin (n₁ + n₂) → Bool) → R),
      onP n₁ (fun y₁ => onP n₂ fun y₂ => ψ (Fin.append y₁ y₂)) = onP (n₁ + n₂) ψ)
    (g : GameShape) (f : List Bool → R) :
    eval onV onP (mergeProver g) f = eval onV onP g f := by
  fun_induction mergeProver g generalizing f with
  | case3 n g n' g' hmerged ih =>
    refine (eval_merge_prover hP [] g' n n' f).symm.trans ?_
    simp only [List.nil_append, ← hmerged, eval, ih]
  | _ => simp only [eval, *]

private def splitPadEquiv {k P : ℕ} (hk : k ≤ P) :
    (Fin k → Bool) × (Fin (P - k) → Bool) ≃ (Fin P → Bool) :=
  (Fin.appendEquiv k (P - k)).trans
    ((finCongr (Nat.add_sub_of_le hk)).arrowCongr (Equiv.refl Bool))

private theorem ofFn_splitPadEquiv {k P : ℕ} (hk : k ≤ P)
    (r₁ : Fin k → Bool) (r₂ : Fin (P - k) → Bool) :
    List.ofFn (splitPadEquiv hk (r₁, r₂)) = List.ofFn r₁ ++ List.ofFn r₂ := by
  rw [← List.ofFn_fin_append]
  exact List.ext_getElem (by simp only [List.length_ofFn]; omega) fun _ _ _ => by
    simp only [List.getElem_ofFn]
    rfl

private theorem stripPad_cons_splitPad {k P : ℕ} (hk : k ≤ P) (p : GamePlayer) (g : GameShape)
    (q : (Fin k → Bool) × (Fin (P - k) → Bool)) (t : List Bool) :
    stripPad P ((p, k) :: g) (List.ofFn (splitPadEquiv hk q) ++ t) =
      List.ofFn q.1 ++ stripPad P g t := by
  rw [stripPad, List.drop_left' List.length_ofFn, ofFn_splitPadEquiv, List.append_assoc,
    List.take_left' List.length_ofFn]

/-- **Generic parallel repetition is multiplicative.** -/
theorem eval_repeatShape_prod {R : Type*} [CommMonoid R] (P : R → Prop)
    {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hVP : ∀ n ψ, (∀ r, P (ψ r)) → P (onV n ψ))
    (hPP : ∀ n ψ, (∀ y, P (ψ y)) → P (onP n ψ))
    (hV : ∀ m n (ψ : Fin m → (Fin n → Bool) → R), (∀ i r, P (ψ i r)) →
      onV (m * n) (fun r => ∏ i, ψ i (BitString.block r i)) = ∏ i, onV n (ψ i))
    (hP : ∀ m n (ψ : Fin m → (Fin n → Bool) → R), (∀ i y, P (ψ i y)) →
      onP (m * n) (fun y => ∏ i, ψ i (BitString.block y i)) = ∏ i, onP n (ψ i))
    (m : ℕ) (g : GameShape) (f : Fin m → List Bool → R) (hf : ∀ i t, P (f i t)) :
    eval onV onP (repeatShape m g) (fun w => ∏ i, f i (copyTranscript m i g w)) =
      ∏ i, eval onV onP g (f i) := by
  suffices h : (∀ i, P (eval onV onP g (f i))) ∧
      eval onV onP (repeatShape m g) (fun w => ∏ i, f i (copyTranscript m i g w)) =
        ∏ i, eval onV onP g (f i) from h.2
  induction g generalizing f with
  | nil => exact ⟨fun i => hf i [], rfl⟩
  | cons x g ih =>
    have ih_p (i) (r : Fin x.2 → Bool) :=
      (ih (fun j t => f j (List.ofFn r ++ t)) (fun j _ => hf j _)).1 i
    have ih_eq (r : Fin (m * x.2) → Bool) :=
      (ih (fun i t => f i (List.ofFn (BitString.block r i) ++ t)) (fun i _ => hf i _)).2
    rcases x with ⟨_ | _, n⟩
    · exact ⟨fun i => hVP n _ (ih_p i), by
        simpa only [repeatShape_cons, eval, copyTranscript_ofFn_append, ih_eq] using hV m n _ ih_p⟩
    · exact ⟨fun i => hPP n _ (ih_p i), by
        simpa only [repeatShape_cons, eval, copyTranscript_ofFn_append, ih_eq] using hP m n _ ih_p⟩

/-- Extensive-form evaluation of `g` against a fixed deterministic prover strategy `P`, which sees
the move index `j` and the transcript prefix `p` so far. -/
@[expose] def evalWithProver {R : Type*}
    (onVerifier : ∀ n, ((Fin n → Bool) → R) → R)
    (P : ℕ → List Bool → List Bool) :
    GameShape → ℕ → List Bool → (List Bool → R) → R
  | [], _, _, f => f []
  | (.verifier, n) :: g, j, p, f =>
      onVerifier n fun r =>
        evalWithProver onVerifier P g (j + 1) (p ++ List.ofFn r) fun t => f (List.ofFn r ++ t)
  | (.prover, n) :: g, j, p, f =>
      let y := List.ofFn (BitString.ofList n (P j p))
      evalWithProver onVerifier P g (j + 1) (p ++ y) fun t => f (y ++ t)

private theorem evalWithProver_congr {R : Type*} (onV : ∀ n, ((Fin n → Bool) → R) → R)
    {P P' : ℕ → List Bool → List Bool} (g : GameShape) (j : ℕ) (p : List Bool)
    (f : List Bool → R) (h : ∀ i q, j ≤ i → p.IsPrefix q → P i q = P' i q) :
    evalWithProver onV P g j p f = evalWithProver onV P' g j p f :=
  match g with
  | [] => rfl
  | (.verifier, n) :: g => congrArg (onV n) (funext fun r => evalWithProver_congr onV g (j + 1)
      (p ++ List.ofFn r) _ fun i q _ hq => h i q (by omega) ((List.prefix_append _ _).trans hq))
  | (.prover, _) :: g => by
    simpa only [evalWithProver, h j p le_rfl List.prefix_rfl] using evalWithProver_congr onV g
      (j + 1) _ _ fun i q _ hq => h i q (by omega) ((List.prefix_append _ _).trans hq)

/-- **Deterministic prover upper bound**: every deterministic prover strategy achieves at most the
game value. -/
theorem evalWithProver_le {R : Type*} [Preorder R]
    {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hV : ∀ n, Monotone (onV n)) (hP : ∀ n ψ y, ψ y ≤ onP n ψ)
    (P : ℕ → List Bool → List Bool) (g : GameShape) (j : ℕ) (p : List Bool)
    (f : List Bool → R) :
    evalWithProver onV P g j p f ≤ eval onV onP g f :=
  match g with
  | [] => le_rfl
  | (.verifier, n) :: g => hV n fun r => evalWithProver_le hV hP P g (j + 1) (p ++ List.ofFn r) _
  | (.prover, n) :: g => (evalWithProver_le hV hP P g (j + 1) _ _).trans
      (hP n (fun y => eval onV onP g fun t => f (List.ofFn y ++ t)) (BitString.ofList n (P j p)))

/-- **Optimal deterministic prover attainment**: whenever each prover move combinator is attained
by some message, a single deterministic prover strategy attains the full game value. -/
theorem exists_evalWithProver_eq {R : Type*}
    {onV onP : ∀ n, ((Fin n → Bool) → R) → R}
    (hP : ∀ n ψ, ∃ y, onP n ψ = ψ y)
    (g : GameShape) (j : ℕ) (p : List Bool) (f : List Bool → R) :
    ∃ P : ℕ → List Bool → List Bool, evalWithProver onV P g j p f = eval onV onP g f :=
  match g with
  | [] => ⟨fun _ _ => [], rfl⟩
  | (.verifier, n) :: g => by
    choose P hP' using fun r : Fin n → Bool =>
      exists_evalWithProver_eq hP g (j + 1) (p ++ List.ofFn r) fun t => f (List.ofFn r ++ t)
    exact ⟨fun i q => P (BitString.ofList n (q.drop p.length)) i q,
      congrArg (onV n) (funext fun r => (evalWithProver_congr onV g (j + 1) (p ++ List.ofFn r) _
        (P' := P r) fun _ _ _ ⟨_, hq⟩ => by
          simp only [← hq, List.append_assoc, List.drop_left,
            BitString.ofList_ofFn_append]).trans (hP' r))⟩
  | (.prover, n) :: g => by
    obtain ⟨y, hy⟩ := hP n fun y : Fin n → Bool => eval onV onP g fun t => f (List.ofFn y ++ t)
    obtain ⟨P, hP'⟩ := exists_evalWithProver_eq hP g (j + 1) (p ++ List.ofFn y) fun t =>
      f (List.ofFn y ++ t)
    exact ⟨fun i q => if i = j then List.ofFn y else P i q, by
      simpa only [evalWithProver, eval, ↓reduceIte, BitString.ofList_ofFn] using
        (evalWithProver_congr onV g (j + 1) (p ++ List.ofFn y) _ (P' := P)
          fun i _ hi _ => ite_eq_right fun h => by omega).trans (hP'.trans hy.symm)⟩

/-! ### Natural-number (`evalNat`) and normalized rational (`evalRat`) evaluators -/

/-- Natural-number extensive-form evaluation of `g`: sums over verifier moves and takes `Finset.sup`
over prover moves. -/
@[expose] def evalNat (g : GameShape) (f : List Bool → ℕ) : ℕ :=
  eval (fun _ ψ => ∑ r, ψ r) (fun _ ψ => univ.sup ψ) g f

/-- Natural-number evaluation of `g` against a fixed deterministic prover strategy `P`. -/
@[expose] def evalNatWithProver (P : ℕ → List Bool → List Bool) (g : GameShape) (j : ℕ)
    (p : List Bool) (f : List Bool → ℕ) : ℕ :=
  evalWithProver (fun _ ψ => ∑ r, ψ r) P g j p f

/-- Normalized rational extensive-form value of `g`: averages over verifier moves and takes the
maximum (`b = true`) or minimum (`b = false`) over prover moves. -/
@[expose] def evalRat (b : Bool) (g : GameShape) (f : List Bool → ℚ) : ℚ :=
  eval (fun n ψ => (∑ r : Fin n → Bool, ψ r) / 2 ^ n)
    (fun _ ψ => if b then univ.sup' univ_nonempty ψ else univ.inf' univ_nonempty ψ) g f

@[simp] theorem evalNat_nil (f : List Bool → ℕ) : evalNat [] f = f [] := rfl

theorem evalNat_verifier (n : ℕ) (g : GameShape) (f : List Bool → ℕ) :
    evalNat ((.verifier, n) :: g) f = ∑ r : Fin n → Bool, evalNat g fun t => f (List.ofFn r ++ t) :=
  rfl

theorem evalNat_prover (n : ℕ) (g : GameShape) (f : List Bool → ℕ) :
    evalNat ((.prover, n) :: g) f =
      univ.sup fun y : Fin n → Bool => evalNat g fun t => f (List.ofFn y ++ t) :=
  rfl

@[simp] theorem evalRat_nil (b : Bool) (f : List Bool → ℚ) : evalRat b [] f = f [] := rfl

theorem evalRat_verifier (b : Bool) (n : ℕ) (g : GameShape) (f : List Bool → ℚ) :
    evalRat b ((.verifier, n) :: g) f =
      (∑ r : Fin n → Bool, evalRat b g fun t => f (List.ofFn r ++ t)) / 2 ^ n := rfl

theorem evalRat_prover_true (n : ℕ) (g : GameShape) (f : List Bool → ℚ) :
    evalRat true ((.prover, n) :: g) f =
      univ.sup' univ_nonempty fun y : Fin n → Bool =>
        evalRat true g fun t => f (List.ofFn y ++ t) :=
  rfl

theorem evalRat_prover_false (n : ℕ) (g : GameShape) (f : List Bool → ℚ) :
    evalRat false ((.prover, n) :: g) f =
      univ.inf' univ_nonempty fun y : Fin n → Bool =>
        evalRat false g fun t => f (List.ofFn y ++ t) :=
  rfl

theorem evalNat_append (g h : GameShape) (f : List Bool → ℕ) :
    evalNat (g ++ h) f = evalNat g fun s => evalNat h fun t => f (s ++ t) :=
  eval_append _ _ g h f

theorem evalNat_congr_of_length (g : GameShape) {f f' : List Bool → ℕ}
    (h : ∀ t : List Bool, t.length = transcriptLength g → f t = f' t) :
    evalNat g f = evalNat g f' :=
  eval_congr_of_length _ _ g h

theorem evalNat_zero (g : GameShape) : evalNat g (fun _ => 0) = 0 := by
  induction g with
  | nil => rfl
  | cons x g ih => rcases x with ⟨_ | _, _⟩ <;> simp [evalNat_verifier, evalNat_prover, ih]

theorem evalNat_mul (g : GameShape) (k : ℕ) (f : List Bool → ℕ) :
    evalNat g (fun t => k * f t) = k * evalNat g f :=
  (eval_map (k * ·) (fun _ _ => mul_sum ..) (fun _ _ => Finset.apply_sup_eq_sup_comp (k * ·)
    (fun x y => (Nat.mul_max_mul_left k x y).symm) (by simp)) g f).symm

theorem evalNatWithProver_le (P : ℕ → List Bool → List Bool) (g : GameShape) (j : ℕ)
    (p : List Bool) (f : List Bool → ℕ) :
    evalNatWithProver P g j p f ≤ evalNat g f :=
  evalWithProver_le (onV := fun _ ψ => ∑ r, ψ r) (fun _ _ _ hle => sum_le_sum fun r _ => hle r)
    (fun _ ψ y => Finset.le_sup (f := ψ) (mem_univ y)) P g j p f

theorem exists_evalNatWithProver_eq (g : GameShape) (j : ℕ) (p : List Bool) (f : List Bool → ℕ) :
    ∃ P : ℕ → List Bool → List Bool, evalNatWithProver P g j p f = evalNat g f :=
  exists_evalWithProver_eq
    (fun _ ψ => let ⟨y, _, hy⟩ := exists_mem_eq_sup univ univ_nonempty ψ; ⟨y, hy⟩) g j p f

theorem evalRat_append (b : Bool) (g h : GameShape) (f : List Bool → ℚ) :
    evalRat b (g ++ h) f = evalRat b g fun s => evalRat b h fun t => f (s ++ t) :=
  eval_append _ _ g h f

/-- Duality between prover maximization (`b = true`) and minimization (`b = false`). -/
theorem evalRat_one_sub (b : Bool) (g : GameShape) (f : List Bool → ℚ) :
    evalRat b g (fun t => 1 - f t) = 1 - evalRat (!b) g f := by
  suffices h : ∀ f, evalRat true g (fun t => 1 - f t) = 1 - evalRat false g f by
    cases b
    · exact (sub_sub_cancel 1 _).symm.trans (congrArg (1 - ·)
        (by simpa only [Bool.not_false, sub_sub_cancel] using (h fun t => 1 - f t).symm))
    · exact h f
  intro f
  exact (eval_map (fun x : ℚ => 1 - x)
    (fun n ψ => by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, sub_div, Nat.cast_pow, Nat.cast_ofNat, mul_one,
        div_self (by positivity : (2 : ℚ) ^ n ≠ 0)])
    (fun _ ψ => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty ψ
      exact le_antisymm (hi ▸ le_sup' (fun y => 1 - ψ y) (mem_univ i))
        (sup'_le _ _ fun y _ => sub_le_sub_left (inf'_le ψ (mem_univ y)) 1)) g f).symm

private theorem evalRat_eq_of_true {g₁ g₂ : GameShape} {f₁ f₂ : List Bool → ℚ} (b : Bool)
    (h : ∀ φ : ℚ → ℚ, evalRat true g₁ (φ ∘ f₁) = evalRat true g₂ (φ ∘ f₂)) :
    evalRat b g₁ f₁ = evalRat b g₂ f₂ :=
  match b with
  | false => sub_right_inj.1
      (by simpa only [Function.comp_def, evalRat_one_sub, Bool.not_true] using h (1 - ·))
  | true => h id

theorem evalRat_mono_of_length (b : Bool) (g : GameShape) {f f' : List Bool → ℚ}
    (h : ∀ t : List Bool, t.length = transcriptLength g → f t ≤ f' t) :
    evalRat b g f ≤ evalRat b g f' := by
  unfold evalRat
  refine eval_mono_of_length ?_ ?_ g h
  · exact fun _ _ _ hle => div_le_div_of_nonneg_right (sum_le_sum fun r _ => hle r) (by positivity)
  · intro _ _ _ hle
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_inf' _ _ fun y _ => (inf'_le _ (mem_univ y)).trans (hle y)
    · exact sup'_le _ _ fun y _ => (hle y).trans (le_sup' _ (mem_univ y))

theorem evalRat_mono (b : Bool) (g : GameShape) {f f' : List Bool → ℚ} (h : ∀ t, f t ≤ f' t) :
    evalRat b g f ≤ evalRat b g f' :=
  evalRat_mono_of_length b g fun t _ => h t

/-- Rational game values commute with nonnegative affine maps. -/
theorem evalRat_affine (b : Bool) (g : GameShape) (f : List Bool → ℚ) {c : ℚ} (hc : 0 ≤ c)
    (d : ℚ) : evalRat b g (fun t => c * f t + d) = c * evalRat b g f + d := by
  have hm : Monotone fun x : ℚ => c * x + d := fun _ _ h =>
    add_le_add (mul_le_mul_of_nonneg_left h hc) le_rfl
  exact (eval_map (fun x : ℚ => c * x + d)
    (fun n ψ => by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc,
        Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)])
    (fun _ _ => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Finset.apply_inf'_eq_inf'_comp univ_nonempty (fun x : ℚ => c * x + d)
          fun _ _ => hm.map_min
      · exact Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun x : ℚ => c * x + d)
          fun _ _ => hm.map_max)
    g f).symm

theorem evalRat_const (b : Bool) (g : GameShape) (d : ℚ) : evalRat b g (fun _ => d) = d := by
  simpa using evalRat_affine b g (fun _ => 0) le_rfl d

theorem evalRat_const_add (b : Bool) (g : GameShape) (f : List Bool → ℚ) (d : ℚ) :
    evalRat b g (fun t => d + f t) = d + evalRat b g f := by
  simpa only [one_mul, add_comm] using evalRat_affine b g f zero_le_one d

theorem evalRat_nonneg (b : Bool) (g : GameShape) {f : List Bool → ℚ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ evalRat b g f :=
  (evalRat_const b g 0).symm.le.trans (evalRat_mono b g hf)

theorem evalRat_le_one (b : Bool) (g : GameShape) {f : List Bool → ℚ} (hf : ∀ t, f t ≤ 1) :
    evalRat b g f ≤ 1 :=
  (evalRat_mono b g hf).trans (evalRat_const b g 1).le

theorem evalRat_merge_verifier (b : Bool) (σ τ : GameShape) (n₁ n₂ : ℕ) (f : List Bool → ℚ) :
    evalRat b (σ ++ (.verifier, n₁) :: (.verifier, n₂) :: τ) f =
      evalRat b (σ ++ (.verifier, n₁ + n₂) :: τ) f :=
  eval_merge_verifier (fun n₁ n₂ ψ => by
    simp only [div_eq_mul_inv, ← sum_mul, mul_assoc, ← mul_inv, mul_comm (2 ^ n₂ : ℚ), ← pow_add,
      ← Fintype.sum_prod_type']
    exact congrArg (· * _) (Fintype.sum_equiv (Fin.appendEquiv n₁ n₂) _ _ fun _ => rfl)) σ τ n₁ n₂ f

theorem evalRat_merge_prover (b : Bool) (σ τ : GameShape) (n₁ n₂ : ℕ) (f : List Bool → ℚ) :
    evalRat b (σ ++ (.prover, n₁) :: (.prover, n₂) :: τ) f =
      evalRat b (σ ++ (.prover, n₁ + n₂) :: τ) f :=
  evalRat_eq_of_true b fun φ => eval_merge_prover (fun n₁ n₂ ψ => by
    simp only [↓reduceIte]
    refine le_antisymm
      (sup'_le _ _ fun y₁ _ => sup'_le _ _ fun y₂ _ => le_sup' ψ (mem_univ (Fin.append y₁ y₂)))
      (sup'_le _ _ fun y _ => ?_)
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendEquiv n₁ n₂).surjective y
    exact (le_sup' (fun y₂ => ψ (Fin.append y₁ y₂)) (mem_univ y₂)).trans
      (le_sup' (fun y₁ => univ.sup' univ_nonempty fun y₂ => ψ (Fin.append y₁ y₂)) (mem_univ y₁)))
    σ τ n₁ n₂ (φ ∘ f)

theorem evalRat_mergeProver (b : Bool) (g : GameShape) (f : List Bool → ℚ) :
    evalRat b (mergeProver g) f = evalRat b g f := by
  fun_induction mergeProver g generalizing f with
  | case1 => rfl
  | case3 n g n' g' hmerged ih =>
    refine (evalRat_merge_prover b [] g' n n' f).symm.trans ?_
    simp only [List.nil_append, ← hmerged, evalRat, eval] at ih ⊢
    simp only [ih]
  | _ =>
    simp only [evalRat] at *
    simp only [eval, *]

theorem evalRat_insert_zero (b : Bool) (σ τ : GameShape) (p : GamePlayer) (f : List Bool → ℚ) :
    evalRat b (σ ++ (p, 0) :: τ) f = evalRat b (σ ++ τ) f :=
  eval_insert_zero (fun _ => by simp)
    (fun _ => by cases b <;> simp [inf'_const, sup'_const]) σ τ p f

private theorem sup'_splitPadEquiv {R : Type*} [SemilatticeSup R] {k P : ℕ} (hk : k ≤ P)
    {F : (Fin P → Bool) → R} {G : (Fin k → Bool) → R}
    (h : ∀ q, F (splitPadEquiv hk q) = G q.1) :
    univ.sup' univ_nonempty F = univ.sup' univ_nonempty G :=
  le_antisymm
    (sup'_le _ _ fun y _ => let ⟨q, hq⟩ := (splitPadEquiv hk).surjective y
      hq ▸ (h q).le.trans (le_sup' G (mem_univ q.1)))
    (sup'_le _ _ fun r₁ _ => (h (r₁, fun _ => false)).symm.le.trans
      (le_sup' F (mem_univ (splitPadEquiv hk (r₁, fun _ => false)))))

theorem evalRat_stripPad (b : Bool) (P : ℕ) (g : GameShape) (hg : ∀ x ∈ g, x.2 ≤ P)
    (f : List Bool → ℚ) :
    evalRat b (g.map fun x => (x.1, P)) (fun w => f (stripPad P g w)) = evalRat b g f := by
  suffices ∀ f, evalRat true (g.map fun x => (x.1, P)) (fun w => f (stripPad P g w)) =
      evalRat true g f from evalRat_eq_of_true b fun φ => this (φ ∘ f)
  intro f
  induction g generalizing f with
  | nil => rfl
  | cons x g ih =>
    obtain ⟨p, k⟩ := x
    have hk : k ≤ P := hg (p, k) List.mem_cons_self
    have hrec (q : (Fin k → Bool) × (Fin (P - k) → Bool)) :
        evalRat true (g.map fun x => (x.1, P)) (fun t => f (stripPad P ((p, k) :: g)
          (List.ofFn (splitPadEquiv hk q) ++ t))) =
          evalRat true g fun t => f (List.ofFn q.1 ++ t) := by
      simpa only [stripPad_cons_splitPad] using
        ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) fun t => f (List.ofFn q.1 ++ t)
    cases p
    · simp only [List.map_cons, evalRat_verifier]
      rw [← Fintype.sum_equiv (splitPadEquiv hk) _ _ fun _ => rfl, Fintype.sum_prod_type]
      simp only [hrec, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℚ) ^ P = 2 ^ (P - k) * 2 ^ k by rw [← pow_add, Nat.sub_add_cancel hk],
        mul_div_mul_left _ _ (by positivity)]
    · exact sup'_splitPadEquiv hk hrec

/-- **Parallel repetition of rational game values is multiplicative.** -/
theorem evalRat_repeatShape_prod (b : Bool) (m : ℕ) (g : GameShape)
    (f : Fin m → List Bool → ℚ) (hf : ∀ i t, 0 ≤ f i t) :
    evalRat b (repeatShape m g) (fun w => ∏ i, f i (copyTranscript m i g w)) =
      ∏ i, evalRat b g (f i) := by
  refine eval_repeatShape_prod (0 ≤ ·)
    (fun _ _ h => div_nonneg (sum_nonneg fun r _ => h r) (by positivity))
    (fun _ _ h => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact le_inf' _ _ fun y _ => h y
      · exact (h fun _ => false).trans (le_sup' _ (mem_univ _)))
    (fun m n ψ _ => by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n m,
        Fintype.prod_sum]
      exact congrArg (· / _) (Fintype.sum_equiv BitString.blocksEquiv _ _ fun _ => rfl))
    (fun m n ψ hψ => by
      have hbk (z : Fin m → Fin n → Bool) (i : Fin m) :
          BitString.block (BitString.blocksEquiv.symm z) i = z i :=
        congrFun (BitString.blocksEquiv.apply_symm_apply z) i
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · choose z hz using fun i => exists_mem_eq_inf' univ_nonempty (ψ i)
        exact le_antisymm
          ((inf'_le _ (mem_univ (BitString.blocksEquiv.symm z))).trans_eq
            (prod_congr rfl fun i _ => by rw [hbk, (hz i).2]))
          (le_inf' _ _ fun y _ => prod_le_prod₀ (fun i _ => le_inf' _ _ fun x _ => hψ i x)
            fun i _ => inf'_le (ψ i) (mem_univ _))
      · choose z hz using fun i => exists_mem_eq_sup' univ_nonempty (ψ i)
        exact le_antisymm
          (sup'_le _ _ fun y _ => prod_le_prod₀ (fun i _ => hψ i _)
            fun i _ => le_sup' (ψ i) (mem_univ _))
          ((prod_congr rfl fun i _ => by rw [(hz i).2, hbk]).trans_le
            (le_sup' (fun y => ∏ i, ψ i (BitString.block y i))
              (mem_univ (BitString.blocksEquiv.symm z)))))
    m g f hf

/-- The natural-number count is `2 ^ verifierBits g` times the rational maximizing value. -/
theorem evalNat_eq_two_pow_mul_evalRat (g : GameShape) (f : List Bool → ℕ) :
    (evalNat g f : ℚ) = 2 ^ verifierBits g * evalRat true g fun t => (f t : ℚ) :=
  match g with
  | [] => by simp [evalNat, evalRat, eval]
  | (.verifier, n) :: g => by
    simp only [evalNat_verifier, verifierBits_verifier, evalRat_verifier, Nat.cast_sum,
      evalNat_eq_two_pow_mul_evalRat g, ← mul_sum, pow_add, mul_comm ((2 : ℚ) ^ n), mul_assoc,
      div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)]
  | (.prover, _) :: g => by
    rw [evalNat_prover, verifierBits_prover, evalRat_prover_true, ← sup'_eq_sup univ_nonempty,
      Finset.apply_sup'_eq_sup'_comp univ_nonempty (Nat.cast : ℕ → ℚ) Nat.cast_max,
      Finset.apply_sup'_eq_sup'_comp univ_nonempty _
        fun x y => mul_max_of_nonneg x y (by positivity)]
    exact sup'_congr univ_nonempty rfl fun y _ => evalNat_eq_two_pow_mul_evalRat g _

theorem evalNat_repeatShape_prod (m : ℕ) (g : GameShape) (f : Fin m → List Bool → ℕ) :
    evalNat (repeatShape m g) (fun w => ∏ i, f i (copyTranscript m i g w)) =
      ∏ i, evalNat g (f i) := by
  exact_mod_cast (by
    simp only [evalNat_eq_two_pow_mul_evalRat, verifierBits_repeatShape, Nat.cast_prod,
      evalRat_repeatShape_prod true m g (fun i t => (f i t : ℚ)) (fun _ _ => Nat.cast_nonneg _),
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm] :
    ((evalNat (repeatShape m g) (fun w => ∏ i, f i (copyTranscript m i g w)) : ℕ) : ℚ) =
      ((∏ i, evalNat g (f i) : ℕ) : ℚ))

/-- A count of a `0`/`1`-bounded payoff is at most `2 ^ verifierBits g`. -/
theorem evalNat_le_two_pow (g : GameShape) (f : List Bool → ℕ) (hf : ∀ t, f t ≤ 1) :
    evalNat g f ≤ 2 ^ verifierBits g := by
  exact_mod_cast (evalNat_eq_two_pow_mul_evalRat g f).trans_le
    (mul_le_of_le_one_right (by positivity) (evalRat_le_one _ _ fun t => by exact_mod_cast hf t))

/-- Unpadded `evalNat` equals padded `evalNat` restricted to zero-padded verifier moves. -/
theorem evalNat_stripPad_isPadded (P : ℕ) (g : GameShape) (hg : ∀ x ∈ g, x.2 ≤ P)
    (f : List Bool → ℕ) :
    evalNat (g.map fun x => (x.1, P))
        (fun w => if isPadded P g w then f (stripPad P g w) else 0) =
      evalNat g f := by
  induction g generalizing f with
  | nil => rfl
  | cons x g ih =>
    obtain ⟨p, k⟩ := x
    have hk : k ≤ P := hg (p, k) List.mem_cons_self
    have ih' (r₁ : Fin k → Bool) :=
      ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) fun t => f (List.ofFn r₁ ++ t)
    cases p
    · simp only [List.map_cons, evalNat_verifier]
      rw [← Fintype.sum_equiv (splitPadEquiv hk) _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine sum_congr rfl fun r₁ _ => ?_
      have hpad (r₂ : Fin (P - k) → Bool) (t : List Bool) :
          isPadded P ((.verifier, k) :: g) (List.ofFn (splitPadEquiv hk (r₁, r₂)) ++ t) =
            (decide (r₂ = fun _ => false) && isPadded P g t) := by
        rw [isPadded, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
          ofFn_splitPadEquiv, List.drop_left' List.length_ofFn, ← List.ofFn_const]
        simp only [List.ofFn_injective.eq_iff]
      rw [Finset.sum_eq_single_of_mem (fun _ => false) (mem_univ _) fun r₂ _ hr₂ => by
        simp [hpad, hr₂, evalNat_zero]]
      simpa only [hpad, decide_true, Bool.true_and, stripPad_cons_splitPad] using ih' r₁
    · simp only [List.map_cons, evalNat_prover, ← sup'_eq_sup univ_nonempty]
      exact sup'_splitPadEquiv hk fun q => by
        simpa only [isPadded, List.drop_left' List.length_ofFn,
          stripPad_cons_splitPad] using ih' q.1

/-! ### Polynomial-time certificates for game shape operations -/

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Total transcript length is at most the encoded length of a game shape. -/
theorem transcriptLength_le_length_encGameShape (g : GameShape) :
    transcriptLength g ≤ (encGameShape g).length := by
  induction g with
  | nil => simp [transcriptLength]
  | cons x g ih => enc_len [transcriptLength, List.map_cons, List.sum_cons, encGameShape] at ih ⊢

/-- Every polynomial-time dynamic game shape of constant pattern `π` admits a uniform polynomial
bound `P` on all move lengths, whose padded shape `π.map (·, P)` evaluates at `n` to
`(g n).map fun x => (x.1, P.eval n)`. -/
theorem exists_poly_uniform_bound {g : ℕ → GameShape} {π : List GamePlayer}
    (hg : ∀ n, (g n).map Prod.fst = π)
    (hgp : ComputableInPolyTime g encUnary encGameShape) :
    ∃ P : Polynomial ℕ,
      (∀ n, ∀ x ∈ g n, x.2 ≤ P.eval n) ∧
      (∀ n, evalShape (π.map (·, P)) n = (g n).map fun x => (x.1, P.eval n)) :=
  let ⟨c, d, hglen⟩ := hgp.polyBounded_length.exists_le
  ⟨Polynomial.C c * (Polynomial.X + 1) ^ d,
    fun n x hx => by
      simpa using ((le_transcriptLength_of_mem hx).trans
        (transcriptLength_le_length_encGameShape (g n))).trans (hglen n),
    fun n => by simp [← hg n, evalShape, Function.comp_def]⟩

/-- Evaluating a fixed polynomial shape `G` at unary `n` is polynomial-time. -/
theorem computableInPolyTime_evalShape (G : List (GamePlayer × Polynomial ℕ)) :
    ComputableInPolyTime (evalShape G) encUnary encGameShape :=
  match G with
  | [] => .const []
  | x :: G => (((const (encOut := encGamePlayer) x.1).prod (unary_eval x.2)).cons'
      (computableInPolyTime_evalShape G)).of_enc_eq fun _ => by simp [evalShape]

/-- `transcriptLength` on a polynomial-time shape is polynomial-time. -/
theorem computableInPolyTime_transcriptLength {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → GameShape} (hg : ComputableInPolyTime g encIn encGameShape) :
    ComputableInPolyTime (fun x => transcriptLength (g x)) encIn encUnary :=
  let hspec := foldl_spec (encA := encProd encGamePlayer encUnary) (step := fun s x => s + x.2)
    hg (.const 0) (by fun_prop) (fun _ pre s => s = transcriptLength pre) (fun _ => rfl)
    (fun _ _ _ _ _ hs => by simp [transcriptLength, hs]) hg.polyBounded_length
    (fun x _ _ hpre hs => by
      simpa only [hs, encUnary_apply, List.length_replicate] using
        (transcriptLength_le_of_prefix hpre).trans (transcriptLength_le_length_encGameShape (g x)))
  hspec.1.of_enc_eq fun x => congrArg encUnary (hspec.2 x).symm

/-- `verifierMoves` on a polynomial-time shape is polynomial-time. -/
theorem computableInPolyTime_verifierMoves {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → GameShape} (hg : ComputableInPolyTime g encIn encGameShape) :
    ComputableInPolyTime (fun x => verifierMoves (g x)) encIn encUnary :=
  countWithInput (mapWithInput hg (f := fun _ e => e.1) (by fun_prop)) (.const GamePlayer.verifier)

/-- `moveLength` on a polynomial-time shape is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_moveLength {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → GameShape} {j : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => moveLength (g x) (j x)) encIn encUnary :=
  (listGetDWithInput hg hj (.prover, 0)).snd'.of_enc_eq fun x => congrArg encUnary (by
    simp only [moveLength, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (g x)[j x]? <;> simp)

/-- `repeatShape` for a dynamic shape and repetition count is polynomial-time. -/
theorem computableInPolyTime_repeatShape {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {g : γ → GameShape}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGameShape) :
    ComputableInPolyTime (fun x => repeatShape (m x) (g x)) encIn encGameShape :=
  (mapWithInput hg (f := fun x (e : GamePlayer × ℕ) => (e.1, m x * e.2))
    (by fun_prop)).of_enc_eq fun _ => rfl

/-- Parameters `(copies, copyIdx)` for iterative `copyTranscript`. -/
private structure CopyParam where
  copies : ℕ
  copyIdx : ℕ
  deriving Repr, DecidableEq

private enc_structure encCopyParam : CopyParam where
  copies : encUnary, copyIdx : encUnary

/-- Accumulator `(rem, acc)` for iterative transcript slicing (`copyTranscript` / `stripPad`). -/
private structure SliceState where
  rem : List Bool
  acc : List Bool
  deriving Repr, DecidableEq

private enc_structure encSliceState : SliceState where
  rem : encBits, acc : encBits

/-- Shared polynomial-time fold over a `GameShape` that drops from `rem` and appends at most `val.2`
bits to `acc` at each move. -/
private theorem computableInPolyTime_sliceFold {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {g : γ → GameShape} {w : γ → List Bool}
    {step : π → SliceState → GamePlayer × ℕ → SliceState}
    (hpar : ComputableInPolyTime par encIn encP) (hg : ComputableInPolyTime g encIn encGameShape)
    (hw : ComputableInPolyTime w encIn encBits)
    (hstep : ComputableInPolyTime
      (fun q : (π × SliceState) × (GamePlayer × ℕ) => step q.1.1 q.1.2 q.2)
      (encProd (encProd encP encSliceState) (encProd encGamePlayer encUnary)) encSliceState)
    (hrem : ∀ p st val, (step p st val).rem.length ≤ st.rem.length)
    (hacc : ∀ p st val, (step p st val).acc.length ≤ st.acc.length + val.2) :
    ComputableInPolyTime (fun x => ((g x).foldl (step (par x)) ⟨w x, []⟩).acc) encIn encBits :=
  encSliceState_acc_polyTime (foldlWith_spec (encA := encProd encGamePlayer encUnary) (step := step)
    hpar hg (encSliceState_mk_polyTime hw (.const [])) hstep
    (fun x pre st => st.rem.length ≤ (w x).length ∧ st.acc.length ≤ transcriptLength pre)
    (fun _ => ⟨le_rfl, Nat.zero_le _⟩)
    (fun _ _ st val _ ⟨hr, ha⟩ => ⟨(hrem _ st val).trans hr,
      (hacc _ st val).trans (by
        simp only [transcriptLength, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at ha ⊢
        omega)⟩)
    (size := fun x => 2 * (encBits (w x)).length + (encGameShape (g x)).length + 1)
    (by growth_poly) (fun x _ st hpre ⟨hr, ha⟩ => by
      have := (transcriptLength_le_of_prefix hpre).trans
        (transcriptLength_le_length_encGameShape (g x))
      enc_len [encSliceState_apply])).1

private def copyStep (p : CopyParam) (st : SliceState) (x : GamePlayer × ℕ) : SliceState :=
  ⟨st.rem.drop (p.copies * x.2), st.acc ++ BitString.listRow x.2 p.copyIdx st.rem⟩

private theorem foldl_copyStep (m i : ℕ) : ∀ (g : GameShape) (w acc : List Bool),
    (g.foldl (copyStep ⟨m, i⟩) ⟨w, acc⟩).acc = acc ++ copyTranscript m i g w
  | [], _, _ => (List.append_nil _).symm
  | _ :: g, _, _ => by
      simp only [List.foldl_cons, copyStep, foldl_copyStep m i g, copyTranscript, List.append_assoc]

/-- **`copyTranscript` is polynomial-time** for dynamic shapes, copy counts, and indices. -/
theorem computableInPolyTime_copyTranscript {γ : Type} {encIn : γ ↪ List Bool}
    {m i : γ → ℕ} {g : γ → GameShape} {w : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGameShape) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => copyTranscript (m x) (i x) (g x) (w x)) encIn encBits :=
  (computableInPolyTime_sliceFold (encCopyParam_mk_polyTime hm hi) hg hw
    (step := copyStep) (by polytime [copyStep]) (fun _ _ _ => List.length_drop ▸ Nat.sub_le _ _)
    (fun _ _ _ => by simp [copyStep])).of_enc_eq fun _ => by
      simp only [foldl_copyStep, List.nil_append]

private def stripStep (P : ℕ) (st : SliceState) (x : GamePlayer × ℕ) : SliceState :=
  ⟨st.rem.drop P, st.acc ++ st.rem.take x.2⟩

private theorem foldl_stripStep (P : ℕ) : ∀ (g : GameShape) (w acc : List Bool),
    (g.foldl (stripStep P) ⟨w, acc⟩).acc = acc ++ stripPad P g w
  | [], _, _ => (List.append_nil _).symm
  | _ :: g, _, _ => by
      simp only [List.foldl_cons, stripStep, foldl_stripStep P g, stripPad, List.append_assoc]

/-- `stripPad` on a dynamic shape and uniform block width is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_stripPad {γ : Type} {encIn : γ ↪ List Bool}
    {P : γ → ℕ} {g : γ → GameShape} {w : γ → List Bool}
    (hP : ComputableInPolyTime P encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => stripPad (P x) (g x) (w x)) encIn encBits :=
  (computableInPolyTime_sliceFold hP hg hw (step := stripStep) (by polytime [stripStep])
    (fun _ _ _ => List.length_drop ▸ Nat.sub_le _ _)
    (fun _ _ _ => by simp only [stripStep, List.length_append, List.length_take]; omega)).of_enc_eq
    fun _ => by simp only [foldl_stripStep, List.nil_append]

private def mergeCons (acc : GameShape) (x : GamePlayer × ℕ) : GameShape :=
  if decide (x.1 = .prover) && !acc.isEmpty && decide ((acc.headD (.verifier, 0)).1 = .prover) then
    (.prover, x.2 + (acc.headD (.verifier, 0)).2) :: acc.tail
  else x :: acc

private theorem foldl_mergeCons_reverse : ∀ g : GameShape,
    g.reverse.foldl mergeCons [] = mergeProver g
  | [] => rfl
  | (.verifier, _) :: g => by
      simp [List.reverse_cons, foldl_mergeCons_reverse g, mergeCons, mergeProver]
  | (.prover, _) :: g => by
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_mergeCons_reverse g]
    rcases h : mergeProver g with _ | ⟨⟨_ | _, _⟩, _⟩ <;> simp [mergeCons, mergeProver, h]

/-- `mergeProver` on a polynomial-time shape is polynomial-time. -/
theorem computableInPolyTime_mergeProver {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → GameShape} (hg : ComputableInPolyTime g encIn encGameShape) :
    ComputableInPolyTime (fun x => mergeProver (g x)) encIn encGameShape := by
  have hAccLen (l : GameShape) :
      (encGameShape l).length ≤ 8 * l.length + 2 * transcriptLength l := by
    induction l with
    | nil => simp [transcriptLength]
    | cons y ys ih =>
      enc_len [encGameShape, show (encGamePlayer y.1).length = 1 by cases y.1 <;> rfl,
        transcriptLength, List.map_cons, List.sum_cons] at ih ⊢
  have hrev := listReverseWithInput hg
  exact (foldl_spec (encA := encProd encGamePlayer encUnary) (step := mergeCons) hrev (.const [])
    (by polytime [mergeCons])
    (fun _ pre acc => acc.length ≤ pre.length ∧ transcriptLength acc ≤ transcriptLength pre)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ acc x _ ⟨hl, ht⟩ => by
      rcases acc with _ | ⟨⟨_ | _, m⟩, _⟩ <;> rcases x with ⟨_ | _, n⟩ <;>
        simp only [mergeCons, transcriptLength, List.length_cons, List.map_cons, List.sum_cons,
          List.map_append, List.sum_append, List.length_append, List.isEmpty_nil, List.isEmpty_cons,
          List.headD_cons, List.tail_cons, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.and_false, Bool.false_and, reduceCtorEq, decide_true, decide_false,
          ↓reduceIte] at hl ht ⊢ <;> omega)
    (size := fun x => 10 * (encGameShape (g x).reverse).length) (by growth_poly)
    (fun x pre acc hpre ⟨hl, ht⟩ => (hAccLen acc).trans (by
      have := hpre.length_le.trans
        (SizedListEncoding.length_le (encA := encProd encGamePlayer encUnary)
          (encL := encGameShape) (g x).reverse)
      have := (transcriptLength_le_of_prefix hpre).trans
        (transcriptLength_le_length_encGameShape (g x).reverse)
      omega))).1.of_enc_eq fun x => congrArg encGameShape (foldl_mergeCons_reverse (g x)).symm

end GameShape

end Cslib.Complexity
