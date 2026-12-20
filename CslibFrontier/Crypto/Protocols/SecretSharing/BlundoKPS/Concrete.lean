/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS
public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import CslibFrontier.Languages.Probabilistic.Sum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security of bivariate key predistribution against adaptive adversaries

`CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS` proves that the key of one fixed pair is
uniform and independent of the key polynomials of one fixed coalition of at most `t` other parties
(`coalition_indepUniform`), and that `t + 1` parties recover every key
(`collusionRecover_pairKey`). This module states the security of the scheme as a game against an
adversary that chooses what to learn as it goes, and locates the threshold exactly.

Parties are identified with field elements. The adversary may corrupt a party, which returns its
key polynomial, and may ask for the key of a pair, as when a session key leaks. Each request may
depend on the answers to the earlier ones. The adversary then names a target pair, receives a
challenge, and may make further requests before it answers. In `keyGame` the challenge is the key
of the target or an independent uniform field element. The requests must be fresh for the target
(`FreshFor`): no target party is corrupted, and every requested key involves a party outside the
target pair. A run that is not fresh counts as `false` in both games.

An adversary with at most `q` requests of either kind, before and after the challenge, has
advantage `0` when `q ≤ t` (`keyGame_indistinguishableWithin`). So the scheme tolerates any mix of
corruptions and leaked keys up to `t` in total, chosen adaptively. For the proof, each request
that is fresh for the target is blocked by one of its parties outside the target pair. A master
polynomial that vanishes on the key polynomials of the at most `t` blocking parties and has key
`1` at the target is constructed directly via `Shamir.SymBivarPoly.rankOne` and the nodal
polynomial of the blocking parties. Adding a multiple of it changes no
answer, hence no later request, and shifts the target key. The shift depends on the run, but it
is the same before and after shifting, so it is a bijection of the master polynomials for each
fixed challenge value.

The threshold is sharp for every mix. With `t + 1` helper parties, the `interpolationAttack`
learns the key that each helper shares with one target party, by corrupting the helper or by
asking for that key, as a predicate `corrupt` on the helpers prescribes. It makes one request per
helper in phase 1 (`queriesWith_interpolationAttack`), zero requests after the challenge
(`queriesWith_interpolationAttack_test`, `queriesSatisfy_interpolationAttack`), and recognizes the
target key with advantage `1 - 1 / |F|` (`advantage_keyGame_interpolationAttack`). In particular
`t + 1` leaked keys break a pair without any corruption.

The games count requests and not running time. A randomized adversary is a distribution over
deterministic strategies; the strategies and their tests are arbitrary functions. Requests for a
key between the two target parties and themselves, such as the key of a target party with itself,
are excluded by `FreshFor` together with the target key; nothing is proved about them.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.Strategy`: a deterministic adaptive strategy,
  an oracle program over `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.requestSpec` that returns
  a `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.Guess`.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.IsRequestBounded`: at most `q` requests in
  total.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.FreshFor`: a request avoids the target pair.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyGame`: the key-indistinguishability game.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.interpolationAttack`: the attack with `t + 1`
  helpers.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.keyGame_indistinguishableWithin`: advantage `0`
  for at most `t` adaptive requests.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.advantage_keyGame_interpolationAttack`: advantage
  `1 - 1 / |F|` with `t + 1` requests.
* `Cslib.Crypto.Protocols.SecretSharing.BlundoKPS.isRequestBounded_interpolationAttack`: the
  attack makes one request for each helper.

## References

The scheme is the one formalized in the underlying module, which names its background sources
without locators; no source was consulted here. The game, the freshness condition and the proof
are this module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.BlundoKPS

open Cslib Cslib.Probability
open Shamir (SymBivarPoly)
open scoped NNReal ENNReal

/-- A request of an adversary: `Sum.inl x` corrupts the party `x` and `Sum.inr (x, y)` asks for
the key of the parties `x` and `y`. -/
abbrev Request (F : Type) : Type := F ⊕ F × F

/-- A corruption is answered by a key polynomial and a key request by a field element. -/
abbrev requestSpec (F : Type) [Semiring F] : OracleSpec (Request F) :=
  OracleSpec.sum (fun _ : F => Polynomial F) (fun _ : F × F => F)

/-- The output of the first phase of a strategy: the two parties of the target pair, and what the
strategy does with the challenge key. -/
structure Guess (F : Type) [Semiring F] where
  /-- The first party of the target pair. -/
  left : F
  /-- The second party of the target pair. -/
  right : F
  /-- The second phase: given the challenge key, further requests and then a verdict. -/
  test : F → OracleComp (requestSpec F) Bool

/-- A deterministic adaptive strategy: each request may depend on the answers to the earlier
ones. -/
abbrev Strategy (F : Type) [Semiring F] : Type := OracleComp (requestSpec F) (Guess F)

/-- The strategy makes at most `q` requests in total, before and after it receives the challenge
key, whatever the answers and the challenge. -/
@[expose] def IsRequestBounded {F : Type} [Semiring F] (P : Strategy F) (q : ℕ) : Prop :=
  ∀ k, (P >>= fun g => g.test k).IsQueryBounded q

section Answer

variable {F : Type} [CommSemiring F] {t : ℕ}

/-- The dealer's answer to a request under the master polynomial `A`: the key polynomial of a
corrupted party, or the key of a pair. -/
@[expose] noncomputable def answer (A : SymBivarPoly F t) : (r : Request F) → requestSpec F r
  | .inl x => A.rowPoly x
  | .inr p => A.eval p.1 p.2

end Answer

section Fixed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] in
/-- The request avoids the target pair `u`, `v`: a corrupted party is neither of them, and a
requested key involves a party other than them. -/
@[expose] def FreshFor (u v : F) : Request F → Prop
  | .inl x => x ≠ u ∧ x ≠ v
  | .inr p => (p.1 ≠ u ∧ p.1 ≠ v) ∨ (p.2 ≠ u ∧ p.2 ≠ v)

omit [Field F] [Fintype F] in
instance (u v : F) : DecidablePred (FreshFor u v)
  | .inl x => inferInstanceAs (Decidable (x ≠ u ∧ x ≠ v))
  | .inr p => inferInstanceAs (Decidable ((p.1 ≠ u ∧ p.1 ≠ v) ∨ (p.2 ≠ u ∧ p.2 ≠ v)))

/-- The key-indistinguishability experiment for one strategy. The dealer draws a uniform master
polynomial and answers the requests of the strategy, which names a target pair. The strategy then
receives the key of the target (`real = true`) or an independent uniform field element
(`real = false`) and continues. The outcome is its verdict if all requests of both phases are
fresh for the target, and `false` otherwise. -/
@[expose] noncomputable def keyRun (t : ℕ) (real : Bool) (P : Strategy F) : Game :=
  (PMF.uniformOfFintype (SymBivarPoly F t)).bind fun A =>
    let g : Guess F := OracleComp.interpret (m := Id) (answer A) P
    (if real then PMF.pure (A.eval g.left g.right) else PMF.uniformOfFintype F).map fun k =>
      (OracleComp.interpret (m := Id) (answer A) (g.test k) : Bool) &&
        decide (∀ r ∈ OracleComp.queriesWith (answer A) P ++
          OracleComp.queriesWith (answer A) (g.test k), FreshFor g.left g.right r)

/-- The key-indistinguishability game of the `t`-secure key predistribution scheme against a
randomized adaptive adversary, given as a distribution over deterministic strategies. -/
@[expose] noncomputable def keyGame (t : ℕ) (real : Bool) (adversary : PMF (Strategy F)) : Game :=
  adversary.bind (keyRun t real)

/-! ### Security below the threshold -/

omit [Field F] [Fintype F] in
/-- A party of a request that is neither `u` nor `v`, when the request is fresh for them. -/
private def blocker (u v : F) : Request F → F
  | .inl x => x
  | .inr p => if p.1 ≠ u ∧ p.1 ≠ v then p.1 else p.2

omit [Field F] [Fintype F] in
private theorem blocker_ne {u v : F} {r : Request F} (h : FreshFor u v r) :
    blocker u v r ≠ u ∧ blocker u v r ≠ v := by
  rcases r with x | p <;> grind [blocker, FreshFor]

/-- Explicit symmetric rank-1 shift vanishing on all blocking parties of `L` and evaluating to `1`
at `(u, v)`, or `0` if there are more than `t` requests or one of them is not fresh. -/
private noncomputable def shiftOf (t : ℕ) (L : List (Request F)) (u v : F) :
    SymBivarPoly F t :=
  if L.length ≤ t ∧ ∀ r ∈ L, FreshFor u v r then
    let p := Lagrange.nodal (L.map (blocker u v)).toFinset id
    (p.eval u * p.eval v)⁻¹ • SymBivarPoly.rankOne p
  else 0

private theorem answer_add_smul_shiftOf (L : List (Request F)) (u v : F) (A : SymBivarPoly F t)
    (c : F) : ∀ r ∈ L, answer (A + c • shiftOf t L u v) r = answer A r := fun r hr => by
  rw [shiftOf]
  split_ifs with h
  · have hp : (Lagrange.nodal (L.map (blocker u v)).toFinset id).natDegree ≤ t :=
      Lagrange.natDegree_nodal.le.trans ((List.toFinset_card_le _).trans (by simpa using h.1))
    have hev : (Lagrange.nodal (L.map (blocker u v)).toFinset id).eval (blocker u v r) = 0 :=
      Lagrange.eval_nodal_at_node (v := id) (List.mem_toFinset.mpr (List.mem_map_of_mem hr))
    rcases r with x | q <;> dsimp only [blocker] at hev
    · simp [answer, SymBivarPoly.rowPoly_add, SymBivarPoly.rowPoly_smul,
        SymBivarPoly.rowPoly_rankOne hp, hev]
    · split_ifs at hev <;> simp [answer, SymBivarPoly.eval_add, SymBivarPoly.eval_smul,
        SymBivarPoly.eval_rankOne hp, hev]
  · rw [smul_zero, add_zero]

private theorem eval_add_smul_shiftOf {L : List (Request F)} {u v : F} (hL : L.length ≤ t)
    (hfresh : ∀ r ∈ L, FreshFor u v r) (A : SymBivarPoly F t) (c : F) :
    (A + c • shiftOf t L u v).eval u v = A.eval u v + c := by
  rw [shiftOf, ite_eq_left ⟨hL, hfresh⟩]
  have hp : (Lagrange.nodal (L.map (blocker u v)).toFinset id).natDegree ≤ t :=
    Lagrange.natDegree_nodal.le.trans ((List.toFinset_card_le _).trans (by simpa using hL))
  have hnot (z : F) (hz : ∀ r ∈ L, blocker u v r ≠ z) :
      (Lagrange.nodal (L.map (blocker u v)).toFinset id).eval z ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun _ hw _ => by grind [List.mem_toFinset]
  rw [SymBivarPoly.eval_add, SymBivarPoly.eval_smul, SymBivarPoly.eval_smul,
    SymBivarPoly.eval_rankOne hp,
    inv_mul_cancel₀ (mul_ne_zero (hnot u fun r hr => (blocker_ne (hfresh r hr)).1)
      (hnot v fun r hr => (blocker_ne (hfresh r hr)).2)), mul_one]

/-- A strategy with at most `t` requests accepts the key of its target and a uniform field
element with the same probability. -/
private theorem keyRun_true_apply_true_eq {P : Strategy F} {q : ℕ} (hP : IsRequestBounded P q)
    (hq : q ≤ t) : (keyRun t true P) true = (keyRun t false P) true := by
  let run (A : SymBivarPoly F t) : Guess F := OracleComp.interpret (m := Id) (answer A) P
  let key (A : SymBivarPoly F t) : F := A.eval (run A).left (run A).right
  let log (A : SymBivarPoly F t) (k : F) : List (Request F) :=
    OracleComp.queriesWith (answer A) P ++ OracleComp.queriesWith (answer A) ((run A).test k)
  let O (A : SymBivarPoly F t) (k : F) : Bool :=
    (OracleComp.interpret (m := Id) (answer A) ((run A).test k) : Bool) &&
      decide (∀ r ∈ log A k, FreshFor (run A).left (run A).right r)
  let μ₁ := (PMF.uniformOfFintype (SymBivarPoly F t)).map fun A => (O A (key A), key A)
  let μ₂ := (PMF.uniformOfFintype (SymBivarPoly F t)).bind fun A =>
    (PMF.uniformOfFintype F).map fun c => (O A c, c)
  rw [show keyRun t true P = μ₁.map Prod.fst by
        simp only [keyRun, ite_true, PMF.map, μ₁, PMF.pure_bind, PMF.bind_bind, Function.comp_def,
          O, key, log, run],
    show keyRun t false P = μ₂.map Prod.fst by
      simp only [keyRun, Bool.false_eq_true, ite_false, μ₂, PMF.map_bind, PMF.map_comp,
        Function.comp_def, O, log, run],
    PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ₁,
    PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ₂]
  congr 3
  funext g
  let φ (c : F) (A : SymBivarPoly F t) : SymBivarPoly F t :=
    A + c • shiftOf t (log A g) (run A).left (run A).right
  have hφ (c : F) (A : SymBivarPoly F t) :
      log (φ c A) g = log A g ∧ run (φ c A) = run A ∧ O (φ c A) g = O A g := by
    have h := answer_add_smul_shiftOf (log A g) (run A).left (run A).right A c
    obtain ⟨hrun, hlog⟩ := OracleComp.interpret_id_congr (answer A) (answer (φ c A)) P fun r hr =>
      h r (List.mem_append_left _ hr)
    obtain ⟨hbit, hlog'⟩ := OracleComp.interpret_id_congr (answer A) (answer (φ c A))
      ((run A).test g) fun r hr => h r (List.mem_append_right _ hr)
    have hlg : log (φ c A) g = log A g := by simp only [log, run, hrun, hlog, hlog']
    exact ⟨hlg, hrun, by simp only [O, hlg, run, hrun, hbit]⟩
  have hinv (c : F) (A : SymBivarPoly F t) : φ (-c) (φ c A) = A := by
    dsimp only [φ]
    rw [(hφ c A).1, (hφ c A).2.1, neg_smul, add_neg_cancel_right]
  let e (c : F) : SymBivarPoly F t ≃ SymBivarPoly F t :=
    ⟨φ c, φ (-c), hinv c, fun A => by simpa only [neg_neg] using hinv (-c) A⟩
  trans ((PMF.uniformOfFintype F).bind fun c =>
      (PMF.uniformOfFintype (SymBivarPoly F t)).bind fun A =>
        PMF.pure (O A g && decide (key A + c = g)))
  · drop_uniform ← with c
    simp only [μ₁, Function.comp_def, ← PMF.bind_pure_comp]
    relabel_uniform ← (e c) with A
    by_cases hfresh : ∀ r ∈ log A g, FreshFor (run A).left (run A).right r
    · have hkey : key (φ c A) = key A + c := by
        simpa only [key, (hφ c A).2.1, φ] using eval_add_smul_shiftOf
          (by simpa only [OracleComp.queriesWith_bind] using
            (OracleComp.IsQueryBounded.length_queriesWith_le (answer A) (hP g)).trans hq)
          hfresh A c
      by_cases h : key A + c = g <;> simp [e, hkey, h, (hφ c A).2.2]
    · by_cases h : key (φ c A) = g <;>
        simp only [e, Equiv.coe_fn_mk, h, (hφ c A).2.2, O, hfresh,
          decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and]
  · simp only [μ₂, PMF.map_bind, PMF.map_comp, Function.comp_def]
    pmf_swap with A
    rw [← PMF.bind_pure_comp]
    relabel_uniform (fun c => key A + c) with c
    by_cases h : key A + c = g <;> simp [h]

/-! ### The interpolation attack above the threshold -/

omit [Fintype F] [DecidableEq F] in
/-- Ask for the key that `x` shares with `v`: read it off the key polynomial of `x` if
`corrupt x`, and request the key otherwise. -/
private noncomputable def askKey (corrupt : F → Bool) (v x : F) :
    OracleComp (requestSpec F) F :=
  if corrupt x then
    (fun p : Polynomial F => p.eval v) <$> OracleComp.query (spec := requestSpec F) (Sum.inl x)
  else OracleComp.query (spec := requestSpec F) (Sum.inr (x, v))

omit [Fintype F] in
/-- Ask for the keys that the parties `xs` share with `v`, and tabulate them. -/
private noncomputable def collectKeys (corrupt : F → Bool) (v : F) :
    List F → OracleComp (requestSpec F) (F → F)
  | [] => pure fun _ => 0
  | x :: xs => do
    let y ← askKey corrupt v x
    let keys ← collectKeys corrupt v xs
    pure (Function.update keys x y)

omit [Fintype F] in
/-- The interpolation attack on the pair `u`, `v` with the helpers `xs`. For each helper `x` it
obtains the key of `x` and `v`, from the key polynomial of `x` if `corrupt x` and by a key request
otherwise. It interpolates the key polynomial of `v` through these keys and, without further
requests, accepts the challenge key exactly when it is the value of that polynomial at `u`. -/
noncomputable def interpolationAttack (corrupt : F → Bool) (xs : List F) (u v : F) :
    Strategy F :=
  (fun keys => ⟨u, v, fun k =>
    pure (decide (k = collusionRecover xs.toFinset id u fun w => keys w))⟩) <$>
      collectKeys corrupt v xs

omit [Fintype F] [DecidableEq F] in
private theorem interpret_askKey (A : SymBivarPoly F t) (corrupt : F → Bool) (v x : F) :
    OracleComp.interpret (m := Id) (answer A) (askKey corrupt v x) = A.eval x v := by
  unfold askKey
  split_ifs <;> first | exact A.eval_rowPoly x v | rfl

omit [Fintype F] in
private theorem interpret_collectKeys (A : SymBivarPoly F t) (corrupt : F → Bool) (v : F) :
    ∀ (xs : List F) {w : F}, w ∈ xs →
      (OracleComp.interpret (m := Id) (answer A) (collectKeys corrupt v xs) : F → F) w =
        A.eval w v
  | x :: xs, w, hw => by
    simp only [collectKeys, OracleComp.interpret_bind, interpret_askKey, OracleComp.interpret_pure]
    change Function.update (_ : F → F) x (A.eval x v) w = A.eval w v
    by_cases hwx : w = x
    · simp [hwx]
    · exact (Function.update_of_ne hwx _ _).trans
        (interpret_collectKeys A corrupt v xs ((List.mem_cons.mp hw).resolve_left hwx))

omit [Fintype F] in
/-- In phase 1 against any handler `ans`, `interpolationAttack corrupt xs u v` makes one
request per helper `x` in `xs`: corrupting `x` (`Sum.inl x`) when `corrupt x = true`, and
asking for the key of `x` and `v` (`Sum.inr (x, v)`) when `corrupt x = false`. -/
theorem queriesWith_interpolationAttack (ans : (r : Request F) → requestSpec F r)
    (corrupt : F → Bool) (xs : List F) (u v : F) :
    OracleComp.queriesWith ans (interpolationAttack corrupt xs u v) =
      xs.map fun x => if corrupt x then Sum.inl x else Sum.inr (x, v) := by
  rw [interpolationAttack, OracleComp.queriesWith_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectKeys, askKey, OracleComp.queriesWith_bind, OracleComp.queriesWith_pure,
      List.append_nil, List.map_cons, ih]
    split_ifs <;> simp

omit [Fintype F] in
/-- Phase 2 of `interpolationAttack corrupt xs u v` makes no requests after receiving the
challenge key. -/
@[simp] theorem queriesWith_interpolationAttack_test
    (ans : (r : Request F) → requestSpec F r) (corrupt : F → Bool) (xs : List F) (u v k : F) :
    OracleComp.queriesWith ans
      ((OracleComp.interpret (m := Id) ans (interpolationAttack corrupt xs u v)).test k) = [] := by
  rw [interpolationAttack, OracleComp.interpret_map]
  rfl

omit [Fintype F] in
/-- Across both phases, every request of `interpolationAttack corrupt xs u v` satisfies any
predicate `p` holding on each helper's prescribed request. -/
theorem queriesSatisfy_interpolationAttack {p : Request F → Prop} (corrupt : F → Bool)
    {xs : List F} {u v : F}
    (hp : ∀ x ∈ xs, p (if corrupt x then Sum.inl x else Sum.inr (x, v))) (k : F) :
    OracleComp.QueriesSatisfy p (interpolationAttack corrupt xs u v >>= fun g => g.test k) := by
  rw [interpolationAttack, bind_map_left]
  refine OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
  induction xs with
  | nil => exact .pure _
  | cons x xs ih =>
    refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
      (ih fun z hz => hp z (List.mem_cons_of_mem _ hz)).bind fun _ => .pure _
    have hx := hp x List.mem_cons_self
    rw [askKey]
    split_ifs with hc <;> simpa [hc] using OracleComp.QueriesSatisfy.query (by simpa [hc] using hx)

omit [Fintype F] in
/-- The interpolation attack makes at most `xs.length` requests in total across both phases; see
`queriesWith_interpolationAttack` and `queriesWith_interpolationAttack_test` for the exact
phase-1 request list and zero phase-2 requests. -/
theorem isRequestBounded_interpolationAttack (corrupt : F → Bool) (xs : List F) (u v : F) :
    IsRequestBounded (interpolationAttack corrupt xs u v) xs.length := fun k => by
  rw [interpolationAttack, bind_map_left]
  refine (?_ : (collectKeys corrupt v xs).IsQueryBounded xs.length).bind fun _ => .pure _ 0
  induction xs with
  | nil => exact .pure _ 0
  | cons x xs ih =>
    refine (OracleComp.IsCostBounded.bind (n := 1) ?_ fun _ => ih.bind fun _ => .pure _ 0).mono
      (by simp [Nat.add_comm])
    rw [askKey]
    split_ifs <;> simp [OracleComp.isCostBounded_map_iff, OracleComp.IsCostBounded.query]

/-- With at least `t + 1` distinct helpers other than `u` and `v`, the attack is fresh and its
test compares the challenge key with the key of `u` and `v`. -/
private theorem keyRun_interpolationAttack (real : Bool) (corrupt : F → Bool) {xs : List F}
    (hxs : xs.Nodup) (hlen : t + 1 ≤ xs.length) {u v : F} (hu : u ∉ xs) (hv : v ∉ xs) :
    keyRun t real (interpolationAttack corrupt xs u v) =
      (PMF.uniformOfFintype (SymBivarPoly F t)).bind fun A =>
        (if real then PMF.pure (A.eval u v) else PMF.uniformOfFintype F).map fun k =>
          decide (k = A.eval u v) := by
  unfold keyRun
  refine congrArg _ (funext fun A => ?_)
  have hg : OracleComp.interpret (m := Id) (answer A) (interpolationAttack corrupt xs u v) =
      ⟨u, v, fun k => pure (decide (k = A.eval u v))⟩ := by
    rw [interpolationAttack, OracleComp.interpret_map]
    exact congrArg (fun x => (⟨u, v, fun k => pure (decide (k = x))⟩ : Guess F))
      ((funext fun w : xs.toFinset =>
          interpret_collectKeys A corrupt v xs (List.mem_toFinset.mp w.property)) ▸
        collusionRecover_pairKey A xs.toFinset (by rwa [List.toFinset_card_of_nodup hxs])
          id (Set.injOn_id _) u v)
  have hfresh : ∀ r ∈ OracleComp.queriesWith (answer A) (interpolationAttack corrupt xs u v),
      FreshFor u v r := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp
      (queriesWith_interpolationAttack (answer A) corrupt xs u v ▸ hr)
    split_ifs <;> grind [FreshFor]
  simp only [hg, OracleComp.interpret_pure, OracleComp.queriesWith_pure, List.append_nil,
    decide_eq_true hfresh, Bool.and_true]
  rfl

/-- **The threshold is sharp.** With at least `t + 1` distinct helpers other than the target
parties, `interpolationAttack` distinguishes the target key from a uniform field element with
advantage `1 - 1 / |F|` (making `t + 1` phase-1 requests as specified by
`queriesWith_interpolationAttack` and `queriesSatisfy_interpolationAttack`). -/
theorem advantage_keyGame_interpolationAttack (corrupt : F → Bool) {xs : List F}
    (hxs : xs.Nodup) (hlen : t + 1 ≤ xs.length) {u v : F} (hu : u ∉ xs) (hv : v ∉ xs) :
    Game.advantage (keyGame t true (PMF.pure (interpolationAttack corrupt xs u v)))
        (keyGame t false (PMF.pure (interpolationAttack corrupt xs u v))) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  have hreal : keyGame t true (PMF.pure (interpolationAttack corrupt xs u v)) = PMF.pure true := by
    simp [keyGame, keyRun_interpolationAttack true corrupt hxs hlen hu hv]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  ennreal_to_nnreal [Game.succProbability, keyGame, PMF.pure_bind,
    keyRun_interpolationAttack false corrupt hxs hlen hu hv, PMF.bind_apply,
    Bool.false_eq_true, ite_false, PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply (α := F), ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Fixed

variable {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]

/-- **Security of bivariate key predistribution against adaptive adversaries, concretely.** A
randomized adversary adaptively corrupts parties and asks for keys of pairs, names a target pair,
and continues after it receives the challenge. If it makes at most `q` requests in total, all
fresh for the target, it distinguishes the key of the target from a uniform field element with
advantage `0` when `q ≤ t`. For `q > t` the bound is the trivial `1`, and
`advantage_keyGame_interpolationAttack` shows that `1 - 1 / |F|` is reached at `q = t + 1`
(whenever `t + 2 ≤ |F|`, or `t + 3 ≤ |F|` for distinct target parties). -/
theorem keyGame_indistinguishableWithin (t : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ κ, PMF (Strategy (F κ))) κ => keyGame (t κ) true (A κ))
      (fun A κ => keyGame (t κ) false (A κ))
      (fun κ (q : ℕ) A => ∀ P ∈ (A κ).support, IsRequestBounded P q)
      (fun κ q => if q ≤ t κ then 0 else 1) := fun κ q A hA => by
  dsimp only
  split_ifs with hq
  · exact Game.advantage_bind_le_of_support _ _ _ fun P hP => by
      simp [Game.advantage, Game.succProbability, keyRun_true_apply_true_eq (hA P hP) hq]
  · exact Game.advantage_le_one _ _

end Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
