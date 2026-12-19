/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.SumRing

/-!
# Amplitudes of Hadamard–Toffoli and real monomial oracle circuits as path sums

The gates of `CslibFrontier/Computability/Circuit/Quantum/Code.lean` act on basis states either as
permutations (NOT, CNOT, Toffoli) or by branching into two basis states with amplitudes `±1/√2`
(Hadamard). Following one branch per Hadamard gate gives a *path*: a bit string of length `h`, the
number of Hadamard gates (`Cslib.Quantum.hadamardCount`). The classical simulation
`Cslib.Quantum.pathStep` follows a path on a register written as a bit string. It writes the next
path bit into the target of a Hadamard gate, flipping a sign when the old and new bits are both
one, and it applies classical gates directly.

More generally, for any instruction type `Inst` classified into elementary real gates and real
monomial oracle queries (`|z⟩ ↦ (±1) |z'⟩`) by `asGate : Inst → Option GateCode`,
`Cslib.Quantum.instPathStep` and `Cslib.Quantum.instPathRun` extend `pathStep` with the query
action `qAction : Inst → List Bool → List Bool × Bool`, and
`Cslib.Quantum.sum_onesAt_star_run_inst_mul_run` /
`Cslib.Quantum.measureProb_onesAt_inst_eq_pairGap` express projected overlaps and measurement
probabilities as `instOnesPairGap / 2^h`. This shared engine serves ordinary Hadamard–Toffoli
circuits (`asGate = some`), classical-oracle `BQP^A` (`Inst = Option GateCode`, `asGate = id`),
and unitary-oracle `QMA^U` (`Inst = GateCode ⊕ UnitaryOracleQueryCode`, `asGate = Sum.getLeft?`).

Specializing to `GateCode` (`asGate = some`), every amplitude is a signed count of paths divided by
`√2^h` (`Cslib.Quantum.run_ofCodes_apply`): `⟨y|C|x⟩ = (∑_π ±[π ends in y]) / √2^h` (adapting
[Fortnow, Rogers][FortnowRogers1999], Lemma 3.2, from quantum Turing machines to circuits).
Squaring and summing over outcomes in which every qubit of `S` reads `1` yields
`Cslib.Quantum.onesProb_eq_onesGap`, `Cslib.Quantum.acceptProb_eq_acceptGap`, and
`Cslib.Quantum.sum_onesAt_star_run_mul_run`.

## Main definitions

* `Cslib.Quantum.pathStep`, `Cslib.Quantum.pathRun`: the path simulation for `GateCode`.
* `Cslib.Quantum.hadamardCount`: the number of Hadamard gates.
* `Cslib.Quantum.pathTerm`, `Cslib.Quantum.pathGap`: the signed path count of an amplitude.
* `Cslib.Quantum.onesTerm`, `Cslib.Quantum.onesGap`, `Cslib.Quantum.acceptGap`,
  `Cslib.Quantum.onesPairTerm`, `Cslib.Quantum.onesPairGap`: projected pair-path gaps for
  `GateCode`.
* `Cslib.Quantum.instHadamardCount`, `Cslib.Quantum.instPathStep`, `Cslib.Quantum.instPathRun`,
  `Cslib.Quantum.instOnesPairGap`: generalized path simulation and projected pair-path gap for
  classified real-gate and monomial-oracle instruction lists.

## Main results

* `Cslib.Quantum.sum_onesAt_star_run_inst_mul_run`,
  `Cslib.Quantum.measureProb_onesAt_inst_eq_pairGap`: projected overlaps and measurement
  probabilities of classified real-gate and monomial-oracle circuits equal `instOnesPairGap / 2^h`.
* `Cslib.Quantum.run_ofCodes_apply`: amplitudes of Hadamard–Toffoli circuits are path sums.
* `Cslib.Quantum.onesProb_eq_onesGap`, `Cslib.Quantum.acceptProb_eq_acceptGap`: probabilities are
  projected gaps over `2^h`.
* `Cslib.Quantum.sum_onesAt_star_run_mul_run`: overlaps are projected pair gaps over `2^h`.
* `Cslib.Quantum.onesGap_nonneg_and_le`, `Cslib.Quantum.onesGap_nil_eq_two_pow`: projected gaps
  lie between `0` and `2^h`, with `2^h` for the empty list.
* `Cslib.Quantum.acceptGap_nil`: the acceptance gap of the empty circuit is the bit of qubit `0`.

## References

* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
-/

open Cslib.ForMathlib.List (getD_set_ne)

@[expose] public section

namespace Cslib.Quantum

open Finset

variable {m : ℕ}

/-! ### The path simulation -/

/-- One step of the path simulation. The state holds the register bits, the unread path bits and a
sign. A Hadamard gate on `t` writes the next path bit `c` into `t`, flipping the sign when the old
and new bits are both one; a classical gate flips `t` when all its controls are one. -/
def pathStep : List Bool × List Bool × Bool → GateCode → List Bool × List Bool × Bool
  | (s, π, σ), ⟨true, t, _⟩ =>
    (s.set t (π.headD false), π.tail, σ ^^ (s.getD t false && π.headD false))
  | (s, π, σ), ⟨false, t, cs⟩ =>
    (s.set t (s.getD t false ^^ cs.all fun c => s.getD c false), π, σ)

/-- The number of Hadamard gates in a list of gate codes. -/
def hadamardCount : List GateCode → ℕ
  | [] => 0
  | ⟨true, _, _⟩ :: gs => hadamardCount gs + 1
  | ⟨false, _, _⟩ :: gs => hadamardCount gs

@[simp] theorem hadamardCount_nil : hadamardCount [] = 0 := rfl

@[simp] theorem hadamardCount_cons_true (t : ℕ) (cs : List ℕ) (gs : List GateCode) :
    hadamardCount (⟨true, t, cs⟩ :: gs) = hadamardCount gs + 1 := rfl

@[simp] theorem hadamardCount_cons_false (t : ℕ) (cs : List ℕ) (gs : List GateCode) :
    hadamardCount (⟨false, t, cs⟩ :: gs) = hadamardCount gs := rfl

/-- The Hadamard gates are the codes flagged `true`. -/
theorem hadamardCount_eq_countP (gs : List GateCode) :
    hadamardCount gs = gs.countP fun g => g.isHadamard := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨_ | _, t, cs⟩ := g <;> simp [ih]

/-- The final register and sign of the simulation from the register `x` along the path `π`. -/
def pathRun (gs : List GateCode) (x π : List Bool) : List Bool × Bool :=
  match gs.foldl pathStep (x, π, false) with
  | (s, _, σ) => (s, σ)

/-- The signed contribution of the path `π` to the amplitude `⟨y|C|x⟩`: `±1` when the simulation
from `x` along `π` ends in `y`, with the sign it accumulates, and `0` otherwise. -/
def pathTerm (gs : List GateCode) (x y π : List Bool) : ℤ :=
  match pathRun gs x π with
  | (s, σ) => if s = y then (if σ then -1 else 1) else 0

/-- The amplitude gap: the sum of `pathTerm` over all paths of one bit per Hadamard gate. -/
def pathGap (gs : List GateCode) (x y : List Bool) : ℤ :=
  ∑ π : Fin (hadamardCount gs) → Bool, pathTerm gs x y (List.ofFn π)

/-- The signed contribution of a pair of paths to the probability that every qubit of `S` reads
`1`: the product of their signs when both end in the same register with every qubit of `S` equal
to one, and `0` otherwise. -/
def onesTerm (S : List ℕ) (gs : List GateCode) (x π π' : List Bool) : ℤ :=
  match pathRun gs x π, pathRun gs x π' with
  | (s, σ), (s', σ') =>
    if s = s' ∧ (S.all fun j => s.getD j false) = true then (if σ ^^ σ' then -1 else 1) else 0

/-- The **projected gap** of `S`: the sum of `onesTerm S` over all pairs of paths. -/
def onesGap (S : List ℕ) (gs : List GateCode) (x : List Bool) : ℤ :=
  ∑ π : Fin (hadamardCount gs) → Bool, ∑ π' : Fin (hadamardCount gs) → Bool,
    onesTerm S gs x (List.ofFn π) (List.ofFn π')

/-- The acceptance gap: the projected gap of qubit `0`. -/
def acceptGap (gs : List GateCode) (x : List Bool) : ℤ := onesGap [0] gs x

/-- The signed contribution of a pair of paths, one from the register `x` and one from `x'`, to the
overlap of the two final states on the outcomes in which every qubit of `S` reads `1`: the product
of their signs when both end in the same register with every qubit of `S` equal to one, and `0`
otherwise. For `x = x'` this is `onesTerm` (`Cslib.Quantum.onesTerm_eq_onesPairTerm`). -/
def onesPairTerm (S : List ℕ) (gs : List GateCode) (x x' π π' : List Bool) : ℤ :=
  match pathRun gs x π, pathRun gs x' π' with
  | (s, σ), (s', σ') =>
    if s = s' ∧ (S.all fun j => s.getD j false) = true then (if σ ^^ σ' then -1 else 1) else 0

/-- The **projected pair gap** of `S` on the registers `x` and `x'`: the sum of `onesPairTerm S`
over all pairs of paths. For `x = x'` this is `onesGap` (`Cslib.Quantum.onesGap_eq_onesPairGap`). -/
def onesPairGap (S : List ℕ) (gs : List GateCode) (x x' : List Bool) : ℤ :=
  ∑ π : Fin (hadamardCount gs) → Bool, ∑ π' : Fin (hadamardCount gs) → Bool,
    onesPairTerm S gs x x' (List.ofFn π) (List.ofFn π')

theorem onesTerm_eq_onesPairTerm (S : List ℕ) (gs : List GateCode) (x π π' : List Bool) :
    onesTerm S gs x π π' = onesPairTerm S gs x x π π' :=
  rfl

theorem onesGap_eq_onesPairGap (S : List ℕ) (gs : List GateCode) (x : List Bool) :
    onesGap S gs x = onesPairGap S gs x x :=
  rfl

/-- The contribution of a pair of paths from two registers to the acceptance overlap: the product
of their signs when both end in the same register with qubit `0` equal to one, and `0`
otherwise. -/
theorem onesPairTerm_zero (gs : List GateCode) (x x' π π' : List Bool) :
    onesPairTerm [0] gs x x' π π' =
      if (pathRun gs x π).1 = (pathRun gs x' π').1 ∧ (pathRun gs x π).1.headD false = true then
        (if (pathRun gs x π).2 ^^ (pathRun gs x' π').2 then -1 else 1) else 0 := by
  simp only [onesPairTerm, List.all_cons, List.all_nil, Bool.and_true]
  rcases pathRun gs x π with ⟨_ | _, _⟩ <;> rfl

/-- The contribution of a pair of paths to the acceptance gap: the product of their signs when both
end in the same register with qubit `0` equal to one, and `0` otherwise. -/
theorem onesTerm_zero (gs : List GateCode) (x π π' : List Bool) :
    onesTerm [0] gs x π π' =
      if (pathRun gs x π).1 = (pathRun gs x π').1 ∧ (pathRun gs x π).1.headD false = true then
        (if (pathRun gs x π).2 ^^ (pathRun gs x π').2 then -1 else 1) else 0 :=
  onesPairTerm_zero gs x x π π'

/-- The acceptance gap of the empty circuit is the bit of qubit `0`. -/
theorem acceptGap_nil (x : List Bool) : acceptGap [] x = if x.headD false then 1 else 0 := by
  simp only [acceptGap, onesGap, hadamardCount_nil, onesTerm_zero,
    pathRun, List.ofFn_zero, List.foldl_nil, true_and, Bool.xor_self, Bool.false_eq_true,
    ↓reduceIte]
  cases x.headD false <;> rfl

/-! ### Generalized path sum for classified real-gate and monomial-oracle instructions -/

/-- Number of Hadamard gates in a classified instruction list. -/
def instHadamardCount {Inst : Type} (asGate : Inst → Option GateCode) (gs : List Inst) : ℕ :=
  gs.countP fun inst => (asGate inst).elim false fun g => g.isHadamard

/-- One step of the signed path simulation: elementary real gates (`asGate inst = some g`) step via
`pathStep`, while oracle queries (`asGate inst = none`) apply the monomial action `qAction inst`. -/
def instPathStep {Inst : Type} (asGate : Inst → Option GateCode)
    (qAction : Inst → List Bool → List Bool × Bool) :
    (List Bool × List Bool × Bool) → Inst → List Bool × List Bool × Bool
  | (s, π, σ), inst =>
    match asGate inst with
    | some g => pathStep (s, π, σ) g
    | none =>
      let res := qAction inst s
      (res.1, π, σ ^^ res.2)

/-- Final register and accumulated phase sign from register `x` along Hadamard-branching bits
`π`. -/
def instPathRun {Inst : Type} (asGate : Inst → Option GateCode)
    (qAction : Inst → List Bool → List Bool × Bool)
    (gs : List Inst) (x π : List Bool) : List Bool × Bool :=
  match gs.foldl (instPathStep asGate qAction) (x, π, false) with
  | (s, _, σ) => (s, σ)

private def instPathGap {Inst : Type} (asGate : Inst → Option GateCode)
    (qAction : Inst → List Bool → List Bool × Bool)
    (gs : List Inst) (x y : List Bool) : ℤ :=
  ∑ π : Fin (instHadamardCount asGate gs) → Bool,
    match instPathRun asGate qAction gs x (List.ofFn π) with
    | (s, σ) => if s = y then (if σ then -1 else 1) else 0

/-- Signed pair-path overlap gap on the outcomes where every qubit of `S` reads `1`, for two
initial registers `x` and `x'`. -/
def instOnesPairGap {Inst : Type} (asGate : Inst → Option GateCode)
    (qAction : Inst → List Bool → List Bool × Bool)
    (S : List ℕ) (gs : List Inst) (x x' : List Bool) : ℤ :=
  ∑ π : Fin (instHadamardCount asGate gs) → Bool,
    ∑ π' : Fin (instHadamardCount asGate gs) → Bool,
      match instPathRun asGate qAction gs x (List.ofFn π),
            instPathRun asGate qAction gs x' (List.ofFn π') with
      | (s, σ), (s', σ') =>
        if s = s' ∧ (S.all fun j => s.getD j false) = true then
          (if σ ^^ σ' then -1 else 1) else 0

private def instTerm {Inst : Type} (asGate : Inst → Option GateCode)
    (qAction : Inst → List Bool → List Bool × Bool)
    (gs : List Inst) (x y : List Bool) (σ : Bool) (π : List Bool) : ℤ :=
  if (gs.foldl (instPathStep asGate qAction) (x, π, σ)).1 = y then
    (if (gs.foldl (instPathStep asGate qAction) (x, π, σ)).2.2 then -1 else 1) else 0

/-- The simulation keeps the register length. -/
theorem length_foldl_pathStep (gs : List GateCode) (s π : List Bool) (σ : Bool) :
    (gs.foldl pathStep (s, π, σ)).1.length = s.length := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨_ | _, _, _⟩ := g <;> simp only [List.foldl_cons, pathStep, ih, List.length_set]

/-- The simulation leaves untouched any qubit that no gate targets. -/
theorem getD_foldl_pathStep_of_forall_ne (gs : List GateCode) {j : ℕ}
    (havoid : ∀ g ∈ gs, GateCode.target g ≠ j) (s π : List Bool) (σ : Bool) :
    (gs.foldl pathStep (s, π, σ)).1.getD j false = s.getD j false := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨_ | _, t, cs⟩ := g <;> simp only [List.foldl_cons, pathStep] <;>
      rw [ih (fun g' hg' => havoid g' (List.mem_cons_of_mem _ hg')),
        getD_set_ne (havoid _ List.mem_cons_self)]

section ClassifiedPathSum

variable {Inst : Type} {asGate : Inst → Option GateCode}
  {toPlaced : Inst → Option (PlacedGate m)} {instWf : Inst → Prop}
  (qAction : Inst → List Bool → List Bool × Bool)
  (hGate : ∀ inst g, asGate inst = some g → instWf inst →
    g.WellFormed m ∧ toPlaced inst = g.toPlacedGate? m)
  (hqEval : ∀ inst, asGate inst = none → instWf inst →
    ∃ pg, toPlaced inst = some pg ∧
      ∀ z : Fin m → Bool, ∃ z' : Fin m → Bool,
        List.ofFn z' = (qAction inst (List.ofFn z)).1 ∧
        pg.eval (ket z) = (if (qAction inst (List.ofFn z)).2 then (-1 : ℂ) else 1) • ket z')

include hGate hqEval in
private theorem sgn_mul_run_inst_apply (gs : List Inst) (hgs : ∀ inst ∈ gs, instWf inst)
    (x y : Fin m → Bool) (σ : Bool) :
    (if σ then (-1 : ℂ) else 1) * (Circuit.run (gs.filterMap toPlaced) x).ofLp y =
      (∑ π : Fin (instHadamardCount asGate gs) → Bool,
        (instTerm asGate qAction gs (List.ofFn x) (List.ofFn y) σ (List.ofFn π) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ instHadamardCount asGate gs := by
  have hsgn_mul (a b : Bool) :
      (if a ^^ b then (-1 : ℂ) else 1) =
        (if a then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) := by
    cases a <;> cases b <;> simp
  induction gs generalizing x σ with
  | nil =>
    have hterm (π : List Bool) : instTerm asGate qAction [] (List.ofFn x) (List.ofFn y) σ π =
        if x = y then (if σ then -1 else 1) else 0 := by
      by_cases h : x = y <;> simp [instTerm, h]
    simp only [List.filterMap_nil, Circuit.run, Circuit.eval_nil, ket_apply, hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp only [instHadamardCount, List.countP_nil, pow_zero, one_smul, mul_one]
    rcases eq_or_ne x y with rfl | hne
    · cases σ <;> simp
    · simp [hne, Ne.symm hne]
  | cons inst gs ih =>
    have hgs' : ∀ i ∈ gs, instWf i := fun i hi => hgs i (List.mem_cons_of_mem _ hi)
    have hwf := hgs inst List.mem_cons_self
    cases hcls : asGate inst with
    | none =>
      obtain ⟨pg, hpg, hq⟩ := hqEval inst hcls hwf
      obtain ⟨x', hx', heval⟩ := hq x
      have hcnt : instHadamardCount asGate (inst :: gs) = instHadamardCount asGate gs := by
        simp [instHadamardCount, hcls]
      simp only [List.filterMap_cons, hpg, Circuit.run, Circuit.eval_cons]
      rw [heval, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        ← hsgn_mul, ← Circuit.run, ih hgs' x', hcnt]
      simp only [instTerm, List.foldl_cons, instPathStep, hcls, hx']
    | some g =>
      obtain ⟨hgwf, hto⟩ := hGate inst g hcls hwf
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hgwf)
      have hrun (z : Fin m → Bool) :
          Circuit.run ((inst :: gs).filterMap toPlaced) z =
          Circuit.eval (gs.filterMap toPlaced) (pg.eval (ket z)) := by
        simp only [List.filterMap_cons, hto, hpg, Circuit.run, Circuit.eval_cons]
      obtain ⟨hflag, t, cs⟩ := g
      cases hflag
      · have ht : t < m := hgwf.2.2 t List.mem_cons_self
        have hcnt : instHadamardCount asGate (inst :: gs) = instHadamardCount asGate gs := by
          simp [instHadamardCount, hcls]
        rw [hrun, GateCode.eval_toPlacedGate_ket hpg ht, ← Circuit.run, ih hgs', hcnt]
        simp only [instTerm, List.foldl_cons, instPathStep, hcls, pathStep,
          List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
      · have ht : t < m := hgwf.1
        cases hgwf.2
        have hcnt : instHadamardCount asGate (inst :: gs) = instHadamardCount asGate gs + 1 := by
          simp [instHadamardCount, hcls]
        have hterm (c : Bool) (π' : Fin (instHadamardCount asGate gs) → Bool) :
            instTerm asGate qAction (inst :: gs) (List.ofFn x) (List.ofFn y) σ
              (List.ofFn (Fin.cons c π' : Fin (instHadamardCount asGate gs + 1) → Bool)) =
            instTerm asGate qAction gs (List.ofFn (Function.update x ⟨t, ht⟩ c)) (List.ofFn y)
              (σ ^^ (x ⟨t, ht⟩ && c)) (List.ofFn π') := by
          simp only [instTerm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons,
            instPathStep, hcls, pathStep, List.headD_cons, List.tail_cons,
            List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rw [hrun, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, map_sum, hcnt,
          ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
          WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Fin.consEquiv_apply, hterm, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        have hih := ih hgs' (Function.update x ⟨t, ht⟩ c) (σ ^^ (x ⟨t, ht⟩ && c))
        rw [Circuit.run, hsgn_mul] at hih
        rw [pow_succ]
        linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * hih

include hqEval in
private theorem length_foldl_instPathStep_of_length (gs : List Inst)
    (hgs : ∀ inst ∈ gs, instWf inst) (s π : List Bool) (σ : Bool) (hs : s.length = m) :
    (gs.foldl (instPathStep asGate qAction) (s, π, σ)).1.length = m := by
  induction gs generalizing s π σ with
  | nil => exact hs
  | cons inst gs ih =>
    have hgs' : ∀ i ∈ gs, instWf i := fun i hi => hgs i (List.mem_cons_of_mem _ hi)
    have hwf := hgs inst List.mem_cons_self
    simp only [List.foldl_cons, instPathStep]
    cases hg : asGate inst with
    | some g =>
      obtain ⟨_ | _, _, _⟩ := g <;> simp only [pathStep] <;> exact ih hgs' _ _ _ (by simp [hs])
    | none =>
      obtain ⟨_, _, hq⟩ := hqEval inst hg hwf
      have hz : List.ofFn (fun i : Fin m => s[i.val]'(hs ▸ i.isLt)) = s :=
        List.ext_getElem (by simp [hs]) fun i _ _ => by simp
      obtain ⟨z', hz', -⟩ := hq _
      exact ih hgs' _ _ _ (by rw [← hz, ← hz', List.length_ofFn])

include hGate hqEval in
/-- **Projected overlaps of classified circuits equal `instOnesPairGap / 2^h`**: for any well-formed
list of real elementary gates and monomial oracle queries (`|z⟩ ↦ (±1) |z'⟩`), the overlap of the
final states from `x` and `x'` on `onesAt m S` equals `instOnesPairGap / 2^h`. -/
theorem sum_onesAt_star_run_inst_mul_run
    (S : List ℕ) (gs : List Inst) (hgs : ∀ inst ∈ gs, instWf inst) (x x' : Fin m → Bool) :
    ∑ y ∈ onesAt m S,
        star ((Circuit.run (gs.filterMap toPlaced) x).ofLp y) *
        (Circuit.run (gs.filterMap toPlaced) x').ofLp y =
      (instOnesPairGap asGate qAction S gs (List.ofFn x) (List.ofFn x') : ℂ) /
        2 ^ instHadamardCount asGate gs := by
  have hamp (z y : Fin m → Bool) :
      (Circuit.run (gs.filterMap toPlaced) z).ofLp y =
      (instPathGap asGate qAction gs (List.ofFn z) (List.ofFn y) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ instHadamardCount asGate gs := by
    have h := sgn_mul_run_inst_apply qAction hGate hqEval gs hgs z y false
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [h, instPathGap, Int.cast_sum]
    rfl
  have hr : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ instHadamardCount asGate gs *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ instHadamardCount asGate gs =
      1 / 2 ^ instHadamardCount asGate gs := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp
  have hterm (π π' : Fin (instHadamardCount asGate gs) → Bool) :
      ∑ y ∈ onesAt m S,
        (match instPathRun asGate qAction gs (List.ofFn x) (List.ofFn π) with
          | (s, σ) => if s = List.ofFn y then (if σ then (-1 : ℤ) else 1) else 0) *
        (match instPathRun asGate qAction gs (List.ofFn x') (List.ofFn π') with
          | (s', σ') => if s' = List.ofFn y then (if σ' then (-1 : ℤ) else 1) else 0) =
      match instPathRun asGate qAction gs (List.ofFn x) (List.ofFn π),
            instPathRun asGate qAction gs (List.ofFn x') (List.ofFn π') with
      | (s, σ), (s', σ') =>
        if s = s' ∧ (S.all fun j => s.getD j false) = true then
          (if σ ^^ σ' then (-1 : ℤ) else 1) else 0 := by
    have hs : (instPathRun asGate qAction gs (List.ofFn x) (List.ofFn π)).1.length = m := by
      have hlen := length_foldl_instPathStep_of_length qAction hqEval gs hgs (List.ofFn x)
        (List.ofFn π) false List.length_ofFn
      unfold instPathRun
      rcases h : gs.foldl (instPathStep asGate qAction) (List.ofFn x, List.ofFn π, false) with
        ⟨_, _, _⟩
      rwa [h] at hlen
    rcases hr₁ : instPathRun asGate qAction gs (List.ofFn x) (List.ofFn π) with ⟨s, σ⟩
    rcases hr₂ : instPathRun asGate qAction gs (List.ofFn x') (List.ofFn π') with ⟨s', σ'⟩
    rw [hr₁] at hs
    dsimp only at hs ⊢
    let y₀ : Fin m → Bool := fun i => s.getD i false
    have hs₀ : s = List.ofFn y₀ := List.ext_getElem (by simp [hs])
      fun i h₁ _ => by simp [y₀, List.getD_eq_getElem?_getD, h₁]
    have hiff (y : Fin m → Bool) : s = List.ofFn y ↔ y = y₀ := by
      rw [hs₀, List.ofFn_inj, eq_comm]
    simp only [hiff, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (onesAt m S) y₀]
    have hacc : y₀ ∈ onesAt m S ↔ (S.all fun j => s.getD j false) = true := by
      simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, y₀]
      refine forall₂_congr fun j _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
      by_contra hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show s.length ≤ j by omega)] at h
    by_cases h₀ : y₀ ∈ onesAt m S
    · simp only [h₀, ite_true, ← hs₀, hacc.mp h₀, and_true]
      rcases eq_or_ne s s' with rfl | hss
      · cases σ <;> cases σ' <;> simp
      · simp [hss, Ne.symm hss]
    · simp only [h₀, ite_false, mt hacc.mpr h₀, Bool.false_eq_true, and_false]
  have hsum :
      ∑ y ∈ onesAt m S,
          instPathGap asGate qAction gs (List.ofFn x) (List.ofFn y) *
            instPathGap asGate qAction gs (List.ofFn x') (List.ofFn y) =
        instOnesPairGap asGate qAction S gs (List.ofFn x) (List.ofFn x') := by
    sum_ring [instPathGap, instOnesPairGap, ← hterm]
  rw [div_eq_mul_one_div, ← hr]
  sum_ring [hamp, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, map_intCast,
    ← hsum, Int.cast_sum, Int.cast_mul]

include hGate hqEval in
/-- **Measurement probabilities of classified circuits equal `instOnesPairGap / 2^h`**: the
diagonal (`x' = x`) specialization of `sum_onesAt_star_run_inst_mul_run`. -/
theorem measureProb_onesAt_inst_eq_pairGap
    (S : List ℕ) (gs : List Inst) (hgs : ∀ inst ∈ gs, instWf inst) (x : Fin m → Bool) :
    measureProb (Circuit.run (gs.filterMap toPlaced) x) (onesAt m S) =
      (instOnesPairGap asGate qAction S gs (List.ofFn x) (List.ofFn x) : ℝ) /
        2 ^ instHadamardCount asGate gs := by
  have hre := congrArg Complex.re
    (sum_onesAt_star_run_inst_mul_run qAction hGate hqEval S gs hgs x x)
  rw [Complex.re_sum] at hre
  have hlhs :
      ∑ y ∈ onesAt m S,
        (star ((Circuit.run (gs.filterMap toPlaced) x).ofLp y) *
          (Circuit.run (gs.filterMap toPlaced) x).ofLp y).re =
      measureProb (Circuit.run (gs.filterMap toPlaced) x) (onesAt m S) := by
    unfold measureProb
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs :
      ((instOnesPairGap asGate qAction S gs (List.ofFn x) (List.ofFn x) : ℂ) /
        2 ^ instHadamardCount asGate gs).re =
      (instOnesPairGap asGate qAction S gs (List.ofFn x) (List.ofFn x) : ℝ) /
        2 ^ instHadamardCount asGate gs := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hre

end ClassifiedPathSum

/-! ### Specialization to Hadamard–Toffoli circuits -/

private theorem instHadamardCount_some (gs : List GateCode) :
    instHadamardCount some gs = hadamardCount gs :=
  (hadamardCount_eq_countP gs).symm

/-- **Amplitudes are path sums**: for well-formed codes, the amplitude `⟨y|C|x⟩` of the decoded
circuit is the amplitude gap `pathGap` divided by `√2^h`, where `h` counts the Hadamard gates. -/
theorem run_ofCodes_apply (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x y : Fin m → Bool) :
    (Circuit.run (Circuit.ofCodes m gs) x).ofLp y =
      (pathGap gs (List.ofFn x) (List.ofFn y) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hadamardCount gs := by
  have h := sgn_mul_run_inst_apply (asGate := some) (toPlaced := GateCode.toPlacedGate? m)
    (instWf := GateCode.WellFormed m) (fun _ s => (s, false))
    (fun _ _ hg hwf => ⟨Option.some.inj hg ▸ hwf, Option.some.inj hg ▸ rfl⟩)
    (fun _ hnone => by simp at hnone) gs hgs x y false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
  have hcnt := instHadamardCount_some gs
  rw [Circuit.ofCodes, h, hcnt]
  congr 1
  rw [pathGap, Int.cast_sum]
  generalize hadamardCount gs = n at *
  subst hcnt
  rfl

/-- **Probabilities are projected gaps over `2^h`**: for well-formed codes, the probability that
every qubit of `S` reads `1` is `onesGap S` divided by `2^h`, where `h` counts the Hadamard
gates. -/
theorem onesProb_eq_onesGap (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed m) (S : List ℕ)
    (x : List Bool) :
    onesProb m gs S x =
      (onesGap S gs (List.ofFn (inputState m x)) : ℝ) / 2 ^ hadamardCount gs := by
  have h := measureProb_onesAt_inst_eq_pairGap (asGate := some)
    (toPlaced := GateCode.toPlacedGate? m) (instWf := GateCode.WellFormed m)
    (fun _ s => (s, false))
    (fun _ _ hg hwf => ⟨Option.some.inj hg ▸ hwf, Option.some.inj hg ▸ rfl⟩)
    (fun _ hnone => by simp at hnone)
    S gs hgs (inputState m x)
  rw [onesProb, Circuit.ofCodes, h]
  have hcnt := instHadamardCount_some gs
  rw [hcnt]
  congr 2
  unfold instOnesPairGap onesGap onesTerm
  generalize hadamardCount gs = n at *
  subst hcnt
  rfl

/-- **The acceptance probability is a gap over `2^h`**: for well-formed codes on `m` qubits, the
acceptance probability is `acceptGap` divided by `2^h`, where `h` counts the Hadamard gates. -/
theorem acceptProb_eq_acceptGap (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x : List Bool) :
    acceptProb m gs x =
      (acceptGap gs (List.ofFn (inputState m x)) : ℝ) / 2 ^ hadamardCount gs := by
  rw [acceptGap, acceptProb_eq_onesProb, onesProb_eq_onesGap gs hgs]

/-- **Overlaps are projected pair gaps over `2^h`**: for well-formed codes, the overlap
`∑_{y ∈ onesAt m S} conj ⟨y|C|x⟩ ⟨y|C|x'⟩` of the final states from the basis states `x` and `x'` on
the outcomes in which every qubit of `S` reads `1` is `onesPairGap S` divided by `2^h`. The
amplitudes are real, so no conjugate remains on the right. -/
theorem sum_onesAt_star_run_mul_run (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (S : List ℕ) (x x' : Fin m → Bool) :
    ∑ y ∈ onesAt m S, star ((Circuit.run (Circuit.ofCodes m gs) x).ofLp y) *
        (Circuit.run (Circuit.ofCodes m gs) x').ofLp y =
      (onesPairGap S gs (List.ofFn x) (List.ofFn x') : ℂ) / 2 ^ hadamardCount gs := by
  have h := sum_onesAt_star_run_inst_mul_run (asGate := some)
    (toPlaced := GateCode.toPlacedGate? m) (instWf := GateCode.WellFormed m)
    (fun _ s => (s, false))
    (fun _ _ hg hwf => ⟨Option.some.inj hg ▸ hwf, Option.some.inj hg ▸ rfl⟩)
    (fun _ hnone => by simp at hnone)
    S gs hgs x x'
  rw [Circuit.ofCodes, h]
  have hcnt := instHadamardCount_some gs
  rw [hcnt]
  congr 2
  unfold instOnesPairGap onesPairGap onesPairTerm
  generalize hadamardCount gs = n at *
  subst hcnt
  rfl

/-- **A projected gap is a count between `0` and `2 ^ h`** for well-formed codes on the register
`X`, since it is `2 ^ h` times a probability. -/
theorem onesGap_nonneg_and_le (S : List ℕ) {X : List Bool} (gs : List GateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed X.length) :
    0 ≤ onesGap S gs X ∧ onesGap S gs X ≤ 2 ^ hadamardCount gs := by
  have h := onesProb_eq_onesGap gs hgs S X
  rw [ofFn_inputState le_rfl, Nat.sub_self, List.replicate_zero, List.append_nil] at h
  have h0 : (0 : ℝ) ≤ onesGap S gs X :=
    ((div_nonneg_iff.mp (h ▸ onesProb_nonneg X.length gs S X)).resolve_right
      fun hc => hc.2.not_gt (by positivity)).1
  have h1 : (onesGap S gs X : ℝ) ≤ 2 ^ hadamardCount gs :=
    (div_le_one (by positivity)).mp (h ▸ onesProb_le_one X.length gs S X)
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- **The projected gap of no condition is `2 ^ h`**, the squared norm of the final state. -/
theorem onesGap_nil_eq_two_pow {X : List Bool} (gs : List GateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed X.length) :
    onesGap [] gs X = 2 ^ hadamardCount gs := by
  have h := onesProb_eq_onesGap gs hgs [] X
  rw [ofFn_inputState le_rfl, Nat.sub_self, List.replicate_zero, List.append_nil,
    onesProb_nil, eq_div_iff (by positivity), one_mul] at h
  exact_mod_cast h.symm

end Cslib.Quantum
