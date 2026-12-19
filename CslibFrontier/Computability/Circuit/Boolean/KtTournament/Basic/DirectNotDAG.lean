/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic.TopoDAG
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Direct negation-dependency DAGs, transition bounds, and single-output `K_t` necessity

Defines monotone and strictly increasing chains (`MonoChain`, `StrictMonoChain`), the direct
monotone-only negation-dependency DAG `directNotDAG p` of a canonical De Morgan program, joint
anti-monotonicity of negation gates (`evalNot_anti_of_inNbrs`), minimal flip and drop step bounds
(`card_minFlipSteps_le_capAt`, `card_dropSteps_le_inNbrs`, `one_add_trChain_le_phiCap`), and
single-output `K_t` necessity (`directNotDAG_eq_completeDAG_of_decrease`,
`circuit_directNotDAG_eq_completeDAG_of_decrease`).

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.MonoChain`, `StrictMonoChain`, `canonicalChain`: monotone
  and strictly increasing chains in `{0, 1} ^ n`.
* `Cslib.Circuits.Boolean.KtTournament.evalNot`, `nu`, `reachMonPass`, `directNotDAG`: negation
  profiles and direct monotone-only negation-dependency DAG `G_dir(p)`.
* `Cslib.Circuits.Boolean.KtTournament.trChain`, `minFlipSteps`, `dropSteps`, `decreaseOn`: chain
  transitions, minimal flip steps, `true → false` drop steps, and function decrease.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.evalNot_anti_of_inNbrs`: joint anti-monotonicity of each
  negation gate in `(x, bᵢ(x))`.
* `Cslib.Circuits.Boolean.KtTournament.card_dropSteps_le_inNbrs`: direct-predecessor drop bound
  for `1 → 0` transitions of each negation gate.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_phiCap`: universal circuit transition
  upper bound `1 + trChain p X ≤ (directNotDAG p).phiCap`.
* `Cslib.Circuits.Boolean.KtTournament.directNotDAG_eq_completeDAG_of_decrease`,
  `circuit_directNotDAG_eq_completeDAG_of_decrease`: single-output `K_t` necessity.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (Doklady)][Markov1957]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### Monotone chains in `{0, 1} ^ n` -/

/-- A monotone chain `x₀ ≤ x₁ ≤ ⋯ ≤ xₘ` in `{0, 1} ^ n`. -/
structure MonoChain (n m : ℕ) where
  /-- Points of the chain. -/
  pts : Fin (m + 1) → (Fin n → Bool)
  /-- Coordinatewise monotonicity at every step. -/
  mono : ∀ r : Fin m, ∀ i : Fin n, pts r.castSucc i ≤ pts r.succ i

/-- A strictly increasing chain `x₀ < x₁ < ⋯ < xₘ` in `{0, 1} ^ n`. -/
structure StrictMonoChain (n m : ℕ) extends MonoChain n m where
  /-- Strict increase at every step. -/
  strict : ∀ r : Fin m, pts r.castSucc ≠ pts r.succ

/-- Canonical strictly increasing chain of length `n` flipping coordinates `0, 1, ..., n - 1`. -/
@[expose] def canonicalChain (n : ℕ) : StrictMonoChain n n where
  pts r i := decide (i.val < r.val)
  mono r i := by
    by_cases h : i.val < r.val
    · simp [h, show i.val < r.val + 1 by omega]
    · simp [h]
  strict r h := by
    have hval := congrFun h ⟨r.val, r.isLt⟩
    simp at hval

instance (n : ℕ) : Inhabited (StrictMonoChain n n) := ⟨canonicalChain n⟩
instance (n : ℕ) : Inhabited (MonoChain n n) := ⟨(canonicalChain n).toMonoChain⟩

theorem MonoChain.mono_le {n m : ℕ} (X : MonoChain n m) {a b : Fin (m + 1)} (hab : a.val ≤ b.val)
    (i : Fin n) : X.pts a i ≤ X.pts b i :=
  (Fin.monotone_iff_le_succ (f := fun r => X.pts r i)).mpr (fun r => X.mono r i)
    (Fin.le_def.mpr hab)

/-! ### Direct monotone-only negation-dependency DAG -/

variable {n g : ℕ}

/-- Value of the `i`-th negation gate of `p` on input `x`. -/
@[expose] def evalNot (p : Program Boolean.signature n g) (x : BitString n)
    (i : Fin p.notCount) : Bool :=
  p.eval Boolean.interpretation x (p.notGate i)

/-- Negation-gate output profile `ν(x) ∈ {0, 1} ^ t`. -/
@[expose] def nu (p : Program Boolean.signature n g) (x : BitString n) : Fin p.notCount → Bool :=
  evalNot p x

/-- Single-pass bottom-up pass for `(p, target)`: returns `(wireReach, notArgReach)` where
`wireReach : Vector Bool g` records monotone reachability from gate `target` to every gate of `p`,
and `notArgReach : List Bool` records monotone reachability from `target` to the input wire of
each `.not` gate of `p` in topological order. -/
@[expose] def reachMonPass {n : ℕ} :
    {g : ℕ} → Program Boolean.signature n g → ℕ → Vector Bool g × List Bool
  | _, .empty, _ => (#v[], [])
  | g + 1, .gate p line, target =>
    let res := reachMonPass p target
    let prior := res.1
    let wireVal : Wire n g → Bool := Wire.elim (fun _ => false) (fun j => prior[j])
    match line.op, line.wires with
    | .const _, _ => (prior.push false, res.2)
    | .not, ws => (prior.push (decide (g = target)), res.2 ++ [wireVal (ws 0)])
    | .and, ws => (prior.push (wireVal (ws 0) || wireVal (ws 1)), res.2)
    | .or, ws => (prior.push (wireVal (ws 0) || wireVal (ws 1)), res.2)

/-- Length of the `.not`-argument reachability list returned by `reachMonPass` equals `p.notCount`.
-/
@[simp, scoped grind =] theorem length_reachMonPass_snd (p : Program Boolean.signature n g)
    (target : ℕ) : (reachMonPass p target).2.length = p.notCount := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rcases line with ⟨op, ws⟩
    cases op <;> simp [reachMonPass, ih]

private def reachMonWire (p : Program Boolean.signature n g) (target : ℕ) : Wire n g → Bool :=
  Wire.elim (fun _ => false) (fun k => (reachMonPass p target).1[k])

@[local simp] private theorem reachMonWire_input (p : Program Boolean.signature n g)
    (target : ℕ) (i : Fin n) : reachMonWire p target (.input i) = false := rfl

@[local simp] private theorem reachMonWire_gate_castSucc (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (target : ℕ) (w : Wire n g) :
    reachMonWire (p.gate line) target w.castSucc = reachMonWire p target w := by
  cases w with
  | input _ => rfl
  | gate j =>
    rcases line with ⟨op, ws⟩
    cases op <;> simp [reachMonWire, reachMonPass]

@[local simp] private theorem reachMonWire_gate_last (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (target : ℕ) :
    reachMonWire (p.gate line) target (.gate (Fin.last g)) =
      match line.op, line.wires with
      | .const _, _ => false
      | .not, _ => decide (g = target)
      | .and, ws => reachMonWire p target (ws 0) || reachMonWire p target (ws 1)
      | .or, ws => reachMonWire p target (ws 0) || reachMonWire p target (ws 1) := by
  rcases line with ⟨op, ws⟩
  cases op <;> simp [reachMonWire, reachMonPass]

private theorem reachMonWire_le (p : Program Boolean.signature n g) {target : ℕ} {k : Fin g} :
    reachMonWire p target (.gate k) = true → target ≤ k.val := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun k' h => ih (by
      simpa only [← Wire.castSucc_gate, reachMonWire_gate_castSucc] using h)) k
    rcases line with ⟨op, ws⟩
    cases op with
    | const _ => simp
    | not =>
      simp only [reachMonWire_gate_last, decide_eq_true_eq, Fin.val_last]
      omega
    | and | or =>
      simp only [reachMonWire_gate_last, Bool.or_eq_true, Fin.val_last]
      have harg (w : Wire n g) (h : reachMonWire p target w = true) : target ≤ g := by
        cases w with
        | input _ => simp at h
        | gate j => exact le_trans (ih h) (Nat.le_of_lt j.isLt)
      rintro (h | h) <;> exact harg _ h

private theorem mapWires_castSucc_eq_not {n g : ℕ} {l : Line Boolean.signature n g}
    {ws : Fin 1 → Wire n (g + 1)} (hl : l.mapWires Wire.Renaming.castSucc = ⟨.not, ws⟩) :
    ∃ ws₀ : Fin 1 → Wire n g, l = ⟨.not, ws₀⟩ ∧ ws 0 = (ws₀ 0).castSucc := by
  rcases l with ⟨op₀, ws₀⟩
  have hop₀ : op₀ = .not := by simpa [Line.mapWires] using congrArg Line.op hl
  subst hop₀
  refine ⟨ws₀, rfl, ?_⟩
  have := congrArg (fun l : Line Boolean.signature n (g + 1) =>
    match l with | ⟨.not, w⟩ => w 0 | _ => .gate (Fin.last g)) hl
  simpa [Line.mapWires] using this.symm

private theorem getElem_reachMonPass_snd (p : Program Boolean.signature n g) (target : ℕ)
    (i : Fin p.notCount) {ws : Fin 1 → Wire n g} (hl : p.lines (p.notGate i) = ⟨.not, ws⟩) :
    (reachMonPass p target).2[i.val]'(by rw [length_reachMonPass_snd]; exact i.isLt) =
      reachMonWire p target (ws 0) := by
  induction p with
  | empty => exact Fin.elim0 i
  | @gate g p line ih =>
    have hstep {i' : Fin p.notCount} (hgate : (p.gate line).notGate i = (p.notGate i').castSucc)
        (hhl : (p.gate line).lines ((p.gate line).notGate i) = ⟨.not, ws⟩) :
        (reachMonPass p target).2[i'.val]'(by rw [length_reachMonPass_snd]; exact i'.isLt) =
          reachMonWire (p.gate line) target (ws 0) := by
      rw [hgate, Program.lines_gate_castSucc] at hhl
      obtain ⟨ws₀, hl₀, hw0⟩ := mapWires_castSucc_eq_not hhl
      rw [hw0, reachMonWire_gate_castSucc]
      exact ih i' hl₀
    rcases line with ⟨op, ws'⟩
    cases op with
    | const c | and | or => exact hstep (by simp [Program.notGate, Program.notList]) hl
    | not =>
      by_cases hlt : i.val < p.notCount
      · simp only [reachMonPass]
        rw [List.getElem_append_left (by rw [length_reachMonPass_snd]; exact hlt)]
        exact hstep (i' := ⟨i.val, hlt⟩) (by
          simp only [Program.notGate, Program.notList]
          rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]) hl
      · have hi_eq : i.val = p.notCount := by
          have := i.isLt
          simp only [Program.notCount_gate, Boolean.notCost_not] at this
          omega
        have hgate : (p.gate ⟨.not, ws'⟩).notGate i = Fin.last g := by
          simp only [Program.notGate, Program.notList]
          rw [List.getElem_append_right (by simp [hi_eq])]
          simp [hi_eq]
        rw [hgate, Program.lines_gate_last] at hl
        obtain ⟨_, hl₀, hw0⟩ := mapWires_castSucc_eq_not hl
        cases hl₀
        simp only [hw0, reachMonWire_gate_castSucc, reachMonPass]
        rw [List.getElem_append_right (by rw [length_reachMonPass_snd]; omega)]
        simp [hi_eq, reachMonWire]

/-- Direct monotone-only negation-dependency DAG `G_dir(p)` of a De Morgan program `p`. -/
@[expose] def directNotDAG (p : Program Boolean.signature n g) : TopoDAG p.notCount where
  edge j i :=
    (reachMonPass p (p.notGate j).val).2[i.val]'(by rw [length_reachMonPass_snd]; exact i.isLt)
  edge_lt j i h := by
    have his := p.op_lines_notGate i
    rcases hline : p.lines (p.notGate i) with ⟨op, ws⟩
    rw [hline] at his
    cases his
    rw [getElem_reachMonPass_snd p (p.notGate j).val i hline] at h
    cases hw : ws 0 with
    | input _ => simp [hw] at h
    | gate k =>
      rw [hw] at h
      have hlt_k : k.val < (p.notGate i).val := by
        have hlt' := p.lt_of_lines_wires_eq_gate (p.notGate i)
        rw [hline] at hlt'
        exact hlt' 0 k hw
      have hlt : (p.notGate j).val < (p.notGate i).val :=
        Nat.lt_of_le_of_lt (reachMonWire_le p h) hlt_k
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · exact lt_irrefl _ (Fin.ext heq ▸ hlt)
      · exact lt_irrefl _ (Nat.lt_trans hlt (p.notGate_strictMono hgt))

private theorem trace_mono_of_reachMon_aux (p : Program Boolean.signature n g)
    {x y : BitString n} (hxy : ∀ k : Fin n, x k ≤ y k) {w : Wire n g}
    (hnu : ∀ k : Fin g, (p.lines k).op = .not → reachMonWire p k.val w = true →
      p.eval Boolean.interpretation x k ≤ p.eval Boolean.interpretation y k) :
    p.trace Boolean.interpretation x w ≤ p.trace Boolean.interpretation y w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hxy i
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    have hlift (w' : Wire n g)
        (himp : ∀ k : Fin g, reachMonWire p k.val w' = true →
          reachMonWire (p.gate line) k.val w = true) :
        p.trace Boolean.interpretation x w' ≤ p.trace Boolean.interpretation y w' :=
      ih fun k hk hr => by
        have h := hnu k.castSucc
          (by simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hk) (himp k hr)
        simpa only [Program.eval_gate_castSucc] using h
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact hlift w' fun k hr => by
        simpa only [reachMonWire_gate_castSucc, Fin.val_castSucc] using hr
    | last =>
      change (p.gate line).eval Boolean.interpretation x (Fin.last g) ≤
        (p.gate line).eval Boolean.interpretation y (Fin.last g)
      rcases line with ⟨op, ws⟩
      cases op with
      | const b =>
        simp only [Program.eval_gate_last, Line.eval, Boolean.interpretation, Bool.le_refl]
      | not => exact hnu (Fin.last g) (by simp) (by simp)
      | and | or =>
        have h0 := hlift (ws 0) fun k hr => by simp [hr]
        have h1 := hlift (ws 1) fun k hr => by simp [hr]
        have hbool : ∀ a b c d : Bool, a ≤ c → b ≤ d →
            (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide
        first
          | simpa only [Program.eval_gate_last, Line.eval, Boolean.interpretation,
              Function.comp_apply, Program.trace] using (hbool _ _ _ _ h0 h1).1
          | simpa only [Program.eval_gate_last, Line.eval, Boolean.interpretation,
              Function.comp_apply, Program.trace] using (hbool _ _ _ _ h0 h1).2

private theorem trace_mono_of_reachMon (p : Program Boolean.signature n g) {x y : BitString n}
    (hxy : ∀ k : Fin n, x k ≤ y k) {w : Wire n g}
    (hnu : ∀ q : Fin p.notCount, reachMonWire p (p.notGate q).val w = true →
      evalNot p x q ≤ evalNot p y q) :
    p.trace Boolean.interpretation x w ≤ p.trace Boolean.interpretation y w :=
  trace_mono_of_reachMon_aux p hxy fun k hk hreach => by
    obtain ⟨q, rfl⟩ := p.exists_notGate_of_op_eq_not hk
    exact hnu q hreach

/-- Joint anti-monotonicity of each negation gate in `(x, bᵢ(x))`. -/
theorem evalNot_anti_of_inNbrs (p : Program Boolean.signature n g) {x y : BitString n}
    (hxy : ∀ k : Fin n, x k ≤ y k) {i : Fin p.notCount}
    (hb : ∀ u : Fin p.notCount, (directNotDAG p).edge u i = true →
      evalNot p x u ≤ evalNot p y u) :
    evalNot p y i ≤ evalNot p x i := by
  have his := p.op_lines_notGate i
  rcases hl : p.lines (p.notGate i) with ⟨op, ws⟩
  rw [hl] at his
  cases his
  have hchild := trace_mono_of_reachMon p hxy (w := ws 0) fun u hu => hb u (by
    change (reachMonPass p (p.notGate u).val).2[i.val]'(by
      rw [length_reachMonPass_snd]; exact i.isLt) = true
    rw [getElem_reachMonPass_snd p (p.notGate u).val i hl, hu])
  have hnot : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide
  unfold evalNot
  rw [p.eval_of_lines_not hl x, p.eval_of_lines_not hl y]
  exact hnot _ _ hchild

/-! ### Chain transitions, minimal flip steps, and coupled saturation bound -/

/-- Number of `ν`-transitions of `p` along a monotone chain `X`. -/
def trChain (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ))).card

/-- Unfolding lemma for `trChain`. -/
theorem trChain_eq (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m) :
    trChain p X =
      (Finset.univ.filter (fun r : Fin m =>
        nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ))).card := by
  rfl

/-- Steps `r` where `vᵢ` flips while all strict transitive ancestors of `vᵢ` stay constant. -/
def minFlipSteps (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) : Finset (Fin m) :=
  Finset.univ.filter (fun r : Fin m =>
    evalNot p (X.pts r.castSucc) i ≠ evalNot p (X.pts r.succ) i ∧
    ∀ u : Fin p.notCount, (directNotDAG p).anc u i = true →
      evalNot p (X.pts r.castSucc) u = evalNot p (X.pts r.succ) u)

/-- Membership characterization for `minFlipSteps`. -/
@[simp, scoped grind =]
theorem mem_minFlipSteps {p : Program Boolean.signature n g} {m : ℕ} {X : MonoChain n m}
    {i : Fin p.notCount} {r : Fin m} :
    r ∈ minFlipSteps p X i ↔
      evalNot p (X.pts r.castSucc) i ≠ evalNot p (X.pts r.succ) i ∧
      ∀ u : Fin p.notCount, (directNotDAG p).anc u i = true →
        evalNot p (X.pts r.castSucc) u = evalNot p (X.pts r.succ) u := by
  simp only [minFlipSteps, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Steps `r` where `vᵢ` drops from `true` to `false`. -/
def dropSteps (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) : Finset (Fin m) :=
  Finset.univ.filter (fun r : Fin m =>
    evalNot p (X.pts r.castSucc) i = true ∧ evalNot p (X.pts r.succ) i = false)

/-- Membership characterization for `dropSteps`. -/
@[simp, scoped grind =]
theorem mem_dropSteps {p : Program Boolean.signature n g} {m : ℕ} {X : MonoChain n m}
    {i : Fin p.notCount} {r : Fin m} :
    r ∈ dropSteps p X i ↔
      evalNot p (X.pts r.castSucc) i = true ∧ evalNot p (X.pts r.succ) i = false := by
  simp only [dropSteps, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every minimal flip step of negation gate `i` is a `true → false` drop step. -/
theorem minFlipSteps_subset_dropSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) : minFlipSteps p X i ⊆ dropSteps p X i := by
  intro r hr
  rcases mem_minFlipSteps.mp hr with ⟨hne, hanc⟩
  have hanti : evalNot p (X.pts r.succ) i ≤ evalNot p (X.pts r.castSucc) i :=
    evalNot_anti_of_inNbrs p (X.mono r) fun u hu => by rw [hanc u (TopoDAG.anc_of_edge hu)]
  rw [mem_dropSteps]
  cases h1 : evalNot p (X.pts r.castSucc) i <;> cases h2 : evalNot p (X.pts r.succ) i <;>
    simp_all [Bool.le_iff_imp]

/-- The number of minimal flip steps of `i` is at most its number of drop steps. -/
theorem card_minFlipSteps_le_dropSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ (dropSteps p X i).card :=
  Finset.card_le_card (minFlipSteps_subset_dropSteps p X i)

/-- Every `ν`-transition belongs to `minFlipSteps` of its least flipping negation gate. -/
theorem trChain_le_sum_minFlipSteps (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) :
    trChain p X ≤ ∑ i : Fin p.notCount, (minFlipSteps p X i).card := by
  refine (Finset.card_le_card fun r hr => ?_).trans Finset.card_biUnion_le
  have hne : nu p (X.pts r.castSucc) ≠ nu p (X.pts r.succ) := (Finset.mem_filter.mp hr).2
  have hex : ∃ k : ℕ, ∃ hk : k < p.notCount,
      evalNot p (X.pts r.castSucc) ⟨k, hk⟩ ≠ evalNot p (X.pts r.succ) ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun q => hall q.val q.isLt)
  classical
  obtain ⟨hk₀, hflip⟩ := Nat.find_spec hex
  refine Finset.mem_biUnion.mpr ⟨⟨Nat.find hex, hk₀⟩, Finset.mem_univ _,
    mem_minFlipSteps.mpr ⟨hflip, fun u hu => ?_⟩⟩
  have hmin := Nat.find_min hex (TopoDAG.anc_lt hu)
  push Not at hmin
  exact hmin u.isLt

private theorem card_le_one_add_of_between {m : ℕ} (S T : Finset (Fin m))
    (hbet : ∀ a ∈ S, ∀ b ∈ S, a.val < b.val → ∃ s ∈ T, a.val < s.val ∧ s.val < b.val) :
    S.card ≤ 1 + T.card := by
  induction S using Finset.induction_on_max generalizing T with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem fun h => lt_irrefl a (ha a h)]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨s, hsT, hms, hsa⟩ := hbet (S.max' hne)
        (Finset.mem_insert_of_mem (Finset.max'_mem S hne)) a
        (Finset.mem_insert_self a S) (ha _ (Finset.max'_mem S hne))
      have hih := ih (T.erase s) fun x hx y hy hxy => by
        obtain ⟨t, htT, hxt, hty⟩ := hbet x (Finset.mem_insert_of_mem hx) y
          (Finset.mem_insert_of_mem hy) hxy
        have hys : y.val < s.val := lt_of_le_of_lt (Finset.le_max' S y hy) hms
        exact ⟨t, Finset.mem_erase.mpr ⟨fun h => by subst h; omega, htT⟩, hxt, hty⟩
      have hcard := Finset.card_erase_add_one hsT
      omega

/-- Between any `r₁ < r₂` with `evalNot (r₁ + 1) i = false` and `evalNot r₂ i = true`, some step
`s` with `r₁ < s < r₂` sees a `0 → 1` rise of `vᵢ`. -/
theorem exists_rise_between (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) {r₁ r₂ : Fin m} (hlt : r₁.val < r₂.val)
    (hf : evalNot p (X.pts r₁.succ) i = false) (ht : evalNot p (X.pts r₂.castSucc) i = true) :
    ∃ s : Fin m, r₁.val < s.val ∧ s.val < r₂.val ∧
      evalNot p (X.pts s.castSucc) i = false ∧ evalNot p (X.pts s.succ) i = true := by
  by_contra hall
  push Not at hall
  suffices h : ∀ k (hk : k ≤ r₂.val), r₁.val + 1 ≤ k →
      evalNot p (X.pts ⟨k, by omega⟩) i = false by
    exact Bool.noConfusion ((h r₂.val le_rfl hlt).symm.trans ht)
  intro k hk hge
  induction k, hge using Nat.le_induction with
  | base => exact hf
  | succ k hge ih =>
    have hprev := ih (by omega)
    cases hcur : evalNot p (X.pts ⟨k + 1, by omega⟩) i with
    | false => rfl
    | true =>
      exact absurd hcur (hall ⟨k, by omega⟩ (Nat.lt_of_succ_le hge) (Nat.lt_of_succ_le hk) hprev)

/-- Each minimal flip of `i` is separated from the next by a minimal flip of a strict ancestor. -/
theorem card_minFlipSteps_le_anc (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤
      1 + ∑ u ∈ (directNotDAG p).ancFinset i, (minFlipSteps p X u).card := by
  refine (card_le_one_add_of_between _ (((directNotDAG p).ancFinset i).biUnion (minFlipSteps p X))
      fun r₁ hr₁ r₂ hr₂ hlt => ?_).trans (Nat.add_le_add_left Finset.card_biUnion_le 1)
  obtain ⟨s, hs1, hs2, hsf, hst⟩ := exists_rise_between p X i hlt
    (mem_dropSteps.mp (minFlipSteps_subset_dropSteps p X i hr₁)).2
    (mem_dropSteps.mp (minFlipSteps_subset_dropSteps p X i hr₂)).1
  have hex : ∃ k : ℕ, ∃ hk : k < p.notCount,
      (directNotDAG p).anc ⟨k, hk⟩ i = true ∧
      evalNot p (X.pts s.castSucc) ⟨k, hk⟩ ≠ evalNot p (X.pts s.succ) ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    have hanti := evalNot_anti_of_inNbrs p (X.mono s) (i := i) fun u hu => by
      rw [hall u.val u.isLt (TopoDAG.anc_of_edge hu)]
    rw [hst, hsf] at hanti
    exact absurd (hanti rfl) Bool.noConfusion
  classical
  obtain ⟨hk₀, hanc_k₀, hflip_k₀⟩ := Nat.find_spec hex
  refine ⟨s, Finset.mem_biUnion.mpr ⟨⟨Nat.find hex, hk₀⟩, TopoDAG.mem_ancFinset.mpr hanc_k₀,
    mem_minFlipSteps.mpr ⟨hflip_k₀, fun u hu => ?_⟩⟩, hs1, hs2⟩
  have hmin := Nat.find_min hex (TopoDAG.anc_lt hu)
  push Not at hmin
  exact hmin u.isLt (TopoDAG.anc_trans hu hanc_k₀)

/-- **Direct-predecessor drop bound.** Every `0 → 1` rise of `vᵢ` forces at least one direct
predecessor `u ∈ N_dir(vᵢ)` to drop `1 → 0`, yielding `|D_X(vᵢ)| ≤ 1 + ∑_{u ∈ N_dir(vᵢ)} |D_X(u)|`.
-/
theorem card_dropSteps_le_inNbrs (p : Program Boolean.signature n g) {m : ℕ} (X : MonoChain n m)
    (i : Fin p.notCount) :
    (dropSteps p X i).card ≤ 1 + ∑ u ∈ (directNotDAG p).inNbrs i, (dropSteps p X u).card := by
  refine (card_le_one_add_of_between _ (((directNotDAG p).inNbrs i).biUnion (dropSteps p X))
      fun r₁ hr₁ r₂ hr₂ hlt => ?_).trans (Nat.add_le_add_left Finset.card_biUnion_le 1)
  obtain ⟨s, hs1, hs2, hsf, hst⟩ :=
    exists_rise_between p X i hlt (mem_dropSteps.mp hr₁).2 (mem_dropSteps.mp hr₂).1
  have hex : ∃ u ∈ (directNotDAG p).inNbrs i,
      evalNot p (X.pts s.castSucc) u = true ∧ evalNot p (X.pts s.succ) u = false := by
    by_contra hall
    push Not at hall
    have hanti := evalNot_anti_of_inNbrs p (X.mono s) (i := i) fun u hu => by
      cases h1 : evalNot p (X.pts s.castSucc) u with
      | false => exact Bool.false_le _
      | true => rw [Bool.eq_true_of_not_eq_false (hall u (TopoDAG.mem_inNbrs.mpr hu) h1)]
    rw [hst, hsf] at hanti
    exact absurd (hanti rfl) Bool.noConfusion
  obtain ⟨u, hu, hdrop⟩ := hex
  exact ⟨s, Finset.mem_biUnion.mpr ⟨u, hu, mem_dropSteps.mpr hdrop⟩, hs1, hs2⟩

/-- Joint `(x, b)` anti-monotonicity separates any two steps `r₁ < r₂` in `minFlipSteps p X i`: we
cannot have `bᵢ(x_{r₁}) ≤ bᵢ(x_{r₂})` coordinatewise. -/
theorem not_inNbrs_le_of_minFlipSteps_lt (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) {r₁ r₂ : Fin m}
    (hr₁ : r₁ ∈ minFlipSteps p X i) (hr₂ : r₂ ∈ minFlipSteps p X i) (hlt : r₁.val < r₂.val) :
    ¬(∀ u : Fin p.notCount, (directNotDAG p).edge u i = true →
      evalNot p (X.pts r₁.castSucc) u ≤ evalNot p (X.pts r₂.castSucc) u) := by
  intro hble
  have hanti : evalNot p (X.pts r₂.castSucc) i ≤ evalNot p (X.pts r₁.succ) i :=
    evalNot_anti_of_inNbrs p (X.mono_le (Nat.succ_le_of_lt hlt)) fun u hu => by
      rw [← (mem_minFlipSteps.mp hr₁).2 u (TopoDAG.anc_of_edge hu)]
      exact hble u hu
  rw [(mem_dropSteps.mp (minFlipSteps_subset_dropSteps p X i hr₂)).1,
    (mem_dropSteps.mp (minFlipSteps_subset_dropSteps p X i hr₁)).2] at hanti
  exact absurd (hanti rfl) Bool.noConfusion

/-- Each negation gate has at most `2 ^ inDeg i` minimal flip steps. -/
theorem card_minFlipSteps_le_two_pow (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ 2 ^ ((directNotDAG p).inDeg i) := by
  classical
  let code : Fin m → ({u : Fin p.notCount // u ∈ (directNotDAG p).inNbrs i} → Bool) :=
    fun r u => evalNot p (X.pts r.castSucc) u.val
  have hinj : Set.InjOn code (minFlipSteps p X i : Set (Fin m)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · exact not_inNbrs_le_of_minFlipSteps_lt p X i hr₁ hr₂ hlt fun u hu =>
        (congrFun heq ⟨u, TopoDAG.mem_inNbrs.mpr hu⟩).le
    · exact not_inNbrs_le_of_minFlipSteps_lt p X i hr₂ hr₁ hgt fun u hu =>
        (congrFun heq ⟨u, TopoDAG.mem_inNbrs.mpr hu⟩).symm.le
  calc (minFlipSteps p X i).card
      = ((minFlipSteps p X i).image code).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card ({u : Fin p.notCount // u ∈ (directNotDAG p).inNbrs i} → Bool) :=
        Finset.card_le_univ _
    _ = 2 ^ ((directNotDAG p).inDeg i) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          TopoDAG.inDeg_eq_card_inNbrs]

/-- Minimal flip steps at gate `i` are bounded by `(directNotDAG p).capAt i`. -/
theorem card_minFlipSteps_le_capAt (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) (i : Fin p.notCount) :
    (minFlipSteps p X i).card ≤ (directNotDAG p).capAt i := by
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [TopoDAG.capAt_eq]
    refine le_min (card_minFlipSteps_le_two_pow p X i)
      ((card_minFlipSteps_le_anc p X i).trans (Nat.add_le_add_left ?_ 1))
    exact Finset.sum_le_sum fun u hu =>
      ih u.val (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)) u rfl

/-- **Universal coupled ancestor-upset saturation bound.** For every De Morgan program `p`
and every monotone chain `X`, `1 + trChain p X ≤ (directNotDAG p).phiCap`. -/
theorem one_add_trChain_le_phiCap (p : Program Boolean.signature n g) {m : ℕ}
    (X : MonoChain n m) :
    1 + trChain p X ≤ (directNotDAG p).phiCap := by
  rw [TopoDAG.phiCap_eq_one_add_sum]
  exact Nat.add_le_add_left
    ((trChain_le_sum_minFlipSteps p X).trans
      (Finset.sum_le_sum fun i _ => card_minFlipSteps_le_capAt p X i)) 1

/-! ### Decrease and single-output `K_t` necessity -/

/-- Number of `true → false` drops of a Boolean function `f` along a monotone chain `X`. -/
def decreaseOn (f : BitString n → Bool) {m : ℕ} (X : MonoChain n m) : ℕ :=
  (Finset.univ.filter (fun r : Fin m =>
    f (X.pts r.castSucc) = true ∧ f (X.pts r.succ) = false)).card

/-- Any function computed at wire `out` of `p` has at most `trChain p X` decreases along `X`. -/
theorem decreaseOn_le_trChain (p : Program Boolean.signature n g) {out : Wire n g}
    {f : BitString n → Bool} (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    {m : ℕ} (X : MonoChain n m) : decreaseOn f X ≤ trChain p X := by
  refine Finset.card_le_card fun r hr => ?_
  rcases (Finset.mem_filter.mp hr).2 with ⟨ht, hf⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun heq => ?_⟩
  have hmono := trace_mono_of_reachMon p (X.mono r) (w := out) fun q _ => (congrFun heq q).le
  rw [hcomp, hcomp, ht, hf] at hmono
  exact absurd (hmono rfl) Bool.noConfusion

/-- **Single-output `K_t` necessity.** Any `t`-NOT De Morgan program (`t ≥ 2`, arbitrary size)
computing a single-output Boolean function `f` on wire `out` whose decrease along some monotone
chain is at least `3 * 2 ^ (t - 2)` must satisfy `directNotDAG p = completeDAG t`. -/
theorem directNotDAG_eq_completeDAG_of_decrease (p : Program Boolean.signature n g)
    (ht : 2 ≤ p.notCount) {out : Wire n g} {f : BitString n → Bool}
    (hcomp : ∀ x, p.trace Boolean.interpretation x out = f x)
    {m : ℕ} (X : MonoChain n m) (hdec : 3 * 2 ^ (p.notCount - 2) ≤ decreaseOn f X) :
    directNotDAG p = completeDAG p.notCount := by
  have h1 := decreaseOn_le_trChain p hcomp X
  have h2 := one_add_trChain_le_phiCap p X
  exact TopoDAG.eq_completeDAG_of_phiCap_gt ht (directNotDAG p) (by omega)

/-- **Single-output `K_t` necessity for canonical `Cslib.Circuits.Circuit Boolean.signature`.**
Any canonical De Morgan circuit `c` with `t = c.notCount ≥ 2` computing a single-output
Boolean function `f` whose decrease along some monotone chain `X` is at least `3 * 2 ^ (t - 2)`
forces `directNotDAG c.program = completeDAG c.notCount`. -/
theorem circuit_directNotDAG_eq_completeDAG_of_decrease {n m : ℕ}
    (c : Circuit Boolean.signature n 1) (ht : 2 ≤ c.notCount)
    {f : BitString n → Bool} (hcomp : c.Computes Boolean.interpretation (single f))
    (X : MonoChain n m) (hdec : 3 * 2 ^ (c.notCount - 2) ≤ decreaseOn f X) :
    directNotDAG c.program = completeDAG c.notCount :=
  directNotDAG_eq_completeDAG_of_decrease c.program ht (out := c.outputs 0)
    (fun x => by simpa [Circuit.eval] using congrFun (hcomp x) 0) X hdec

end Cslib.Circuits.Boolean.KtTournament
