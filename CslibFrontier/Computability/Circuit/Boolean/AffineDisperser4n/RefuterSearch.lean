/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Refuter
import CslibFrontier.Foundations.Data.BitString.ListParity

/-!
# The refuter's final search finds a counterexample

`findCounterexample C f d S` searches the candidates `candidates d S`: `2^d` points of `Φ(Z(P))`
built from the free parameters of `S`. When `S` is a valid terminal state for the function of `C`
(no refuter step applies) with `d < S.a`, the output of `S` is constant on the enumerated
`d`-dimensional affine subspace, so a `d`-affine disperser `f` disagrees with `C` at one of the
enumerated points.

## Main results

* `Cslib.Circuits.Boolean.AffineDisperser4n.findReader_spec`: a gate found by `findReader S G` is
  another gate of `S` reading `G`.
* `Cslib.Circuits.Boolean.AffineDisperser4n.length_allAssignments`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.getD_allAssignments`: `allAssignments d` has `2^d`
  entries, and entry `j < d` of the assignment at index `i < 2^d` is bit `d - 1 - j` of `i`.
* `Cslib.Circuits.Boolean.AffineDisperser4n.length_candidates_le`: at most `2^d` candidates.
* `Cslib.Circuits.Boolean.AffineDisperser4n.exists_mem_candidates_ne`: on a valid terminal state
  with `d < S.a`, some candidate is a counterexample.
* `Cslib.Circuits.Boolean.AffineDisperser4n.findCounterexample_eq_find?`: the search returns the
  first candidate that is a counterexample.
* `Cslib.Circuits.Boolean.AffineDisperser4n.findCounterexample_spec`: every returned point is a
  counterexample.
* `Cslib.Circuits.Boolean.AffineDisperser4n.findCounterexample_isSome`: on a valid terminal state
  with `d < S.a`, the search returns a point.

Supporting declarations, not results, shared with the packed candidates of `Refuter4n`:
`isFstOfAnyPair_eq_true_iff`, `terminalVal_fst`, `terminalVal_of_getElem`, `freeParams`,
`nodup_freeParams`, `mem_freeParams`, `terminal_andOnPair`, `terminal_gate`.
-/

public section

namespace Cslib.Circuits.Boolean.AffineDisperser4n

open Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Circuits.Boolean.AffineDisperserCore.State
open Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Complexity.XORSAT.Dense Cslib.Circuits Cslib.BitString

/-! ### List utilities -/

private theorem mem_allAssignments : ∀ {d : ℕ} {A : List Bool}, A.length = d → A ∈ allAssignments d
  | 0, [], _ => by simp [allAssignments]
  | d + 1, b :: A, h => by cases b <;> simp [allAssignments, mem_allAssignments (by simpa using h)]

/-- There are `2^d` assignments of length `d`. -/
theorem length_allAssignments : ∀ d : ℕ, (allAssignments d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by simp [allAssignments, length_allAssignments d, pow_succ, Nat.mul_two]

/-- Entry `j < d` of the assignment at index `i < 2^d` of `allAssignments d` is bit `d - 1 - j` of
`i` (the most significant of the low `d` bits comes first). -/
theorem getD_allAssignments : ∀ {d i : ℕ}, i < 2 ^ d → ∀ j < d,
    ((allAssignments d).getD i []).getD j false = i.testBit (d - 1 - j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, i, hi, j, _ => by
    have hlen : ((allAssignments d).map (false :: ·)).length = 2 ^ d := by
      rw [List.length_map, length_allAssignments]
    rw [List.getD_eq_getElem?_getD (l := allAssignments (d + 1)),
      List.getElem?_eq_getElem ((length_allAssignments (d + 1)).symm ▸ hi), Option.getD_some]
    rcases Nat.lt_or_ge i (2 ^ d) with hlt | hge
    · have hA := List.getElem?_eq_getElem ((length_allAssignments d).symm ▸ hlt)
      simp only [allAssignments, List.getElem_append_left (hlen.symm ▸ hlt), List.getElem_map]
      cases j with
      | zero => simpa using (Nat.testBit_lt_two_pow hlt).symm
      | succ j =>
        simpa [List.getD_eq_getElem?_getD, hA, show d - (j + 1) = d - 1 - j by omega] using
          getD_allAssignments hlt j (by omega)
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hlt : x < 2 ^ d := by grind [pow_succ]
      have hA := List.getElem?_eq_getElem ((length_allAssignments d).symm ▸ hlt)
      have hle : ((allAssignments d).map (false :: ·)).length ≤ 2 ^ d + x := by omega
      simp only [allAssignments, List.getElem_append_right hle, hlen, Nat.add_sub_cancel_left,
        List.getElem_map]
      cases j with
      | zero => simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      | succ j =>
        rw [List.getD_cons_succ, Nat.testBit_two_pow_add_gt (by omega)]
        simpa [List.getD_eq_getElem?_getD, hA, show d - (j + 1) = d - 1 - j by omega] using
          getD_allAssignments hlt j (by omega)

/-! ### `findPair` and `terminalVal` -/

variable {n : ℕ}

/-- A pair found by `findPair S x` is a pair of `S` containing `x`. -/
theorem findPair_spec {S : State n} {x : ℕ} {pr : ZeroPair} (h : findPair S x = some pr) :
    pr ∈ S.pairs ∧ (pr.fst = x ∨ pr.snd = x) := by
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨by simpa using List.find?_some hr, ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hr)
  unfold pairCandidate
  split <;> simp

/-- A gate found by `findReader S G` is a gate of `S` other than `G` that reads `G`. -/
theorem findReader_spec {S : State n} {G K : ℕ} (h : findReader S G = some K) :
    K ∈ S.gates ∧ K ≠ G ∧ (S.gate K).Reads G :=
  ⟨(Finset.mem_sort _).1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

/-- On a valid state, `findPair S x` finds a pair whenever `x` belongs to one. -/
theorem findPair_isSome {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {pr : ZeroPair}
    (hpr : pr ∈ S.pairs) {x : ℕ} (hx : pr.Contains x) : (findPair S x).isSome := by
  have hmem := hS.pair_mem pr hpr
  obtain ⟨fst, b₁, snd, b₂⟩ := pr
  have hgo (r : ℕ) (hr : r ∈ S.params)
      (hc : ⟨fst, b₁, snd, b₂⟩ ∈ pairCandidates x r) : (findPair S x).isSome :=
    List.findSome?_isSome_iff.2 ⟨r, (Finset.mem_sort _).2 hr,
      List.find?_isSome.2 ⟨⟨fst, b₁, snd, b₂⟩, hc, by simpa using hpr⟩⟩
  rcases hx with rfl | rfl
  · exact hgo snd hmem.2.1 (by
      cases b₁ <;> cases b₂ <;> simp [pairCandidates, pairCandidate, List.range_succ])
  · exact hgo fst hmem.1 (by
      cases b₁ <;> cases b₂ <;> simp [pairCandidates, pairCandidate, List.range_succ])

private theorem eq_of_findPair_eq_some {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {x : ℕ}
    {pr pr' : ZeroPair} (h : findPair S x = some pr') (hpr : pr ∈ S.pairs) (hx : pr.fst = x) :
    pr' = pr := by
  obtain ⟨hpr', hx'⟩ := findPair_spec h
  by_contra hne
  have := hS.pairs_disjoint pr' hpr' pr hpr hne
  rcases hx' with h' | h' <;> simp only at this <;> omega

/-- On a valid state, `isFstOfAnyPair S x` holds exactly when `x` is the first member of a pair
of `S`. -/
theorem isFstOfAnyPair_eq_true_iff {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {x : ℕ} : isFstOfAnyPair S x = true ↔ ∃ pr ∈ S.pairs, pr.fst = x := by
  unfold isFstOfAnyPair
  rcases h : findPair S x with _ | pr
  · exact ⟨by simp, fun ⟨pr, hpr, hx⟩ => by simpa [h] using findPair_isSome hS hpr (Or.inl hx)⟩
  · simp only [decide_eq_true_eq]
    exact ⟨fun hx => ⟨pr, (findPair_spec h).1, hx⟩,
      fun ⟨pr', hpr', hx⟩ => eq_of_findPair_eq_some hS h hpr' hx ▸ hx⟩

/-- On a valid state, `terminalVal` gives the first member of a pair its bias. -/
theorem terminalVal_fst {f : BooleanFunction n} {S : State n} (hS : S.Valid f) (L : List ℕ)
    (A : List Bool) {pr : ZeroPair} (hpr : pr ∈ S.pairs) :
    terminalVal S L A pr.fst = pr.fstBias := by
  obtain ⟨pr', h'⟩ := Option.isSome_iff_exists.1 (findPair_isSome hS hpr (Or.inl rfl))
  obtain rfl := eq_of_findPair_eq_some hS h' hpr rfl
  simp [terminalVal, h']

/-- `terminalVal` gives entry `j` of a duplicate-free list that is not the first member of a pair
the entry `j` of the assignment. -/
theorem terminalVal_of_getElem {S : State n} {L : List ℕ} (hL : L.Nodup) (A : List Bool)
    {j : ℕ} (hj : j < L.length) (hfst : isFstOfAnyPair S L[j] = false) :
    terminalVal S L A L[j] = A.getD j false := by
  have hidx : L.findIdx? (· = L[j]) = some j := List.findIdx?_eq_some_iff_getElem.2
    ⟨hj, decide_eq_true rfl, fun k hk =>
      mt of_decide_eq_true ((hL.getElem_inj_iff (hi := hk.trans hj) (hj := hj)).not.2 hk.ne)⟩
  unfold terminalVal
  rcases h : findPair S L[j] with _ | pr
  · simp [hidx]
  · simp only [isFstOfAnyPair, h, decide_eq_false_iff_not] at hfst
    simp [hidx, hfst]

private theorem isAffine_terminalVal {d : ℕ} (S : State n) (L : List ℕ) (x : ℕ) :
    IsAffine fun u : BitString d => terminalVal S L (List.ofFn u) x := by
  have hidx : IsAffine fun u : BitString d =>
      match L.findIdx? (· = x) with | some i => (List.ofFn u).getD i false | none => false := by
    rcases L.findIdx? (· = x) with _ | i
    · exact isAffine_const rfl
    · exact fun _ _ _ => by
        by_cases hi : i < d <;> simp [List.getD_eq_getElem?_getD, hi, BooleanRing.add_self]
  unfold terminalVal
  rcases findPair S x with _ | pr
  · exact hidx
  · by_cases h : pr.fst = x
    · simpa [h] using isAffine_const (BooleanRing.add_self pr.fstBias)
    · simp only [h, ite_false]
      exact hidx

/-! ### The free parameters -/

/-- The free parameters scanned by `findCounterexample`. -/
abbrev freeParams (S : State n) : List ℕ :=
  (S.params.sort (· ≤ ·)).filter (fun x => !(isFstOfAnyPair S x))

/-- The free parameters have no duplicates. -/
theorem nodup_freeParams (S : State n) : (freeParams S).Nodup :=
  (Finset.sort_nodup _ _).filter _

/-- The free parameters are the parameters that are not the first member of a pair. -/
theorem mem_freeParams {S : State n} {x : ℕ} :
    x ∈ freeParams S ↔ x ∈ S.params ∧ isFstOfAnyPair S x = false := by
  simp [freeParams]

private theorem length_freeParams {f : BooleanFunction n} {S : State n} (hS : S.Valid f) :
    (freeParams S).length = S.a := by
  rw [← List.toFinset_card_of_nodup (nodup_freeParams S),
    ← hS.card_sdiff_image ZeroPair.fst (fun _ _ => Or.inl rfl)]
  exact congrArg Finset.card (Finset.ext fun x => by
    simp [← Bool.not_eq_true, isFstOfAnyPair_eq_true_iff hS])

/-! ### The generic search -/

private theorem findSome_isSome_of_family {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) (σ : List Bool → ℕ → Bool)
    (hσ : ∀ x, IsAffine fun u : BitString d => σ (List.ofFn u) x)
    {L : List ℕ} (hLp : ∀ x ∈ L, x ∈ S.params) (hlen : L.length = d)
    (hcoord : ∀ A j (hj : j < L.length), σ A L[j] = A.getD j false)
    (hlocus : ∀ A, S.Locus (σ A)) (b : Bool)
    (hout : ∀ A val, S.Consistent val → (∀ j ∈ S.params, val j = σ A j) → S.out.eval val = b) :
    ((allAssignments d).findSome? fun A =>
      let x_vec : BitString n := S.phi fun y =>
        if decide (y ∈ S.params) then σ A y else evaluateAux S y (σ A)
      if C.eval fullInterpretation x_vec 0 != f x_vec then some x_vec else none).isSome := by
  let g : BitString d → BitString n := fun u => S.phi (σ (List.ofFn u))
  have hval : ∀ w, C.eval fullInterpretation (g w) 0 = b := fun w => by
    obtain ⟨val, hv, hcons⟩ := hS.wf.exists_consistent (σ (List.ofFn w))
    simpa only [hout _ val hcons hv, hS.phi_congr val _ hv] using
      (hS.computes val hcons fun pr hpr =>
        (ZeroPair.holds_congr (hv _ (hS.pair_mem pr hpr).1)
          (hv _ (hS.pair_mem pr hpr).2.1)).2 (hlocus _ pr hpr)).symm
  obtain ⟨u, v, huv⟩ := hf g (hS.phi_affine.comp fun x y z => funext (hσ · x y z))
    fun u v h => funext fun ⟨j, hj⟩ => by
      simpa [hcoord _ _ (hlen ▸ hj), List.getD_eq_getElem?_getD, hj] using
        hS.phi_injective _ _ h L[j] (hLp _ (List.getElem_mem (hlen ▸ hj)))
  obtain ⟨w, hw⟩ : ∃ w, C.eval fullInterpretation (g w) 0 ≠ f (g w) :=
    if hu : C.eval fullInterpretation (g u) 0 = f (g u) then
      ⟨v, fun hv => huv (by rw [← hu, ← hv, hval, hval])⟩
    else ⟨u, hu⟩
  refine List.findSome?_isSome_iff.2 ⟨List.ofFn w, mem_allAssignments (by simp), ?_⟩
  rw [hS.phi_congr _ (σ (List.ofFn w)) fun j hj => by simp [hj]]
  simp [g, hw]

private theorem mem_freeParams_iff {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {x : ℕ} : x ∈ freeParams S ↔ x ∈ S.params ∧ ∀ pr ∈ S.pairs, pr.fst ≠ x := by
  simp [← Bool.not_eq_true, isFstOfAnyPair_eq_true_iff hS]

/-- The search over the first `d` free parameters with `terminalVal` succeeds when the output is
constant on the corresponding consistent assignments. -/
private theorem findSome_isSome_terminalVal {d : ℕ} {C : Circuit (fullSignature 2 Bool) n 1}
    {f : BitString n → Bool} (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) (hd : d ≤ S.a) (b : Bool)
    (hout : ∀ A val, S.Consistent val →
      (∀ j ∈ S.params, val j = terminalVal S ((freeParams S).take d) A j) →
      S.out.eval val = b) :
    ((allAssignments d).findSome? fun A =>
      let x_vec : BitString n := S.phi fun y =>
        if decide (y ∈ S.params) then terminalVal S ((freeParams S).take d) A y
        else evaluateAux S y (terminalVal S ((freeParams S).take d) A)
      if C.eval fullInterpretation x_vec 0 != f x_vec then some x_vec else none).isSome :=
  findSome_isSome_of_family C f hf hS (fun A => terminalVal S ((freeParams S).take d) A)
    (isAffine_terminalVal S _) (fun _ hx => (mem_freeParams.1 (List.mem_of_mem_take hx)).1)
    (by simp [length_freeParams hS, hd])
    (fun A j hj =>
      terminalVal_of_getElem ((nodup_freeParams S).sublist (List.take_sublist _ _)) A hj
        (mem_freeParams.1 (List.mem_of_mem_take (List.getElem_mem hj))).2)
    (fun A pr hpr => ZeroPair.holds_of_eq_bias (x := pr.fst) (Or.inl rfl)
      (by simp [ZeroPair.bias, terminalVal_fst hS _ A hpr])) b hout

/-- The search over `d` free parameters avoiding `q ∈ freeParams S` succeeds for any affine
parameter family `σ` agreeing with `terminalVal` on those free parameters and satisfying the locus
with constant output. -/
private theorem findSome_isSome_filter {d : ℕ} {C : Circuit (fullSignature 2 Bool) n 1}
    {f : BitString n → Bool} (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) {q : ℕ} (hq : q ∈ freeParams S)
    (ha : d < S.a) (σ : List Bool → ℕ → Bool)
    (hσ : ∀ x, IsAffine fun u : BitString d => σ (List.ofFn u) x)
    (hagree : ∀ A x, x ∈ freeParams S → x ≠ q →
      σ A x = terminalVal S (((freeParams S).filter (· ≠ q)).take d) A x)
    (hlocus : ∀ A pr, pr ∈ S.pairs →
      σ A pr.fst = terminalVal S (((freeParams S).filter (· ≠ q)).take d) A pr.fst ∨
        pr.Holds (σ A))
    (b : Bool)
    (hout : ∀ A val, S.Consistent val → (∀ j ∈ S.params, val j = σ A j) → S.out.eval val = b) :
    ((allAssignments d).findSome? fun A =>
      let x_vec : BitString n := S.phi fun y =>
        if decide (y ∈ S.params) then σ A y else evaluateAux S y (σ A)
      if C.eval fullInterpretation x_vec 0 != f x_vec then some x_vec else none).isSome := by
  have hlen : (((freeParams S).filter (· ≠ q)).take d).length = d := by
    rw [List.length_take, show (freeParams S).filter (· ≠ q) = (freeParams S).erase q from
        (((nodup_freeParams S).erase_eq_filter q).trans (by congr 1)).symm,
      List.length_erase_of_mem hq, length_freeParams hS]
    omega
  refine findSome_isSome_of_family C f hf hS σ hσ
    (fun _ hx => (mem_freeParams.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1).1) hlen
    (fun A j hj => by
      obtain ⟨hxf, hxq⟩ := List.mem_filter.1 (List.mem_of_mem_take (List.getElem_mem hj))
      rw [hagree A _ hxf (by simpa using hxq)]
      exact terminalVal_of_getElem (((nodup_freeParams S).filter _).sublist (List.take_sublist _ _))
        A hj (mem_freeParams.1 hxf).2)
    (fun A pr hpr => (hlocus A pr hpr).elim (fun h => ZeroPair.holds_of_eq_bias (x := pr.fst)
      (Or.inl rfl) (by simp [ZeroPair.bias, h, terminalVal_fst hS _ A hpr])) id) b hout

/-- The search pinning the free parameter `t` to `c A`, and reading the other parameters with
`terminalVal` over `d` further free parameters, succeeds when the output is constant on the
corresponding consistent assignments. -/
private theorem findSome_isSome_pin {d : ℕ} {C : Circuit (fullSignature 2 Bool) n 1}
    {f : BitString n → Bool} (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) {t : ℕ} (ht : t ∈ freeParams S)
    (ha : d < S.a) (c : List Bool → Bool) (hc : IsAffine fun u : BitString d => c (List.ofFn u))
    (b : Bool) (hout : ∀ A val, S.Consistent val → (∀ j ∈ S.params, val j =
      if j = t then c A else terminalVal S (((freeParams S).filter (· ≠ t)).take d) A j) →
      S.out.eval val = b) :
    ((allAssignments d).findSome? fun A =>
      let σ := fun y => if y = t then c A else
        terminalVal S (((freeParams S).filter (· ≠ t)).take d) A y
      let x_vec : BitString n := S.phi fun y =>
        if decide (y ∈ S.params) then σ y else evaluateAux S y σ
      if C.eval fullInterpretation x_vec 0 != f x_vec then some x_vec else none).isSome :=
  findSome_isSome_filter hf hS ht ha
    (fun A y => if y = t then c A else terminalVal S (((freeParams S).filter (· ≠ t)).take d) A y)
    (fun x => by
      by_cases hx : x = t <;> simpa [hx] using by
        first | exact hc | exact isAffine_terminalVal S _ x)
    (fun _ _ _ hne => ite_eq_right hne)
    (fun _ pr hpr => Or.inl (ite_eq_right (((mem_freeParams_iff hS).1 ht).2 pr hpr))) b hout

/-- `fixArg g w` fixes the argument `w` of a non-affine gate to a value making it constant. -/
theorem fixArg_spec {g : Gate} (hg : ¬ IsAffineOp g.op) {a w : ℕ} (haw : a ≠ w)
    (hargs : (g.left = .node a ∧ g.right = .node w) ∨ (g.left = .node w ∧ g.right = .node a))
    (val : ℕ → Bool) (hw : val w = (fixArg g w).1) : g.eval val = (fixArg g w).2 := by
  obtain ⟨α, β, γ, H⟩ := exists_and_form hg
  rcases hargs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals simp only [fixArg, Gate.eval_of_args hl hr, hr, H, Arg.node.injEq, haw,
    ite_true, ite_false] at hw ⊢
  all_goals rw [hw]
  all_goals cases α <;> cases β <;> cases γ <;> cases val a <;> decide

/-- Inversion of `findAndOnPair S = some (G, p)`. -/
theorem findAndOnPair_eq_some {S : State n} {G p : ℕ} (h : findAndOnPair S = some (G, p)) :
    G ∈ S.gates ∧ ¬ IsAffineOp (S.gate G).op ∧ S.Paired p ∧ ∃ w, p ≠ w ∧ p ∈ S.params ∧
      w ∈ S.params ∧ (S.gate G).Reads p ∧ (S.gate G).Reads w ∧ otherArg (S.gate G) p = w := by
  obtain ⟨G', hx, hg⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hg with hna
  rcases hl : (S.gate G').left with _ | p' <;> rcases hr : (S.gate G').right with _ | w'
  all_goals simp only [hl, hr] at hg
  all_goals try cases hg
  split_ifs at hg with hc hp hw <;> cases hg
  · exact ⟨(Finset.mem_sort _).1 hx, hna, hp, w', hc.1, hc.2.1, hc.2.2, Or.inl hl, Or.inr hr,
      by simp [otherArg, hl, hr]⟩
  · exact ⟨(Finset.mem_sort _).1 hx, hna, hw, p', hc.1.symm, hc.2.2, hc.2.1, Or.inr hr, Or.inl hl,
      by simp [otherArg, hl, hr, hc.1]⟩

/-- On a terminal state whose output reads the name `u` outside the parameters, a gate found by
`findAndOnPair` is `u`. -/
theorem terminal_andOnPair {S : State n} {u G p : ℕ} (hterm : chooseStep? S = none)
    (hu : S.out.arg = .node u) (hup : u ∉ S.params) (hAOP : findAndOnPair S = some (G, p)) :
    u = G := by
  unfold chooseStep? at hterm
  simp only [hu, hup, ite_false, hAOP] at hterm
  repeat' split at hterm
  all_goals first | exact ‹u = G› | simp at hterm

/-- On a terminal state whose output reads the name `u` outside the parameters, with no gate for
Case 5a and some gate: `(D1)` and the movable gate search fail, the minimal gate has no auxiliary
argument, and `u` is the minimal gate. -/
theorem terminal_gate {S : State n} {u : ℕ} (hterm : chooseStep? S = none)
    (hu : S.out.arg = .node u) (hup : u ∉ S.params) (hAOP : findAndOnPair S = none)
    (hne : S.gates.Nonempty) :
    findD1 S = none ∧ findMovable S = none ∧
      S.auxIn (S.gates.min' hne) = 0 ∧ u = S.gates.min' hne := by
  unfold chooseStep? at hterm
  simp only [hu, hup, ite_false, hAOP] at hterm
  repeat' split at hterm
  all_goals first
    | exact absurd hne ‹¬S.gates.Nonempty›
    | exact ⟨Option.eq_none_iff_forall_ne_some.2 ‹_›,
        Option.eq_none_iff_forall_ne_some.2 ‹_›,
        Nat.eq_zero_of_not_pos ‹_›, ‹u = S.gates.min' _›⟩
    | simp at hterm

private theorem terminal_gate_shape {f : BooleanFunction n} {S : State n} (hS : S.Valid f) {u : ℕ}
    (hterm : chooseStep? S = none) (hu : S.out.arg = .node u) (hup : u ∉ S.params)
    (hAOP : findAndOnPair S = none) (hne : S.gates.Nonempty) :
    ∃ t₁ t₂ α β γ, (S.gate (S.gates.min' hne)).left = .node t₁ ∧
      (S.gate (S.gates.min' hne)).right = .node t₂ ∧ t₁ ∈ freeParams S ∧
      (∀ a b, (S.gate (S.gates.min' hne)).op a b = (((a ^^ α) && (b ^^ β)) ^^ γ)) ∧
      u = S.gates.min' hne := by
  obtain ⟨h1, hm, haux, huG⟩ := terminal_gate hterm hu hup hAOP hne
  set G := S.gates.min' hne
  have hG : G ∈ S.gates := Finset.min'_mem _ _
  have hdeg := List.find?_eq_none.1 h1 G ((Finset.mem_sort _).2 hG)
  unfold isDegenerate at hdeg
  rcases hl : (S.gate G).left with _ | t₁ <;> rcases hr : (S.gate G).right with _ | t₂
  all_goals simp only [hl, hr, not_true_eq_false, decide_eq_true_eq] at hdeg
  have hnotgate (t : ℕ) (ht : (S.gate G).Reads t) : t ∉ S.gates := fun htg =>
    absurd (hS.wf.reads_lt G hG t htg ht) (not_lt.2 (Finset.min'_le _ _ htg))
  have hparam {t : ℕ} (ht : (S.gate G).Reads t) : t ∈ S.params := by
    have hta : t ∉ S.aux := fun h => by
      rcases ht with ht | ht <;> simp [State.auxIn, State.auxArg, ht, h] at haux
    simpa [live, hnotgate t ht, hta] using hS.wf.reads_live G hG t ht
  have hnaff : ¬ IsAffineOp (S.gate G).op := by
    simpa [hl, hr, isGate, hnotgate t₁ (Or.inl hl), hnotgate t₂ (Or.inr hr)] using
      List.find?_eq_none.1 hm G ((Finset.mem_sort _).2 hG)
  obtain ⟨α, β, γ, H⟩ := exists_and_form hnaff
  exact ⟨t₁, t₂, α, β, γ, rfl, rfl, (mem_freeParams_iff hS).2 ⟨hparam (Or.inl hl),
    fun pr hpr heq => by
      simpa [hl, hr, hnaff, hparam (Or.inl hl), hparam (Or.inr hr), hdeg,
        show S.Paired t₁ from ⟨pr, hpr, Or.inl heq⟩] using
        List.findSome?_eq_none_iff.1 hAOP G ((Finset.mem_sort _).2 hG)⟩, H, huG⟩

/-- On a valid terminal state of the refuter for the function of `C` with `d < S.a`, the final
search of `findCounterexample` succeeds. -/
theorem findCounterexample_isSome {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) (hterm : chooseStep? S = none)
    (ha : d < S.a)
    (hrep : ∀ u ∈ S.aux, S.AffineIn u (findAffineRep S u).1 (findAffineRep S u).2) :
    (findCounterexample C f d S).isSome := by
  unfold findCounterexample candidateFamily
  rcases hu : S.out.arg with b | u
  · exact findSome_isSome_terminalVal hf hS ha.le (b ^^ S.out.neg)
      fun _ _ _ _ => by simp [Lit.eval, hu, Arg.eval]
  dsimp only
  by_cases hcase : (decide (u ∈ S.params) || S.gates.card == 0) = true
  · rw [ite_eq_left hcase]
    set p := if decide (u ∈ S.params) = true then (false, ({u} : Finset ℕ)) else findAffineRep S u
    have hAff : S.AffineIn u p.1 p.2 :=
      if hup : u ∈ S.params then by simpa [p, hup] using affineIn_param hup
      else by simpa [p, hup] using hrep u (by
        simpa [live, hup, show S.gates = ∅ by simpa [hup] using hcase] using hS.wf.out_live u hu)
    rcases hpiv : (freeParams S).find? (fun v => decide (v ∈ p.2)) with _ | pivot
    · exact findSome_isSome_terminalVal hf hS ha.le
        ((p.1 + ∑ y ∈ p.2, terminalVal S [] [] y) ^^ S.out.neg) fun A val hcons hval => by
        rw [Lit.eval, hu, Arg.eval, hAff.2 val hcons.1, Finset.sum_congr rfl fun y hy => ?_]
        obtain ⟨pr, hpr, rfl⟩ := (isFstOfAnyPair_eq_true_iff hS).1 (Bool.ne_false_iff.1 fun h => by
          simpa [hy] using List.find?_eq_none.1 hpiv y (mem_freeParams.2 ⟨hAff.1 hy, h⟩))
        rw [hval _ (hAff.1 hy), terminalVal_fst hS _ _ hpr, terminalVal_fst hS _ _ hpr]
    · have hpT : pivot ∈ p.2 := by simpa using List.find?_some hpiv
      exact findSome_isSome_pin hf hS (List.mem_of_find?_eq_some hpiv) ha _ (by
          simp only [foldl_xor_sort_eq_sum]
          exact isAffine_const_add_sum (σ := fun u : BitString d => terminalVal S _ (List.ofFn u))
            (fun a b c => funext fun y => isAffine_terminalVal S _ y a b c) (p.1 ^^ S.out.neg) _)
        false fun A val hcons hval => by
        rw [Lit.eval, hu, Arg.eval, hAff.2 val hcons.1, ← Finset.add_sum_erase _ _ hpT,
          hval pivot (hAff.1 hpT), ite_eq_left rfl, foldl_xor_sort_eq_sum, Finset.filter_ne',
          Finset.sum_congr rfl fun y hy => (hval y (hAff.1 (Finset.mem_erase.1 hy).2)).trans
            (ite_eq_right (Finset.mem_erase.1 hy).1)]
        cases p.1 <;> cases S.out.neg <;> cases ∑ y ∈ p.2.erase pivot, terminalVal S _ A y <;> rfl
  · rw [ite_eq_right hcase]
    have hup : u ∉ S.params := fun h => by simp [h] at hcase
    rcases hAOP : findAndOnPair S with _ | ⟨G, p⟩
    · have hne : S.gates.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by simp [h] at hcase
      obtain ⟨t₁, t₂, α, β, γ, hl, hr, ht₁, H, huG⟩ := terminal_gate_shape hS hterm hu hup hAOP hne
      rw [dite_eq_left hne, hl]
      exact findSome_isSome_pin hf hS ht₁ ha _ (isAffine_const (BooleanRing.add_self _))
        (γ ^^ S.out.neg) fun A val hcons hval => by
        simp only [Lit.eval, hu, Arg.eval, huG, hcons.2 _ (Finset.min'_mem _ hne), Gate.eval,
          hl, hr, hval _ (mem_freeParams.1 ht₁).1, ↓reduceIte, H]
        cases α <;> cases β <;> cases γ <;> cases val t₂ <;> cases S.out.neg <;> decide
    · obtain ⟨hG, hna, ⟨pr₀, hpr₀, hc₀⟩, w, hpw, hp, -, hGp, hGw, -⟩ := findAndOnPair_eq_some hAOP
      obtain ⟨pr, hpr_eq⟩ := Option.isSome_iff_exists.1 (findPair_isSome hS hpr₀ hc₀)
      obtain ⟨hprm, hprp⟩ := findPair_spec hpr_eq
      have ⟨_, hpr_snd_par, hne⟩ := hS.pair_mem pr hprm
      have hnp {x} (h1 : x ≠ pr.fst) (h2 : x ≠ pr.snd) : x ≠ p ∧ x ≠ pr.partner p :=
        ⟨hprp.elim (· ▸ h1) (· ▸ h2), (pr.contains_partner hprp).elim (· ▸ h1) (· ▸ h2)⟩
      have hd {pr'} (h' : pr' ∈ S.pairs) (hn : pr' ≠ pr) := hS.pairs_disjoint pr' h' pr hprm hn
      simp only [hpr_eq]
      exact findSome_isSome_filter hf hS ((mem_freeParams_iff hS).2 ⟨hpr_snd_par,
          fun pr' h' e => if h : pr' = pr then hne (h ▸ e) else (hd h' h).2.1 e⟩) ha _
        (fun x => by split_ifs <;> first
          | exact isAffine_const (BooleanRing.add_self _) | exact isAffine_terminalVal S _ x)
        (fun _ x hxf hxs => by simp [hnp (((mem_freeParams_iff hS).1 hxf).2 pr hprm).symm hxs])
        (fun _ pr' h' => if h : pr' = pr then
          Or.inr (h.symm ▸ ZeroPair.holds_of_eq_partnerBias hprp (by simp [pr.partner_ne hne hprp]))
        else Or.inl (by simp [hnp (hd h' h).1 (hd h' h).2.1]))
        ((fixArg (S.gate G) p).2 ^^ S.out.neg) fun A val hcons hval => by
        rw [Lit.eval, hu, terminal_andOnPair hterm hu hup hAOP, Arg.eval, hcons.2 G hG,
          fixArg_spec hna hpw.symm (Gate.args_of_reads hpw.symm hGw hGp) val (by simp [hval p hp])]

/-- A terminal state has at most `2^d` candidates. -/
theorem length_candidates_le (d : ℕ) (S : State n) : (candidates d S).length ≤ 2 ^ d := by
  unfold candidates
  cases candidateFamily d S <;> simp [length_allAssignments]

/-- The search returns the first candidate on which `C` and `f` disagree. -/
theorem findCounterexample_eq_find? {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (S : State n) :
    findCounterexample C f d S =
      (candidates d S).find? fun x => C.eval fullInterpretation x 0 != f x := by
  unfold findCounterexample candidates
  cases candidateFamily d S <;>
    simp [List.find?_eq_findSome?_guard, List.findSome?_map, Function.comp_def]

/-- Every input returned by `findCounterexample` is a counterexample. -/
theorem findCounterexample_spec {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (S : State n) {x : BitString n}
    (h : findCounterexample C f d S = some x) : C.eval fullInterpretation x 0 ≠ f x := by
  rw [findCounterexample_eq_find?] at h
  simpa using List.find?_some h

/-- On a valid terminal state of the refuter for the function of `C` with `d < S.a`, some candidate
is an input on which `C` and the `d`-affine disperser `f` disagree. -/
theorem exists_mem_candidates_ne {d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1)
    (f : BitString n → Bool) (hf : IsAffineDisperser f d) {S : State n}
    (hS : S.Valid (fun x => C.eval fullInterpretation x 0)) (hterm : chooseStep? S = none)
    (ha : d < S.a)
    (hrep : ∀ u ∈ S.aux, S.AffineIn u (findAffineRep S u).1 (findAffineRep S u).2) :
    ∃ x ∈ candidates d S, C.eval fullInterpretation x 0 ≠ f x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (findCounterexample_isSome C f hf hS hterm ha hrep)
  rw [findCounterexample_eq_find?] at hx
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩

end Cslib.Circuits.Boolean.AffineDisperser4n
