/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Kleene
public import CslibFrontier.Computability.Circuit.Weft
public import CslibFrontier.Computability.Circuit.Encoding.Layer -- shake: keep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Certificates for circuits of weft one

A list of *claims* (wire, value) certifies that a wire of a circuit over the unbounded fan-in basis
is true. The check of the claims (`claimsValid`) does not read the input; what depends on the
input is whether the *checks* of the claims hold on it. For a wire of weft at most one and depth
at most `d`, the wire is true on an input exactly when some list of at most `2 ^ d` claims is
valid for it and all its checks hold on the input (`exists_claimsValid`, `eval_of_claimsValid`).

A claim on a conjunction that it is true, or on a disjunction that it is false, is *checked*
through the arguments of the gate. A claim on an input is checked by the input itself. The claims
are *valid* (`claimsValid`) for an output wire when two things hold. First, Kleene evaluation finds
the output true, with the claimed gates replaced by constants and from the claimed inputs. Second,
every check lies at *small depth* at most `d`. The small depth (`smallDepths`) is the length of a
longest path of gates with at most two arguments that ends at the wire, capped at `d + 1`. The same
check for a claimed value of any wire is `claimsValidFor`, and `claimsGive` is its first half. The
claims for a wire of weft at most `t + 1` can be chosen with checks of weft at most `t`
(`exists_claimsGive`), which serves the levels above `W[1]`.

* **Soundness** (`eval_of_claimsValid`): if the claims are valid and every check holds on an
  input, then the output is true on that input.
* **Completeness** (`exists_claimsValid`): if the output has weft at most one and depth at most
  `d`, and is true on an input, then some list of at most `2 ^ d` claims that are correct on the
  input is valid for it.
* **Locality** (`exists_determining`): a wire of small depth `D ≤ d` is determined by at most
  `2 ^ D` inputs. Kleene evaluation knows its value from any partial input that agrees with the
  input on them.
* **Complexity** (`computableInPolyTime_claimsValid`): for a fixed `d`, checking claims is
  polynomial-time.

The claims and their check by Kleene evaluation are an original device of this library, used to
reduce weighted satisfiability of circuits of weft one to `Clique`. The bound of `2 ^ d` on the
inputs that determine a wire of depth `d` built from gates with at most two arguments is the
standard fact behind the `W[1]`-hardness of `Clique` (cf. [Cygan et al., Chapter 13][CyganEtAl2015];
the precise theorem number there is not verified).

## Main definitions

* `WeftOne.claimsValid`, `WeftOne.claimsValidFor`: the certificate check, for a true output and for
  any value of a wire.
* `WeftOne.claimsGive`: whether claims give a wire a value, whatever their checks.
* `WeftOne.claimChecks`: the checks of a claim.
* `WeftOne.smallDepths`: the capped small depths of the wires.

## Main results

* `WeftOne.eval_of_claimsGive`, `WeftOne.eval_of_claimsValid`,
  `WeftOne.eval_of_claimsValid_circuit`: soundness.
* `WeftOne.exists_claimsGive`, `WeftOne.exists_claimsValidFor`, `WeftOne.exists_claimsValid`,
  `WeftOne.exists_claimsValid_circuit`: completeness.
* `WeftOne.exists_determining`: locality.
* `WeftOne.checks_correct`: correct claims have checks that hold.
* `WeftOne.computableInPolyTime_claimsValid`, `WeftOne.computableInPolyTime_checks`: the check of
  the claims and the list of their checks are polynomial-time.

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM

namespace WeftOne

/-! ### Claims and their checks -/

/-- The gate of wire `w` of a gate list from `n` inputs, or a nullary negation when `w` is not a
gate. -/
def gateAt (n : ℕ) (gates : List (Op × List ℕ)) (w : ℕ) : Op × List ℕ :=
  gates.getD (w - n) (.not, [])

/-- The value that a gate can be claimed to have, on the strength of its arguments: a conjunction
can be claimed true and a disjunction false, when all their arguments have that value. -/
def claimable (g : Op × List ℕ) : Option Bool :=
  match g.1 with
  | .not => none
  | .and _ => some true
  | .or _ => some false

/-- Replace gate `j` by a nullary conjunction or disjunction when it is claimed to have the value
it can be claimed to have. -/
def overrideGate (n : ℕ) (claims : List (ℕ × Bool)) (g : Op × List ℕ) (j : ℕ) : Op × List ℕ :=
  if claimable g = some true ∧ (n + j, true) ∈ claims then (.and 0, [])
  else if claimable g = some false ∧ (n + j, false) ∈ claims then (.or 0, [])
  else g

/-- The gates with the claimed ones replaced by constants. -/
def overrideGates (n : ℕ) (claims : List (ℕ × Bool)) (gates : List (Op × List ℕ)) :
    List (Op × List ℕ) :=
  gates.zipIdx.map fun p => overrideGate n claims p.1 p.2

/-- The value claimed for input `i`, if any. -/
def claimInput (claims : List (ℕ × Bool)) (i : ℕ) : Option Bool :=
  if (i, true) ∈ claims then some true else if (i, false) ∈ claims then some false else none

/-- The claimed values of the `n` inputs. -/
def claimInputs (n : ℕ) (claims : List (ℕ × Bool)) : List (Option Bool) :=
  (List.range n).map (claimInput claims)

/-- The checks of a claim: a claimed input is checked itself, and a gate claimed to have the value
it can be claimed to have is checked through its arguments. -/
def claimChecks (n : ℕ) (gates : List (Op × List ℕ)) (c : ℕ × Bool) : List (ℕ × Bool) :=
  if c.1 < n then [c]
  else if claimable (gateAt n gates c.1) = some c.2 then (gateAt n gates c.1).2.map (·, c.2)
  else []

/-- The larger of the first two entries of a list. -/
def maxTwo (l : List ℕ) : ℕ :=
  max (l.getD 0 0) (l.getD 1 0)

/-- The small depth of a gate from those of its arguments, capped at `d + 1`: a gate with at most
two arguments is one deeper than they are, and a gate with more arguments has depth `d + 1`. -/
def smallDepthOp (d : ℕ) (_op : Op) (l : List ℕ) : ℕ :=
  if l.length ≤ 2 then min (d + 1) (maxTwo l + 1) else d + 1

/-- The small depths of the wires of a gate list from `n` inputs, capped at `d + 1`: the length of
a longest path of gates with at most two arguments ending at a wire, through such gates only. -/
def smallDepths (d n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  gates.foldl (fun sd g => sd ++ [smallDepthOp d g.1 (g.2.map (sd.getD · (d + 1)))])
    (List.replicate n 0)

/-- The claims give wire `e.1` the value `e.2`: Kleene evaluation of the gates with the claimed
gates replaced by constants, from the claimed inputs, finds that value. -/
def claimsGive (n : ℕ) (gates : List (Op × List ℕ)) (e : ℕ × Bool) (claims : List (ℕ × Bool)) :
    Bool :=
  decide ((kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD e.1 none =
    some e.2)

/-- **The certificate check** for the value `e.2` of wire `e.1` of a gate list from `n` inputs: the
claims give the wire that value, and every check of a claim is at small depth at most `d`. -/
def claimsValidFor (d n : ℕ) (gates : List (Op × List ℕ)) (e : ℕ × Bool)
    (claims : List (ℕ × Bool)) : Bool :=
  claimsGive n gates e claims &&
    (claims.flatMap (claimChecks n gates)).all fun e =>
      decide ((smallDepths d n gates).getD e.1 (d + 1) ≤ d)

/-- **The certificate check** for the output wire `o` to be true. -/
def claimsValid (d n : ℕ) (gates : List (Op × List ℕ)) (o : ℕ) (claims : List (ℕ × Bool)) :
    Bool :=
  claimsValidFor d n gates (o, true) claims

/-! ### Basic facts -/

/-- The checks of valid claims are at small depth at most `d`. -/
theorem smallDepths_le_of_claimsValidFor {d n : ℕ} {gates : List (Op × List ℕ)} {e : ℕ × Bool}
    {claims : List (ℕ × Bool)} (h : claimsValidFor d n gates e claims = true) :
    ∀ e ∈ claims.flatMap (claimChecks n gates), (smallDepths d n gates).getD e.1 (d + 1) ≤ d :=
  fun e he => decide_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 e he)

@[simp] theorem length_overrideGates (n : ℕ) (claims : List (ℕ × Bool))
    (gates : List (Op × List ℕ)) : (overrideGates n claims gates).length = gates.length := by
  simp [overrideGates]

theorem getElem?_overrideGates (n : ℕ) (claims : List (ℕ × Bool)) (gates : List (Op × List ℕ))
    (j : ℕ) : (overrideGates n claims gates)[j]? = gates[j]?.map (overrideGate n claims · j) := by
  simp only [overrideGates, List.getElem?_map, List.getElem?_zipIdx, Option.map_map,
    Function.comp_def, zero_add]

theorem isCodeFrom_overrideGates {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) (claims : List (ℕ × Bool)) :
    Program.IsCodeFrom signature n 0 (overrideGates n claims gates) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  have hj' : j < gates.length := by simpa using hj
  simp only [overrideGates, List.getElem_map, List.getElem_zipIdx, zero_add, overrideGate]
  obtain ⟨h₁, h₂⟩ := h.getElem j hj'
  split_ifs <;> first | exact ⟨h₁, h₂⟩ | exact ⟨rfl, by simp⟩

theorem gateAt_add {n : ℕ} {gates : List (Op × List ℕ)} {j : ℕ} {g : Op × List ℕ}
    (hg : gates[j]? = some g) : gateAt n gates (n + j) = g := by
  simp [gateAt, List.getD_eq_getElem?_getD, hg]

@[simp] theorem length_claimInputs (n : ℕ) (claims : List (ℕ × Bool)) :
    (claimInputs n claims).length = n := by
  simp [claimInputs]

theorem getD_claimInputs {n : ℕ} (claims : List (ℕ × Bool)) {i : ℕ} (hi : i < n) :
    (claimInputs n claims).getD i none = claimInput claims i := by
  simp [claimInputs, List.getD_eq_getElem?_getD, hi]

/-- The Kleene value of a gate after replacing the claimed gates. -/
theorem getD_kleeneEval_overrideGates {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {ρ : List (Option Bool)} (hρ : ρ.length = n)
    (claims : List (ℕ × Bool)) {j : ℕ} {g : Op × List ℕ} (hg : gates[j]? = some g) :
    (kleeneEval ρ (overrideGates n claims gates)).getD (n + j) none =
      if claimable g = some true ∧ (n + j, true) ∈ claims then some true
      else if claimable g = some false ∧ (n + j, false) ∈ claims then some false
      else kleeneOp g.1 (g.2.map ((kleeneEval ρ (overrideGates n claims gates)).getD · none)) := by
  rw [getD_kleeneEval_add hρ (isCodeFrom_overrideGates h claims)
    (by rw [getElem?_overrideGates, hg, Option.map_some]), overrideGate]
  split_ifs <;> simp [kleeneOp, kleeneAnd, kleeneOr]

/-- The Boolean value of a gate, for an input list of length `n`. -/
private theorem getD_evalCode_add {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {j : ℕ}
    {g : Op × List ℕ} (hg : gates[j]? = some g) :
    (evalCode interpretation false x gates).getD (n + j) false =
      interpretation g.1 fun a => g.2[a.val]?.elim false
        ((evalCode interpretation false x gates).getD · false) := by
  subst hx
  exact getD_evalCode interpretation false x h hg

/-! ### Soundness -/

/-- **Replacing correctly claimed gates.** If every claim on an input, and every claim on a gate
of the value it can be claimed to have, is correct, then Kleene evaluation of the gates with the
claimed ones replaced, from the claimed inputs, approximates Boolean evaluation. -/
theorem approx_override {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {claims : List (ℕ × Bool)}
    (hcl : ∀ c ∈ claims, (c.1 < n ∨ claimable (gateAt n gates c.1) = some c.2) →
      (evalCode interpretation false x gates).getD c.1 false = c.2) (w : ℕ) :
    Approx ((kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD w none)
      ((evalCode interpretation false x gates).getD w false) := by
  have hρ := length_claimInputs n claims
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hw | hw
    · rw [getD_kleeneEval_of_lt _ _ (hρ.symm ▸ hw), getD_claimInputs _ hw, claimInput]
      split_ifs with h₁ h₂
      · exact approx_some.2 (hcl _ h₁ (.inl hw)).symm
      · exact approx_some.2 (hcl _ h₂ (.inl hw)).symm
      · exact approx_none _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
    rcases hg : gates[j]? with _ | g
    · rw [List.getD_eq_default _ _
        (by simp [length_kleeneEval, hρ, List.getElem?_eq_none_iff.1 hg])]
      exact approx_none _
    rw [getD_kleeneEval_overrideGates h hρ claims hg]
    split_ifs with h₁ h₂
    · exact approx_some.2 (hcl _ h₁.2 (.inr (gateAt_add hg ▸ h₁.1))).symm
    · exact approx_some.2 (hcl _ h₂.2 (.inr (gateAt_add hg ▸ h₂.1))).symm
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨harity, hlt⟩ := h.getElem j hj
    rw [getD_evalCode_add h hx hg, ← ofFn_elim_eq_map none _ _ harity]
    refine kleeneInterpretation_approx _ _ _ fun a => ?_
    rcases ha : gates[j].2[a.val]? with _ | i
    · exact approx_none _
    · exact ih i (hlt i (List.mem_of_getElem? ha))

/-- A claimable gate has the value it can be claimed to have exactly when all its arguments do. -/
theorem getD_evalCode_eq_iff_of_claimable {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {j : ℕ}
    {g : Op × List ℕ} (hg : gates[j]? = some g) {b : Bool} (hb : claimable g = some b) :
    (evalCode interpretation false x gates).getD (n + j) false = b ↔
      ∀ c ∈ g.2, (evalCode interpretation false x gates).getD c false = b := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  have hlen := hgj ▸ (h.getElem j hj).1
  rw [getD_evalCode_add h hx hg]
  cases op with
  | not => simp [claimable] at hb
  | and m | or m =>
    obtain rfl := Option.some.inj hb
    simp only [Op.arity] at hlen
    subst hlen
    simp [interpretation_and, interpretation_or, List.mem_iff_getElem, Fin.forall_iff]

/-- **Soundness of claims.** If claims give a wire a value and every check of a claim holds on an
input, the wire has that value on the input. -/
theorem eval_of_claimsGive {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {e : ℕ × Bool} {claims : List (ℕ × Bool)}
    (hgive : claimsGive n gates e claims = true) {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ e ∈ claims.flatMap (claimChecks n gates),
      (evalCode interpretation false x gates).getD e.1 false = e.2) :
    (evalCode interpretation false x gates).getD e.1 false = e.2 := by
  rw [claimsGive, decide_eq_true_eq] at hgive
  refine (approx_some.1 (hgive ▸ approx_override h hx (fun c hc hcases => ?_) e.1)).symm
  rcases Nat.lt_or_ge c.1 n with hlt | hge
  · exact hchecks c (List.mem_flatMap.2 ⟨c, hc, by simp [claimChecks, hlt]⟩)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
    have hb := hcases.resolve_left hge.not_gt
    rcases hg : gates[j]? with _ | g
    · simp [gateAt, hj, List.getD_eq_getElem?_getD, hg, claimable] at hb
    rw [hj, gateAt_add hg] at hb
    rw [hj, getD_evalCode_eq_iff_of_claimable h hx hg hb]
    exact fun c' hc' => hchecks (c', c.2) (List.mem_flatMap.2
      ⟨c, hc, by simp [claimChecks, hj, gateAt_add hg, hb, Nat.not_lt.2 (Nat.le_add_right n j),
        hc']⟩)

/-- **Soundness of the certificate check.** If claims are valid for wire `o` and every check of a
claim holds on an input, the input makes wire `o` true. -/
theorem eval_of_claimsValid {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {o : ℕ} {claims : List (ℕ × Bool)}
    (hvalid : claimsValid d n gates o claims = true) {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ e ∈ claims.flatMap (claimChecks n gates),
      (evalCode interpretation false x gates).getD e.1 false = e.2) :
    (evalCode interpretation false x gates).getD o false = true :=
  eval_of_claimsGive h (Bool.and_eq_true_iff.1 hvalid).1 hx hchecks

/-! ### Small depths and the inputs that determine a wire -/

theorem smallDepths_eq (d n : ℕ) {gates : List (Op × List ℕ)}
    (h : ∀ g ∈ gates, g.2.length = g.1.arity) :
    smallDepths d n gates = evalCode (σ := signature) (fun op a => smallDepthOp d op (List.ofFn a))
      (d + 1) (List.replicate n 0) gates :=
  foldl_eq_evalCode (σ := signature) (smallDepthOp d) (d + 1) _ h

theorem getD_smallDepths_add {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {j : ℕ} {g : Op × List ℕ}
    (hg : gates[j]? = some g) :
    (smallDepths d n gates).getD (n + j) (d + 1) =
      smallDepthOp d g.1 (g.2.map ((smallDepths d n gates).getD · (d + 1))) := by
  rw [smallDepths_eq d n (length_eq_arity_of_isCodeFrom h)]
  exact getD_evalCode_eq_map (σ := signature) (smallDepthOp d) (fun _ _ => rfl) (d + 1)
    List.length_replicate h hg

theorem getD_smallDepths_of_lt (d n : ℕ) (gates : List (Op × List ℕ)) {w : ℕ} (hw : w < n) :
    (smallDepths d n gates).getD w (d + 1) = 0 := by
  suffices ∀ x, x <+: gates.foldl
      (fun sd g => sd ++ [smallDepthOp d g.1 (g.2.map (sd.getD · (d + 1)))]) x by
    obtain ⟨t, ht⟩ := this (List.replicate n 0)
    rw [smallDepths, ← ht, List.getD_append _ _ _ _ (by simpa using hw)]
    simp [List.getD_eq_getElem?_getD, hw]
  induction gates with
  | nil => exact fun _ => List.prefix_refl _
  | cons _ _ ih => exact fun _ => (List.prefix_append _ _).trans (ih _)

/-- Inputs have depth zero. -/
private theorem getD_evalCode_depth_of_lt (cost : Op → ℕ) {n : ℕ} (gates : List (Op × List ℕ))
    {w : ℕ} (hw : w < n) : (evalCode (depthInterpretation (σ := signature) cost) 0
      (List.replicate n 0) gates).getD w 0 = 0 := by
  rw [getD_evalCode_of_lt _ _ _ _ (by simpa using hw)]
  simp [hw]

theorem length_smallDepths (d n : ℕ) (gates : List (Op × List ℕ)) :
    (smallDepths d n gates).length = n + gates.length := by
  unfold smallDepths
  conv_rhs => rw [← List.length_replicate (n := n) (a := 0)]
  generalize List.replicate n 0 = x
  induction gates generalizing x with
  | nil => simp
  | cons _ _ ih =>
    rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private theorem le_maxTwo {l : List ℕ} (hl : l.length ≤ 2) {v : ℕ} (hv : v ∈ l) : v ≤ maxTwo l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp [maxTwo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem maxTwo_le {l : List ℕ} {D : ℕ} (h : ∀ v ∈ l, v ≤ D) : maxTwo l ≤ D :=
  max_le (List.getD_le_of_forall_le h 0) (List.getD_le_of_forall_le h 1)

/-- **Wires of small depth are determined by few inputs.** A wire of small depth `D ≤ d` has a set
of at most `2 ^ D` inputs such that Kleene evaluation from partial inputs that agree with an
input `x` on that set knows the value of the wire on `x`. -/
theorem exists_determining {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {w D : ℕ}
    (hw : (smallDepths d n gates).getD w (d + 1) ≤ D) (hD : D ≤ d) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ D ∧ (∀ s ∈ S, s < n) ∧
      ∀ (x : List Bool) (ρ : List (Option Bool)), x.length = n → ρ.length = n →
        (∀ s ∈ S, ρ.getD s none = some (x.getD s false)) →
        (kleeneEval ρ gates).getD w none =
          some ((evalCode interpretation false x gates).getD w false) := by
  induction w using Nat.strong_induction_on generalizing D with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · refine ⟨{w}, by simpa using Nat.one_le_two_pow, by simpa using hwn, fun x ρ hx hρ hS => ?_⟩
      rw [getD_kleeneEval_of_lt _ _ (by omega), getD_evalCode_of_lt _ _ _ _ (by omega)]
      exact hS w (Finset.mem_singleton_self w)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    rcases hg : gates[j]? with _ | g
    · rw [List.getD_eq_default _ _
        (by simp [length_smallDepths, List.getElem?_eq_none_iff.1 hg])] at hw
      omega
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨hlen, hlt⟩ := h.getElem j hj
    rw [getD_smallDepths_add h hg, smallDepthOp, List.length_map] at hw
    split_ifs at hw with h2
    · have hmin := min_le_iff.1 hw
      choose! S hScard hSlt hSdet using fun c (hc : c ∈ gates[j].2) =>
        ih c (hlt c hc) (D := D - 1)
          (by
            have := le_maxTwo (by simpa only [List.length_map] using h2)
              (List.mem_map_of_mem (f := ((smallDepths d n gates).getD · (d + 1))) hc)
            omega)
          (by omega)
      refine ⟨gates[j].2.toFinset.biUnion S, ?_,
        fun s hs => (Finset.mem_biUnion.1 hs).elim fun c ⟨hc, hs⟩ =>
          hSlt c (List.mem_toFinset.1 hc) s hs,
        fun x ρ hx hρ hagree => ?_⟩
      · refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c hc =>
          hScard c (List.mem_toFinset.1 hc))).trans ?_
        simpa only [Finset.sum_const, smul_eq_mul] using
          (Nat.mul_le_mul_right (2 ^ (D - 1)) ((List.toFinset_card_le _).trans h2)).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
      · rw [getD_kleeneEval_add hρ h hg, getD_evalCode_add h hx hg,
          (List.map_congr_left fun c hc => hSdet c hc x ρ hx hρ fun s hs =>
            hagree s (Finset.mem_biUnion.2 ⟨c, List.mem_toFinset.2 hc, hs⟩)).trans
            (List.map_map (g := some)
              (f := ((evalCode interpretation false x gates).getD · false))).symm,
          ← ofFn_elim_eq_map (σ := signature) false _ _ hlen, List.map_ofFn,
          ← kleeneInterpretation_some]
        rfl
    · omega

/-! ### Depth bounds -/

/-- A wire of weft zero has small depth at most its depth. -/
theorem getD_smallDepths_le {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {w : ℕ} (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD w 0 = 0) :
    (smallDepths d n gates).getD w (d + 1) ≤
      (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        gates).getD w 0 := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · simpa only [getD_smallDepths_of_lt _ _ _ hwn] using Nat.zero_le _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    have hg : gates[j]? = some gates[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨hlen, hlt⟩ := h.getElem j (by omega)
    have h2 : gates[j].2.length ≤ 2 := by
      have hcost := (cost_le_getD_evalCode_depth (largeGateCost signature) h hg).trans_eq hwd
      unfold largeGateCost at hcost
      rw [hlen]
      split_ifs at hcost <;> omega
    simp only [getD_smallDepths_add h hg, smallDepthOp, List.length_map, h2, ↓reduceIte]
    refine (min_le_right _ _).trans
      (Nat.add_le_of_le_sub (cost_le_getD_evalCode_depth 1 h hg) (maxTwo_le fun v hv => ?_))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    have h1 : _ + 1 ≤ _ := getD_evalCode_depth_le 1 h hg hc
    have := getD_evalCode_depth_le (largeGateCost signature) h hg hc
    have := ih c (hlt c hc) ((hlt c hc).trans hw) (by omega)
    omega

/-! ### Completeness -/

/-- Under correct claims, a known Kleene value is the Boolean value. -/
theorem getD_kleeneEval_overrideGates_eq {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {claims : List (ℕ × Bool)}
    (hcl : ∀ c ∈ claims, (evalCode interpretation false x gates).getD c.1 false = c.2) {w : ℕ}
    (hne : (kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD w none ≠ none) :
    (kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD w none =
      some ((evalCode interpretation false x gates).getD w false) := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
  exact hb.trans
    (congrArg some (approx_some.1 (hb ▸ approx_override h hx (fun _ h _ => hcl _ h) w)))

/-- A conjunction with a false argument, or a disjunction with a true one, is known. -/
private theorem kleeneOp_of_claimable {g : Op × List ℕ} {b : Bool} (hb : claimable g = some b)
    {l : List (Option Bool)} (hl : some (!b) ∈ l) : kleeneOp g.1 l ≠ none := by
  rcases g with ⟨_ | m | m, args⟩ <;> cases b <;>
    simp_all [claimable, kleeneOp, kleeneAnd_of_mem, kleeneOr_of_mem]

private theorem getD_kleeneEval_overrideGates_ne_none {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) (claims : List (ℕ × Bool)) {j : ℕ}
    {g : Op × List ℕ} (hg : gates[j]? = some g)
    (hne : kleeneOp g.1 (g.2.map ((kleeneEval (claimInputs n claims)
      (overrideGates n claims gates)).getD · none)) ≠ none) :
    (kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD (n + j) none ≠
      none := by
  rw [getD_kleeneEval_overrideGates h (length_claimInputs n claims) claims hg]
  split_ifs <;> first | exact Option.some_ne_none _ | exact hne

/-- A large gate can be claimed to have some value. -/
private theorem exists_claimable {g : Op × List ℕ} (hg : 2 < g.1.arity) :
    ∃ b, claimable g = some b := by
  obtain ⟨_ | _ | _, args⟩ := g
  · simp [Op.arity] at hg
  all_goals exact ⟨_, rfl⟩

/-- **Claims for a wire.** A wire of weft at most `t + 1` has a list of at most `2 ^ depth` correct
claims whose checks have weft at most `t` and are no deeper than the wire, such that with any
correct claims including them, Kleene evaluation of the gates with the claimed ones replaced knows
the wire. -/
private theorem exists_claims {t n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {w : ℕ}
    (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD w 0 ≤ t + 1) :
    ∃ cl : List (ℕ × Bool),
      cl.length ≤ 2 ^ (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        gates).getD w 0 ∧
      (∀ c ∈ cl, c.1 < n + gates.length ∧
        (evalCode interpretation false x gates).getD c.1 false = c.2) ∧
      (∀ e ∈ cl.flatMap (claimChecks n gates), e.1 < n + gates.length ∧
        (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
          gates).getD e.1 0 ≤ t ∧
        (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
          gates).getD e.1 0 ≤
          (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
            gates).getD w 0) ∧
      ∀ claims : List (ℕ × Bool), cl ⊆ claims →
        (∀ c ∈ claims, (evalCode interpretation false x gates).getD c.1 false = c.2) →
        (kleeneEval (claimInputs n claims) (overrideGates n claims gates)).getD w none ≠ none := by
  set v := evalCode interpretation false x gates
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · refine ⟨[(w, v.getD w false)], by simpa using Nat.one_le_two_pow, by simp [hw],
        fun e he => ?_, fun claims hsub _ => ?_⟩
      · obtain rfl : e = (w, v.getD w false) := by
          simpa only [List.flatMap_singleton, claimChecks, hwn, ↓reduceIte,
            List.mem_singleton] using he
        exact ⟨hw, (getD_evalCode_depth_of_lt _ gates hwn).trans_le (Nat.zero_le t), le_rfl⟩
      have hmem := hsub (List.mem_singleton_self _)
      rw [getD_kleeneEval_of_lt _ _ (by simp [hwn]), getD_claimInputs _ hwn, claimInput]
      cases hb : v.getD w false <;> split_ifs <;> simp_all
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    obtain ⟨g, hg⟩ : ∃ g, gates[j]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hlen, hlt⟩ := (List.getElem?_eq_some_iff.1 hg).2 ▸ h.getElem j (by omega)
    have hwdc (c : ℕ) (hc : c ∈ g.2) := (getD_evalCode_depth_le _ h hg hc).trans hwd
    have hdpc (c : ℕ) (hc : c ∈ g.2) : _ + 1 ≤ _ := getD_evalCode_depth_le 1 h hg hc
    have hle (c : ℕ) (hc : c ∈ g.2) := (Nat.le_succ _).trans (hdpc c hc)
    have ihc (c : ℕ) (hc : c ∈ g.2) := ih c (hlt c hc) ((hlt c hc).trans hw)
      ((Nat.le_add_right _ _).trans (hwdc c hc))
    by_cases hlarge : 2 < g.2.length
    · have hcost : largeGateCost signature g.1 = 1 := by grind [largeGateCost]
      obtain ⟨b0, hb0⟩ := exists_claimable (hlarge.trans_eq hlen)
      by_cases hvb : v.getD (n + j) false = b0
      · refine ⟨[(n + j, b0)], by simpa using Nat.one_le_two_pow,
          fun c hc => List.mem_singleton.1 hc ▸ ⟨hw, hvb⟩, fun e he => ?_, fun claims hsub _ => by
            rw [getD_kleeneEval_overrideGates h (length_claimInputs n claims) claims hg]
            cases b0 <;> simp [hb0, hsub (List.mem_singleton_self _)]⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (by
          simpa only [List.flatMap_singleton, claimChecks, Nat.not_lt.2 (Nat.le_add_right n j),
            gateAt_add hg, hb0, ↓reduceIte] using he)
        exact ⟨(hlt c hc).trans hw, Nat.le_of_succ_le_succ
          ((Nat.add_le_add_left hcost.ge _).trans (hwdc c hc)), hle c hc⟩
      · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ g.2, v.getD c false ≠ b0 := by
          simpa only [v, getD_evalCode_eq_iff_of_claimable h hx hg hb0, not_forall,
            Classical.not_imp, exists_prop] using hvb
        obtain ⟨cl, hlen', hcorr', hchk', hfin'⟩ := ihc c hc
        exact ⟨cl, hlen'.trans (Nat.pow_le_pow_right two_pos (hle c hc)), hcorr',
          fun e he => (hchk' e he).imp_right (.imp_right (·.trans (hle c hc))),
          fun claims hsub hcorr => getD_kleeneEval_overrideGates_ne_none h claims hg
            (kleeneOp_of_claimable hb0 (List.mem_map.2 ⟨c, hc,
              (getD_kleeneEval_overrideGates_eq h hx hcorr (hfin' claims hsub hcorr)).trans
                (congrArg some (Bool.eq_not_iff.2 hvc))⟩))⟩
    · choose! CL hCL_len hCL_corr hCL_chk hCL_fin using ihc
      refine ⟨g.2.flatMap CL, ?_, List.forall_mem_flatMap.2 hCL_corr,
        List.flatMap_assoc ▸ List.forall_mem_flatMap.2 (fun c hc e he =>
          (hCL_chk c hc e he).imp_right (.imp_right (·.trans (hle c hc)))),
        fun claims hsub hcorr => getD_kleeneEval_overrideGates_ne_none h claims hg ?_⟩
      · have h1 : 1 ≤ _ := cost_le_getD_evalCode_depth 1 h hg
        refine (List.length_flatMap ▸ List.sum_le_length_nsmul _ _ (List.forall_mem_map.2
          fun c hc => (hCL_len c hc).trans (Nat.pow_le_pow_right two_pos
            (Nat.le_sub_one_of_lt (hdpc c hc))))).trans ?_
        simpa only [List.length_map, smul_eq_mul] using
          (Nat.mul_le_mul_right _ (Nat.le_of_not_lt hlarge)).trans_eq
            (by rw [← pow_succ', Nat.sub_add_cancel h1])
      · rw [(List.map_congr_left fun c hc => getD_kleeneEval_overrideGates_eq h hx hcorr
            (hCL_fin c hc claims (fun _ h' => hsub (List.mem_flatMap.2 ⟨c, hc, h'⟩)) hcorr)).trans
          (List.map_map (g := some) (f := (v.getD · false))).symm]
        exact kleeneOp_map_some_ne_none g.1 ((List.length_map ..).trans hlen)

/-- Correct claims give correct checks. -/
theorem checks_correct {n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {claims : List (ℕ × Bool)}
    (hcl : ∀ c ∈ claims, (evalCode interpretation false x gates).getD c.1 false = c.2) :
    ∀ e ∈ claims.flatMap (claimChecks n gates),
      (evalCode interpretation false x gates).getD e.1 false = e.2 := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  unfold claimChecks at he
  split_ifs at he with h₁ h₂
  · exact List.mem_singleton.1 he ▸ hcl c hc
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h₁)
    rcases hg : gates[j]? with _ | g
    · simp [gateAt, hj, List.getD_eq_getElem?_getD, hg, claimable] at h₂
    rw [hj, gateAt_add hg] at h₂ he
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 he
    exact ((getD_evalCode_eq_iff_of_claimable h hx hg h₂).1 (hj ▸ hcl c hc)) c' hc'
  · cases he

/-- **Completeness of claims.** A wire of weft at most `t + 1` and depth at most `d` has a list of
at most `2 ^ d` claims, correct on the input, that give it its value and whose checks have weft at
most `t` and depth at most `d`. -/
theorem exists_claimsGive {t d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {w : ℕ}
    (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD w 0 ≤ t + 1)
    (hdp : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD w 0 ≤ d) :
    ∃ claims : List (ℕ × Bool), claims.length ≤ 2 ^ d ∧
      (∀ c ∈ claims, c.1 < n + gates.length ∧
        (evalCode interpretation false x gates).getD c.1 false = c.2) ∧
      claimsGive n gates (w, (evalCode interpretation false x gates).getD w false) claims = true ∧
      ∀ e ∈ claims.flatMap (claimChecks n gates), e.1 < n + gates.length ∧
        (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
          gates).getD e.1 0 ≤ t ∧
        (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
          gates).getD e.1 0 ≤ d := by
  obtain ⟨cl, hlen, hcorr, hchk, hfin⟩ := exists_claims h hx hw hwd
  exact ⟨cl, hlen.trans (Nat.pow_le_pow_right (by decide) hdp), hcorr,
    decide_eq_true (getD_kleeneEval_overrideGates_eq h hx (fun c hc => (hcorr c hc).2)
      (hfin cl (.refl _) fun c hc => (hcorr c hc).2)),
    fun e he => (hchk e he).imp_right (.imp_right (·.trans hdp))⟩

/-- **Completeness of the certificate check.** If wire `w` has weft at most one and depth at most
`d`, then some list of at most `2 ^ d` claims that are correct on the input is valid for its
value. -/
theorem exists_claimsValidFor {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {w : ℕ}
    (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD w 0 ≤ 1)
    (hdp : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD w 0 ≤ d) :
    ∃ claims : List (ℕ × Bool), claims.length ≤ 2 ^ d ∧
      (∀ c ∈ claims, c.1 < n + gates.length ∧
        (evalCode interpretation false x gates).getD c.1 false = c.2) ∧
      claimsValidFor d n gates (w, (evalCode interpretation false x gates).getD w false)
        claims = true := by
  obtain ⟨cl, hlen, hcorr, hgive, hchk⟩ := exists_claimsGive (t := 0) h hx hw hwd hdp
  exact ⟨cl, hlen, hcorr, Bool.and_eq_true_iff.2 ⟨hgive, List.all_eq_true.2 fun e he =>
    decide_eq_true ((getD_smallDepths_le h (hchk e he).1
      (Nat.le_zero.1 (hchk e he).2.1)).trans (hchk e he).2.2)⟩⟩

/-- **Completeness of the certificate check** for a true wire `o`, of weft at most one and depth at
most `d`. -/
theorem exists_claimsValid {d n : ℕ} {gates : List (Op × List ℕ)}
    (h : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n) {o : ℕ}
    (ho : o < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0)
      gates).getD o 0 ≤ 1)
    (hdp : (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      gates).getD o 0 ≤ d)
    (hv : (evalCode interpretation false x gates).getD o false = true) :
    ∃ claims : List (ℕ × Bool), claims.length ≤ 2 ^ d ∧
      (∀ c ∈ claims, c.1 < n + gates.length ∧
        (evalCode interpretation false x gates).getD c.1 false = c.2) ∧
      claimsValid d n gates o claims = true := by
  obtain ⟨cl, hlen, hcorr, hvalid⟩ := exists_claimsValidFor h hx ho hwd hdp
  exact ⟨cl, hlen, hcorr, by rwa [hv] at hvalid⟩

/-! ### Polynomial time -/

/-- The encoding of lists of claims, with wires in unary. -/
abbrev encClaimList : List (ℕ × Bool) ↪ List Bool :=
  encList (encProd encUnary encBool)

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {nf : γ → ℕ} {gf : γ → List (Op × List ℕ)}
  {of : γ → ℕ} {cf : γ → List (ℕ × Bool)}

/-- Whether an operation, by its number, can be claimed to have value `b`. -/
private def claimFlag (op : Op) (b : Bool) : Bool :=
  !(op.toNat == 0) && ((op.toNat % 2 == 1) == b)

private theorem claimFlag_eq (op : Op) (b : Bool) (g : List ℕ) :
    claimFlag op b = decide (claimable (op, g) = some b) := by
  cases op <;> cases b <;> simp [claimFlag, claimable, Op.toNat, Nat.add_mod]

private theorem claimInput_eq (claims : List (ℕ × Bool)) (i : ℕ) :
    claimInput claims i = if decide ((i, true) ∈ claims) then some true
      else if decide ((i, false) ∈ claims) then some false else none := by
  simp only [claimInput, decide_eq_true_eq]

@[local fun_prop]
private theorem computableInPolyTime_claimInputs
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => claimInputs (nf a) (cf a)) encIn
      (encList (encSilentOption encBool)) := by
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  simp only [claimInput_eq]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_claimFlag {f : γ → Op × List ℕ} {b : γ → Bool}
    (hf : ComputableInPolyTime f encIn (Circuit.encGate encOp))
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => claimFlag (f a).1 (b a)) encIn encBool := by
  have hop : ComputableInPolyTime (fun a => (f a).1.toNat) encIn encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hf).of_enc_eq fun _ => rfl
  unfold claimFlag
  polytime

private theorem overrideGate_eq (n : ℕ) (claims : List (ℕ × Bool)) (g : Op × List ℕ) (j : ℕ) :
    overrideGate n claims g j =
      if claimFlag g.1 true && decide ((n + j, true) ∈ claims) then (.and 0, [])
      else if claimFlag g.1 false && decide ((n + j, false) ∈ claims) then (.or 0, [])
      else g := by
  simp only [overrideGate, claimFlag_eq g.1 _ g.2, Bool.and_eq_true, decide_eq_true_eq]

@[local fun_prop]
private theorem computableInPolyTime_overrideGates
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => overrideGates (nf a) (cf a) (gf a)) encIn
      (encList (Circuit.encGate encOp)) := by
  simp only [overrideGates, overrideGate_eq]
  polytime

private theorem claimChecks_eq (n : ℕ) (gates : List (Op × List ℕ)) (c : ℕ × Bool) :
    claimChecks n gates c = if decide (c.1 < n) then [c]
      else if claimFlag (gateAt n gates c.1).1 c.2 then (gateAt n gates c.1).2.map (·, c.2)
      else [] := by
  simp only [claimChecks, claimFlag_eq _ _ (gateAt n gates c.1).2, decide_eq_true_eq]

/-- **The checks of claims are polynomial-time**, for inputs, gates and claims computed in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checks
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => (cf a).flatMap (claimChecks (nf a) (gf a))) encIn
      (encList (encProd encNat encBool)) := by
  refine ComputableInPolyTime.flatMapWithInput hc ?_
  simp only [claimChecks_eq]
  have _ : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => p.2)
      (encProd encIn (encProd encUnary encBool)) (encProd encNat encBool) := by
    simpa only [Prod.eta] using (by polytime : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) => (p.2.1, p.2.2)) _ _)
  polytime [gateAt]

private theorem computableInPolyTime_smallDepthOp (d : ℕ) :
    ComputableInPolyTime (fun l : List ℕ => smallDepthOp d Op.not l) (encList encUnary)
      encUnary := by
  fun_prop [smallDepthOp, maxTwo]

private theorem smallDepthOp_le (d : ℕ) (op : Op) (l : List ℕ) : smallDepthOp d op l ≤ d + 1 := by
  by_cases h : l.length ≤ 2 <;> simp [smallDepthOp, h]

private theorem computableInPolyTime_smallDepths (d : ℕ)
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun a => smallDepths d (nf a) (gf a)) encIn (encList encUnary) := by
  refine ComputableInPolyTime.foldl_of_bounded_growth (encA := Circuit.encGate encOp) hg
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)) ?_
    (growth := 2 * (d + 1) + 5) fun sd g => ?_
  · exact ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' ((computableInPolyTime_smallDepthOp d).comp
        (ComputableInPolyTime.mapWithInput (by fun_prop)
          (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
            (d + 1) (by fun_prop) (by fun_prop)))) (by fun_prop))
  · have := smallDepthOp_le d g.1 (g.2.map (sd.getD · (d + 1)))
    enc_len [encList_append, List.append_nil]

/-- Whether claims give a wire a value is decided in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_claimsGive {ef : γ → ℕ × Bool}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (he : ComputableInPolyTime ef encIn (encProd encNat encBool))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => claimsGive (nf a) (gf a) (ef a) (cf a)) encIn encBool := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encSilentOption encBool)
    (encL := encList (encSilentOption encBool)) none
    (computableInPolyTime_kleeneEval (computableInPolyTime_claimInputs hn hc)
      (computableInPolyTime_overrideGates hn hg hc)) he.fst'
  polytime [claimsGive]

/-- **The certificate check is polynomial-time**, for a fixed depth bound `d` and inputs, gates,
wire, value and claims computed in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_claimsValidFor (d : ℕ) {ef : γ → ℕ × Bool}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (he : ComputableInPolyTime ef encIn (encProd encNat encBool))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => claimsValidFor d (nf a) (gf a) (ef a) (cf a)) encIn
      encBool := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
    (d + 1) ((computableInPolyTime_smallDepths d hn hg).comp
      (g := fun p : γ × (ℕ × Bool) => p.1) (by polytime))
    (by polytime : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => p.2.1)
      (encProd encIn (encProd encNat encBool)) encNat)
  polytime [claimsValidFor]

/-- The certificate check for a true output is polynomial-time. -/
theorem computableInPolyTime_claimsValid (d : ℕ)
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (ho : ComputableInPolyTime of encIn encNat)
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => claimsValid d (nf a) (gf a) (of a) (cf a)) encIn encBool :=
  computableInPolyTime_claimsValidFor d hn hg (ho.prod (.const true)) hc

end PolyTime

/-! ### Circuits -/

section Circuits

variable {n : ℕ} (c : Circuit signature n 1)

/-- **Soundness for circuits.** If claims are valid for the output of a circuit and every check
of a claim holds on an input, the circuit accepts the input. -/
theorem eval_of_claimsValid_circuit {d : ℕ} {claims : List (ℕ × Bool)}
    (hvalid : claimsValid d n c.code.1 (c.outputs 0).toNat claims = true) (x : BitString n)
    (hchecks : ∀ e ∈ claims.flatMap (claimChecks n c.code.1),
      (evalCode interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2) :
    c.eval interpretation x 0 = true := by
  rw [c.eval_eq_getD interpretation false]
  exact eval_of_claimsValid c.isCodeFrom_code hvalid (List.length_ofFn) hchecks

/-- **Completeness for circuits.** If a circuit of weft at most one and depth at most `d` accepts
an input, some list of at most `2 ^ d` claims that are correct on the input is valid for its
output. -/
theorem exists_claimsValid_circuit {d : ℕ} (hw : c.weft ≤ 1) (hd : c.depth ≤ d) (x : BitString n)
    (hx : c.eval interpretation x 0 = true) :
    ∃ claims : List (ℕ × Bool), claims.length ≤ 2 ^ d ∧
      (∀ e ∈ claims, e.1 < n + c.code.1.length ∧
        (evalCode interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2) ∧
      claimsValid d n c.code.1 (c.outputs 0).toNat claims = true := by
  rw [c.eval_eq_getD interpretation false] at hx
  refine exists_claimsValid c.isCodeFrom_code List.length_ofFn (c.toNat_outputs_lt 0) ?_ ?_ hx
  · simpa only [Circuit.getD_evalCode_depthInterpretation] using c.weft_le_iff.1 hw 0
  · simpa only [Circuit.getD_evalCode_depthInterpretation] using
      (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hd)

end Circuits

end WeftOne

end Cslib.Circuits.Boolean.Unbounded
