/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.MPoly
public import CslibFrontier.Probability.CountLaw

/-!
# Certificates of secret-independent laws of polynomial views

A masked circuit's probe observes a list of Boolean values that are polynomials over `GF(2)`
(`Cslib.Digital.MPoly`) in the secret and in uniform random bits. This file checks, by a kernel
computation on a certificate, that such a view has the same law for every secret
(`Cslib.Probability.LawIndep`).

**Views.** An assignment family `α : σ → R → ℕ → Bool` gives the value of each variable for the
secret `s` and the randomness `r`; the polynomial view of a list `C` of polynomials is
`Cslib.Digital.MPoly.pview α C s r`, the list of their values. Two families are used:

* `Cslib.Digital.MPoly.asg`: the randomness `r : Fin n → Bool` gives variables `0` to `n - 1`, the
  secret the others;
* `Cslib.Digital.MPoly.cutval`: the values of a list `Z` of polynomials under `asg`, variable `j`
  standing for `Z[j]`; a view of polynomials in these variables is a function of the view of `Z`,
  a **cut**.

**Steps** (`Cslib.Digital.MPoly.Step`), each of which keeps the view's law secret-independent if
the law after the step is:

* `xor i j`: add coordinate `j` to coordinate `i` (an invertible map of the view);
* `subst v g`: substitute `v + g` for a variable `v` that the randomness can flip on its own
  (`Cslib.Digital.MPoly.FlipVar`), with `g` free of `v`; for each secret, `r ↦ r` with `v`
  flipped by `g` is an involution of the randomness (a bijection that may depend on the secret),
  so the view's law is unchanged.

More is true: for every secret, the law before the steps is that of one function of the view after
them (`Cslib.Digital.MPoly.exists_lawCount_eq_of_runSteps`). So a bound on how far the law after the
steps moves with the secret is also one for the law before them.

**Ends.** `Cslib.Digital.MPoly.certCheck`: after the steps no coordinate reads a secret variable,
so the view does not depend on the secret at all (`Cslib.Digital.MPoly.certCheck_sound`).
`Cslib.Digital.MPoly.cutCheck`: steps on a cut whose flippable variables are fresh random bits
(`Cslib.Digital.MPoly.cutFlip`), then a certificate for the cut, with the coordinates that the
final view no longer reads set to `0` (`Cslib.Digital.MPoly.cutCheck_sound`).
-/

@[expose] public section

namespace Cslib.Digital.MPoly

/-- A step of a law certificate. -/
inductive Step where
  /-- Add coordinate `j` to coordinate `i`. -/
  | xor (i j : ℕ)
  /-- Substitute `v + g` for the random variable `v`. -/
  | subst (v : ℕ) (g : MPoly)

/-- The step's side condition, for the flippable variables `flip`. -/
def Step.ok (flip : ℕ → Bool) : Step → Bool
  | .xor i j => i != j
  | .subst v g => flip v && !hasVar v g

/-- The coordinates after the step. -/
def Step.apply : Step → List MPoly → List MPoly
  | .xor i j, C => C.set i (add (C.getD i []) (C.getD j []))
  | .subst v g, C => C.map (substVar v g)

/-- Run the steps, checking their side conditions. -/
def runSteps (flip : ℕ → Bool) : List Step → List MPoly → Option (List MPoly)
  | [], C => some C
  | s :: ss, C => bif s.ok flip then runSteps flip ss (s.apply C) else none

/-- No coordinate reads a variable `≥ n`. -/
def below (n : ℕ) (C : List MPoly) : Bool := C.all fun p => p.all fun m => Nat.blt m (2 ^ n)

/-- **The certificate check**: the steps, with variables `< n` random, end in coordinates that read
only random variables. -/
def certCheck (n : ℕ) (C : List MPoly) (steps : List Step) : Bool :=
  match runSteps (fun v => Nat.blt v n) steps C with
  | some C' => below n C'
  | none => false

/-! ### Soundness -/

open Cslib.Probability

variable {σ R : Type*} [Fintype R]

/-- **The polynomial view**: the values of the coordinates `C` for the secret `s` and the
randomness `r`, under the assignment family `α`. -/
def pview (α : σ → R → ℕ → Bool) (C : List MPoly) (s : σ) (r : R) : List Bool :=
  C.map (eval (α s r))

omit [Fintype R] in
/-- A view is the list of the values of its polynomials. -/
theorem pview_eq_ofFn (α : σ → R → ℕ → Bool) (C : List MPoly) (s : σ) (r : R) :
    pview α C s r = List.ofFn fun i : Fin C.length => eval (α s r) C[i] :=
  List.ext_getElem (by simp [pview]) fun i h₁ h₂ => by simp [pview]

/-- **A flippable variable**: some involution of the randomness, for every bit `b`, adds `b` to
variable `v` and changes no other variable, whatever the secret. -/
def FlipVar (α : σ → R → ℕ → Bool) (v : ℕ) : Prop :=
  ∃ fl : R → Bool → R, (∀ r b, fl (fl r b) b = r) ∧
    ∀ s r b, α s (fl r b) = Function.update (α s r) v (α s r v ^^ b)

/-- Adding coordinate `j` to coordinate `i` twice changes nothing. -/
private theorem set_xor_set_xor (l : List Bool) {i j : ℕ} (hij : i ≠ j) :
    let l' := l.set i (l.getD i false ^^ l.getD j false)
    l = l'.set i (l'.getD i false ^^ l'.getD j false) := by
  intro l'
  apply List.ext_getElem?
  intro n
  simp only [l', List.getElem?_set, List.length_set, List.getD_eq_getElem?_getD]
  by_cases hn : i = n
  · subst hn
    by_cases hi : i < l.length
    · simp [hi, hij]
    · simp [hi]
  · simp [hn]

/-- The law of the view of `C` is, for every secret, that of one function of the view of `C'`. -/
private def LawFactors (α : σ → R → ℕ → Bool) (C C' : List MPoly) : Prop :=
  ∃ f : List Bool → List Bool, ∀ s a,
    lawCount (pview α C s) a = lawCount (fun r => f (pview α C' s r)) a

private theorem lawFactors_xor {α : σ → R → ℕ → Bool} {C : List MPoly} {i j : ℕ} (hij : i ≠ j) :
    LawFactors α C (C.set i (add (C.getD i []) (C.getD j []))) := by
  refine ⟨fun l => l.set i (l.getD i false ^^ l.getD j false), fun s a => ?_⟩
  have hgetD : ∀ (r : R) k, eval (α s r) (C.getD k []) = (pview α C s r).getD k false := by
    intro r k
    simp only [pview, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases C[k]? <;> rfl
  congr 1
  funext r
  have hset : pview α (C.set i (add (C.getD i []) (C.getD j []))) s r =
      (pview α C s r).set i ((pview α C s r).getD i false ^^ (pview α C s r).getD j false) := by
    rw [← hgetD, ← hgetD]
    simp only [pview, List.map_set, eval_add]
  rw [hset]
  exact set_xor_set_xor _ hij

private theorem lawFactors_subst {α : σ → R → ℕ → Bool} {C : List MPoly} {v : ℕ} {g : MPoly}
    (hv : FlipVar α v) (hg : hasVar v g = false) : LawFactors α C (C.map (substVar v g)) := by
  obtain ⟨fl, hfl, hα⟩ := hv
  refine ⟨id, fun s a => ?_⟩
  let φ : R → R := fun r => fl r (eval (α s r) g)
  have hgφ : ∀ r, eval (α s (φ r)) g = eval (α s r) g := by
    intro r
    change eval (α s (fl r (eval (α s r) g))) g = _
    rw [hα, eval_update_of_hasVar hg]
  have hinv : ∀ r, φ (φ r) = r := by
    intro r
    change fl (fl r (eval (α s r) g)) (eval (α s (φ r)) g) = r
    rw [hgφ, hfl]
  have hview : ∀ r, pview α (C.map (substVar v g)) s r = pview α C s (φ r) := by
    intro r
    simp only [pview, List.map_map, φ, hα]
    refine List.map_congr_left fun p _ => ?_
    simp [eval_substVar]
  simp only [id, hview]
  exact (lawCount_comp_equiv (Function.Involutive.toPerm _ hinv) (pview α C s) a).symm

/-- **The steps keep the law up to a function**: if they run from `C` to `C'` with every substituted
variable flippable, then the view of `C` has, for every secret, the law of `f` of the view of `C'`,
with a function `f` that does not depend on the secret. So whatever cannot tell two secrets apart
from the view of `C'` cannot do so from the view of `C`. -/
theorem exists_lawCount_eq_of_runSteps {α : σ → R → ℕ → Bool} {flip : ℕ → Bool}
    (hflip : ∀ v, flip v = true → FlipVar α v) :
    ∀ (steps : List Step) (C C' : List MPoly), runSteps flip steps C = some C' →
      ∃ f : List Bool → List Bool, ∀ s a,
        lawCount (pview α C s) a = lawCount (fun r => f (pview α C' s r)) a
  | [], C, C', h => by
    simp only [runSteps, Option.some.injEq] at h
    exact ⟨id, fun _ _ => by rw [h]; rfl⟩
  | st :: steps, C, C', h => by
    simp only [runSteps] at h
    cases hok : st.ok flip
    · simp [hok] at h
    rw [hok, Bool.cond_true] at h
    have h₁ : LawFactors α C (st.apply C) := by
      cases st with
      | xor i j => exact lawFactors_xor (by simpa [Step.ok] using hok)
      | subst v g =>
        simp only [Step.ok, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        exact lawFactors_subst (hflip v hok.1) hok.2
    obtain ⟨f₁, h₁⟩ := h₁
    obtain ⟨f₂, h₂⟩ := exists_lawCount_eq_of_runSteps hflip steps _ _ h
    exact ⟨f₁ ∘ f₂, fun s a => (h₁ s a).trans
      (sameLaw_iff_lawCount_eq.1 ((sameLaw_iff_lawCount_eq.2 (h₂ s)).map f₁) a)⟩

/-- **The steps are sound**: under the same conditions, a secret-independent law of the view of `C'`
gives one of the view of `C`. -/
theorem lawIndep_of_runSteps {α : σ → R → ℕ → Bool} {flip : ℕ → Bool}
    (hflip : ∀ v, flip v = true → FlipVar α v) {steps : List Step} {C C' : List MPoly}
    (h : runSteps flip steps C = some C') (h' : LawIndep (pview α C')) : LawIndep (pview α C) := by
  obtain ⟨f, hf⟩ := exists_lawCount_eq_of_runSteps hflip steps C C' h
  intro s s' a
  rw [hf, hf]
  exact h'.map f s s' a

/-- **The assignment of the randomness `r : Fin n → Bool` and the secret**: variable `v < n` is
`r v`, a variable `v ≥ n` is `sec s v`. -/
def asg {n : ℕ} (sec : σ → ℕ → Bool) (s : σ) (r : Fin n → Bool) (v : ℕ) : Bool :=
  if h : v < n then r ⟨v, h⟩ else sec s v

theorem flipVar_asg {n : ℕ} (sec : σ → ℕ → Bool) {v : ℕ} (hv : v < n) :
    FlipVar (asg (n := n) sec) v := by
  refine ⟨fun r b => Function.update r ⟨v, hv⟩ (r ⟨v, hv⟩ ^^ b), fun r b => ?_, fun s r b => ?_⟩
  · funext k
    by_cases hk : k = ⟨v, hv⟩
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  · funext w
    by_cases hw : w = v
    · subst hw
      simp [asg, hv]
    · have : ∀ h : w < n, (⟨w, h⟩ : Fin n) ≠ ⟨v, hv⟩ := fun _ h' => hw (Fin.mk.inj h')
      simp only [asg, Function.update_of_ne hw]
      split_ifs with h
      · rw [Function.update_of_ne (this h)]
      · rfl

/-- **A view reading only random variables** does not depend on the secret. -/
theorem lawIndep_of_below {n : ℕ} (sec : σ → ℕ → Bool) {C : List MPoly} (h : below n C = true) :
    LawIndep (pview (asg (n := n) sec) C) := by
  intro s s' a
  suffices e : pview (asg sec) C s = pview (asg sec) C s' by rw [e]
  funext r
  simp only [below, List.all_eq_true, Nat.blt_eq] at h
  refine List.map_congr_left fun p hp => eval_congr fun m hm v hv => ?_
  have hvn : v < n := by
    by_contra hvn
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (h p hp m hm)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hvn)))
    rw [hv] at this
    exact absurd this (by simp)
  simp [asg, hvn]

/-- **Soundness of the certificate check.** -/
theorem certCheck_sound {n : ℕ} (sec : σ → ℕ → Bool) {C : List MPoly} {steps : List Step}
    (h : certCheck n C steps = true) : LawIndep (pview (asg (n := n) sec) C) := by
  unfold certCheck at h
  split at h
  · rename_i C' hrun
    exact lawIndep_of_runSteps (fun v hv => flipVar_asg sec (by simpa using hv)) hrun
      (lawIndep_of_below sec h)
  · exact absurd h (by simp)

/-! ### Cuts -/

/-- **The values of a cut** `Z`: variable `j` is the value of `Z[j]` under `asg`. -/
def cutval {n : ℕ} (sec : σ → ℕ → Bool) (Z : List MPoly) (s : σ) (r : Fin n → Bool) (j : ℕ) :
    Bool :=
  eval (asg sec s r) (Z.getD j [])

/-- Variable `j` of the cut `Z` is a fresh random bit: `Z[j]` is a random variable `v < n` that no
other coordinate of `Z` reads. -/
def cutFlip (n : ℕ) (Z : List MPoly) (j : ℕ) : Bool :=
  match Z.getD j [] with
  | [m] => (List.range n).any fun v => m == 2 ^ v &&
      (List.range Z.length).all fun k => k == j || !hasVar v (Z.getD k [])
  | _ => false

theorem flipVar_cutval {n : ℕ} (sec : σ → ℕ → Bool) {Z : List MPoly} {j : ℕ}
    (h : cutFlip n Z j = true) : FlipVar (cutval (n := n) sec Z) j := by
  unfold cutFlip at h
  split at h
  · rename_i m hm
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨v, hv, hm2, hk⟩ := h
    obtain ⟨fl, hfl, hα⟩ := flipVar_asg (n := n) sec hv
    refine ⟨fl, hfl, fun s r b => ?_⟩
    funext k
    simp only [cutval, hα]
    by_cases hkj : k = j
    · subst hkj
      rw [hm, hm2]
      simp
    · rw [Function.update_of_ne hkj]
      by_cases hkl : k < Z.length
      · rcases hk k hkl with h' | h'
        · exact absurd (by simpa using h') hkj
        · exact eval_update_of_hasVar h' _
      · have hZ : Z.getD k [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        simp only [cutval, hZ, eval_nil]
  · exact absurd h (by simp)

/-- The cut `Z` with the coordinates that no polynomial of `Q` reads set to `0`. -/
def zeroUnused (Z Q : List MPoly) : List MPoly :=
  Z.mapIdx fun j p => bif Q.any (hasVar j) then p else []

theorem lawIndep_cutval_of_zeroUnused {n : ℕ} (sec : σ → ℕ → Bool) {Z Q : List MPoly}
    (h : LawIndep (pview (asg (n := n) sec) (zeroUnused Z Q))) :
    LawIndep (pview (cutval (n := n) sec Z) Q) := by
  let F : List Bool → List Bool := fun z => Q.map (eval fun j => z.getD j false)
  have key : ∀ (s : σ) (r : Fin n → Bool), pview (cutval (n := n) sec Z) Q s r =
      F (pview (asg (n := n) sec) (zeroUnused Z Q) s r) := by
    intro s r
    refine List.map_congr_left fun q hq => eval_congr fun m hm j hj => ?_
    have hused : Q.any (hasVar j) = true :=
      List.any_eq_true.2 ⟨q, hq, List.any_eq_true.2 ⟨m, hm, hj⟩⟩
    simp only [cutval, pview, zeroUnused, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_mapIdx]
    cases Z[j]? <;> simp [hused]
  have := h.map F
  simpa only [← key] using this

/-- **The cut check**: the steps on `Q` (substituting only fresh random bits of the cut `Z`), then a
certificate for `Z` with its unread coordinates set to `0`. -/
def cutCheck (n : ℕ) (Z Q : List MPoly) (csteps steps : List Step) : Bool :=
  match runSteps (cutFlip n Z) csteps Q with
  | some Q' => certCheck n (zeroUnused Z Q') steps
  | none => false

/-- **Soundness of the cut check.** -/
theorem cutCheck_sound {n : ℕ} (sec : σ → ℕ → Bool) {Z Q : List MPoly} {csteps steps : List Step}
    (h : cutCheck n Z Q csteps steps = true) : LawIndep (pview (cutval (n := n) sec Z) Q) := by
  unfold cutCheck at h
  split at h
  · rename_i Q' hrun
    exact lawIndep_of_runSteps (fun j hj => flipVar_cutval sec hj) hrun
      (lawIndep_cutval_of_zeroUnused sec (certCheck_sound sec h))
  · exact absurd h (by simp)

/-! Clients. -/

/-- A masked bit `r₀ + s` (random variable `0`, secret variable `1`): substituting `r₀ + s` for
`r₀` leaves `r₀`, which reads no secret. -/
private example : certCheck 1 [[1, 2]] [Step.subst 0 [2]] = true := by decide +kernel

/-- So the masked bit has a secret-independent law, for a secret bit read as variable `1`. -/
private example : LawIndep (pview (asg (n := 1) fun (s : Bool) _ => s) [[1, 2]]) :=
  certCheck_sound (steps := [Step.subst 0 [2]]) _ (by decide +kernel)

/-- Two shares of a bit masked with `r₀` and refreshed with `r₁`: the view `(r₀ + r₁, s + r₀)`.
Substituting `r₀ + s` for `r₀` and then `r₁ + s` for `r₁` removes the secret from both. -/
private example : certCheck 2 [[1, 2], [1, 4]] [Step.subst 0 [4], Step.subst 1 [4]] = true := by
  decide +kernel

/-- A cut `Z = (r₀, s + r₁, s)` (random variables `0`, `1`, the secret variable `2`) and the view
`(z₀ + z₂, z₁)` of it. Substituting `z₀ + z₂` for the fresh random bit `z₀` and adding coordinate
`0` to coordinate `1` leave `(z₀, z₀ + z₁)`, which no longer reads `z₂ = s`; that coordinate of the
cut is set to `0`, and substituting `r₁ + s` for `r₁` removes the secret from the rest. -/
private example :
    cutCheck 2 [[1], [2, 4], [4]] [[1, 4], [2]] [Step.subst 0 [4], Step.xor 1 0]
      [Step.subst 1 [4]] = true := by
  decide +kernel

/-- So the view of the cut has a secret-independent law. -/
private example :
    LawIndep (pview (cutval (n := 2) (fun (s : Bool) _ => s) [[1], [2, 4], [4]]) [[1, 4], [2]]) :=
  cutCheck_sound (csteps := [Step.subst 0 [4], Step.xor 1 0]) (steps := [Step.subst 1 [4]]) _
    (by decide +kernel)

end Cslib.Digital.MPoly
