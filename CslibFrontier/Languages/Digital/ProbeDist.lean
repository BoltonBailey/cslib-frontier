/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.LawDist
public import CslibFrontier.Languages.Digital.ProbeCert

/-!
# Certified bounds on how far the law of a probe moves with the secret

For a masked netlist (`Cslib.Digital.Netlist.Masking`) and a list of probed signals,
`Cslib.Digital.Netlist.probeCheck` certifies that the law of what the probe observes does not depend
on the secret. Here the law may depend on it, and `Cslib.Digital.Netlist.probeDistCheck` certifies a
bound `ε`: for every value of the public bits and every two secrets, the two laws of the values of
the probed signals are at total variation distance at most `ε`
(`Cslib.Digital.Netlist.probeDistCheck_sound`). There is no other hypothesis. By
`Cslib.Probability.FinDist.abs_prob_sub_le`, the probabilities of any event about these values then
differ by at most `ε` between the two secrets.

**The check.** The polynomials of the probed signals are confirmed as for `probeCheck`
(`Cslib.Digital.Netlist.valueCheck`), and the masking's polynomials are substituted in them
(`Cslib.Digital.Netlist.compose`). The steps of a law certificate (`Cslib.Digital.MPoly.Step`)
can then remove random bits: after them the view may only have become more informative
(`Cslib.Digital.MPoly.exists_lawCount_eq_of_runSteps`), so a bound for the new view is one for the
old. At last the laws are compared by exact counts (`Cslib.Digital.MPoly.distCheck`).

**The counts are exact**, and without steps the least accepted `ε` is the largest distance over all
public values and pairs of secrets. For `ε = 0` the check gives a secret-independent law
(`Cslib.Digital.Netlist.lawIndep_of_probeDistCheck`).

**Limits.** The counting is exponential in the number of variables that are left after the steps:
a view with about 15 such variables is practical, one with 20 is not
(`CslibFrontier.Languages.Digital.LawDist` has measured times). The bound is about one observation,
in one clock cycle. Nothing is said about several observations or cycles.

## Main definitions

* `Cslib.Digital.Netlist.DistCert`, `Cslib.Digital.Netlist.probeDistCheck`.

## Main results

* `Cslib.Digital.Netlist.probeDistCheck_sound`, `Cslib.Digital.Netlist.lawIndep_of_probeDistCheck`.
-/

public section

namespace Cslib.Digital.Netlist

open Cslib.Probability
open Cslib.Digital.Anf (Poly Mono)

/-- **A certificate** for a bound on the distance of the laws of a list of probed signals. -/
structure DistCert extends ValueCert where
  /-- The steps on the polynomials of the probed signals in the bits of the masking. -/
  steps : List MPoly.Step

/-- The polynomial `p` with the polynomials `Z` substituted for its variables. -/
@[expose] def compose (Z : ℕ → MPoly) (p : Poly) : MPoly :=
  p.foldr (fun m q => MPoly.add (m.foldr (fun v r => MPoly.mul (Z v) r) [0]) q) []

/-- **The test**: the polynomials of the probed signals are confirmed (`valueCheck`), the masking
has a polynomial for every stable signal, and after the steps the counts of the view in the bits of
the masking differ by at most `ε` between any two secrets. -/
@[expose] noncomputable def probeDistCheck (N : Netlist) (M : Masking) (J : List ℕ) (c : DistCert)
    (ε : ℚ) : Bool :=
  N.valueCheck J c.toValueCert && Nat.beq M.enc.length (N.inputs + N.regs) &&
    match MPoly.runSteps (Nat.blt · M.rand) c.steps
        (c.polys.map (compose fun k => M.enc.getD k [])) with
    | some C => MPoly.distCheck M.rand M.pub C ε
    | none => false

/-! ### Soundness -/

private theorem eval_compose (ρ : ℕ → Bool) (Z : ℕ → MPoly) (p : Poly) :
    MPoly.eval ρ (compose Z p) = Poly.eval (fun v => MPoly.eval ρ (Z v)) p := by
  have hm : ∀ m : Mono, MPoly.eval ρ (m.foldr (fun v r => MPoly.mul (Z v) r) [0]) =
      Mono.eval (fun v => MPoly.eval ρ (Z v)) m := fun m => by
    induction m with
    | nil => simp
    | cons v m ih => rw [List.foldr_cons, MPoly.eval_mul, ih, Anf.Mono.eval_cons]
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [Anf.Poly.eval_cons, ← ih, ← hm, ← MPoly.eval_add]
    rfl

/-- The public and secret bits as one assignment of the variables from `M.rand` on. -/
private def Masking.others (M : Masking) (s : ℕ → Bool) (p : Fin M.pub → Bool) : ℕ → Bool :=
  MPoly.asg (fun s : ℕ → Bool => s) s (Fin.append (fun _ : Fin M.rand => false) p)

private theorem asg_others (M : Masking) (s : ℕ → Bool) (p : Fin M.pub → Bool)
    (r : Fin M.rand → Bool) : MPoly.asg (fun t : ℕ → Bool => t) (M.others s p) r =
      MPoly.asg (fun s : ℕ → Bool => s) s (Fin.append r p) := by
  funext v
  by_cases h : v < M.rand
  · simp only [MPoly.asg, h, h.trans_le (Nat.le_add_right _ M.pub), ↓reduceDIte]
    exact (Fin.append_left r p ⟨v, h⟩).symm
  · by_cases h' : v < M.rand + M.pub
    · obtain ⟨j, hj⟩ : ∃ j : Fin M.pub, (⟨v, h'⟩ : Fin (M.rand + M.pub)) = Fin.natAdd M.rand j :=
        ⟨⟨v - M.rand, by omega⟩, Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.1 h)).symm⟩
      simp only [MPoly.asg, Masking.others, h, h', ↓reduceDIte, hj, Fin.append_right]
    · simp only [MPoly.asg, Masking.others, h, h', ↓reduceDIte]

/-- The values of the probed signals are the view of the composed polynomials. -/
private theorem map_signals_eq_pview {N : Netlist} {M : Masking} {J : List ℕ} {c : ValueCert}
    (h : N.valueCheck J c = true) (henc : M.enc.length = N.inputs + N.regs) (s : ℕ → Bool)
    (p : Fin M.pub → Bool) (r : Fin M.rand → Bool) :
    (J.map fun j => (N.signals (fun i => M.val s p r i)
      (fun i => M.val s p r (N.inputs + i))).getD j false) =
    MPoly.pview (MPoly.asg fun t : ℕ → Bool => t)
      (c.polys.map (compose fun k => M.enc.getD k [])) (M.others s p) r := by
  rw [← valueCheck_sound h fun k _ => congrFun (stableVal_masking henc s p r) k, MPoly.pview,
    List.map_map]
  refine List.map_congr_left fun q _ => ?_
  rw [Function.comp_apply, eval_compose, asg_others]
  rfl

/-- **Soundness of the test.** If it accepts, then for every value `p` of the public bits and every
two secrets `s`, `s'`, the laws of the values of the probed signals `J` are at total variation
distance at most `ε`, in a cycle whose inputs and state are drawn according to the masking `M`. -/
theorem probeDistCheck_sound {N : Netlist} {M : Masking} {J : List ℕ} {c : DistCert} {ε : ℚ}
    (h : N.probeDistCheck M J c ε = true) (p : Fin M.pub → Bool) (s s' : ℕ → Bool) :
    FinDist.tvDist
      ((FinDist.uniform ℚ (Fin M.rand → Bool)).map fun r (i : Fin J.length) =>
        (N.signals (fun i => M.val s p r i) (fun i => M.val s p r (N.inputs + i))).getD J[i] false)
      ((FinDist.uniform ℚ (Fin M.rand → Bool)).map fun r (i : Fin J.length) =>
        (N.signals (fun i => M.val s' p r i)
          (fun i => M.val s' p r (N.inputs + i))).getD J[i] false) ≤ ε := by
  simp only [probeDistCheck, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hv, henc⟩, hd⟩ := h
  split at hd
  · rename_i C hrun
    obtain ⟨f, hf⟩ := MPoly.exists_lawCount_eq_of_runSteps (fun v hv => MPoly.flipVar_asg
      (fun t : ℕ → Bool => t) (by simpa using hv)) _ _ _ hrun
    let g : List Bool → Fin J.length → Bool := fun l i => l.getD i false
    let φ : (Fin C.length → Bool) → Fin J.length → Bool := fun b => g (f (List.ofFn b))
    have key : ∀ s a, lawCount (fun r (i : Fin J.length) => (N.signals (fun i => M.val s p r i)
        (fun i => M.val s p r (N.inputs + i))).getD J[i] false) a =
        lawCount (fun r => φ fun i =>
          MPoly.eval (MPoly.asg (fun t : ℕ → Bool => t) (M.others s p) r) C[i]) a := fun s a => by
      have e : (fun r (i : Fin J.length) => (N.signals (fun i => M.val s p r i)
          (fun i => M.val s p r (N.inputs + i))).getD J[i] false) = fun r => g (MPoly.pview
            (MPoly.asg fun t : ℕ → Bool => t) (c.polys.map (compose fun k => M.enc.getD k []))
            (M.others s p) r) := by
        funext r i
        rw [← map_signals_eq_pview hv henc]
        simp [g]
      rw [e]
      simp only [φ, ← MPoly.pview_eq_ofFn]
      exact sameLaw_iff_lawCount_eq.1 ((sameLaw_iff_lawCount_eq.2 (hf (M.others s p))).map g) a
    refine (tvDist_map_uniform_le φ (key s) (key s')).trans (MPoly.distCheck_sound hd ?_)
    intro v h₁ h₂
    simp [Masking.others, MPoly.asg, h₂]
  · cases hd

/-- **For `ε = 0` the law does not depend on the secret.** -/
theorem lawIndep_of_probeDistCheck {N : Netlist} {M : Masking} {J : List ℕ} {c : DistCert}
    (h : N.probeDistCheck M J c 0 = true) (p : Fin M.pub → Bool) :
    LawIndep fun (s : ℕ → Bool) (r : Fin M.rand → Bool) (i : Fin J.length) =>
      (N.signals (fun i => M.val s p r i)
        (fun i => M.val s p r (N.inputs + i))).getD J[i] false :=
  lawIndep_iff_tvDist_eq_zero.2 fun s s' =>
    (probeDistCheck_sound h p s s').antisymm (FinDist.tvDist_nonneg _ _)

/-! ### Example: a masked `AND` gate with a biased random bit

The two-share multiplication of `CslibFrontier.Languages.Digital.ProbeCert`: `r` protects the sum
`(r + a₀ b₁) + a₁ b₀`, signal `10`, which is `r + a b₀ + b a₀` for the secrets `a` and `b`. If `r`
is the product of two random bits, it is `1` with probability `1 / 4`. Then signal `10` is `1` with
probability `1 / 4` for `a = b = 0`, and with probability `1 / 2` for all other secrets. -/

/-- The masked `AND`: signals `0` to `4` are the inputs `a₀, a₁, b₀, b₁, r`. -/
private def maskedAnd : Netlist := ⟨5, [], [(.and, [0, 2]), (.and, [0, 3]), (.and, [1, 2]),
  (.and, [1, 3]), (.xor, [4, 6]), (.xor, [9, 7]), (.xor, [5, 4]), (.xor, [8, 10])]⟩

/-- Random bits `0` to `3` and the secret bits `a = 4`, `b = 5`, with the shares `0` and `0 + a`,
`1` and `1 + b`, and the biased bit `r = 2 · 3`. -/
private def biased : Masking := ⟨4, 0, [[1], [1, 16], [2], [2, 32], [12]]⟩

/-- Random bits `0` to `2` and the secret bits `a = 3`, `b = 4`, with a uniform `r = 2`. -/
private def uniformR : Masking := ⟨3, 0, [[1], [1, 8], [2], [2, 16], [4]]⟩

/-- The polynomial of signal `10`, with the steps `steps`. -/
private def certTen (steps : List MPoly.Step) : DistCert :=
  ⟨⟨[[0, 1, 2, 3, 4]], List.replicate 8 (.ev true [0]), [[[1, 2], [0, 3], [4]]]⟩, steps⟩

/-- With the biased bit, the laws of signal `10` for two secrets are at distance at most `1 / 4`. -/
private example (p : Fin 0 → Bool) (s s' : ℕ → Bool) :
    FinDist.tvDist
      ((FinDist.uniform ℚ (Fin 4 → Bool)).map fun r (i : Fin [10].length) =>
        (maskedAnd.signals (fun i => biased.val s p r i)
          (fun i => biased.val s p r (maskedAnd.inputs + i))).getD [10][i] false)
      ((FinDist.uniform ℚ (Fin 4 → Bool)).map fun r (i : Fin [10].length) =>
        (maskedAnd.signals (fun i => biased.val s' p r i)
          (fun i => biased.val s' p r (maskedAnd.inputs + i))).getD [10][i] false) ≤ 1 / 4 := by
  have h : maskedAnd.probeDistCheck biased [10] (certTen []) (1 / 4) = true := by
    decide +kernel
  exact probeDistCheck_sound h p s s'

/-- **The bound is sharp**: the secrets `a = b = 0` and `a = b = 1` attain it, so no certificate is
accepted for a smaller `ε`. -/
private example (c : DistCert) {ε : ℚ} (hε : ε < 1 / 4) :
    maskedAnd.probeDistCheck biased [10] c ε = false := by
  by_contra h
  have h := probeDistCheck_sound (Bool.eq_true_of_not_eq_false h) (fun _ => false) (fun _ => false)
    fun _ => true
  rw [tvDist_map_uniform] at h
  refine absurd (h.trans_lt hε) ?_
  decide +kernel

/-- With a uniform bit `r` the check accepts `ε = 0`: signal `10` has a secret-independent law. The
step `r ↦ r + a b₀ + b a₀` leaves the one variable `r`. -/
private example (p : Fin 0 → Bool) :
    LawIndep fun (s : ℕ → Bool) (r : Fin 3 → Bool) (i : Fin [10].length) =>
      (maskedAnd.signals (fun i => uniformR.val s p r i)
        (fun i => uniformR.val s p r (maskedAnd.inputs + i))).getD [10][i] false := by
  have h : maskedAnd.probeDistCheck uniformR [10] (certTen [.subst 2 [10, 17]]) 0 = true := by
    decide +kernel
  exact lawIndep_of_probeDistCheck h p

end Cslib.Digital.Netlist
