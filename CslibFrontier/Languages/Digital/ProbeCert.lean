/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Hyb
public import CslibFrontier.Languages.Digital.LawCert
public import CslibFrontier.Languages.Digital.StrongProbe
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Certified laws of the probes of a masked netlist

A masked circuit (`Cslib.Digital.Netlist`) works on random shares of secret bits. A **probe** on
some of its signals observes their values in a clock cycle. This file gives one kernel-checked test,
`Cslib.Digital.Netlist.probeCheck`, on a netlist, a masking of its stable signals, a list of
probed signals and an untrusted certificate. If it accepts, the joint law of the values of the
probed signals is the same for every secret, for each value of the public bits
(`Cslib.Digital.Netlist.probeCheck_sound`). There is no other hypothesis.

**The masking** (`Cslib.Digital.Netlist.Masking`) says how the stable signals of the cycle (the
inputs and the flip-flop outputs) are drawn: each is a polynomial over `GF(2)`
(`Cslib.Digital.MPoly`) in uniform, independent random bits, public bits and secret bits. For
instance, the two shares of a secret bit `s` under the mask `r` are the polynomials `r` and
`r + s`. The masking is part of the statement, not of the certificate: which bits are secret, public
or random is a claim about the environment of the circuit.

**The check** joins the symbolic pass and the law certificates:

* `Cslib.Digital.Netlist.passH` evaluates the gates with the stable signals as variables, and
  `Cslib.Digital.Hyb.checkH` compares the probed signals with the polynomials that the certificate
  claims for them;
* `Cslib.Digital.MPoly.cutCheck` checks a law certificate for these polynomials, with the masking's
  polynomials as the cut.

**Public bits.** `cutCheck` knows random and secret variables only. The check takes the public bits
as further random bits and adds them to the view. If the law of the view together with the public
bits does not depend on the secret, then neither does the law of the view for any fixed value of
the public bits (`Cslib.Probability.LawIndep.of_pair`).

**Probe models.**

* *Value probes*: the probed signals are any list of signals, so the test covers a set of several
  probes in one cycle.
* *Glitch-extended probes*: such a probe on a gate observes the stable signals of its support
  (`Cslib.Digital.Netlist.probeSet`). These are signals too, so the same test applies to them
  (`Cslib.Digital.Netlist.probeCheck_probeSet`), and to any list of stable signals
  (`Cslib.Digital.Netlist.probeCheck_view`).

Not covered: probes that observe several cycles, as in the strong model of
`CslibFrontier.Languages.Digital.StrongProbe`, and randomness that is not uniform and independent. A
rejection says nothing, since another certificate may be accepted; a law that depends on the secret
can be bounded with `CslibFrontier.Languages.Digital.ProbeDist`. The test is about one list of
signals; the security of a circuit against one probe needs a certificate for every signal, as in the
example.

## Main definitions

* `Cslib.Digital.Netlist.Masking`, `Cslib.Digital.Netlist.Masking.val`: the masking and the values
  it gives to the stable signals.
* `Cslib.Digital.Netlist.ValueCert`, `Cslib.Digital.Netlist.valueCheck`: the certificate and the
  test for the values of the probed signals.
* `Cslib.Digital.Netlist.ProbeCert`, `Cslib.Digital.Netlist.probeCheck`: the certificate and the
  test for their law.

## Main results

* `Cslib.Digital.Netlist.probeCheck_sound`: value probes.
* `Cslib.Digital.Netlist.probeCheck_view`, `Cslib.Digital.Netlist.probeCheck_probeSet`: lists of
  stable signals and glitch-extended probes.
* `Cslib.Digital.Netlist.valueCheck_sound`: the symbolic part of the test.
-/

public section

namespace Cslib.Digital.Netlist

open Cslib.Probability Cslib.Digital.Hyb
open Cslib.Digital.Anf (Poly Mono)

/-- **A masking** of the stable signals of a netlist: stable signal `k` has the value of the
polynomial `enc[k]`, in which the variables below `rand` are uniform random bits, the next `pub`
variables are public bits, and the others are secret bits. -/
structure Masking where
  /-- The number of random bits. -/
  rand : ℕ
  /-- The number of public bits. -/
  pub : ℕ
  /-- The polynomials of the stable signals: the inputs, then the flip-flop outputs. -/
  enc : List MPoly

/-- The value of stable signal `k` for the secret `s` (secret variable `v` is `s v`), the public
bits `p` and the random bits `r`. -/
@[expose] def Masking.val (M : Masking) (s : ℕ → Bool) (p : Fin M.pub → Bool)
    (r : Fin M.rand → Bool) (k : ℕ) : Bool :=
  MPoly.cutval (fun s => s) M.enc s (Fin.append r p) k

/-- **A certificate** for the values of a list of probed signals, as polynomials in the stable
signals. -/
structure ValueCert where
  /-- The regions of the symbolic pass: lists of stable signals. -/
  regions : List (List ℕ)
  /-- The actions of the symbolic pass, one for each gate or run of skipped gates. -/
  acts : List Act
  /-- The polynomials of the probed signals, in the stable signals. -/
  polys : List Poly

/-- **A certificate** for the law of a list of probed signals. -/
structure ProbeCert extends ValueCert where
  /-- The steps on the polynomials of the probed signals. -/
  cutSteps : List MPoly.Step
  /-- The steps on the polynomials of the masking. -/
  steps : List MPoly.Step

/-- **The test of the values**: the netlist is well formed, the certificate has a polynomial for
every signal of `J`, and the symbolic pass confirms these polynomials. -/
@[expose] noncomputable def valueCheck (N : Netlist) (J : List ℕ) (c : ValueCert) : Bool :=
  let st := N.inputs + N.regs
  let d := N.signalCount.log2 + 1
  let R := fun r => c.regions.getD r []
  let T := treeOfList d ((List.range st).map fun k => (k, HV.var k))
  N.WellFormed && Nat.beq c.polys.length J.length &&
    checkH d R (passH d R N.gates c.acts st none T (.full none d)).1 (J.zip c.polys)

/-- A polynomial with its monomials as bit masks. -/
@[expose] def toMPoly (p : Poly) : MPoly := p.map maskOf

/-- **The test**: the polynomials of the probed signals are confirmed (`valueCheck`), the masking
has a polynomial for every stable signal, and the law certificate for the polynomials and the
public bits is accepted. -/
@[expose] noncomputable def probeCheck (N : Netlist) (M : Masking) (J : List ℕ) (c : ProbeCert) :
    Bool :=
  let st := N.inputs + N.regs
  N.valueCheck J c.toValueCert && Nat.beq M.enc.length st &&
    MPoly.cutCheck (M.rand + M.pub)
      (M.enc ++ (List.range M.pub).map fun i => MPoly.var (M.rand + i))
      (c.polys.map toMPoly ++ (List.range M.pub).map fun i => MPoly.var (st + i))
      c.cutSteps c.steps

/-! ### Soundness -/

private theorem eval_toMPoly (ρ : ℕ → Bool) (p : Poly) :
    MPoly.eval ρ (toMPoly p) = Poly.eval ρ p := by
  have hm : ∀ m : Mono, MPoly.mEval ρ (maskOf m) = Mono.eval ρ m := fun m => by
    induction m with
    | nil => simp [maskOf]
    | cons v m ih => rw [maskOf, MPoly.mEval_or, MPoly.mEval_two_pow, ih, Anf.Mono.eval_cons]
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [toMPoly, List.map_cons, MPoly.eval_cons, Anf.Poly.eval_cons, hm]
    exact congrArg _ ih

/-- **Soundness of the test of the values**: in a cycle in which the stable signals have the values
`ρ`, the claimed polynomials have the values of the signals `J`. -/
theorem valueCheck_sound {N : Netlist} {J : List ℕ} {c : ValueCert} (h : N.valueCheck J c = true)
    {ρ : ℕ → Bool} {u : BitString N.inputs} {x : BitString N.regs}
    (hρ : ∀ k < N.inputs + N.regs, N.stableVal u x k = ρ k) :
    c.polys.map (Poly.eval ρ) = J.map fun j => (N.signals u x).getD j false := by
  simp only [valueCheck, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hN, hJ⟩, hc⟩ := h
  have hT := passH_sound N hN Nat.lt_log2_self.le (fun r => c.regions.getD r []) ρ
    (fun _ v => v) u x N.gates 0 c.acts none _ _ rfl (fun _ _ => rfl) (soundH_treeOfList
      ((List.range (N.inputs + N.regs)).map fun k => (k, HV.var k)) fun e he => ?_)
    (soundH_full _ _ _ _) nofun
  · simp only [faultySignals_id] at hT
    refine List.ext_getElem (by simp [hJ]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simpa using checkH_sound hT.1 hc (J[i], c.polys[i])
      (List.mem_iff_getElem.2 ⟨i, by simp [h1, h2], by simp⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hk := List.mem_range.1 hk
    simpa only [faultySignals_id, getD_signals_stable u x hk, hρ k hk] using HV.den_var _ ρ k

/-- In a cycle drawn according to a masking with a polynomial for every stable signal, the stable
signals have the values of the masking. -/
theorem stableVal_masking {N : Netlist} {M : Masking} (h : M.enc.length = N.inputs + N.regs)
    (s : ℕ → Bool) (p : Fin M.pub → Bool) (r : Fin M.rand → Bool) :
    N.stableVal (fun i => M.val s p r i) (fun i => M.val s p r (N.inputs + i)) = M.val s p r := by
  funext k
  rw [stableVal]
  split_ifs with h1 h2
  · rfl
  · simp only [Nat.add_sub_cancel' (Nat.not_lt.1 h1)]
  · rw [Masking.val, MPoly.cutval, List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The view that the law certificate is about** consists of the values of the probed signals and
the public bits. -/
private theorem pview_cut {N : Netlist} {M : Masking} {J : List ℕ} {c : ValueCert}
    (h : N.valueCheck J c = true) (henc : M.enc.length = N.inputs + N.regs) (s : ℕ → Bool)
    (p : Fin M.pub → Bool) (r : Fin M.rand → Bool) :
    MPoly.pview (MPoly.cutval (fun s : ℕ → Bool => s)
        (M.enc ++ (List.range M.pub).map fun i => MPoly.var (M.rand + i)))
      (c.polys.map toMPoly ++ (List.range M.pub).map fun i => MPoly.var (N.inputs + N.regs + i))
      s (Fin.append r p) =
    (J.map fun j => (N.signals (fun i => M.val s p r i)
      (fun i => M.val s p r (N.inputs + i))).getD j false) ++ List.ofFn p := by
  set ρ := MPoly.cutval (fun s : ℕ → Bool => s)
    (M.enc ++ (List.range M.pub).map fun i => MPoly.var (M.rand + i)) s (Fin.append r p) with hρ
  have hval : ∀ k < N.inputs + N.regs, N.stableVal (fun i => M.val s p r i)
      (fun i => M.val s p r (N.inputs + i)) k = ρ k := fun k hk => by
    rw [stableVal_masking henc, hρ, Masking.val, MPoly.cutval, MPoly.cutval,
      List.getD_append _ _ _ _ (henc ▸ hk)]
  rw [MPoly.pview, List.map_append, List.map_map, List.map_map]
  congr 1
  · rw [← valueCheck_sound h hval]
    exact List.map_congr_left fun q _ => eval_toMPoly ρ q
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < M.pub := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, MPoly.eval_var,
      List.getElem_ofFn, ← henc]
    rw [MPoly.cutval, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, MPoly.eval_var, MPoly.asg, Nat.add_lt_add_iff_left, hi,
      ↓reduceDIte]
    exact Fin.append_right r p ⟨i, hi⟩

/-- **Soundness of the test, value probes.** If the test accepts, then for every value `p` of the
public bits the joint law of the values of the probed signals `J` does not depend on the secret, in
a cycle whose inputs and state are drawn according to the masking `M`. -/
theorem probeCheck_sound {N : Netlist} {M : Masking} {J : List ℕ} {c : ProbeCert}
    (h : N.probeCheck M J c = true) (p : Fin M.pub → Bool) :
    LawIndep fun (s : ℕ → Bool) (r : Fin M.rand → Bool) =>
      J.map fun j => (N.signals (fun i => M.val s p r i)
        (fun i => M.val s p r (N.inputs + i))).getD j false := by
  refine LawIndep.of_pair (V := fun s (x : (Fin M.rand → Bool) × (Fin M.pub → Bool)) =>
    J.map fun j => (N.signals (fun i => M.val s x.2 x.1 i)
      (fun i => M.val s x.2 x.1 (N.inputs + i))).getD j false) ?_ p
  have hs := h
  simp only [probeCheck, Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨hv, henc⟩, hcut⟩ := hs
  have hlaw := (MPoly.cutCheck_sound (fun s : ℕ → Bool => s) hcut).map
    fun l => (l.take J.length, fun i : Fin M.pub => l.getD (J.length + i) false)
  intro s s' a
  have key := hlaw s s' a
  rw [← lawCount_comp_equiv (Fin.appendEquiv M.rand M.pub),
    ← lawCount_comp_equiv (Fin.appendEquiv M.rand M.pub)] at key
  have e : ∀ s (x : (Fin M.rand → Bool) × (Fin M.pub → Bool)), _ := fun s x =>
    pview_cut hv henc s x.2 x.1
  simpa [Fin.appendEquiv, e] using key

/-- **Probes on stable signals**: if the test accepts for a list `S` of stable signals, the law of
their view does not depend on the secret. A set of glitch-extended probes observes such a list, the
stable signals in the supports of the probed gates. -/
theorem probeCheck_view {N : Netlist} {M : Masking} {S : List ℕ} {c : ProbeCert}
    (hS : ∀ k ∈ S, k < N.inputs + N.regs) (h : N.probeCheck M S c = true) (p : Fin M.pub → Bool) :
    LawIndep fun (s : ℕ → Bool) (r : Fin M.rand → Bool) =>
      N.view S (fun i => M.val s p r i) (fun i => M.val s p r (N.inputs + i)) := by
  simpa only [view_eq_map_signals hS] using probeCheck_sound h p

/-- **Glitch-extended probes.** Such a probe on signal `j` observes the stable signals of its
support in the certificate `P` (`probeSet`; `supportCheck` checks `P`). If the test accepts for
these signals, the law of the probe's view does not depend on the secret. -/
theorem probeCheck_probeSet {N : Netlist} {M : Masking} {P j : ℕ} {c : ProbeCert}
    (h : N.probeCheck M (N.probeSet P j) c = true) (p : Fin M.pub → Bool) :
    LawIndep fun (s : ℕ → Bool) (r : Fin M.rand → Bool) =>
      N.view (N.probeSet P j) (fun i => M.val s p r i) (fun i => M.val s p r (N.inputs + i)) :=
  probeCheck_view (fun _ hk => List.mem_range.1 (List.mem_filter.1 hk).1) h p

/-! ### Example: a masked `AND` gate

The standard two-share multiplication with one fresh random bit `r`: from the shares `a₀, a₁` of `a`
and `b₀, b₁` of `b` it computes `c₀ = a₀ b₀ + r` and `c₁ = a₁ b₁ + ((r + a₀ b₁) + a₁ b₀)`. The order
of the additions matters: `a₀ b₁ + a₁ b₀` without `r` depends on the secret. -/

/-- The masked `AND`: signals `0` to `4` are the inputs `a₀, a₁, b₀, b₁, r`, signals `11` and `12`
the outputs. -/
private def maskedAnd : Netlist := ⟨5, [], [(.and, [0, 2]), (.and, [0, 3]), (.and, [1, 2]),
  (.and, [1, 3]), (.xor, [4, 6]), (.xor, [9, 7]), (.xor, [5, 4]), (.xor, [8, 10])]⟩

/-- The same function with `a₀ b₁ + a₁ b₀` computed first, as signal `9`. -/
private def leakyAnd : Netlist := ⟨5, [], [(.and, [0, 2]), (.and, [0, 3]), (.and, [1, 2]),
  (.and, [1, 3]), (.xor, [6, 7]), (.xor, [4, 9]), (.xor, [5, 4]), (.xor, [8, 10])]⟩

/-- The masking: random bits `0, 1, 2` and the secret bits `a = 3`, `b = 4`, with `a₀ = 0`,
`a₁ = 0 + a`, `b₀ = 1`, `b₁ = 1 + b` and `r = 2`. -/
private def andMasking : Masking := ⟨3, 0, [[1], [1, 8], [2], [2, 16], [4]]⟩

/-- A certificate for one probed signal of the masked `AND`, whose gates are all evaluated in the
region of the five inputs. -/
private def andCert (q : Poly) (cutSteps steps : List MPoly.Step) : ProbeCert :=
  ⟨⟨[[0, 1, 2, 3, 4]], List.replicate 8 (.ev true [0]), [q]⟩, cutSteps, steps⟩

/-- The certificates for signals `0` to `12`. -/
private def andCerts : List ProbeCert :=
  [andCert [[0]] [] [], andCert [[1]] [] [.subst 0 [8]], andCert [[2]] [] [],
    andCert [[3]] [] [.subst 1 [16]], andCert [[4]] [] [], andCert [[0, 2]] [] [],
    andCert [[0, 3]] [] [.subst 1 [16]], andCert [[1, 2]] [] [.subst 0 [8]],
    andCert [[1, 3]] [] [.subst 0 [8], .subst 1 [16]], andCert [[0, 3], [4]] [] [.subst 1 [16]],
    andCert [[1, 2], [0, 3], [4]] [.subst 4 [6, 9]] [], andCert [[0, 2], [4]] [] [],
    andCert [[1, 2], [0, 3], [1, 3], [4]] [.subst 4 [6, 9, 10]] []]

/-- **The masked `AND` is secure against one value probe**: for every signal `j`, the law of its
value does not depend on the secrets `a` and `b`. -/
private example (p : Fin 0 → Bool) (j : ℕ) (hj : j < 13) :
    LawIndep fun (s : ℕ → Bool) (r : Fin 3 → Bool) =>
      [j].map fun j => (maskedAnd.signals (fun i => andMasking.val s p r i)
        (fun i => andMasking.val s p r (maskedAnd.inputs + i))).getD j false := by
  have h : ((List.range 13).all fun j =>
      maskedAnd.probeCheck andMasking [j] (andCerts.getD j (andCert [] [] []))) = true := by
    decide +kernel
  exact probeCheck_sound (List.all_eq_true.1 h j (List.mem_range.2 hj)) p

/-- **The test rejects the flawed order, whatever the certificate**, because the law of signal `9`
depends on the secret: it is `0` for `a = b = 0`, and uniform for `a = b = 1`. -/
private example (c : ProbeCert) : leakyAnd.probeCheck andMasking [9] c = false := by
  by_contra h
  have := probeCheck_sound (Bool.eq_true_of_not_eq_false h) (fun _ => false) (fun _ => false)
    (fun _ => true) [true]
  revert this
  decide +kernel

/-- The supports of the signals of the masked `AND` (`supportCheck`). -/
private def andSupport : ℕ := 36532965097748041793

/-- A glitch-extended probe on signal `9` of the masked `AND` observes `a₀`, `b₁` and `r`. -/
private example (p : Fin 0 → Bool) :
    maskedAnd.supportCheck andSupport = true ∧
      LawIndep fun (s : ℕ → Bool) (r : Fin 3 → Bool) =>
        maskedAnd.view (maskedAnd.probeSet andSupport 9) (fun i => andMasking.val s p r i)
          (fun i => andMasking.val s p r (maskedAnd.inputs + i)) := by
  have h : maskedAnd.probeCheck andMasking (maskedAnd.probeSet andSupport 9)
      { andCert [] [] [.subst 1 [16]] with polys := [[[0]], [[3]], [[4]]] } = true := by
    decide +kernel
  exact ⟨by decide +kernel, probeCheck_probeSet h p⟩

/-- **The two probe models differ**: a glitch-extended probe on the output `c₁` (signal `12`)
observes all shares, so no certificate for it is accepted. -/
private example (c : ProbeCert) :
    maskedAnd.probeCheck andMasking (maskedAnd.probeSet andSupport 12) c = false := by
  by_contra h
  have := probeCheck_sound (Bool.eq_true_of_not_eq_false h) (fun _ => false) (fun _ => false)
    (fun _ => true) (List.replicate 5 false)
  revert this
  decide +kernel

/-- **A public bit**: a share `s + r` (signal `1`) is added to a public bit (signal `2`), and the
probe observes the sum and the public bit. For either value of the public bit, the law of what it
observes does not depend on `s`. -/
private example (p : Fin 1 → Bool) :
    let N : Netlist := ⟨3, [], [(.xor, [1, 2])]⟩
    let M : Masking := ⟨1, 1, [[1], [1, 4], [2]]⟩
    LawIndep fun (s : ℕ → Bool) (r : Fin 1 → Bool) =>
      [3, 2].map fun j => (N.signals (fun i => M.val s p r i)
        (fun i => M.val s p r (N.inputs + i))).getD j false := by
  have h : probeCheck ⟨3, [], [(.xor, [1, 2])]⟩ ⟨1, 1, [[1], [1, 4], [2]]⟩ [3, 2]
      ⟨⟨[], [.ev true []], [[[1], [2]], [[2]]]⟩, [], [.subst 0 [4]]⟩ = true := by
    decide +kernel
  exact probeCheck_sound h p

end Cslib.Digital.Netlist
