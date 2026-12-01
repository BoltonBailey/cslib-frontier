/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.PseudoBoolean.CompileCuttingPlanes
public import CslibFrontier.Logics.Propositional.PseudoBoolean.OfLRAT
public import CslibFrontier.Logics.Propositional.Resolution.LRUPLowerBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.CuttingPlanes.Pigeonhole

/-!
# Implicational VeriPB refutes the pigeonhole principle in polynomial size, LRUP does not

These results compare the **implicational/cutting-planes VeriPB kernel** (`VeriPB.check`, without
`red`/`dom` redundance rules, restricted to kernel steps `VeriPB.Proof.isKernel` excluding the
hintless extension `rupSearch`) against the **RUP-only fragment of LRAT** (`CNF.checkLRUP`, i.e.,
LRUP, which rejects every RAT step).

**Full LRAT is not separated here.** Full LRAT with RAT steps (`Cslib.Logic.PL.CNF.checkLRATRat`)
simulates Extended Resolution and refutes `PHP^{n+1}_n` in polynomial size (Cook, 1976).
Consequently, neither the exponential separation on `PHP^{n+1}_n` nor the simulation by the
model-preserving checker `VeriPB.check` holds for full LRAT.

**Proof size.** A VeriPB proof's size (`Cslib.Logic.PL.VeriPB.Proof.size`) charges `1` for every
step (recursively inside `pbc` subproofs), plus every `pol` operation (`ops.length`, matching
`VeriPB.opCount`) and every `rup` hint (`hs.length`, matching `VeriPB.hintCount`). Excluding
hintless `rupSearch` (`Cslib.Logic.PL.VeriPB.Proof.isKernel`) ensures no uncharged database search
or packed multi-operation `pol` / nested `pbc` derivation can collapse proof size to `1`. As in
the cited results, coefficient bit sizes and constraint term counts are not measured.

Compiling the polynomial-size cutting planes refutation of the pigeonhole formula `PHP^m_n`
[Cook, Coullard and Turán][CookCoullardTuran1987]
(`Cslib.Logic.PL.CuttingPlanes.refutableInSize_pigeonhole`) into `pol` steps
(`Cslib.Logic.PL.VeriPB.exists_check_cnf_of_refutableInSize`) gives, for `m > n`, a kernel proof
that `VeriPB.check` [Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023]
accepts on the clauses of `PHP^m_n` with at most `(n + 1) (m + 1)²` steps, each a `pol` step of at
most three operations without saturation, hence total size `P.size ≤ 4 (n + 1) (m + 1)²`
(`Cslib.Logic.PL.VeriPB.exists_check_pigeonhole`). The formula's variables `Fin m × Fin n` are
renamed into `ℕ` along any injective map.

On `PHP^{n+1}_n`, every RUP-only certificate that `CNF.checkLRUP` accepts has
`2 ^ (n / 24) ≤ (n + 1) + n (n + 1)² + min (H) (S · (n + 1) n)`, where `S` is its number of steps
and `H` its number of hints (`Cslib.Logic.PL.CNF.two_pow_le_of_checkLRUP_pigeonhole`, from
[Haken's theorem][Haken1985]). Hence any translation of the accepted cutting-planes VeriPB proofs
of `PHP^{n+1}_n` of size `P.size ≤ s` into accepted LRUP certificates with `min (H) (S) ≤ g s`
needs `2 ^ (n / 24) ≤ (n + 1) + n (n + 1)² + g (4 (n + 1) (n + 2)²) · ((n + 1) n + 1)`
(`Cslib.Logic.PL.VeriPB.two_pow_le_of_forall_checkLRUP_of_check_pigeonhole`), so no polynomially
bounded `g` does it (`Cslib.Logic.PL.VeriPB.not_exists_polynomiallyBounded_checkLRUP_pigeonhole`).
Bounding `min (H) (S)` rules out a polynomial simulation whether LRUP size counts steps, hints or
both.

**Implicational VeriPB kernel versus LRUP.** Conversely, every RUP-only certificate that
`CNF.checkLRUP` accepts, with `S` steps and `H` hints, translates into a kernel proof
(`P.isKernel = true`, using only `rup` and `del` steps) that `VeriPB.check` accepts with
`P.size ≤ 2 S + H ≤ 2 (S + H)` (`Cslib.Logic.PL.CNF.check_toVeriPB`). Thus the implicational
VeriPB kernel polynomially simulates LRUP
(`Cslib.Logic.PL.VeriPB.exists_polynomiallyBounded_check_of_checkLRUP`), and LRUP does not
polynomially simulate the implicational VeriPB kernel
(`Cslib.Logic.PL.VeriPB.not_exists_polynomiallyBounded_checkLRUP_of_check`).

These theorems are corollaries, original to this library, of the cited cutting planes upper bound
and resolution lower bound through the translations between VeriPB, cutting planes and LRUP.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Step.isKernel`, `Cslib.Logic.PL.VeriPB.allKernel`,
  `Cslib.Logic.PL.VeriPB.Proof.isKernel`: kernel-format proofs without hintless `rupSearch`.
* `Cslib.Logic.PL.VeriPB.Step.size`, `Cslib.Logic.PL.VeriPB.stepsSize`,
  `Cslib.Logic.PL.VeriPB.Proof.size`: proof size charging steps (recursively inside `pbc`),
  `pol` operations and `rup` hints.

## Main results

* `Cslib.Logic.PL.VeriPB.exists_check_pigeonhole`: polynomial-size cutting-planes VeriPB proofs of
  `PHP^m_n`.
* `Cslib.Logic.PL.VeriPB.two_pow_le_of_forall_checkLRUP_of_check_pigeonhole`: the quantitative
  separation of implicational VeriPB (`VeriPB.check`) from LRUP (`CNF.checkLRUP`) on `PHP^{n+1}_n`.
* `Cslib.Logic.PL.VeriPB.not_exists_polynomiallyBounded_checkLRUP_pigeonhole`: LRUP does not
  polynomially simulate cutting-planes VeriPB on `PHP^{n+1}_n`.
* `Cslib.Logic.PL.VeriPB.exists_polynomiallyBounded_check_of_checkLRUP`: the implicational VeriPB
  kernel (`VeriPB.check`, `Proof.isKernel`) polynomially simulates LRUP (`CNF.checkLRUP`).
* `Cslib.Logic.PL.VeriPB.not_exists_polynomiallyBounded_checkLRUP_of_check`: LRUP (`CNF.checkLRUP`)
  does not polynomially simulate the implicational VeriPB kernel (`VeriPB.check`, `Proof.isKernel`).

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
* [W. Cook, C. R. Coullard, Gy. Turán, *On the complexity of cutting-plane
  proofs*][CookCoullardTuran1987]
* [A. Haken, *The intractability of resolution*][Haken1985]
-/

public section

namespace Cslib.Logic.PL.VeriPB

open CNF CuttingPlanes
open Std.Tactic.BVDecide (LRAT.IntAction)

/-! ### Kernel proofs and proof size -/

mutual

/-- Whether a step belongs to the VeriPB kernel format: `pol`, hinted `rup`, `pbc` whose subproof
steps all belong to the kernel format, or `del`. Excludes the hintless extension `rupSearch`. -/
@[expose] def Step.isKernel : Step → Bool
  | .pol _ => true
  | .rup _ _ => true
  | .rupSearch _ => false
  | .pbc _ sub _ => VeriPB.allKernel sub
  | .del _ => true

/-- Whether every step of a list, including inside `pbc` subproofs, belongs to the VeriPB kernel
format (`Cslib.Logic.PL.VeriPB.Step.isKernel`). -/
@[expose] def allKernel : List Step → Bool
  | [] => true
  | s :: ss => s.isKernel && VeriPB.allKernel ss

end

/-- Whether a proof belongs to the VeriPB kernel format, with no hintless `rupSearch` steps
(top-level or inside `pbc` subproofs). -/
@[expose] def Proof.isKernel (P : Proof) : Bool := allKernel P.steps

mutual

/-- The size of a step: `1` for the step itself, plus `ops.length` for `.pol ops`, plus `hs.length`
for `.rup c hs`, plus the recursive size of `sub` for `.pbc c sub q`. Coefficient bit sizes and
constraint term counts are not measured. -/
@[expose] def Step.size : Step → ℕ
  | .pol ops => 1 + ops.length
  | .rup _ hs => 1 + hs.length
  | .rupSearch _ => 1
  | .pbc _ sub _ => 1 + VeriPB.stepsSize sub
  | .del _ => 1

/-- The size of a list of steps, charging every step (recursively inside `pbc` subproofs), every
`pol` operation and every `rup` hint (`Cslib.Logic.PL.VeriPB.Step.size`). -/
@[expose] def stepsSize : List Step → ℕ
  | [] => 0
  | s :: ss => s.size + VeriPB.stepsSize ss

end

/-- The size of a VeriPB proof: its steps (recursively inside `pbc` subproofs) plus its `pol`
operations and `rup` hints. Coefficient bit sizes and constraint term counts are not measured. -/
@[expose] def Proof.size (P : Proof) : ℕ := stepsSize P.steps

/-- Cutting-planes steps (`pol` without saturation and `del`) belong to the kernel format. -/
private theorem allKernel_of_all_isCP : ∀ {ss : List Step}, ss.all Step.IsCP → allKernel ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := allKernel_of_all_isCP h.2
    cases s <;> simp_all [allKernel, Step.isKernel, Step.IsCP]

/-- For cutting-planes steps (`pol` without saturation and `del`), `stepsSize` equals the number of
steps plus the number of `pol` operations. -/
private theorem stepsSize_eq_of_all_isCP :
    ∀ {ss : List Step}, ss.all Step.IsCP → stepsSize ss = ss.length + opCount ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := stepsSize_eq_of_all_isCP h.2
    cases s <;> simp_all [stepsSize, Step.size, Step.opCount, Step.IsCP] <;> omega

/-- Proofs made solely of hinted `rup` steps and deletions belong to the kernel format and have
size equal to their steps plus their hints. -/
private theorem allKernel_and_stepsSize_of_rup_or_del :
    ∀ {ss : List Step},
      (∀ s ∈ ss, (∃ (d : Clause ℕ) (hs : List Hint), s = .rup d.toPB hs) ∨ ∃ ids, s = .del ids) →
      allKernel ss = true ∧ stepsSize ss = ss.length + hintCount ss
  | [], _ => ⟨rfl, rfl⟩
  | s :: ss, h => by
    have ih := allKernel_and_stepsSize_of_rup_or_del fun t ht => h t (List.mem_cons_of_mem _ ht)
    rcases h s List.mem_cons_self with ⟨d, hs, rfl⟩ | ⟨ids, rfl⟩
    · simp only [allKernel, Step.isKernel, Bool.true_and, stepsSize, Step.size, List.length_cons,
        hintCount, Step.hintCount]
      exact ⟨ih.1, by omega⟩
    · simp only [allKernel, Step.isKernel, Bool.true_and, stepsSize, Step.size, List.length_cons,
        hintCount, Step.hintCount]
      exact ⟨ih.1, by omega⟩

/-! ### Polynomial-size VeriPB proofs of `PHP^m_n` -/

/-- **Polynomial-size cutting-planes VeriPB proofs of the pigeonhole principle.** For `m > n` and
an injective naming `f` of the variables `Fin m × Fin n` of `PHP^m_n` by `ℕ`, the implicational
VeriPB kernel checker `VeriPB.check` accepts a kernel proof (`P.isKernel = true`) of `UNSAT` on the
clauses of `PHP^m_n` with at most `(n + 1) (m + 1)²` steps, each a `pol` step of at most three
operations without saturation, hence `opCount P.steps ≤ 3 (n + 1) (m + 1)²` and
`P.size ≤ 4 (n + 1) (m + 1)²`, the compiled lines of the cutting planes refutation of
[Cook, Coullard and Turán][CookCoullardTuran1987]. Coefficient bit sizes are not measured. -/
theorem exists_check_pigeonhole {m n : ℕ} (h : n < m) {f : Fin m × Fin n → ℕ}
    (hf : Function.Injective f) :
    ∃ P : Proof, check (((pigeonhole m n).relabel f).map Clause.toPB) P = true ∧
      P.steps.length ≤ (n + 1) * (m + 1) ^ 2 ∧
      opCount P.steps ≤ 3 * ((n + 1) * (m + 1) ^ 2) ∧
      P.size ≤ 4 * ((n + 1) * (m + 1) ^ 2) ∧
      P.isKernel = true ∧ P.steps.all Step.IsCP ∧
      ∀ s ∈ P.steps, ∃ ops, s = .pol ops ∧ ops.length ≤ 3 := by
  obtain ⟨P, hP, hlen, hops, hcp, ann, hann⟩ := exists_check_cnf_of_refutableInSize
    (toIneqs_relabel hf (pigeonhole m n) ▸ (refutableInSize_pigeonhole h).relabel f)
  have hsize : P.size ≤ 4 * ((n + 1) * (m + 1) ^ 2) := by
    rw [Proof.size, stepsSize_eq_of_all_isCP hcp]
    omega
  refine ⟨P, hP, hlen, hops, hsize, allKernel_of_all_isCP hcp, hcp, fun s hs => ?_⟩
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 (hann ▸ hs)
  obtain ⟨ops, hops', hlen', -⟩ := l.exists_toStep_eq_pol _
  exact ⟨ops, hops', hlen'⟩

/-- **Exponential separation of implicational VeriPB (`VeriPB.check`) from LRUP (`CNF.checkLRUP`,
RUP-only LRAT without RAT steps) on `PHP^{n+1}_n`**
[Cook, Coullard and Turán][CookCoullardTuran1987] [Haken][Haken1985]. Does **not** apply to full
LRAT with RAT steps (`CNF.checkLRATRat`), which simulates Extended Resolution and refutes
`PHP^{n+1}_n` in polynomial size (Cook, 1976).

Let `f` be an injective naming of the variables of `PHP^{n+1}_n` by `ℕ`. If every proof of `UNSAT`
of size `P.size ≤ s` (counting steps and `pol` operations) that `VeriPB.check` accepts on the
clauses of `PHP^{n+1}_n`, made of `pol` steps without saturation, yields a RUP-only certificate
that `CNF.checkLRUP` accepts with `min (H) (S) ≤ g s`, where `S` is its number of steps and `H`
its number of hints, then
`2 ^ (n / 24) ≤ (n + 1) + n (n + 1)² + g (4 (n + 1) (n + 2)²) · ((n + 1) n + 1)`.
Coefficient bit sizes are not measured, as in the cited results. -/
theorem two_pow_le_of_forall_checkLRUP_of_check_pigeonhole {n : ℕ} {f : Fin (n + 1) × Fin n → ℕ}
    (hf : Function.Injective f) {g : ℕ → ℕ}
    (hsim : ∀ (s : ℕ) (P : Proof),
      check (((pigeonhole (n + 1) n).relabel f).map Clause.toPB) P = true →
      P.steps.all Step.IsCP → P.size ≤ s →
      ∃ cert : Array LRAT.IntAction, ((pigeonhole (n + 1) n).relabel f).checkLRUP cert = true ∧
        min (lrupHintCount cert.toList) cert.size ≤ g s) :
    2 ^ (n / 24) ≤
      (n + 1) + n * (n + 1) ^ 2 + g (4 * ((n + 1) * (n + 2) ^ 2)) * ((n + 1) * n + 1) := by
  obtain ⟨P, hP, -, -, hsize, -, hcp, -⟩ := exists_check_pigeonhole n.lt_succ_self hf
  obtain ⟨cert, hcert, hg⟩ := hsim _ P hP hcp hsize
  have hmin : min (lrupHintCount cert.toList) (cert.size * ((n + 1) * n)) ≤
      min (lrupHintCount cert.toList) cert.size * ((n + 1) * n + 1) := by
    simp only [min_def, mul_add, mul_one]
    split_ifs <;> omega
  exact (two_pow_le_of_checkLRUP_pigeonhole hf hcert).trans
    (Nat.add_le_add_left (hmin.trans (Nat.mul_le_mul_right _ hg)) _)

/-- **LRUP (RUP-only LRAT, without RAT steps) does not polynomially simulate cutting-planes VeriPB
(`VeriPB.check`) on `PHP^{n+1}_n`** [Cook, Coullard and Turán][CookCoullardTuran1987]
[Haken][Haken1985]. Does **not** apply to full LRAT with RAT steps (`CNF.checkLRATRat`), which
simulates Extended Resolution and refutes `PHP^{n+1}_n` in polynomial size (Cook, 1976).

For injective namings `f n` of the variables of `PHP^{n+1}_n` by `ℕ`, no polynomially bounded `g`
turns every proof of `UNSAT` of size `P.size ≤ s` (counting steps and `pol` operations) that
`VeriPB.check` accepts on the clauses of `PHP^{n+1}_n`, for every `n`, made of `pol` steps without
saturation, into a RUP-only certificate that `CNF.checkLRUP` accepts with `min (H) (S) ≤ g s`,
where `S` is its number of steps and `H` its number of hints. Coefficient bit sizes are not
measured, as in the cited results. -/
theorem not_exists_polynomiallyBounded_checkLRUP_pigeonhole
    {f : ∀ n, Fin (n + 1) × Fin n → ℕ} (hf : ∀ n, Function.Injective (f n)) :
    ¬ ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧ ∀ (n s : ℕ) (P : Proof),
      check (((pigeonhole (n + 1) n).relabel (f n)).map Clause.toPB) P = true →
      P.steps.all Step.IsCP → P.size ≤ s →
      ∃ cert : Array LRAT.IntAction, ((pigeonhole (n + 1) n).relabel (f n)).checkLRUP cert = true ∧
        min (lrupHintCount cert.toList) cert.size ≤ g s := by
  rintro ⟨g, hg, hsim⟩
  have hG : PolynomiallyBounded fun k => (24 * k + 1) + 24 * k * (24 * k + 1) ^ 2 +
      g (4 * ((24 * k + 1) * (24 * k + 2) ^ 2)) * ((24 * k + 1) * (24 * k) + 1) := by
    have := hg.comp (g := fun k => 4 * ((24 * k + 1) * (24 * k + 2) ^ 2)) (by fun_prop)
    fun_prop
  obtain ⟨k, hk⟩ := hG.eventually_lt_two_pow.exists
  have := two_pow_le_of_forall_checkLRUP_of_check_pigeonhole (hf (24 * k)) (hsim (24 * k))
  rw [Nat.mul_div_cancel_left k (by decide)] at this
  exact absurd hk (not_lt.2 this)

/-! ### Implicational VeriPB kernel polynomially simulates LRUP, and not conversely -/

/-- **The implicational VeriPB kernel (`VeriPB.check`, `Proof.isKernel`) polynomially simulates
LRUP (RUP-only LRAT, `CNF.checkLRUP`)**, measuring VeriPB size by `Proof.size` (steps, `pol`
operations, `rup` hints, and recursive `pbc` subproofs, excluding hintless `rupSearch`) and LRUP
size by steps plus RUP/empty hints. Every RUP-only certificate of size at most `s` accepted by
`CNF.checkLRUP` for a CNF `φ` translates via `Cslib.Logic.PL.CNF.toVeriPB` into an accepted kernel
proof (`P.isKernel = true`, using only `rup` and `del` steps) of size `P.size ≤ 2 s`. Full LRAT
with RAT steps (`CNF.checkLRATRat`) is **not** simulated by `VeriPB.check` (it requires
`VeriPB.checkRed` with `red` steps, #8981). Coefficient bit sizes are not measured. -/
theorem exists_polynomiallyBounded_check_of_checkLRUP :
    ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧
      ∀ (φ : CNF ℕ) (s : ℕ) (cert : Array LRAT.IntAction), φ.checkLRUP cert = true →
        cert.size + lrupHintCount cert.toList ≤ s →
        ∃ P : Proof, check (φ.map Clause.toPB) P = true ∧ P.isKernel = true ∧ P.size ≤ g s := by
  refine ⟨(2 * ·), by fun_prop, fun φ s cert h hs => ?_⟩
  have ⟨hker, hsize⟩ := allKernel_and_stepsSize_of_rup_or_del (toVeriPB_fragment φ cert)
  have hlen := length_toVeriPB_le φ cert
  have hhint := hintCount_toVeriPB_le φ cert
  refine ⟨φ.toVeriPB cert, check_toVeriPB h, hker, ?_⟩
  rw [Proof.size, hsize]
  dsimp only
  omega

/-- **LRUP (RUP-only LRAT, `CNF.checkLRUP`) does not polynomially simulate the implicational
VeriPB kernel (`VeriPB.check`, `Proof.isKernel`)**, with VeriPB size measured by `Proof.size`
(charging steps, `pol` operations, `rup` hints, and recursive `pbc` subproofs, excluding hintless
`rupSearch`) and LRUP size measured by steps plus hints
[Cook, Coullard and Turán][CookCoullardTuran1987] [Haken][Haken1985].

No polynomially bounded `g` turns every kernel proof of size `P.size ≤ s` accepted by
`VeriPB.check` on the clauses of a CNF `φ` into a RUP-only certificate of size at most `g s`
accepted by `CNF.checkLRUP` for `φ`. With
`Cslib.Logic.PL.VeriPB.exists_polynomiallyBounded_check_of_checkLRUP`, the implicational VeriPB
kernel (`VeriPB.check`, without `red`/`dom`) is strictly stronger than RUP-only LRAT (LRUP),
witnessed exponentially on `PHP^{n+1}_n`
(`Cslib.Logic.PL.VeriPB.two_pow_le_of_forall_checkLRUP_of_check_pigeonhole`,
`Cslib.Logic.PL.VeriPB.not_exists_polynomiallyBounded_checkLRUP_pigeonhole`). This separation does
**not** hold for full LRAT with RAT steps (`CNF.checkLRATRat`), which simulates Extended
Resolution and refutes `PHP^{n+1}_n` in polynomial size (Cook, 1976). Coefficient bit sizes are
not measured, as in the cited results. -/
theorem not_exists_polynomiallyBounded_checkLRUP_of_check :
    ¬ ∃ g : ℕ → ℕ, PolynomiallyBounded g ∧
      ∀ (φ : CNF ℕ) (s : ℕ) (P : Proof), check (φ.map Clause.toPB) P = true →
        P.isKernel = true → P.size ≤ s →
        ∃ cert : Array LRAT.IntAction, φ.checkLRUP cert = true ∧
          cert.size + lrupHintCount cert.toList ≤ g s := by
  rintro ⟨g, hg, hsim⟩
  refine not_exists_polynomiallyBounded_checkLRUP_pigeonhole
    (f := fun _ p => (finProdFinEquiv p : ℕ))
    (fun _ => Fin.val_injective.comp finProdFinEquiv.injective) ⟨g, hg, fun n s P hP hcp hs => ?_⟩
  obtain ⟨cert, hcert, hle⟩ := hsim _ s P hP (allKernel_of_all_isCP hcp) hs
  exact ⟨cert, hcert, (min_le_right _ _).trans (by omega)⟩

end Cslib.Logic.PL.VeriPB
