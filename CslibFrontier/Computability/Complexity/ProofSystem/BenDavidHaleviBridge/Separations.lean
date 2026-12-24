/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Deductive
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Gödelian Padded Deciders, Diagonal Block-i.o. Lower Bounds, and Sparse-Spike Separations

This module formalizes:
* Gödelian padded polynomial-time deciders (`godelPaddedFun`,
  `computableInPolyTime_godelPaddedFun_pair`, `godelPaddedFun_decides_iff_pi1True`,
  `exists_uniform_polyTime_decides_iff_pi1True`);
* exponential diagonal non-membership in `BlockInfinitelyOften` (`diagonal_notMem_blockIO_DTIME`),
  the uniform `Σ₂⁰` formula `diagEasyForm` for `diagonal ∈ P`, and target-specificity of
  `ProvesSatBlockImpliesHard` in the 1-step syntactic `reArithSystem`
  (`reArithSystem_unprovable_diagEasyForm_notMem_blockIO`);
* the unconditional sparse-spike ("Jekyll-and-Hyde") separation
  `BlockInfinitelyOften encBits H (P encBits) \ DTIME(2 ^ (n / 4))` (`jekyllAnchor`, `jekyllSpike`,
  `jekyllHydeLanguage`, `exists_blockIO_P_notMem_DTIME`, `jekyllHydeLanguage_linear_mem_EXP`).
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Gödelian padded deciders -/

/-- Gödelian padded decider (after Hartmanis and Hopcroft 1976, unrefereed *SIGACT News*
8(4):13-24, locator not verified, and Aaronson 2003, unrefereed survey column, §3.1, Theorem 2,
pp. 7-8 of author PDF): runs `f x`, flipping the answer whenever `d_con` outputs `[false]` within
`|x|` steps on some input `m < |x|`. -/
@[expose] def godelPaddedFun (d_con : Pi1Form) (f : List Bool → Bool) (x : List Bool) : Bool :=
  if hasBoundedRefutation d_con x.length then !f x else f x

/-- If `f` is polynomial-time on `encBits`, then the Gödelian padded decider
`(d_con, x) ↦ godelPaddedFun d_con f x` is uniformly polynomial-time on
`encProd Universal.eDesc encBits`. -/
theorem computableInPolyTime_godelPaddedFun_pair {f : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBool) :
    ComputableInPolyTime (fun p : Pi1Form × List Bool => godelPaddedFun p.1 f p.2)
      (encProd Universal.eDesc encBits) encBool := by
  have href : ComputableInPolyTime
      (fun p : Pi1Form × List Bool => hasBoundedRefutation p.1 p.2.length)
      (encProd Universal.eDesc encBits) encBool :=
    computableInPolyTime_hasBoundedRefutation_pair.comp
      ((fst Universal.eDesc encBits).prod (length_bits.comp (snd Universal.eDesc encBits)))
  have hf2 : ComputableInPolyTime (fun p : Pi1Form × List Bool => f p.2)
      (encProd Universal.eDesc encBits) encBool :=
    hf.comp (snd Universal.eDesc encBits)
  exact href.ite' (bool_not.comp hf2) hf2

/-- For any set `A : Set (List Bool)`, Boolean function `f : List Bool → Bool` deciding `A`
(`∀ x, x ∈ A ↔ f x = true`), and machine description `d_con : Pi1Form`, `godelPaddedFun d_con f`
decides `A` on all inputs if and only if `Pi1True d_con` holds (see
`computableInPolyTime_godelPaddedFun_pair` and `exists_uniform_polyTime_decides_iff_pi1True` for
uniform polynomial-time complexity). -/
theorem godelPaddedFun_decides_iff_pi1True (d_con : Pi1Form) {A : Set (List Bool)}
    {f : List Bool → Bool} (hA : ∀ x, x ∈ A ↔ f x = true) :
    (∀ x, x ∈ A ↔ godelPaddedFun d_con f x = true) ↔ Pi1True d_con := by
  refine ⟨fun hdec m t hfalse => ?_, fun hcon x => ?_⟩
  · let x := List.replicate (max (m + 1) t) false
    have href : hasBoundedRefutation d_con x.length = true := hasBoundedRefutation_eq_true_iff.mpr
      ⟨m, by simp [x], by simpa [x] using Universal.runBool_mono (le_max_right (m + 1) t) hfalse⟩
    have h1 := (hA x).symm.trans (hdec x)
    simp only [godelPaddedFun, href, ↓reduceIte] at h1
    cases hfx : f x <;> simp [hfx] at h1
  · have href : hasBoundedRefutation d_con x.length = false :=
      Bool.eq_false_iff.mpr fun h =>
        let ⟨m, _, hfalse⟩ := hasBoundedRefutation_eq_true_iff.mp h; hcon m x.length hfalse
    simpa [godelPaddedFun, href] using hA x

/-- Semantic `Π₁⁰` uniformity step (not an internal `T`-provable implication of `Con(T)`):
for any `A ∈ P encBits`, there exists a single uniform polynomial-time Boolean function
`G : Pi1Form → List Bool → Bool` on `encProd Universal.eDesc encBits` (realized by
`fun d_con => godelPaddedFun d_con f`) such that for every `d_con : Pi1Form`, `G d_con` decides
`A` on all inputs if and only if `Pi1True d_con`.

Quantifying `G` uniformly before `∀ d_con` avoids classical case-splitting on a fixed sentence
`d_con`; this theorem expresses semantic truth equivalence in `ℕ` rather than formal provability
inside an arithmetic theory `T`. -/
theorem exists_uniform_polyTime_decides_iff_pi1True {A : Set (List Bool)}
    (hA : A ∈ P encBits) :
    ∃ G : Pi1Form → List Bool → Bool,
      ComputableInPolyTime (fun p : Pi1Form × List Bool => G p.1 p.2)
        (encProd Universal.eDesc encBits) encBool ∧
      ∀ d_con : Pi1Form, (∀ x, x ∈ A ↔ G d_con x = true) ↔ Pi1True d_con := by
  obtain ⟨f, hf, hspec⟩ := mem_P.mp hA
  exact ⟨fun d_con => godelPaddedFun d_con f, computableInPolyTime_godelPaddedFun_pair hf,
    fun d_con => godelPaddedFun_decides_iff_pi1True d_con hspec⟩

/-! ### Exponential diagonal non-membership in `BlockInfinitelyOften` -/

private theorem mul_succ_le_two_pow_of_five_le : ∀ q : ℕ, 5 ≤ q → q * (q + 1) ≤ 2 ^ q
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by decide
  | q + 6, _ =>
    have ih := mul_succ_le_two_pow_of_five_le (q + 5) (by omega)
    (show (q + 6) * (q + 7) ≤ 2 * ((q + 5) * (q + 6)) by nlinarith).trans
      ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_succ]))

private theorem pow_dominated_by_two_pow_of_quad_le {n C k c₁ c₂ : ℕ}
    (hn : 16 * (C * (k + 2) + c₁ + c₂ + 2) ^ 2 ≤ n) :
    c₁ * (n + 1) ^ (C * (k + 2)) + c₂ ≤ 2 ^ n := by
  set e := C * (k + 2) + c₁ + c₂ + 2
  set q := n / (2 * e)
  have h2e : 0 < 2 * e := by omega
  have hq_mul : 2 * e * q ≤ n := Nat.mul_div_le n (2 * e)
  have hq_lt : n < q * (2 * e) + 2 * e := Nat.lt_div_mul_add h2e
  have hq_ge : 8 * e ≤ q := (Nat.le_div_iff_mul_le h2e).mpr (by nlinarith)
  have hn1 : n + 1 ≤ 2 ^ q :=
    ((show n + 1 ≤ 2 * e * (q + 1) by nlinarith).trans
      (Nat.mul_le_mul_right _ (by omega : 2 * e ≤ q))).trans
      (mul_succ_le_two_pow_of_five_le q (by omega))
  have hpow : (n + 1) ^ (C * (k + 2)) ≤ 2 ^ (q * e) :=
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : C * (k + 2) ≤ e)).trans
      ((Nat.pow_le_pow_left hn1 e).trans_eq (pow_mul 2 q e).symm)
  have hcoef : c₁ + c₂ ≤ 2 ^ (q * e) :=
    ((show c₁ + c₂ ≤ e by omega).trans (Nat.le_mul_of_pos_left e (by omega))).trans
      Nat.lt_two_pow_self.le
  have hpos : 1 ≤ (n + 1) ^ (C * (k + 2)) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  exact (show c₁ * (n + 1) ^ (C * (k + 2)) + c₂ ≤ (c₁ + c₂) * (n + 1) ^ (C * (k + 2)) by
      nlinarith).trans <|
    (Nat.mul_le_mul hcoef hpow).trans <|
      (show 2 ^ (q * e) * 2 ^ (q * e) = 2 ^ (2 * e * q) by rw [← pow_add]; congr 1; ring) ▸
        Nat.pow_le_pow_right (by norm_num) hq_mul

private theorem length_delimit_pad {code : List Bool} {n : ℕ} (h : 2 * code.length + 1 ≤ n) :
    (delimit code ++ List.replicate (n - (2 * code.length + 1)) false).length = n := by
  rw [List.length_append, length_delimit, List.length_replicate, Nat.add_sub_of_le h]

/-- The canonical exponential-time diagonal language `{x | diagonal x = true} ∈ EXP \ P` lies
outside `BlockInfinitelyOften encBits (clockedGrowth d_H htot)` of
`DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))` for every `C : ℕ` whenever
`2 ^ k ≤ clockedGrowth d_H htot k`. -/
theorem diagonal_notMem_blockIO_DTIME {d_H : Universal.Desc} (htot : IsTotalGrowthDesc d_H)
    (hexp : ∀ k, 2 ^ k ≤ clockedGrowth d_H htot k) (C : ℕ) :
    {x | diagonal x = true} ∉ BlockInfinitelyOften encBits (clockedGrowth d_H htot)
      (DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  rintro ⟨B, ⟨c₁, c₂, hB⟩, hblk⟩
  obtain ⟨g, ⟨_, State, _, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hB
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := Universal.eDesc (Universal.desc eS Universal.eBit tm)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow
    (f := fun k => 16 * (C * (k + 2) + c₁ + c₂ + 2) ^ 2) (by fun_prop))
  obtain ⟨k, hk, -, -, hagree⟩ := hblk (max M₁ (2 * code.length + 1))
  let n := clockedGrowth d_H htot k
  let pad := List.replicate (n - (2 * code.length + 1)) false
  let x := delimit code ++ pad
  have hx_len : x.length = n := length_delimit_pad
    ((le_max_right _ _ |>.trans hk).trans (Nat.lt_two_pow_self.le.trans (hexp k)))
  have htime : c₁ * (x.length + 1) ^ (C * (slowInverse d_H x.length + 1)) + c₂ ≤ 2 ^ x.length := by
    rw [hx_len, slowInverse_clockedGrowth htot k]
    exact pow_dominated_by_two_pow_of_quad_le
      ((hM₁ k (le_max_left _ _ |>.trans hk)).le.trans (hexp k))
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le htime
  have hmem := hagree x (by simp [hx_len, n])
    (by simp [hx_len, n, clockedGrowth_le_self_comp htot k])
  change diagonal x = true ↔ x ∈ B at hmem
  rw [show diagonal x = !g x from diagonal_desc eS tm pad hhalt hout, hg x] at hmem
  cases h : g x <;> simp [h] at hmem

/-- Uniform binary Boolean checker for `{x | diagonal x = true} ∈ P encBits`: at `p = (c, 0)`
returns `true` (avoiding 1-step refutation at `0`), and at `p = (c, m + 1)` tests whether the
machine decoded from `Ladner.word c` decides `diagonal` on `Ladner.word m` within
`c * (|x| + 1) ^ c` steps. -/
def diagPolyCheck (p : ℕ × ℕ) : Bool :=
  match p.2 with
  | 0 => true
  | m + 1 =>
    let x := Ladner.word m
    let d := Universal.decodeDesc (undelimit (Ladner.word p.1))
    Universal.runBool d x (p.1 * (x.length + 1) ^ p.1) == some (diagonal x)

/-- At `n = 0`, `diagPolyCheck (c, 0) = true` for every `c : ℕ`. -/
@[simp, scoped grind =]
theorem diagPolyCheck_zero (c : ℕ) : diagPolyCheck (c, 0) = true := by rfl

private theorem isComputable_diagPolyCheck :
    IsComputable diagPolyCheck (encProd encNat encNat) encBool := by
  let encU := encProd encUnary encUnary
  let encRun := encProd Universal.eDesc (encProd encBits encUnary)
  let x (p : ℕ × ℕ) := Ladner.word (p.2 - 1)
  let d (p : ℕ × ℕ) := Universal.decodeDesc (undelimit (Ladner.word p.1))
  let bud (p : ℕ × ℕ) := p.1 * ((x p).length + 1) ^ p.1
  have hdiag : IsComputable diagonal encBits encBool :=
    let ⟨_, h, _⟩ := computableInO_diagonal; h.isComputable
  have _ := Ladner.computableInPolyTime_word
  have _ := Universal.descDecoder.computableInPolyTime
  have hx : ComputableInPolyTime x encU encBits := by polytime [x]
  have hd : ComputableInPolyTime d encU Universal.eDesc := by polytime [d]
  have hbud : ComputableInPolyTime bud encU encNat := by polytime [bud]
  have hrun := (by polytime : ComputableInPolyTime
      (fun r : Universal.Desc × List Bool × ℕ => Universal.runBool r.1 r.2.1 r.2.2)
      encRun (encOption encBool)).isComputable.comp
    (hd.isComputable.prod (enc := encRun)
      (hx.isComputable.prod (enc := encProd encBits encUnary)
        (isComputable_natToUnary.comp hbud.isComputable)))
  have hrhs := (optionSome encBool).isComputable.comp (hdiag.comp hx.isComputable)
  have heq_m := (ComputableInPolyTime.beq (fst (encOption encBool) (encOption encBool))
      (snd (encOption encBool) (encOption encBool))).isComputable.comp
    (hrun.prod (enc := encProd (encOption encBool) (encOption encBool)) hrhs)
  have hcomb := bool_or.isComputable.comp
    ((by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) encU encBool
      ).isComputable.prod (enc := encProd encBool encBool) heq_m)
  refine isComputable_of_unaryPair ?_
  convert hcomb using 1
  exact funext fun ⟨_, n⟩ => by cases n <;> rfl

/-- For each machine index `c : ℕ`, `∀ n, diagPolyCheck (c, n) = true` holds iff the machine
decoded from `Ladner.word c` decides `diagonal` on all inputs `x` within `c * (|x| + 1) ^ c` steps.
-/
theorem forall_diagPolyCheck_eq_true_iff (c : ℕ) :
    (∀ n : ℕ, diagPolyCheck (c, n) = true) ↔
      ∀ x : List Bool,
        Universal.runBool (Universal.decodeDesc (undelimit (Ladner.word c))) x
          (c * (x.length + 1) ^ c) = some (diagonal x) := by
  refine ⟨fun hall x => ?_, fun hx n => ?_⟩
  · simpa only [diagPolyCheck, Ladner.word_index, beq_iff_eq] using hall (Ladner.index x + 1)
  · cases n with
    | zero => rfl
    | succ m => simpa only [diagPolyCheck, beq_iff_eq] using hx (Ladner.word m)

/-- Extensional semantic `Σ₂⁰` witness asserting `{x | diagonal x = true} ∈ P encBits`: chosen from
`diagPolyCheck` via `compileSigma2Form` (`Classical.choose`), retaining pointwise
`Universal.runBool` soundness and eventual completeness. First-order `PA`/`ZFC` instantiation
requires a canonical, `T`-provably-total/sound description rather than this `Classical.choose`
witness. -/
noncomputable def diagEasyForm : Sigma2Form :=
  compileSigma2Form isComputable_diagPolyCheck

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `diagEasyForm.desc` against `diagPolyCheck`. -/
theorem runBool_diagEasyForm_spec :
    diagEasyForm.desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) diagEasyForm.desc diagPolyCheck :=
  runBool_compileSigma2Form_spec isComputable_diagPolyCheck

/-- Uniform `Σ₂⁰` characterization of `{x | diagonal x = true} ∈ P encBits` (both sides false since
`diagonal ∉ P encBits`). -/
theorem diagEasyForm_holds_iff_mem_P :
    diagEasyForm.Holds ↔ {x | diagonal x = true} ∈ P encBits := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hmem => absurd hmem diagonal_notMem_P⟩
  have hspec := (forall_diagPolyCheck_eq_true_iff c).mp
    ((runBool_diagEasyForm_spec.2.fiberTrue_iff c).mp hc)
  let d := Universal.decodeDesc (undelimit (Ladner.word c))
  let f : List Bool → Bool := fun x =>
    (Universal.runBool d x (c * (x.length + 1) ^ c)).getD false
  refine mem_P.mpr ⟨f, ?_, fun x => by simp [f, d, hspec x]⟩
  have _ : ComputableInPolyTime (fun x : List Bool => c * (x.length + 1) ^ c) encBits encUnary :=
    unary_mul' (.const c) ((unary_pow c).comp (unary_add' length_bits (.const 1)))
  polytime [f]

/-- Combined diagonal separation and target-specificity of the single-target `SAT` bridge in
`reArithSystem`: for every total growth description `H` with at least exponential growth
(`∀ k, 2 ^ k ≤ H.clockedGrowth k`), `{x | diagonal x = true} ∈ EXP \ P` lies outside
`BlockInfinitelyOften encBits H.clockedGrowth (DTIME ...)` for every `C : ℕ`, while the concrete
1-step syntactic toy system
`T := reArithSystem (singleTargetBridgeAx (satBlockHardPi1 H.desc H.total) levinSatForm) _`
(whose only `Π₂⁰` rules are 1-step refutation `emitsFalseStep1` and the single-target
`levinSatForm` bridge axiom, with no bridge axiom for `diagonal` or arbitrary 2-step false
machines) is sound, recursively enumerable (`IsRE`), and `Σ₁`-complete, satisfies
`ProvesSatBlockImpliesHard T.ProvesPi1ImpPi2 H (satBlockHardPi1 H.desc H.total) levinSatForm`, yet
fails to prove `¬ diagEasyForm` in both `T` and `pi1TrueExtension T`. This demonstrates
target-specificity of `ProvesSatBlockImpliesHard` in `reArithSystem` rather than a `PA`/`ZFC`-level
contrast with Ben-David and Halevi (1992) (where `diagonal ∉ P` is provable; pair with
`exists_expGrowthDesc` for non-vacuity). -/
theorem reArithSystem_unprovable_diagEasyForm_notMem_blockIO
    (H : TotalGrowthDesc) (hexp : ∀ k, 2 ^ k ≤ H.clockedGrowth k) :
    let φ := satBlockHardPi1 H.desc H.total
    let hSound := singleTargetBridgeAx_sat_sound H
      (fun M => (runBool_satBlockHardPi1_spec H.desc H.total M).2)
      runBool_levinSatForm_spec.2
    let T := reArithSystem (singleTargetBridgeAx φ levinSatForm) hSound
    {x | diagonal x = true} ∈ EXP encBits ∧
    {x | diagonal x = true} ∉ P encBits ∧
    (Pi2NegHolds diagEasyForm ↔ {x | diagonal x = true} ∉ P encBits) ∧
    T.IsRE ∧
    T.IsSigma1Complete ∧
    ProvesSatBlockImpliesHard T.ProvesPi1ImpPi2 H φ levinSatForm ∧
    ¬ T.ProvesPi2 diagEasyForm ∧
    ¬ (pi1TrueExtension T).ProvesPi2 diagEasyForm ∧
    ∀ C : ℕ, {x | diagonal x = true} ∉ BlockInfinitelyOften encBits H.clockedGrowth
      (DTIME encBits (fun n => (n + 1) ^ (C * (slowInverse H.desc n + 1)))) := by
  let φ := satBlockHardPi1 H.desc H.total
  have hφ := fun M => (runBool_satBlockHardPi1_spec H.desc H.total M).2
  have hs := runBool_levinSatForm_spec.2
  have hSound := singleTargetBridgeAx_sat_sound H hφ hs
  let T := reArithSystem (singleTargetBridgeAx φ levinSatForm) hSound
  have hunprov_ext : ¬ (pi1TrueExtension T).ProvesPi2 diagEasyForm := by
    rw [pi1TrueExtension_reArithSystem_provesPi2_iff]
    rintro (h1 | ⟨_, _, heq, -⟩)
    · have hEq := runBool_diagEasyForm_spec.2.1 (0, 0) 1 false (runBool_one_of_emitsFalseStep1 h1 _)
      simp at hEq
    · have hfn := congrFun (eq_of_computesBool runBool_diagEasyForm_spec.2
        (congrArg Sigma2Form.desc heq ▸ hs)) (0, 0)
      simp at hfn
  exact ⟨setOf_diagonal_mem_EXP, diagonal_notMem_P,
    not_exists.symm.trans (not_congr diagEasyForm_holds_iff_mem_P),
    reArithSystem_isRE hSound
      (isRE_singleTargetBridgeAx (computableInPolyTime_satBlockHardPi1 H.desc H.total)
        levinSatForm),
    reArithSystem_isSigma1Complete _ _,
    ⟨hφ, hs, fun M => Or.inl ⟨rfl, M, rfl⟩⟩,
    fun hp => hunprov_ext (T.provesPi2_in_pi1TrueExtension hp), hunprov_ext,
    fun C => diagonal_notMem_blockIO_DTIME H.total hexp C⟩

/-! ### Unconditional sparse-spike `BlockInfinitelyOften(P) \ DTIME(2 ^ (n / 4))` separation -/

/-- Disjoint anchor sequence for the sparse-spike ("Jekyll-and-Hyde") construction: `a 0 = 0`,
`a (j + 1) = H (H (a j)) + 2`. -/
@[expose] def jekyllAnchor (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => H (H (jekyllAnchor H j)) + 2

/-- Step equation `jekyllAnchor H (j + 1) = H (H (jekyllAnchor H j)) + 2`. -/
@[simp, scoped grind =]
theorem jekyllAnchor_succ (H : ℕ → ℕ) (j : ℕ) :
    jekyllAnchor H (j + 1) = H (H (jekyllAnchor H j)) + 2 := rfl

/-- Diagonal spike immediately following the `j`-th massive interval `[H (a j), H (H (a j))]`. -/
@[expose] def jekyllSpike (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  H (H (jekyllAnchor H j)) + 1

/-- `jekyllAnchor H` is strictly increasing whenever `H` is strictly increasing. -/
theorem strictMono_jekyllAnchor {H : ℕ → ℕ} (hInc : StrictMono H) :
    StrictMono (jekyllAnchor H) :=
  strictMono_nat_of_lt_succ fun j => by
    have h1 := hInc.id_le (jekyllAnchor H j)
    have h2 := hInc.id_le (H (jekyllAnchor H j))
    grind

/-- `jekyllSpike H` is strictly increasing whenever `H` is strictly increasing. -/
theorem strictMono_jekyllSpike {H : ℕ → ℕ} (hInc : StrictMono H) :
    StrictMono (jekyllSpike H) :=
  fun _ _ hlt => Nat.add_lt_add_right (hInc (hInc (strictMono_jekyllAnchor hInc hlt))) 1

/-- Every spike `jekyllSpike H i` lies strictly outside every massive interval
`[H (jekyllAnchor H j), H (H (jekyllAnchor H j))]`. -/
theorem jekyllSpike_notMem_interval {H : ℕ → ℕ} (hInc : StrictMono H) (i j : ℕ) :
    ¬ (H (jekyllAnchor H j) ≤ jekyllSpike H i ∧ jekyllSpike H i ≤ H (H (jekyllAnchor H j))) := by
  rintro ⟨hlo, hhi⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsucc := (strictMono_jekyllAnchor hInc).monotone (Nat.succ_le_of_lt hlt)
    have hHj : jekyllAnchor H j ≤ H (jekyllAnchor H j) := hInc.id_le _
    simp only [jekyllSpike, jekyllAnchor_succ] at hlo hsucc; omega
  · simp only [jekyllSpike] at hhi; omega
  · have := lt_trans (Nat.lt_succ_self (H (H (jekyllAnchor H j)))) (strictMono_jekyllSpike hInc hgt)
    omega

/-- Sparse-spike ("Jekyll-and-Hyde") separation language for `H`: coincides with
`timeDiagonal (2 ^ ·)` on the isolated diagonal spikes `jekyllSpike H j` and is empty on all other
lengths (in particular on every massive interval
`[H (jekyllAnchor H j), H (H (jekyllAnchor H j))]`). -/
@[expose] def jekyllHydeLanguage (H : ℕ → ℕ) : Set (List Bool) :=
  {x | (∃ j, x.length = jekyllSpike H j) ∧ timeDiagonal (fun n => 2 ^ n) x = true}

/-- `jekyllHydeLanguage H` belongs to `BlockInfinitelyOften encBits H (P encBits)` for every
strictly increasing `H` (matching `∅ ∈ P encBits` on infinitely many inhabited intervals). -/
theorem jekyllHydeLanguage_mem_blockIO_P {H : ℕ → ℕ} (hInc : StrictMono H) :
    jekyllHydeLanguage H ∈ BlockInfinitelyOften encBits H (P encBits) := by
  refine ⟨∅, mem_P.mpr ⟨fun _ => false, .const false, fun _ => by simp⟩, fun M => ?_⟩
  have hk : M ≤ jekyllAnchor H M := (strictMono_jekyllAnchor hInc).id_le M
  refine ⟨jekyllAnchor H M, hk, hk.trans (hInc.id_le _),
    ⟨List.replicate (H (jekyllAnchor H M)) false, by simp, by simpa using hInc.id_le _⟩,
    fun x hlo hhi => ?_⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, hi⟩, -⟩
  exact jekyllSpike_notMem_interval hInc i M ⟨hi ▸ hlo, hi ▸ hhi⟩

private theorem linear_two_pow_quarter_le {c₁ c₂ n : ℕ}
    (hn : 4 * (c₁ + c₂ + 2) ≤ n) :
    c₁ * 2 ^ (n / 4) + c₂ ≤ 2 ^ n := by
  have h1 : c₁ + c₂ ≤ 2 ^ (n - n / 4) :=
    (show c₁ + c₂ ≤ n - n / 4 by omega).trans Nat.lt_two_pow_self.le
  have hpos : 1 ≤ 2 ^ (n / 4) := Nat.one_le_two_pow
  calc c₁ * 2 ^ (n / 4) + c₂ ≤ (c₁ + c₂) * 2 ^ (n / 4) := by nlinarith
    _ ≤ 2 ^ (n - n / 4) * 2 ^ (n / 4) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self n 4)]

/-- `jekyllHydeLanguage H` lies outside `DTIME encBits (fun n => 2 ^ (n / 4))` for every strictly
increasing `H`. -/
theorem jekyllHydeLanguage_notMem_DTIME {H : ℕ → ℕ} (hInc : StrictMono H) :
    jekyllHydeLanguage H ∉ DTIME encBits (fun n => 2 ^ (n / 4)) := by
  rintro ⟨c₁, c₂, hA⟩
  obtain ⟨g, ⟨_, State, _, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hA
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := Universal.eDesc (Universal.desc eS Universal.eBit tm)
  let N := max (2 * code.length + 1 + 2 ^ code.length) (4 * (c₁ + c₂ + 2))
  let n := jekyllSpike H N
  have hn_ge : N ≤ n := (strictMono_jekyllSpike hInc).id_le N
  let pad := List.replicate (n - (2 * code.length + 1)) false
  let x := delimit code ++ pad
  have hlen : x.length = n :=
    length_delimit_pad (Nat.le_add_right _ _ |>.trans (le_max_left _ _ |>.trans hn_ge))
  have hshort : Diagonal.shortDesc x = true := by
    simp only [Diagonal.shortDesc, x, undelimit_delimit_append, hlen, decide_eq_true_eq]
    exact Nat.le_add_left _ _ |>.trans (le_max_left _ _ |>.trans hn_ge)
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le
    (hlen ▸ linear_two_pow_quarter_le (le_max_right _ _ |>.trans hn_ge))
  have hgx := hg x
  rw [show x ∈ jekyllHydeLanguage H ↔ timeDiagonal (fun m => 2 ^ m) x = true from
      and_iff_right ⟨N, hlen⟩,
    timeDiagonal, ite_eq_left hshort,
    clockedDiagonal_desc eS tm pad (fun m => 2 ^ m) hhalt hout] at hgx
  cases h : g x <;> simp [h] at hgx

/-- Unconditional separation `BlockInfinitelyOften encBits H (P encBits) \ DTIME(2 ^ (n / 4))`:
for every strictly increasing `H : ℕ → ℕ`, `jekyllHydeLanguage H` belongs to
`BlockInfinitelyOften encBits H (P encBits)` yet lies outside
`DTIME encBits (fun n => 2 ^ (n / 4))`. Note that `jekyllHydeLanguage H` is a synthetic diagonal
language (not `NP`-complete and not `SAT`), and membership in `EXP encBits` is proved below only
for the linear schedule `H n = 2 * n + 1` (`jekyllHydeLanguage_linear_mem_EXP`); this refutes the
class inclusion `BlockInfinitelyOften encBits H (P encBits) ⊆ DTIME encBits (fun n => 2 ^ (n / 4))`,
not a complexity bound for `SAT`. -/
theorem exists_blockIO_P_notMem_DTIME (H : ℕ → ℕ) (hInc : StrictMono H) :
    ∃ L : Set (List Bool),
      L ∈ BlockInfinitelyOften encBits H (P encBits) ∧
      L ∉ DTIME encBits (fun n => 2 ^ (n / 4)) :=
  ⟨jekyllHydeLanguage H, jekyllHydeLanguage_mem_blockIO_P hInc,
    jekyllHydeLanguage_notMem_DTIME hInc⟩

private theorem three_mul_jekyllSpike_linear (j : ℕ) :
    3 * jekyllSpike (fun n => 2 * n + 1) j + 8 = 5 * 2 ^ (2 * (j + 1)) := by
  have hpow (m : ℕ) : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
  have ha : ∀ m, 3 * jekyllAnchor (fun n => 2 * n + 1) m + 5 = 5 * 2 ^ (2 * m) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp only [jekyllAnchor_succ]; linarith [hpow m]
  simp only [jekyllSpike]; linarith [ha j, hpow j]

private theorem polyTime_and_timeDiagonal_two_pow_mem_EXP {p : List Bool → Bool}
    (hp : ComputableInPolyTime p encBits encBool) :
    {x | (p x && timeDiagonal (2 ^ ·) x) = true} ∈ EXP encBits := by
  obtain ⟨d, hd⟩ := hp.exists_computableInO_pow
  obtain ⟨e, he⟩ := (bool_and : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
    (encProd encBool encBool) encBool).exists_computableInO_pow
  let A (n : ℕ) := (n + 1) ^ d + (n + 1) ^ 5 * (2 ^ n + 1) ^ 3
  have hand : ComputableInOWithOutput (fun x : List Bool => p x && timeDiagonal (2 ^ ·) x)
      encBits encBool (fun x => A x.length + 1) (fun x => A x.length + 1) := by
    refine (he.comp (hd.prod (computableInO_timeDiagonal timeConstructible_two_pow))).mono
      (16 ^ e + 1) (fun x => ?_) (fun x => ?_)
    all_goals
      simp only [encBits_apply]
      have hpow5 : ((encProd encBool encBool (p x, timeDiagonal (2 ^ ·) x)).length + 1) ^ e ≤
          16 ^ e := Nat.pow_le_pow_left (by simp [encBool_apply]) e
      have hmul : (16 ^ e + 1) * (A x.length + 1 + 1) =
          16 ^ e * A x.length + 2 * 16 ^ e + A x.length + 2 := by ring
      dsimp only [A] at hmul ⊢; omega
  refine DTIME_two_pow_subset_EXP (h := fun n => 4 * n + 4) (by fun_prop)
    (DTIME_mono_of_eventually_le ?_
      (setOf_mem_DTIME_of_computableInO hand (t := fun n => A n + 1) fun _ => le_rfl))
  filter_upwards
    [PolynomiallyBounded.eventually_lt_two_pow (f := fun n => (n + 1) ^ d) (by fun_prop),
      PolynomiallyBounded.eventually_lt_two_pow (f := fun n => (n + 1) ^ 5) (by fun_prop)]
    with n h1 h2
  have hpow3 : (2 ^ n + 1) ^ 3 ≤ 8 * 2 ^ (3 * n) :=
    (Nat.pow_le_pow_left (show 2 ^ n + 1 ≤ 2 * 2 ^ n by
      have := Nat.one_le_two_pow (n := n); omega) 3).trans_eq
      (by rw [mul_pow, ← pow_mul, Nat.mul_comm n 3]; norm_num)
  have hprod : (n + 1) ^ 5 * (2 ^ n + 1) ^ 3 ≤ 8 * 2 ^ (4 * n) :=
    (Nat.mul_le_mul h2.le hpow3).trans_eq (by rw [← mul_left_comm, ← pow_add]; congr 2; omega)
  have h1_le : (n + 1) ^ d ≤ 2 ^ (4 * n) :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (4 * n + 4) = 16 * 2 ^ (4 * n) := by rw [pow_add, Nat.mul_comm]; norm_num
  have hpos : 1 ≤ 2 ^ (4 * n) := Nat.one_le_two_pow
  dsimp only [A]; omega

/-- Concrete decidability witness inside `EXP`: for the linear schedule `H n = 2 * n + 1`,
`jekyllHydeLanguage H` lies in `EXP encBits` (in addition to separating
`BlockInfinitelyOften encBits H (P encBits)` from `DTIME encBits (fun n => 2 ^ (n / 4))`). -/
theorem jekyllHydeLanguage_linear_mem_EXP :
    jekyllHydeLanguage (fun n => 2 * n + 1) ∈ EXP encBits := by
  let H : ℕ → ℕ := fun n => 2 * n + 1
  have hInc : StrictMono H := fun _ _ h => by dsimp only [H]; omega
  let isSpike : ℕ → Bool := fun n =>
    (List.range (n + 1)).any fun j => decide (3 * n + 8 = 5 * 2 ^ (2 * (j + 1)))
  have hisSpike : ∀ n, isSpike n = true ↔ ∃ j, n = jekyllSpike H j := fun n => by
    simp only [isSpike, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨j, -, hj⟩
      exact ⟨j, by have := three_mul_jekyllSpike_linear j; dsimp only [H]; omega⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (strictMono_jekyllSpike hInc).id_le j, three_mul_jekyllSpike_linear j⟩
  have hisSpike_poly : ComputableInPolyTime isSpike encUnary encBool := by
    have _ : ComputableInPolyTime (fun q : ℕ × ℕ => 3 * q.1 + 8)
        (encProd encUnary encUnary) encNat := by polytime
    have _ : ComputableInPolyTime (fun q : ℕ × ℕ => 5 * 2 ^ (2 * (q.2 + 1)))
        (encProd encUnary encUnary) encNat :=
      binary_mul' (.const 5) (binary_two_pow.comp (by polytime))
    polytime [isSpike]
  exact (show jekyllHydeLanguage H = {x | (isSpike x.length && timeDiagonal (2 ^ ·) x) = true} by
    ext x; simp only [jekyllHydeLanguage, Set.mem_ofPred_eq, Bool.and_eq_true, hisSpike]) ▸
    polyTime_and_timeDiagonal_two_pow_mem_EXP (hisSpike_poly.comp length_bits)

end Cslib.Complexity.Independence
