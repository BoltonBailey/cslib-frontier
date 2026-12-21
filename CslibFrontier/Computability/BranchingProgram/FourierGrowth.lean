/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.SumRing

/-!
# Unknown-Order Regular and Permutation ROBP Fourier Growth

Step-level formalization of length-independent level-`k` Fourier `ℓ₁` bounds for regular and
permutation read-once branching programs (ROBPs) in arbitrary coordinate order
`π : Equiv.Perm (Fin L)`, together with restriction-closure properties needed to instantiate the
polarizing random walk PRG (`CslibFrontier.Probability.PRG.PolarizingWalk`) after
[ReingoldSteinkeVadhan2013] (*APPROX/RANDOM* 2013, LNCS 8096) and
[ChattopadhyayHatamiHosseiniLovett2019] (*Theory of Computing* 15(10), 2019).

## Mathematical results

* **Regular ROBP Fourier growth (`fourierL1_regularROBP_bitVal_le_quarter`,
  `fourierL1_regularROBP_signVal_le`):**
  For every regular width-`w` read-once branching program `P : ReadOnceProgram L (Fin w) Bool`
  (`ReadOnceProgram.IsRegular`, from `Regular.lean`), every coordinate permutation `π`, and every
  `k : ℕ`:
  - `0/1` indicator: `fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k ≤ (w ^ 2 / 4) ^ k`,
    completely independent of the input length `L`;
  - `±1` sign (`k ≥ 1`):
    `fourierLevelL1 (fun x => signVal (P.evalPerm π x)) k ≤ 2 * (w ^ 2 / 4) ^ k`.

  The `(w ^ 2 / 4) ^ k` constant is derived directly from `Regular.sliceWeight_le_half_sq`
  (the BRRY pairwise-variation potential bound `sliceWeight ≤ w ^ 2 / 2` for `[0, 1]`-valued
  payoffs, divided by `2` per Fourier level) by decomposing each nonempty Fourier character `S` at
  its maximum index `t = max S` and inducting on `k` over the regular length-`t` prefix
  subprograms, as opposed to the `(2 * w ^ 2) ^ k` bound stated in [ReingoldSteinkeVadhan2013].

* **Restriction closure (honest boundary):**
  - **Permutation ROBPs (`ReadOnceProgram.IsPermutation`) ARE closed under arbitrary coordinate
    restrictions** (`IsPermutation.mask_restrict`, `fourierL1_restrict_permROBP_le_quarter`),
    because fixing a coordinate `x_{π i} = c` replaces layer `i`'s transition by the bijection
    `s ↦ P.step i s c`.
  - **General width-`≤ 2` ROBPs ARE closed under arbitrary coordinate restrictions**
    (`fourierL1_restrict_widthTwoROBP_le`), reusing
    `ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one` directly for `L_{1, k} ≤ 1`.
  - **General regular ROBPs are NOT closed under coordinate restrictions**: fixing a coordinate to
    a constant bit `c` replaces the two transitions `P.step i · false` and `P.step i · true` with
    two copies of `P.step i · c`, which can violate the in-degree-2 invariant whenever
    `P.step i · c` is not a bijection (`exists_regular_not_isRegular_mask`).

## References

* [O. Reingold, T. Steinke, S. Vadhan, *Pseudorandomness for Regular Branching Programs via
  Fourier Analysis*, APPROX/RANDOM 2013, LNCS 8096][ReingoldSteinkeVadhan2013]
* [E. Chattopadhyay, P. Hatami, K. Hosseini, S. Lovett, *Pseudorandom Generators from Polarizing
  Random Walks*, Theory of Computing 15(10), 2019][ChattopadhyayHatamiHosseiniLovett2019]
* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*, FOCS 2018][ForbesKelley2018]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib.BitString Finset
open scoped BigOperators

/-! ### Section 1: Prefix subprograms and layer-maximum Fourier decomposition -/

/-- The prefix of length `m ≤ L` of a read-once branching program `P`, retaining `P.start` and
the first `m` transition layers, with terminal acceptance predicate `accept'`. -/
@[expose] def ReadOnceProgram.takePrefix {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) (accept' : Fin w → Bool := P.accept) :
    ReadOnceProgram m (Fin w) Bool where
  start := P.start
  step i s b := P.step ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ s b
  accept := accept'

/-- Every prefix of a regular read-once branching program is regular. -/
theorem ReadOnceProgram.IsRegular.takePrefix {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) (m : ℕ) (hm : m ≤ L) (accept' : Fin w → Bool := P.accept) :
    (P.takePrefix m hm accept').IsRegular := fun t v =>
  hreg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩ v

private lemma detRun_takePrefix {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) (accept' : Fin w → Bool) :
    ∀ (k t : ℕ) (_hkt : t + k ≤ m) (y : BitString k) (v : Fin w),
      Regular.detRun P.stepAt t y v =
        Regular.detRun (P.takePrefix m hm accept').stepAt t y v
  | 0, _, _, _, _ => rfl
  | k + 1, t, hkt, y, v => by
    have htm : t < m := by omega
    have htL : t < L := Nat.lt_of_lt_of_le htm hm
    simp only [Regular.detRun, ReadOnceProgram.stepAt, htL, htm, ↓reduceDIte,
      ReadOnceProgram.takePrefix]
    exact detRun_takePrefix P m hm accept' k (t + 1) (by omega) (Fin.tail y) _

/-- Running `P.stepAt` for `m ≤ L` steps from `0` and `P.start` produces the final state of
`P.takePrefix m hm`. -/
theorem detRun_eq_takePrefix_finalState {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) (accept' : Fin w → Bool) (y : BitString m) :
    Regular.detRun P.stepAt 0 y P.start = (P.takePrefix m hm accept').finalState y := by
  rw [detRun_takePrefix P m hm accept' m 0 (by omega) y P.start]
  exact Regular.detRun_stepAt_eq_finalState (P.takePrefix m hm accept') y

/-- Splitting a bit string of length `L` at layer `t : Fin L` into prefix of length `t.1`,
single bit at `t`, and suffix of length `L - 1 - t.1`. -/
private def splitAtEquiv {L : ℕ} (t : Fin L) :
    BitString t.val × Bool × BitString (L - 1 - t.val) ≃ BitString L where
  toFun p i :=
    if h1 : i.val < t.val then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = t.val then p.2.1
    else p.2.2 ⟨i.val - t.val - 1, by omega⟩
  invFun x :=
    (fun j => x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩,
     x t,
     fun j => x ⟨t.val + 1 + j.val, by omega⟩)
  left_inv := fun ⟨y₁, b, y₂⟩ => by
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
    · simp only [j.isLt, ↓reduceDIte, Fin.eta]
    · simp only [lt_irrefl, ↓reduceDIte]
    · have h1 : ¬ t.val + 1 + j.val < t.val := by omega
      have h2 : ¬ t.val + 1 + j.val = t.val := by omega
      have h3 : t.val + 1 + j.val - t.val - 1 = j.val := by omega
      simp only [h1, h2, ↓reduceDIte, h3, Fin.eta]
  right_inv x := funext fun i => by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · exact congrArg x (Fin.ext h2.symm)
    · exact congrArg x (Fin.ext (by dsimp only; omega))

private lemma splitAtEquiv_eq_append {L : ℕ} (t : Fin L)
    (y₁ : BitString t.val) (b : Bool) (y₂ : BitString (L - 1 - t.val)) :
    let hlen : t.val + (1 + (L - 1 - t.val)) = L := by omega
    splitAtEquiv t (y₁, b, y₂) =
      (Fin.append y₁ (Fin.append (fun _ : Fin 1 => b) y₂)) ∘ finCongr hlen.symm := by
  intro hlen
  funext i
  simp only [Function.comp_apply, splitAtEquiv, Equiv.coe_fn_mk, finCongr_apply]
  split_ifs with h1 h2
  · rw [show Fin.cast hlen.symm i = Fin.castAdd (1 + (L - 1 - t.val)) ⟨i.val, h1⟩ from Fin.ext rfl,
      Fin.append_left]
  · rw [show Fin.cast hlen.symm i =
        Fin.natAdd t.val (Fin.castAdd (L - 1 - t.val) (0 : Fin 1)) from Fin.ext (by simp [h2]),
      Fin.append_right, Fin.append_left]
  · rw [show Fin.cast hlen.symm i =
        Fin.natAdd t.val (Fin.natAdd 1 ⟨i.val - t.val - 1, by omega⟩) from Fin.ext (by simp; omega),
      Fin.append_right, Fin.append_right]

private lemma detRun_comp_finCongr {w a b : ℕ} (δ : ℕ → Fin w → Bool → Fin w)
    (h : a = b) (s : ℕ) (y : BitString a) (v : Fin w) :
    Regular.detRun δ s (y ∘ finCongr h.symm) v = Regular.detRun δ s y v := by
  subst h
  rfl

private lemma finalState_splitAtEquiv {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (t : Fin L) (y₁ : BitString t.val) (b : Bool) (y₂ : BitString (L - 1 - t.val)) :
    P.finalState (splitAtEquiv t (y₁, b, y₂)) =
      Regular.detRun P.stepAt (t.val + 1) y₂
        (P.step t (Regular.detRun P.stepAt 0 y₁ P.start) b) := by
  have hlen : t.val + (1 + (L - 1 - t.val)) = L := by omega
  rw [← Regular.detRun_stepAt_eq_finalState, splitAtEquiv_eq_append,
    detRun_comp_finCongr P.stepAt hlen, Regular.detRun_append, Regular.detRun_append, Nat.zero_add]
  simp only [Regular.detRun, ReadOnceProgram.stepAt, t.isLt, ↓reduceDIte, Fin.eta]

/-- Embedding of `Fin t.1` into `Fin L` for `t : Fin L`. -/
private def castLtEmb {L : ℕ} (t : Fin L) : Fin t.val ↪ Fin L :=
  ⟨fun j => ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩,
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma notMem_map_castLtEmb {L : ℕ} (t : Fin L) (T : Finset (Fin t.val)) :
    t ∉ T.map (castLtEmb t) := fun hmem => by
  rcases mem_map.1 hmem with ⟨j, _, hj⟩
  have : j.val = t.val := congrArg Fin.val hj
  omega

private lemma chi_insert_map_splitAtEquiv {L : ℕ} (t : Fin L) (T : Finset (Fin t.val))
    (y₁ : BitString t.val) (b : Bool) (y₂ : BitString (L - 1 - t.val)) :
    chi ℝ (insert t (T.map (castLtEmb t))) (splitAtEquiv t (y₁, b, y₂)) =
      signVal b * chi ℝ T y₁ := by
  rw [chi_eq_prod_signVal, Finset.prod_insert (notMem_map_castLtEmb t T), Finset.prod_map,
    chi_eq_prod_signVal]
  congr 1
  · simp [splitAtEquiv]
  · exact prod_congr rfl fun j _ => by
      have hval : (castLtEmb t j).val = j.val := rfl
      simp only [splitAtEquiv, Equiv.coe_fn_mk, hval, j.isLt, ↓reduceDIte, Fin.eta]

/-- Layer-maximum Fourier decomposition: for `t : Fin L` and `T : Finset (Fin t.1)`,
`fourierCoeff (fun x => q (P.finalState x)) (insert t (T.map (castLtEmb t)))` splits cleanly
across the layer-`t` edge differences `d_t v` and the prefix state indicators. -/
private lemma fourierCoeff_payoff_insert_map {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (q : Fin w → ℝ) (t : Fin L) (T : Finset (Fin t.val)) :
    fourierCoeff (fun x => q (P.finalState x)) (insert t (T.map (castLtEmb t))) =
      ∑ v : Fin w,
        ((Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v false) -
          Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v true)) / 2) *
          fourierCoeff (fun y₁ : BitString t.val =>
            if (P.takePrefix t.val t.isLt.le).finalState y₁ = v then (1 : ℝ) else 0) T := by
  rw [fourierCoeff, ← Fintype.expect_equiv (splitAtEquiv t) _ _ (fun _ => rfl),
    Fintype.expect_prod_type]
  have hinner (y₁ : BitString t.val) :
      𝔼 p : Bool × BitString (L - 1 - t.val),
          q (P.finalState (splitAtEquiv t (y₁, p))) *
            chi ℝ (insert t (T.map (castLtEmb t))) (splitAtEquiv t (y₁, p)) =
        ∑ v : Fin w,
          ((Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v false) -
            Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v true)) / 2) *
            ((if (P.takePrefix t.val t.isLt.le).finalState y₁ = v then (1 : ℝ) else 0) *
              chi ℝ T y₁) := by
    rw [Fintype.expect_prod_type]
    have hstep (b : Bool) :
        𝔼 y₂ : BitString (L - 1 - t.val),
            q (P.finalState (splitAtEquiv t (y₁, b, y₂))) *
              chi ℝ (insert t (T.map (castLtEmb t))) (splitAtEquiv t (y₁, b, y₂)) =
          Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q
            (P.step t ((P.takePrefix t.val t.isLt.le).finalState y₁) b) *
            (signVal b * chi ℝ T y₁) := by
      simp_rw [finalState_splitAtEquiv, chi_insert_map_splitAtEquiv,
        detRun_eq_takePrefix_finalState P t.val t.isLt.le P.accept y₁]
      rw [← Finset.expect_mul, Regular.expect_detRun_eq_avgRun]
    simp_rw [hstep]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Fintype.sum_bool,
      Finset.sum_eq_single ((P.takePrefix t.val t.isLt.le).finalState y₁)
        (fun v _ hv => by simp [Ne.symm hv]) (fun h => absurd (mem_univ _) h)]
    simp only [Nat.cast_ofNat, signVal_true, signVal_false, ↓reduceIte, one_mul]
    ring
  simp_rw [hinner]
  rw [Finset.expect_sum_comm]
  exact sum_congr rfl fun v _ => by rw [← Finset.mul_expect, fourierCoeff]

/-- Partitioning `{S : Finset (Fin L) | #S = k + 1}` by `t = S.max'` and prefix subset
`T : Finset (Fin t.1)` with `#T = k`. -/
private lemma sum_card_succ_eq_sum_sigma {L k : ℕ} (F : Finset (Fin L) → ℝ) :
    ∑ S : Finset (Fin L) with #S = k + 1, F S =
      ∑ t : Fin L, ∑ T : Finset (Fin t.val) with #T = k, F (insert t (T.map (castLtEmb t))) := by
  classical
  rw [← Finset.sum_sigma
    (f := fun p : (t : Fin L) × Finset (Fin t.val) => F (insert p.1 (p.2.map (castLtEmb p.1))))]
  refine (Finset.sum_bij
    (fun (p : (t : Fin L) × Finset (Fin t.val)) _ => insert p.1 (p.2.map (castLtEmb p.1)))
    (fun p hp => by
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
      rw [card_insert_of_notMem (notMem_map_castLtEmb p.1 p.2), card_map, hp])
    (fun ⟨t₁, T₁⟩ _ ⟨t₂, T₂⟩ _ h => by
      have hmax (p : (t : Fin L) × Finset (Fin t.val)) :
          (insert p.1 (p.2.map (castLtEmb p.1))).max' (insert_nonempty _ _) = p.1 :=
        le_antisymm (Finset.max'_le _ _ _ fun x hx =>
          (mem_insert.1 hx).elim (fun h => h ▸ le_rfl) fun hxm =>
            let ⟨j, _, hj⟩ := mem_map.1 hxm; hj ▸ le_of_lt j.isLt)
          (Finset.le_max' _ _ (mem_insert_self _ _))
      have ht : t₁ = t₂ := by
        have h1 := hmax ⟨t₁, T₁⟩
        have h2 := hmax ⟨t₂, T₂⟩
        simp only [h] at h1
        exact h1.symm.trans h2
      subst ht
      have her := congrArg (fun S : Finset (Fin L) => S.erase t₁) h
      rw [erase_insert (notMem_map_castLtEmb _ _), erase_insert (notMem_map_castLtEmb _ _)] at her
      exact Sigma.ext rfl (heq_of_eq (Finset.map_injective (castLtEmb t₁) her)))
    (fun S hS => by
      simp only [mem_filter, mem_univ, true_and] at hS
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      let t : Fin L := S.max' hne
      let T : Finset (Fin t.val) := univ.filter fun j : Fin t.val => castLtEmb t j ∈ S.erase t
      have hmap : T.map (castLtEmb t) = S.erase t := by
        ext i
        simp only [mem_map, T, mem_filter, mem_univ, true_and, mem_erase]
        refine ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hi => ?_⟩
        have hlt : i < t := lt_of_le_of_ne (Finset.le_max' S i hi.2) hi.1
        exact ⟨⟨i.val, hlt⟩, hi, Fin.ext rfl⟩
      have hcardT : #T = k := by
        have := card_map (f := castLtEmb t) (s := T)
        rw [hmap, card_erase_of_mem (Finset.max'_mem S hne), hS] at this
        omega
      exact ⟨⟨t, T⟩, by simp [hcardT], by
        dsimp only
        rw [hmap, Finset.insert_erase (Finset.max'_mem S hne)]⟩)
    (fun _ _ => rfl)).symm

/-! ### Section 2: Main regular and permutation ROBP Fourier `ℓ₁` bounds -/

/-- **Regular ROBP Fourier `ℓ₁` growth for arbitrary `[0, 1]`-valued terminal payoffs:**
for every `k : ℕ`, every regular `P : ReadOnceProgram L (Fin w) Bool`, and every `q : Fin w → ℝ`
with `0 ≤ q v ≤ 1`,
`fourierLevelL1 (fun x => q (P.finalState x)) k ≤ (w ^ 2 / 4) ^ k`,
completely independent of the input length `L`. -/
theorem fourierLevelL1_regular_payoff_le :
    ∀ (k : ℕ) {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool} (_hreg : P.IsRegular)
      {q : Fin w → ℝ} (_hq0 : ∀ v, 0 ≤ q v) (_hq1 : ∀ v, q v ≤ 1),
      fourierLevelL1 (fun x => q (P.finalState x)) k ≤ ((w : ℝ) ^ 2 / 4) ^ k
  | 0, L, w, P, _, q, hq0, hq1 => by
    rw [pow_zero, fourierLevelL1,
      show (Finset.univ.filter fun S : Finset (Fin L) => #S = 0) = {∅} by ext S; simp,
      Finset.sum_singleton, fourierCoeff_empty,
      abs_of_nonneg (expect_nonneg fun x _ => hq0 (P.finalState x))]
    exact expect_le univ_nonempty fun x _ => hq1 (P.finalState x)
  | k + 1, L, w, P, hreg, q, hq0, hq1 => by
    rw [fourierLevelL1, sum_card_succ_eq_sum_sigma]
    let edgeW (t : Fin L) (v : Fin w) : ℝ :=
      |Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v false) -
       Regular.avgRun P.stepAt (t.val + 1) (L - 1 - t.val) q (P.step t v true)| / 2
    have hlayer (t : Fin L) :
        ∑ T : Finset (Fin t.val) with #T = k,
            |fourierCoeff (fun x => q (P.finalState x)) (insert t (T.map (castLtEmb t)))| ≤
          (∑ v : Fin w, edgeW t v) * ((w : ℝ) ^ 2 / 4) ^ k := by
      let ind (v : Fin w) (y₁ : BitString t.val) : ℝ :=
        if (P.takePrefix t.val t.isLt.le).finalState y₁ = v then 1 else 0
      calc _ ≤ ∑ T : Finset (Fin t.val) with #T = k, ∑ v : Fin w,
              edgeW t v * |fourierCoeff (ind v) T| :=
            sum_le_sum fun T _ => by
              rw [fourierCoeff_payoff_insert_map]
              exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun v _ => by
                rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num])
        _ = ∑ v : Fin w, edgeW t v * fourierLevelL1 (ind v) k := by sum_ring [fourierLevelL1]
        _ ≤ ∑ v : Fin w, edgeW t v * ((w : ℝ) ^ 2 / 4) ^ k :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (fourierLevelL1_regular_payoff_le k (hreg.takePrefix t.val t.isLt.le)
                (q := fun s => if s = v then 1 else 0)
                (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num))
              (by positivity)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hslice_eq : ∑ t, ∑ v, edgeW t v = Regular.sliceWeight P.stepAt 0 L q / 2 := by
      sum_ring [edgeW, Regular.sliceWeight, Nat.zero_add, ReadOnceProgram.stepAt, Fin.is_lt,
        ↓reduceDIte, div_eq_mul_inv]
    have hwt : Regular.sliceWeight P.stepAt 0 L q ≤ (w : ℝ) ^ 2 / 2 :=
      Regular.sliceWeight_le_half_sq (fun i hi y => by
        simp only [Nat.zero_add, ReadOnceProgram.stepAt, hi, ↓reduceDIte]
        exact hreg ⟨i, hi⟩ y) hq0 hq1
    calc _ ≤ (Regular.sliceWeight P.stepAt 0 L q / 2) * ((w : ℝ) ^ 2 / 4) ^ k :=
          (sum_le_sum fun t _ => hlayer t).trans_eq (by rw [← Finset.sum_mul, hslice_eq])
      _ ≤ ((w : ℝ) ^ 2 / 4) * ((w : ℝ) ^ 2 / 4) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((w : ℝ) ^ 2 / 4) ^ (k + 1) := (pow_succ' _ k).symm

/-- **Unknown-order regular ROBP Fourier `ℓ₁` growth (`0/1` indicator, `(w² / 4) ^ k`):**
for every regular width-`w` read-once branching program `P`, every coordinate permutation `π`, and
every `k : ℕ`, the `0/1` indicator `x ↦ bitVal ℝ (P.evalPerm π x)` satisfies
`fourierLevelL1 ≤ (w ^ 2 / 4) ^ k`, completely independent of the input length `L`.

This step adapts the length-independent regular-ROBP Fourier growth framework of
[ReingoldSteinkeVadhan2013] (*APPROX/RANDOM* 2013, LNCS 8096) and
[ChattopadhyayHatamiHosseiniLovett2019] (*Theory of Computing* 15(10), 2019); whereas
[ReingoldSteinkeVadhan2013] states the constant `(2 * w ^ 2) ^ k`, the `(w ^ 2 / 4) ^ k` bound
here is derived directly from `Regular.sliceWeight_le_half_sq` (`sliceWeight ≤ w ^ 2 / 2`,
divided by `2` per level). -/
theorem fourierL1_regularROBP_bitVal_le_quarter {L w : ℕ}
    {P : ReadOnceProgram L (Fin w) Bool} (hreg : P.IsRegular)
    (π : Equiv.Perm (Fin L)) (k : ℕ) :
    fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k ≤ ((w : ℝ) ^ 2 / 4) ^ k := by
  rw [show (fun x => bitVal ℝ (P.evalPerm π x)) = fun x => bitVal ℝ (P.eval fun i => x (π i)) from
      rfl, fourierLevelL1_comp_perm π (fun y => bitVal ℝ (P.eval y)) k]
  exact fourierLevelL1_regular_payoff_le k hreg (q := fun s => bitVal ℝ (P.accept s))
    (fun s => by cases P.accept s <;> norm_num) (fun s => by cases P.accept s <;> norm_num)

/-- **Unknown-order regular ROBP Fourier `ℓ₁` growth (`±1` sign, `2 * (w² / 4) ^ k`):**
for every regular width-`w` ROBP `P`, every coordinate permutation `π`, and every `k ≥ 1`,
`fourierLevelL1 (fun x => signVal (P.evalPerm π x)) k ≤ 2 * (w ^ 2 / 4) ^ k`. -/
theorem fourierL1_regularROBP_signVal_le {L w : ℕ}
    {P : ReadOnceProgram L (Fin w) Bool} (hreg : P.IsRegular)
    (π : Equiv.Perm (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (P.evalPerm π x)) k ≤ 2 * ((w : ℝ) ^ 2 / 4) ^ k := by
  rw [fourierLevelL1_signVal_eq_two_mul_bitVal _ hk]
  exact mul_le_mul_of_nonneg_left (fourierL1_regularROBP_bitVal_le_quarter hreg π k) zero_le_two

/-! ### Section 3: Restriction closure for permutation & width-2 ROBPs (and regular boundary) -/

/-- Transform the input alphabet of a read-once branching program `P` layerwise via
`f : Fin L → Y → X`, retaining `P.start` and `P.accept`. -/
@[expose] def ReadOnceProgram.mask {L : ℕ} {S X Y : Type*} (P : ReadOnceProgram L S X)
    (f : Fin L → Y → X) : ReadOnceProgram L S Y where
  start := P.start
  step i s y := P.step i s (f i y)
  accept := P.accept

/-- **Permutation ROBPs are closed under coordinate restrictions:**
fixing any subset of coordinates via `ρ : PartialAssignment (Fin L)` yields another permutation
ROBP of the exact same width `w` (every layer transition stays a bijection on `Fin w`). -/
theorem ReadOnceProgram.IsPermutation.mask_restrict {L w : ℕ}
    {P : ReadOnceProgram L (Fin w) Bool} (hperm : P.IsPermutation)
    (π : Equiv.Perm (Fin L)) (ρ : PartialAssignment (Fin L)) :
    (P.mask (fun i b => (ρ (π i)).getD b)).IsPermutation := fun t b => by
  dsimp only [ReadOnceProgram.mask]
  exact hperm t ((ρ (π t)).getD b)

/-- Every coordinate restriction of an unknown-order width-`w` permutation ROBP satisfies the
length-independent Fourier `ℓ₁` bound `L_{1, k} ≤ (w ^ 2 / 4) ^ k`. -/
theorem fourierL1_restrict_permROBP_le_quarter {L w : ℕ}
    {P : ReadOnceProgram L (Fin w) Bool} (hperm : P.IsPermutation)
    (π : Equiv.Perm (Fin L)) (ρ : PartialAssignment (Fin L)) (k : ℕ) :
    fourierLevelL1 ((fun x => bitVal ℝ (P.evalPerm π x)) ∘ ρ.fill) k ≤
      ((w : ℝ) ^ 2 / 4) ^ k := by
  have hfun : (fun x => bitVal ℝ (P.evalPerm π x)) ∘ ρ.fill =
      fun x => bitVal ℝ ((P.mask (fun i b => (ρ (π i)).getD b)).evalPerm π x) :=
    rfl
  rw [hfun]
  exact fourierL1_regularROBP_bitVal_le_quarter (hperm.mask_restrict π ρ).isRegular π k

/-- **General width-`≤ 2` ROBPs are closed under coordinate restrictions** and inherit the
order-invariant bound `L_{1, k} ≤ 1` (`k ≥ 1`) directly from
`ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one`. -/
theorem fourierL1_restrict_widthTwoROBP_le {L : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) (ρ : PartialAssignment (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 ((fun x => bitVal ℝ (P.evalPerm π x)) ∘ ρ.fill) k ≤ 1 := by
  have hfun : (fun x => bitVal ℝ (P.evalPerm π x)) ∘ ρ.fill =
      fun x => bitVal ℝ ((P.mask (fun i b => (ρ (π i)).getD b)).evalPerm π x) :=
    rfl
  rw [hfun]
  exact fourierLevelL1_evalPerm_bitVal_le_one hState (P.mask (fun i b => (ρ (π i)).getD b)) π hk

/-- **Honest negative boundary — regular ROBPs are NOT closed under coordinate restrictions:**
a width-2, length-1 regular ROBP whose `false`-transition collapses both states to `0` and whose
`true`-transition collapses both states to `1` is regular (total in-degree `2 + 0 = 2` at `0` and
`0 + 2 = 2` at `1`), yet fixing its sole coordinate to `false` produces in-degree `4` at `0`,
violating `ReadOnceProgram.IsRegular`. -/
theorem exists_regular_not_isRegular_mask :
    ∃ (P : ReadOnceProgram 1 (Fin 2) Bool) (ρ : PartialAssignment (Fin 1)),
      P.IsRegular ∧ ¬(P.mask (fun i b => (ρ i).getD b)).IsRegular := by
  let P : ReadOnceProgram 1 (Fin 2) Bool :=
    { start := 0, step := fun _ _ b => if b then 1 else 0, accept := fun s => decide (s = 1) }
  refine ⟨P, fun _ => some false, fun t v => by fin_cases t; fin_cases v <;> decide,
    fun hreg => by have h0 := hreg 0 0; exact absurd h0 (by decide)⟩

end Cslib.BranchingPrograms
