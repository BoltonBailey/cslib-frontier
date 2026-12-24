/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests

/-!
# Joint support under an extra probe

Condition a width-2d moment matrix by multiplying each width-d event
by the probe indicator. Every supported conditioned event then has a
signed witness from the original support. The same invariant excludes
all rejections by the original rules.

## Main definitions

* `DoubleSolves` imposes all affine laws under two pins.
* `JointAt` requires a common support at a specified probe.
* `SurvivesConditioning` allows rejections for failure of `JointAt`.

## Main results

* `survives_conditioning` transfers a stable supported set to the
  additional joint-support test at half the width.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d : ℕ}

/-- The affine moment laws with both patterns pinned, including outside
the inspected scope. Each pattern individually has width at most d. -/
@[expose] public def DoubleSolves (H : I → Finset J) (F : Set (Pattern I d))
    (a i : Pattern I d) (z : Pair I d → ℤ) :=
  ∀ (lhs : (Pair I d → ℤ) →+ ℤ) (rhs : ℤ) (U : Finset I), #U ≤ 2 * d →
    (∀ m n, (∀ j, scope j ⊆ U → m j = n j) → lhs m = lhs n) →
    (∀ x, Allowed H F a U x → matchesOn i x → lhs (table x) = rhs) → lhs z = rhs

/-- At the probe `a`, one positive matrix must support a signed solution for each supported
pattern `i` under the combined pins `a` and `i`, with every nonzero pair entry `(j, k)` supported
in both `G (j, k)` and `G (i, j)` (hence also `G (i, k)` by symmetry). -/
@[expose] public def JointAt (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) :=
  ∃ n G, Gram H F a n G ∧ ∀ i, 0 < G (i, i) →
    ∃ z, DoubleSolves H F a i z ∧
      ∀ j k, z (j, k) ≠ 0 → 0 < G (j, k) ∧ 0 < G (i, j)

/-- No finite history refutes the empty pattern, even when failure of
joint support is also allowed to reject any probe. -/
@[expose] public def SurvivesConditioning (H : I → Finset J) (d : ℕ) :=
  ∀ log : ℕ → Set (Pattern I d), log 0 = ∅ →
    (∀ t a, a ∈ log (t + 1) → a ∈ log t ∨
      Reject H (log t) a ∨ ¬ JointAt H (log t) a) →
    ∀ t, ¬ Reject H (log t) (empty I d) ∧ JointAt H (log t) (empty I d)

variable {H : I → Finset J} {F : Set (Pattern I d)} {a i : Pattern I d}

/-- Forgetting the extra test recovers the original exclusion history. -/
public theorem SurvivesConditioning.survives (h : SurvivesConditioning H d) : Survives H d :=
  fun log h₀ step t => (h log h₀ (fun n i hi => (step n i hi).imp_right Or.inl) t).1

private theorem DoubleSolves.forget {z : Pair I d → ℤ} {b : Pattern I d}
    (h : DoubleSolves H F a i z) (le : ∀ x, both (a, i) x → matchesOn b x) :
    Solves H F b 1 z := fun l =>
  let ⟨U, hu, dep, ok⟩ := l.valid
  (h _ _ U hu dep fun x hx hi => ok x ⟨le x ⟨hx.1, hi⟩, hx.2⟩).trans (one_smul _ _).symm

namespace Probe

variable {n : ℕ} {bad : Set (Pattern I (2 * d))} {g : Pair I (2 * d) → ℤ}

private def widen (a : Pattern I d) : Pattern I (2 * d) :=
  ⟨a.vars, a.small.trans (by omega), a.bits⟩

open scoped Classical in
private noncomputable def merge (a i : Pattern I d) : Pattern I (2 * d) :=
  ⟨a.vars ∪ i.vars, scope_le (a, i), fun j => if j ∈ a.vars then a.bits j else i.bits j⟩

private def Compatible (a i : Pattern I d) :=
  ∀ j ∈ a.vars, j ∈ i.vars → a.bits j = i.bits j

open scoped Classical in
omit [Fintype I] in
private theorem merge_spec {x : I → Bool} :
    Compatible a i ∧ matchesOn (merge a i) x ↔ matchesOn a x ∧ matchesOn i x := by
  simp only [Compatible, matchesOn, merge, mem_union]
  grind

open scoped Classical in
/-- Compress a large event matrix by intersecting both of its arguments with a.
Conflicts give zero rows and columns. Distinct indices may merge. -/
private noncomputable def mask (a : Pattern I d) :
    (Pair I (2 * d) → ℤ) →+ (Pair I d → ℤ) where
  toFun g u := if Compatible a u.1 ∧ Compatible a u.2 then
    g (merge a u.1, merge a u.2) else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext u; by_cases h : Compatible a u.1 ∧ Compatible a u.2 <;> simp [h]

open scoped Classical in
omit [Fintype I] in
private theorem mask_table (a : Pattern I d) (x : I → Bool) :
    mask a (table x) = if matchesOn a x then table x else 0 := by
  ext u
  simp only [mask, AddMonoidHom.coe_mk, ZeroHom.coe_mk, table, both, ite_apply, Pi.zero_apply]
  have := merge_spec (a := a) (i := u.1) (x := x)
  have := merge_spec (a := a) (i := u.2) (x := x)
  grind

open scoped Classical in
omit [Fintype I] in
private theorem mask_local {U : Finset I} {m n : Pair I (2 * d) → ℤ}
    (h : ∀ j, scope j ⊆ a.vars ∪ U → m j = n j)
    (j : Pair I d) (hj : scope j ⊆ U) : mask a m j = mask a n j := by
  refine congrArg (if Compatible a j.1 ∧ Compatible a j.2 then · else 0) (h _ ?_)
  simp only [scope, merge, subset_iff, mem_union] at hj ⊢
  grind

open scoped Classical in
/-- Push the coefficients through the merging map, summing over each fiber. -/
private theorem mask_positive (a : Pattern I d) (hg : Positive (fun i j => g (i, j))) :
    Positive (fun i j => mask a g (i, j)) := fun c => by
  let v (i : Pattern I d) := if Compatible a i then c i else 0
  let C (k : Pattern I (2 * d)) := ∑ i, if merge a i = k then v i else 0
  have move (f : Pattern I (2 * d) → ℝ) : ∑ k, C k * f k = ∑ i, v i * f (merge a i) := by
    simp only [C, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  refine (hg C).trans_eq ?_
  simp_rw [mul_assoc, ← mul_sum, move, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases hi : Compatible a i <;> by_cases hj : Compatible a j <;> simp [v, mask, hi, hj]

private theorem allowed_down {U : Finset I} {x : I → Bool} {p : Pattern I (2 * d)}
    (hf : ∀ c ∈ F, widen c ∈ bad)
    (hx : Allowed H bad p U x) (ha : matchesOn a x) {T : Finset I} (ht : T ⊆ U) :
    Allowed H F a T x :=
  ⟨ha, fun l h e => hx.2.1 l h (e.trans ht),
    fun c hc h => hx.2.2 _ (hf c hc) (h.trans ht)⟩

open scoped Classical in
omit [Fintype I] in
private theorem union_bound (a : Pattern I d) {U : Finset I} (hu : #U ≤ 2 * d) :
    #(a.vars ∪ U) ≤ 2 * (2 * d) :=
  ((card_union_le a.vars U).trans (Nat.add_le_add a.small hu)).trans (by omega)

open scoped Classical in
/-- Homogenize the law by replacing its right side by the same multiple of
the probe indicator. It then vanishes even outside the conditioned event. -/
private theorem mask_solves (hg : Solves H bad (empty I (2 * d)) n g)
    (hf : ∀ c ∈ F, widen c ∈ bad) (a : Pattern I d) (l : Law H F a) :
    l.lhs (mask a g) = g (widen a, widen a) * l.rhs := by
  obtain ⟨U, hu, dep, ok⟩ := l.valid
  let f := l.lhs.comp (mask a) -
    (AddMonoidHom.mulRight l.rhs).comp (Pi.evalAddMonoidHom _ (widen a, widen a))
  refine sub_eq_zero.mp ((hg ⟨f, 0, a.vars ∪ U, union_bound a hu,
    fun _ _ h => by simp [f, dep _ _ (mask_local h), h (widen a, widen a) (by simp [scope, widen])],
    fun x hx => by
      have he : both (widen a, widen a) x ↔ matchesOn a x := and_self_iff
      by_cases ha : matchesOn a x
      · simp [f, mask_table, ha, ok x (allowed_down hf hx ha subset_union_right), table, he]
      · simp [f, mask_table, ha, table, he]⟩).trans (smul_zero _))

open scoped Classical in
private theorem mask_double {z : Pair I (2 * d) → ℤ}
    (hi : Compatible a i) (hz : Solves H bad (merge a i) 1 z)
    (hf : ∀ c ∈ F, widen c ∈ bad) : DoubleSolves H F a i (mask a z) := fun l b U hu dep ok =>
  (hz ⟨l.comp (mask a), b, a.vars ∪ U, union_bound a hu, fun _ _ h => dep _ _ (mask_local h),
    fun x hx => by
      obtain ⟨ha, hi'⟩ := merge_spec.mp ⟨hi, hx.1⟩
      simpa only [AddMonoidHom.comp_apply, mask_table, ite_eq_left ha] using
        ok x (allowed_down hf hx ha subset_union_right) hi'⟩).trans (one_smul _ _)

open scoped Classical in
private theorem mask_gram (hg : Gram H bad (empty I (2 * d)) n g)
    (hf : ∀ c ∈ F, widen c ∈ bad) (ha : 0 < g (widen a, widen a)) :
    Gram H F a (g (widen a, widen a)).toNat (mask a g) :=
  ⟨by omega, mask_positive a hg.2.1,
    fun j => by by_cases h : Compatible a j.1 ∧ Compatible a j.2 <;> simp [mask, h, hg.2.2.1],
    fun l => by rw [mask_solves hg.2.2.2 hf a, nsmul_eq_mul, Int.toNat_of_nonneg ha.le]⟩

open scoped Classical in
private theorem at_probe
    (supp : ∀ i, 0 < g (i, i) ↔ i ∉ bad)
    (witness : ∀ i, i ∉ bad → ∃ z, Solves H bad i 1 z ∧
      ∀ j k, z (j, k) ≠ 0 → 0 < g (j, k) ∧ 0 < g (i, j))
    (hf : ∀ c ∈ F, widen c ∈ bad) (a i : Pattern I d) (hi : 0 < mask a g (i, i)) :
    ∃ z, DoubleSolves H F a i z ∧
      ∀ j k, z (j, k) ≠ 0 → 0 < mask a g (j, k) ∧ 0 < mask a g (i, j) := by
  have ⟨hc, hm⟩ : Compatible a i ∧ 0 < g (merge a i, merge a i) := by
    by_cases hc : Compatible a i <;> simp_all [mask]
  obtain ⟨z, hz, hs⟩ := witness _ ((supp _).mp hm)
  refine ⟨_, mask_double hc hz hf, fun j k hjk => ?_⟩
  have ⟨⟨hj', hk'⟩, hne⟩ : (Compatible a j ∧ Compatible a k) ∧
      z (merge a j, merge a k) ≠ 0 := by
    by_cases hjk' : Compatible a j ∧ Compatible a k <;> simp_all [mask]
  have ⟨h1, h2⟩ := hs _ _ hne
  exact ⟨by simpa [mask, hj', hk'] using h1, by simpa [mask, hc, hj'] using h2⟩

private theorem passed (pass : ¬ Reject H bad (widen a))
    (hf : ∀ c ∈ F, widen c ∈ bad) (cert : JointAt H F a) :
    ¬ Reject H F a := by
  obtain ⟨m, M, hM, hs⟩ := cert
  rintro (⟨K, ps, inputs, refute⟩ | hp | hz)
  · exact pass (.pc K ps (fun p hp =>
      let ⟨U, hu, dep, ok⟩ := inputs p hp
      ⟨U, by omega, dep, fun x hx => ok x (allowed_down hf hx hx.1 Subset.rfl)⟩)
      (refute.mono (fun _ h => h) (by omega)))
  · exact hp ⟨m, M, hM⟩
  · obtain ⟨z, hz', _⟩ := hs (empty I d)
      ((hM.2.2.2.forget (Set.empty_subset _)).normalize.symm ▸ Nat.cast_pos.mpr hM.1)
    exact hz ⟨z, hz'.forget fun _ h => h.1⟩

end Probe

open Probe

/-- Stable exclusion sharing with a common support at width 2d suffices for
exclusion sharing with a fresh joint-support test at every width-d probe. -/
public theorem survives_conditioning {bad : Set (Pattern I (2 * d))} {n : ℕ}
    {g : Pair I (2 * d) → ℤ} (hg : Gram H bad (empty I (2 * d)) n g)
    (witness : ∀ i, i ∉ bad → ∃ z, Solves H bad i 1 z ∧
      ∀ j k, z (j, k) ≠ 0 → 0 < g (j, k) ∧ 0 < g (i, j))
    (pass : ∀ a, a ∉ bad → ¬ Reject H bad a) :
    SurvivesConditioning H d ∧ Joint H d := by
  have supp (i) : 0 < g (i, i) ↔ i ∉ bad :=
    ⟨fun h hi => h.ne' (hg.2.2.2.zero hi), fun hi =>
      let ⟨_, hz, hs⟩ := witness i hi
      (hs i i (by simp [hz.normalize])).1⟩
  have he : widen (empty I d) ∉ bad :=
    (supp _).mp (hg.2.2.2.normalize.symm ▸ Nat.cast_pos.mpr hg.1)
  have step (E) (hE : ∀ c ∈ E, widen c ∈ bad) (b) (hb : widen b ∉ bad) :
      ¬ Reject H E b ∧ JointAt H E b :=
    let cert : JointAt H E b :=
      ⟨_, _, mask_gram hg hE ((supp _).mpr hb), at_probe supp witness hE b⟩
    ⟨passed (pass _ hb) hE cert, cert⟩
  refine ⟨fun log h₀ learn t => step _ ?_ _ he, ?_⟩
  · induction t with
    | zero => simp [h₀]
    | succ k ih => exact fun c hc => by_contra fun hn =>
      let ⟨h₁, h₂⟩ := step _ ih c hn
      (learn k c hc).elim (fun h => hn (ih c h)) fun h => h.elim h₁ (· h₂)
  · have pos (i : Pattern I d) : 0 < mask (empty I d) g (i, i) ↔ i ∉ {c | widen c ∈ bad} := by
      classical
      simpa [mask, Compatible, merge, widen, empty] using supp (widen i)
    exact ⟨{c | widen c ∈ bad}, _, _, mask_gram hg (fun _ h => h) ((supp _).mpr he), pos,
      fun i hi => let ⟨z, hz, hs⟩ := at_probe supp witness (fun _ h => h) _ _ ((pos i).mpr hi)
        ⟨z, hz.forget (fun _ h => h.2), hs⟩⟩

section SupportWitnesses

open scoped Classical in
/-- Positive witness: `G = table x` and `z = table x` satisfy `Gram`, `DoubleSolves`, and the
strengthened full-pair support condition of `JointAt`. -/
example :
    let H : Fin 3 → Finset Empty := fun _ => ∅
    let e := empty (Fin 3) 1
    let x : Fin 3 → Bool := fun _ => false
    let G : Pair (Fin 3) 1 → ℤ := table x
    Gram H ∅ e 1 G ∧ DoubleSolves H ∅ e e G ∧
      ∀ j k, G (j, k) ≠ 0 → 0 < G (j, k) ∧ 0 < G (e, j) := by
  intro H e x G
  have hpos : Positive (fun i j => G (i, j)) := fun c => by
    have hsum : ∑ i, ∑ j, c i * c j * (G (i, j) : ℝ) =
        (∑ i, if matchesOn i x then c i else 0) ^ 2 := by
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hi : matchesOn i x <;> by_cases hj : matchesOn j x <;>
        simp [G, table, both, hi, hj]
    rw [hsum]
    exact sq_nonneg _
  have hall : ∀ U : Finset (Fin 3), Allowed H ∅ e U x := fun U =>
    ⟨by simp [matchesOn, e, empty], fun l => l.elim, by simp⟩
  have hds : DoubleSolves H ∅ e e G := fun lhs rhs U _ _ ok =>
    ok x (hall U) (by simp [matchesOn, e, empty])
  refine ⟨⟨Nat.one_pos, hpos, fun u => by by_cases h : both u x <;> simp [G, table, h],
    fun l => by obtain ⟨U, _, _, ok⟩ := l.valid; simpa using ok x (hall U)⟩, hds, fun j k hjk => ?_⟩
  have ⟨hj, hk⟩ : matchesOn j x ∧ matchesOn k x := by
    by_contra h
    exact hjk (by simp [G, table, both, h])
  have he : matchesOn e x := fun _ hi => by simp [e, empty] at hi
  exact ⟨by simp [G, table, both, hj, hk], by simp [G, table, both, he, hj]⟩

open scoped Classical in
/-- Negative witness: on `Fin 3` with `H = fun _ => ∅`, a signed cancellation `z` passes
`DoubleSolves` and the diagonal-only check `∀ p, z (p, p) ≠ 0 → 0 < G (e, p)`, but is rejected
by the strengthened full-pair support condition of `JointAt`. -/
example :
    let H : Fin 3 → Finset Empty := fun _ => ∅
    let e := empty (Fin 3) 1
    let x0 : Fin 3 → Bool := fun _ => false
    let x1 : Fin 3 → Bool := fun i => i == 2
    let y0 : Fin 3 → Bool := fun i => i == 1
    let y1 : Fin 3 → Bool := fun i => i != 0
    let G : Pair (Fin 3) 1 → ℤ := table x0 + table x1
    let z : Pair (Fin 3) 1 → ℤ := table x0 + table y0 - table y1
    DoubleSolves H ∅ e e z ∧
      (∀ p : Pattern (Fin 3) 1, z (p, p) ≠ 0 → 0 < G (e, p)) ∧
      ¬ ∀ j k : Pattern (Fin 3) 1, z (j, k) ≠ 0 → 0 < G (j, k) ∧ 0 < G (e, j) := by
  intro H e x0 x1 y0 y1 G z
  have hall (x : Fin 3 → Bool) (U : Finset (Fin 3)) : Allowed H ∅ e U x :=
    ⟨by simp [matchesOn, e, empty], fun l => l.elim, by simp⟩
  have hds : DoubleSolves H ∅ e e z := fun lhs rhs U _ _ ok => by
    have h0 := ok x0 (hall x0 U) (by simp [matchesOn, e, empty])
    have h1 := ok y0 (hall y0 U) (by simp [matchesOn, e, empty])
    have h2 := ok y1 (hall y1 U) (by simp [matchesOn, e, empty])
    simp only [z, map_sub, map_add, h0, h1, h2]
    omega
  refine ⟨hds, fun p hp => ?_, fun hfull => ?_⟩
  · have hm : matchesOn p x0 ∨ matchesOn p x1 := by
      by_cases h0 : matchesOn p x0
      · exact Or.inl h0
      · by_cases h1 : matchesOn p x1
        · exact Or.inr h1
        · exfalso
          apply hp
          rcases Finset.card_le_one_iff_subset_singleton.1 p.small with ⟨v, hv⟩
          have hne_emp : p.vars.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            exact h0 (fun i hi => by simp [hemp] at hi)
          obtain ⟨u, hu⟩ := hne_emp
          obtain rfl : u = v := Finset.mem_singleton.1 (hv hu)
          have hvar : p.vars = {u} := Finset.Subset.antisymm hv (Finset.singleton_subset_iff.2 hu)
          change table x0 (p, p) + table y0 (p, p) - table y1 (p, p) = 0
          cases hb : p.bits u <;> fin_cases u <;>
            simp_all [table, both, matchesOn, x0, x1, y0, y1]
    have he (x : Fin 3 → Bool) : matchesOn e x := fun _ hi => by simp [e, empty] at hi
    rcases hm with h0 | h1
    · have hnn : (0 : ℤ) ≤ table x1 (e, p) := by by_cases h : both (e, p) x1 <;> simp [table, h]
      have hval : table x0 (e, p) = 1 := by simp [table, both, he x0, h0]
      change 0 < table x0 (e, p) + table x1 (e, p)
      omega
    · have hnn : (0 : ℤ) ≤ table x0 (e, p) := by by_cases h : both (e, p) x0 <;> simp [table, h]
      have hval : table x1 (e, p) = 1 := by simp [table, both, he x1, h1]
      change 0 < table x0 (e, p) + table x1 (e, p)
      omega
  · let j : Pattern (Fin 3) 1 := ⟨{1}, by simp, fun _ => true⟩
    let k : Pattern (Fin 3) 1 := ⟨{2}, by simp, fun _ => false⟩
    have hzjk : z (j, k) = 1 := by
      change table x0 (j, k) + table y0 (j, k) - table y1 (j, k) = 1
      have : ¬ both (j, k) x0 ∧ both (j, k) y0 ∧ ¬ both (j, k) y1 := by
        simp only [both, matchesOn, j, k, Finset.mem_singleton, forall_eq, x0, y0, y1]
        decide
      simp [table, this.1, this.2.1, this.2.2]
    have hGjk : G (j, k) = 0 := by
      change table x0 (j, k) + table x1 (j, k) = 0
      have : ¬ both (j, k) x0 ∧ ¬ both (j, k) x1 := by
        simp only [both, matchesOn, j, k, Finset.mem_singleton, forall_eq, x0, x1]
        decide
      simp [table, this.1, this.2]
    have hlt := (hfull j k (by omega)).1
    omega

end SupportWitnesses

end Cslib.Logic.PL.CoupledFlow
