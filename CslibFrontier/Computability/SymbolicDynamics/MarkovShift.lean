/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Entropy

import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Step Markov Shifts, Higher-Block Recoding, and Strict Entropy Necessity

Develops one-step shifts of finite type (`markovShift T`), higher-block recoding of an arbitrary
shift of finite type into a conjugate essential one-step Markov shift, and an elementary
combinatorial proof (requiring no Perron–Frobenius spectral theory) that every proper subshift
of a mixing shift of finite type has strictly smaller topological entropy.

## Main definitions

* `Cslib.SymbolicDynamics.markovShift`: the one-step SFT `{x : ℤ → V | ∀ i, T (x i) (x (i + 1))}`.
* `Cslib.SymbolicDynamics.IsWalk`, `Cslib.SymbolicDynamics.IsClosedWalk`: legal finite walks and
  closed walks in a transition relation `T`.
* `Cslib.SymbolicDynamics.IsEssential`: every vertex occurs in `markovShift T`.

## Main results

* `Cslib.SymbolicDynamics.ShiftEquiv.isMixing_iff`: topological mixing is a conjugacy invariant.
* `Cslib.SymbolicDynamics.Subshift.exists_equiv_essential_markovShift`: every SFT over a finite
  alphabet is conjugate to an essential one-step Markov shift over a finite vertex set.
* `Cslib.SymbolicDynamics.exists_uniform_mixing`: every essential mixing Markov shift over a
  finite alphabet has a uniform mixing gap `N ≥ 1`.
* `Cslib.SymbolicDynamics.Subshift.topEntropy_lt_of_ssubset_of_isMixing_isSFT`: any proper
  subshift of a mixing SFT has strictly smaller topological entropy.
* `Cslib.SymbolicDynamics.Subshift.properlyEmbeds_imp_of_isMixing_isSFT`: necessity direction of
  Krieger's embedding theorem ([Krieger 1982, Theorem 3][Krieger1982]).

## References

* [W. Krieger, *On the subsystems of topological Markov chains*][Krieger1982]
* [D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*][LindMarcus1995]
-/

public section

namespace Cslib.SymbolicDynamics

section MarkovShift

variable {V : Type*}

/-- A finite list `w : List V` is a legal walk in the transition relation `T` if every adjacent
pair satisfies `T`. -/
@[expose] def IsWalk (T : V → V → Prop) (w : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < w.length), T w[i] w[i + 1]

/-- A nonempty walk `w` is a closed walk if there is also a transition from its last vertex back
to its first vertex. -/
@[expose] def IsClosedWalk (T : V → V → Prop) (w : List V) : Prop :=
  ∃ hw : 0 < w.length, IsWalk T w ∧ T (w[w.length - 1]'(by omega)) (w[0]'hw)

theorem isWalk_nil (T : V → V → Prop) : IsWalk T [] := fun _ hi => by simp at hi

theorem isWalk_singleton (T : V → V → Prop) (v : V) : IsWalk T [v] := fun _ hi => by simp at hi

theorem isWalk_append_iff {T : V → V → Prop} {u v : List V} :
    IsWalk T (u ++ v) ↔
      IsWalk T u ∧ IsWalk T v ∧
        ∀ (hu : 0 < u.length) (hv : 0 < v.length),
          T (u[u.length - 1]'(by omega)) (v[0]'hv) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun hu hv => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at this
    · have := h (u.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at this
      have hidx : u.length + i + 1 - u.length = i + 1 := by omega
      simpa [Nat.add_sub_cancel_left, hidx] using this
    · have := h (u.length - 1) (by simp; omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at this
      have h0 : u.length - 1 + 1 - u.length = 0 := by omega
      simpa [h0] using this
  · rintro ⟨hu, hv, hmid⟩ i hi
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < u.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hu i h1
    · by_cases h2 : i < u.length
      · have heq : i = u.length - 1 := by omega
        subst heq
        have hupos : 0 < u.length := by omega
        have hvpos : 0 < v.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : u.length - 1 + 1 - u.length = 0 := by omega
        simpa [h0] using hmid hupos hvpos
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i + 1 - u.length = (i - u.length) + 1 := by omega
        simpa [hidx] using hv (i - u.length) (by omega)

theorem isWalk_of_infix {T : V → V → Prop} {u w : List V} (hinf : u <:+: w) (hw : IsWalk T w) :
    IsWalk T u := by
  rcases hinf with ⟨p, s, rfl⟩
  exact (isWalk_append_iff.mp (isWalk_append_iff.mp hw).left).right.left

theorem isWalk_append_bridge_append {T : V → V → Prop} {u b v : List V}
    (hu : IsWalk T u) (hv : IsWalk T v) (hupos : 0 < u.length) (hvpos : 0 < v.length)
    (hb : IsWalk T ([u[u.length - 1]'(by omega)] ++ b ++ [v[0]'hvpos])) :
    IsWalk T (u ++ b ++ v) := by
  have h1 : IsWalk T (u ++ b) := by
    rw [isWalk_append_iff]
    refine ⟨hu, isWalk_of_infix ⟨[u[u.length - 1]'(by omega)], [v[0]'hvpos], rfl⟩ hb,
      fun _ hbpos => ?_⟩
    have hstep := (isWalk_append_iff.mp (isWalk_append_iff.mp hb).left).right.right
      (by simp) hbpos
    simpa using hstep
  rw [isWalk_append_iff]
  refine ⟨h1, hv, fun _ _ => ?_⟩
  by_cases hbe : b.length = 0
  · have hbnil : b = [] := List.eq_nil_of_length_eq_zero hbe
    have hstep := (isWalk_append_iff.mp hb).right.right (by simp [hbnil]) (by simp)
    simpa [hbnil] using hstep
  · have hstep := (isWalk_append_iff.mp hb).right.right (by simp) (by simp)
    have hlast1 : (u ++ b)[(u ++ b).length - 1]'(by simp; omega) = b[b.length - 1]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    have hlast2 : ([u[u.length - 1]'(by omega)] ++ b)[
        ([u[u.length - 1]'(by omega)] ++ b).length - 1]'(by simp) =
        b[b.length - 1]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega)]
      congr 1
    rw [hlast1, ← hlast2]
    exact hstep

theorem isClosedWalk_append_bridge_closed {T : V → V → Prop} {u b : List V}
    (hu : IsWalk T u) (hupos : 0 < u.length)
    (hb : IsWalk T ([u[u.length - 1]'(by omega)] ++ b ++ [u[0]'hupos])) :
    IsClosedWalk T (u ++ b) := by
  have hw := isWalk_append_bridge_append hu (isWalk_singleton T (u[0]'hupos)) hupos (by simp)
    (by simpa using hb)
  rcases isWalk_append_iff.mp hw with ⟨hwalk, _, hclose⟩
  refine ⟨by simp; omega, hwalk, ?_⟩
  simpa [List.getElem_append_left hupos] using hclose (by simp; omega) (by simp)

/-- The one-step Markov shift (vertex shift) associated with a transition relation `T`. -/
def markovShift (T : V → V → Prop) : Subshift V where
  carrier := {x : ℤ → V | ∀ i : ℤ, T (x i) (x (i + 1))}
  shift_mem_iff' x := by
    constructor <;> intro hx i
    · simpa [shift] using hx (i - 1)
    · simpa [shift, add_assoc] using hx (i + 1)
  closed_of_blocks' x hx i := by
    rcases hx i 2 with ⟨y, hy, hyx⟩
    have h0 := (block_eq_iff y x i i 2).mp hyx 0 (by omega)
    have h1 := (block_eq_iff y x i i 2).mp hyx 1 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [← h0, ← h1]
    exact hy i

@[simp] theorem mem_markovShift {T : V → V → Prop} {x : ℤ → V} :
    x ∈ markovShift T ↔ ∀ i : ℤ, T (x i) (x (i + 1)) := Iff.rfl

theorem markovShift_isSFT [Finite V] (T : V → V → Prop) : (markovShift T).IsSFT := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let F : Finset (List V) :=
    ((Finset.univ : Finset (V × V)).filter fun p => ¬ T p.fst p.snd).image fun p => [p.fst, p.snd]
  refine ⟨F, ?_⟩
  ext x
  simp only [mem_markovShift, Subshift.mem_ofForbidden, Finset.mem_coe, F, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro hx w ⟨p, hp, rfl⟩ ⟨i, hi⟩
    have hx0 : x i = p.fst := by
      have := congrArg (fun l => l[0]?) hi
      simpa using this
    have hx1 : x (i + 1) = p.snd := by
      have := congrArg (fun l => l[1]?) hi
      simpa using this
    exact hp (hx0 ▸ hx1 ▸ hx i)
  · intro hx i
    by_contra hnot
    refine hx [x i, x (i + 1)] ⟨(x i, x (i + 1)), hnot, rfl⟩ ⟨i, ?_⟩
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      have hk : k < 2 := by simpa using hk₁
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp

theorem periodicSeq_mem_markovShift {T : V → V → Prop} {w : List V} (hw : IsClosedWalk T w) :
    periodicSeq w hw.choose ∈ markovShift T := by
  rcases hw with ⟨hpos, hwalk, hclose⟩
  intro i
  have hlen : (0 : ℤ) < w.length := Int.natCast_pos.mpr hpos
  let r : ℤ := i % (w.length : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg i (ne_of_gt hlen)
  have hrlt : r < w.length := Int.emod_lt_of_pos i hlen
  have hi : periodicSeq w hpos i = w[r.toNat]'(by omega) := rfl
  rw [hi]
  by_cases hlast : r.toNat + 1 < w.length
  · have hmod : (i + 1) % (w.length : ℤ) = r + 1 := by
      have hdiv := Int.mul_ediv_add_emod i (w.length : ℤ)
      have h1 : i + 1 = (w.length : ℤ) * (i / (w.length : ℤ)) + (r + 1) := by dsimp [r]; linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hi1 : periodicSeq w hpos (i + 1) = w[r.toNat + 1]'hlast := by
      simp only [periodicSeq, hmod]
      congr 1; omega
    rw [hi1]
    exact hwalk r.toNat hlast
  · have hreq : r.toNat = w.length - 1 := by omega
    have hrval : r = (w.length : ℤ) - 1 := by omega
    have hmod : (i + 1) % (w.length : ℤ) = 0 := by
      have hdiv := Int.mul_ediv_add_emod i (w.length : ℤ)
      have h1 : i + 1 = (w.length : ℤ) * (i / (w.length : ℤ) + 1) := by linarith
      rw [h1, Int.mul_emod_right]
    have hi1 : periodicSeq w hpos (i + 1) = w[0]'hpos := by
      simp only [periodicSeq, hmod]
      rfl
    rw [hi1]
    simpa [hreq] using hclose

/-- A transition relation `T` is essential if every vertex occurs in some bi-infinite sequence of
`markovShift T`. -/
@[expose] def IsEssential (T : V → V → Prop) : Prop :=
  ∀ v : V, ∃ x ∈ markovShift T, x 0 = v

theorem mem_language_markovShift_of_isWalk {T : V → V → Prop} (hEss : IsEssential T)
    {w : List V} (hpos : 0 < w.length) (hw : IsWalk T w) :
    w ∈ (markovShift T).language := by
  rcases hEss (w[0]'hpos) with ⟨xL, hxL, hxL0⟩
  rcases hEss (w[w.length - 1]'(by omega)) with ⟨xR, hxR, hxR0⟩
  let y : ℤ → V := fun i =>
    if h1 : i < 0 then xL i
    else if h2 : i < w.length then w[i.toNat]'(by omega)
    else xR (i - (w.length - 1 : ℕ))
  have hy : y ∈ markovShift T := by
    intro i
    dsimp only [y]
    split_ifs <;> try omega
    · exact hxL i
    · have hi : i = -1 := by omega
      subst hi
      simpa [hxL0] using hxL (-1)
    · have hidx : (i + 1).toNat = i.toNat + 1 := by omega
      simpa [hidx] using hw i.toNat (by omega)
    · have hidx1 : i.toNat = w.length - 1 := by omega
      have hidx2 : i + 1 - ((w.length - 1 : ℕ) : ℤ) = 1 := by omega
      have hlast : w[i.toNat]'(by omega) = xR 0 := by simpa [hidx1] using hxR0.symm
      rw [hlast, hidx2]
      exact hxR 0
    · have hidx : i + 1 - ((w.length - 1 : ℕ) : ℤ) = (i - ((w.length - 1 : ℕ) : ℤ)) + 1 := by
        omega
      rw [hidx]
      exact hxR _
  refine (markovShift T).mem_language_iff.mpr ⟨y, hy, ?_⟩
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    have hk : k < w.length := by simpa using hk₁
    simp only [getElem_block, zero_add, y, show ¬ ((k : ℤ) < 0) by omega,
      show (k : ℤ) < w.length by omega, ↓reduceDIte]
    congr 1

theorem isWalk_of_mem_language_markovShift {T : V → V → Prop} {w : List V}
    (hw : w ∈ (markovShift T).language) : IsWalk T w := by
  rcases (markovShift T).mem_language_iff.mp hw with ⟨x, hx, hx0⟩
  intro i hi
  have h1 : w[i] = x i := by
    have := congrArg (fun l => l[i]?) hx0
    simpa [Nat.lt_of_succ_lt hi] using this.symm
  have h2 : w[i + 1] = x (i + 1) := by
    have := congrArg (fun l => l[i + 1]?) hx0
    simpa [hi] using this.symm
  rw [h1, h2]
  exact hx i

/-- Every essential mixing Markov shift over a finite vertex set has a uniform mixing gap `N ≥ 1`:
for all `u, v : V` and `k ≥ N`, there is a length-`k` bridge `w` such that `[u] ++ w ++ [v]` is
a legal walk. -/
theorem exists_uniform_mixing [Finite V] {T : V → V → Prop}
    (hEss : IsEssential T) (hMix : (markovShift T).IsMixing) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ u v : V, ∀ k ≥ N, ∃ w : List V, w.length = k ∧ IsWalk T ([u] ++ w ++ [v]) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hpair : ∀ p : V × V, ∃ N : ℕ, ∀ k ≥ N,
      ∃ w : List V, w.length = k ∧ IsWalk T ([p.fst] ++ w ++ [p.snd]) := by
    intro ⟨u, v⟩
    have hu : [u] ∈ (markovShift T).language :=
      mem_language_markovShift_of_isWalk hEss (by simp) (isWalk_singleton T u)
    have hv : [v] ∈ (markovShift T).language :=
      mem_language_markovShift_of_isWalk hEss (by simp) (isWalk_singleton T v)
    rcases hMix [u] hu [v] hv with ⟨N, hN⟩
    exact ⟨N, fun k hk => by
      rcases hN k hk with ⟨w, hwlen, hmem⟩
      exact ⟨w, hwlen, isWalk_of_mem_language_markovShift hmem⟩⟩
  choose Npair hNpair using hpair
  let N : ℕ := 1 + Finset.univ.sup Npair
  refine ⟨N, by omega, fun u v k hk => ?_⟩
  have hle : Npair (u, v) ≤ k :=
    le_trans (Finset.le_sup (f := Npair) (Finset.mem_univ (u, v))) (by omega)
  exact hNpair (u, v) k hle

end MarkovShift

section HigherBlock

variable {A B : Type*}

private theorem ShiftEquiv.isMixing_of_equiv {C D : Type*} {U : Subshift C} {W : Subshift D}
    (e : ShiftEquiv U W) (hU : U.IsMixing) : W.IsMixing := by
  intro u hu v hv
  rcases e.toFun.isSlidingBlockCode with ⟨m, a, hto⟩
  rcases W.mem_language_iff.mp hu with ⟨y₁, hy₁, hy₁0⟩
  rcases W.mem_language_iff.mp hv with ⟨y₂, hy₂, hy₂0⟩
  let x₁ : U := e.invFun ⟨y₁, hy₁⟩
  let x₂ : U := e.invFun ⟨y₂, hy₂⟩
  let u' : List C := block x₁.val (-(m : ℤ)) (u.length + m + a)
  let v' : List C := block x₂.val (-(m : ℤ)) (v.length + m + a)
  have hu' : u' ∈ U.language := U.block_mem_language x₁.property _ _
  have hv' : v' ∈ U.language := U.block_mem_language x₂.property _ _
  rcases hU u' hu' v' hv' with ⟨N, hN⟩
  refine ⟨N + m + a, fun k hk => ?_⟩
  rcases hN (k - m - a) (by omega) with ⟨w', hw'len, hmem'⟩
  rcases U.mem_language_iff.mp hmem' with ⟨z, hz, hz0⟩
  let z' : U := U.shiftBySub (m : ℤ) ⟨z, hz⟩
  let y : W := e.toFun z'
  refine ⟨block y.val u.length k, length_block _ _ _, ?_⟩
  have hy_u : block y.val 0 u.length = u := by
    rw [← hy₁0, length_block, block_eq_iff]
    intro i hi
    have hy1eq : (e.toFun x₁).val = y₁ := congrArg Subtype.val (e.right_inv ⟨y₁, hy₁⟩)
    rw [← hy1eq, zero_add]
    apply hto z' x₁ (i : ℤ) (i : ℤ)
    rw [block_eq_iff]
    intro r hr
    have hidx1 : (i : ℤ) - m + r + m = (i + r : ℕ) := by omega
    have h1 : z'.val ((i : ℤ) - m + r) = z (i + r : ℕ) := by
      dsimp only [z', Subshift.shiftBySub]; simp [hidx1]
    have h2 : z (i + r : ℕ) = (u' ++ w' ++ v')[i + r]'(by simp [u', hw'len]; omega) := by
      have hlt : i + r < (u' ++ w' ++ v').length := by simp [u', hw'len]; omega
      have hget := congrArg (fun l => l[i + r]?) hz0
      rw [List.getElem?_eq_getElem (by rw [length_block]; exact hlt),
        List.getElem?_eq_getElem hlt, getElem_block, zero_add] at hget
      exact Option.some.inj hget
    have h3 : (u' ++ w' ++ v')[i + r]'(by simp [u', hw'len]; omega) =
        x₁.val ((i : ℤ) - m + r) := by
      rw [List.getElem_append_left (by simp [u', hw'len]; omega),
        List.getElem_append_left (by simp [u']; omega)]
      simp only [u', getElem_block]
      exact congrArg x₁.val (by push_cast; ring)
    rw [h1, h2, h3]
  have hy_v : block y.val (u.length + k : ℕ) v.length = v := by
    rw [← hy₂0, length_block, block_eq_iff]
    intro i hi
    have hy2eq : (e.toFun x₂).val = y₂ := congrArg Subtype.val (e.right_inv ⟨y₂, hy₂⟩)
    rw [← hy2eq, zero_add]
    apply hto z' x₂ ((u.length + k : ℕ) + i : ℤ) (i : ℤ)
    rw [block_eq_iff]
    intro r hr
    let pos : ℕ := (u' ++ w').length + (i + r)
    have hpos_eq : ((u.length + k : ℕ) : ℤ) + i - m + r + m = (pos : ℤ) := by
      dsimp only [pos, u']; simp [hw'len]; omega
    have h1 : z'.val (((u.length + k : ℕ) : ℤ) + i - m + r) = z (pos : ℤ) := by
      dsimp only [z', Subshift.shiftBySub]
      rw [shiftBy_apply, hpos_eq]
    have h2 : z (pos : ℤ) = (u' ++ w' ++ v')[pos]'(by simp [pos, v']; omega) := by
      have hpos_lt : pos < (u' ++ w' ++ v').length := by simp [pos, v']; omega
      have hget := congrArg (fun l => l[pos]?) hz0
      rw [List.getElem?_eq_getElem (by rw [length_block]; exact hpos_lt),
        List.getElem?_eq_getElem hpos_lt, getElem_block, zero_add] at hget
      exact Option.some.inj hget
    have h3 : (u' ++ w' ++ v')[pos]'(by simp [pos, v']; omega) = x₂.val ((i : ℤ) - m + r) := by
      have hget1 : (u' ++ w' ++ v')[pos]'(by simp [pos, v']; omega) =
          ((u' ++ w') ++ v')[pos]'(by simp [pos, v']; omega) := by simp [List.append_assoc]
      rw [hget1, List.getElem_append_right (by dsimp [pos]; omega)]
      have hsub : pos - (u' ++ w').length = i + r := by dsimp [pos]; omega
      have hget2 : v'[pos - (u' ++ w').length]'(by simp [pos, v']; omega) =
          v'[i + r]'(by simp [v']; omega) := by congr 1
      rw [hget2]
      simp only [v', getElem_block]
      exact congrArg x₂.val (by push_cast; ring)
    rw [h1, h2, h3]
  have hcat : u ++ block y.val u.length k ++ v = block y.val 0 (u.length + k + v.length) := by
    rw [block_add, block_add, zero_add, zero_add, hy_u, hy_v]
  rw [hcat]
  exact W.block_mem_language y.property 0 _

/-- Topological mixing is preserved under topological conjugacy. -/
theorem ShiftEquiv.isMixing_iff {X : Subshift A} {Y : Subshift B} (e : ShiftEquiv X Y) :
    X.IsMixing ↔ Y.IsMixing :=
  ⟨e.isMixing_of_equiv, e.symm.isMixing_of_equiv⟩

private theorem higherBlock_coord {B : Type*} {Y : Subshift B} {M : ℕ} (hM1 : 1 ≤ M)
    {z : ℤ → {w : List B // w ∈ Y.blocks M}}
    (hz : ∀ i : ℤ, (z i).val.drop 1 = (z (i + 1)).val.take (M - 1)) :
    ∀ (i : ℤ) (k : ℕ) (hk : k < M),
      (z (i + k)).val[0]'(by rw [(z _).property.right]; omega) =
        (z i).val[k]'(by rw [(z i).property.right]; exact hk) := by
  intro i k
  induction k generalizing i with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hstep := hz i
    have h1 : i + ((k + 1 : ℕ) : ℤ) = (i + 1) + k := by omega
    have h2 := ih (i + 1) (by omega)
    have h3 : (z (i + 1)).val[k]'(by rw [(z _).property.right]; omega) =
        (z i).val[k + 1]'(by rw [(z i).property.right]; exact hk) := by
      have hdrop := congrArg (fun l => l[k]?) hstep
      simp only [List.getElem?_drop, List.getElem?_take,
        show k < M - 1 by omega, ↓reduceIte] at hdrop
      have hlen1 : k + 1 < (z i).val.length := by
        rw [(z i).property.right]
        exact hk
      have hlen2 : k < (z (i + 1)).val.length := by
        rw [(z _).property.right]
        omega
      rw [Nat.add_comm 1 k, List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hdrop
      exact Option.some.inj hdrop.symm
    have hcast : (z (i + ((k + 1 : ℕ) : ℤ))).val[0]'(by rw [(z _).property.right]; omega) =
        (z ((i + 1) + k)).val[0]'(by rw [(z _).property.right]; omega) := by
      congr 1
      rw [h1]
    exact hcast.trans (h2.trans h3)

/-- Higher-block recoding: every shift of finite type over a finite alphabet is conjugate to an
essential one-step Markov shift over a finite vertex set. -/
theorem Subshift.exists_equiv_essential_markovShift.{u} {B : Type u} [Finite B] {Y : Subshift B}
    (hSFT : Y.IsSFT) :
    ∃ (V : Type u) (_ : Finite V) (T : V → V → Prop),
      IsEssential T ∧ Nonempty (ShiftEquiv Y (markovShift T)) := by
  by_cases hY : (Y : Set (ℤ → B)).Nonempty
  · rcases hSFT with ⟨F, hYF⟩
    let M : ℕ := max 1 (F.sup List.length)
    have hM1 : 1 ≤ M := le_max_left _ _
    let V : Type u := {w : List B // w ∈ Y.blocks M}
    have hVfin : Finite V := (Y.blocks_finite M).to_subtype
    let T : V → V → Prop := fun u v => u.val.drop 1 = v.val.take (M - 1)
    let toFun : ShiftHom Y (markovShift T) :=
      { toFun := fun y =>
          ⟨fun i => ⟨block y.val i M, Y.block_mem_language y.property i M, length_block _ _ _⟩,
            fun i => by
              simp only [T, block_drop, block_take]
              have hmin : min (M - 1) M = M - 1 := by omega
              rw [hmin]
              rfl⟩
        isSlidingBlockCode' := ⟨0, M - 1, fun x y i j hblk => by
          apply Subtype.ext
          have hlen : 0 + (M - 1) + 1 = M := by omega
          simp only [Nat.cast_zero, sub_zero, hlen] at hblk
          exact hblk⟩ }
    let invFun : ShiftHom (markovShift T) Y :=
      ShiftHom.ofOneBlock (fun v : V => v.val[0]'(by rw [v.property.right]; omega)) fun z hz => by
        suffices h : (fun i => (z i).val[0]'(by rw [(z i).property.right]; omega)) ∈
            ofForbidden (F : Set (List B)) from hYF.symm ▸ h
        rw [Subshift.mem_ofForbidden]
        intro w hw ⟨i, hi⟩
        have hwM : w.length ≤ M :=
          le_trans (Finset.le_sup (f := List.length) hw) (le_max_right _ _)
        have hprefix : w <:+: (z i).val := by
          refine ⟨[], (z i).val.drop w.length, ?_⟩
          rw [List.nil_append]
          have htake : (z i).val.take w.length = w := by
            rw [← hi]
            apply List.ext_getElem
            · simp [(z i).property.right, hwM]
            · intro k hk₁ _
              have hk : k < w.length := by simpa [(z i).property.right, hwM] using hk₁
              simp only [List.getElem_take, getElem_block]
              exact (higherBlock_coord hM1 hz i k (by omega)).symm
          calc w ++ (z i).val.drop w.length
              = (z i).val.take w.length ++ (z i).val.drop w.length := by rw [htake]
            _ = (z i).val := List.take_append_drop _ _
        have hwlang : w ∈ Y.language := Y.mem_language_of_infix hprefix (z i).property.left
        rcases hwlang with ⟨y, hy, hocc⟩
        rw [hYF, Subshift.mem_ofForbidden] at hy
        exact hy w hw hocc
    have hEss : IsEssential T := by
      intro u
      rcases Y.mem_language_iff.mp u.property.left with ⟨y, hy, hy0⟩
      refine ⟨(toFun ⟨y, hy⟩).val, (toFun ⟨y, hy⟩).property, Subtype.ext ?_⟩
      change block y 0 M = u.val
      rwa [u.property.right] at hy0
    refine ⟨V, hVfin, T, hEss, ⟨⟨toFun, invFun, ?_, ?_⟩⟩⟩
    · intro y
      apply Subtype.ext
      rw [ShiftHom.ofOneBlock_apply]
      funext i
      change (block y.val i M)[0]'(by simp; omega) = y.val i
      simp
    · intro z
      apply Subtype.ext
      funext i
      apply Subtype.ext
      change block (invFun z).val i M = (z.val i).val
      rw [ShiftHom.ofOneBlock_apply]
      let fz : ℤ → B := fun j => (z.val j).val[0]'(by rw [(z.val j).property.right]; omega)
      apply List.ext_getElem
      · change (block fz i M).length = (z.val i).val.length
        rw [length_block, (z.val i).property.right]
      · intro k hk₁ _
        have hk : k < M := by simpa using hk₁
        change (block fz i M)[k]'(by rw [length_block]; exact hk) =
          (z.val i).val[k]'(by rw [(z.val i).property.right]; exact hk)
        rw [getElem_block]
        exact higherBlock_coord hM1 z.property i k hk
  · refine ⟨PEmpty.{u + 1}, inferInstance, fun _ _ => False, fun v => PEmpty.elim v, ?_⟩
    have hYempty : ∀ y : Y, False := fun y => hY ⟨y.val, y.property⟩
    have hMempty : ∀ z : markovShift (fun (_ _ : PEmpty) => False), False := fun z =>
      PEmpty.elim (z.val 0)
    exact ⟨⟨⟨fun y => (hYempty y).elim, ⟨0, 0, fun y => (hYempty y).elim⟩⟩,
      ⟨fun z => (hMempty z).elim, ⟨0, 0, fun z => (hMempty z).elim⟩⟩,
      fun y => (hYempty y).elim, fun z => (hMempty z).elim⟩⟩

end HigherBlock

section StrictEntropyNecessity

variable {A B V : Type*}

/-- Recursive gadget-insertion map for a sorted list of strictly increasing cut positions in a
word `z` over `V`, inserting a fixed mixing gadget around `w` at each cut. -/
private def insertGadgets (bridge : V → V → List V) (w : List V)
    (hwpos : 0 < w.length) : List V → List ℕ → List V
  | z, [] => z
  | z, c :: cs =>
    if hc : 0 < c ∧ c < z.length then
      let left := z.take c
      let right := z.drop c
      let gad := bridge (z[c - 1]'(by omega)) (w[0]'hwpos) ++ w ++
        bridge (w[w.length - 1]'(by omega)) (z[c]'hc.right)
      left ++ gad ++ insertGadgets bridge w hwpos right (cs.map (· - c))
    else z
termination_by _ cs => cs.length
decreasing_by simp

private theorem insertGadgets_nil (bridge : V → V → List V) (w : List V)
    (hwpos : 0 < w.length) (z : List V) :
    insertGadgets bridge w hwpos z [] = z := by
  simp [insertGadgets]

private theorem insertGadgets_cons (bridge : V → V → List V) (w : List V)
    (hwpos : 0 < w.length) (z : List V) (c : ℕ) (cs : List ℕ)
    (hc : 0 < c ∧ c < z.length) :
    insertGadgets bridge w hwpos z (c :: cs) =
      z.take c ++
        (bridge (z[c - 1]'(by omega)) (w[0]'hwpos) ++ w ++
          bridge (w[w.length - 1]'(by omega)) (z[c]'hc.right)) ++
        insertGadgets bridge w hwpos (z.drop c) (cs.map (· - c)) := by
  conv_lhs => rw [insertGadgets]
  simp [hc]

private theorem length_insertGadgets (bridge : V → V → List V) (N : ℕ)
    (hblen : ∀ u v, (bridge u v).length = N) (w : List V) (hwpos : 0 < w.length) :
    ∀ (cs : List ℕ) (z : List V),
      cs.Pairwise (· < ·) → (∀ c ∈ cs, 0 < c ∧ c < z.length) →
      (insertGadgets bridge w hwpos z cs).length =
        z.length + cs.length * (2 * N + w.length)
  | [], z, _, _ => by simp [insertGadgets_nil]
  | c :: cs, z, hpw, hbounds => by
    have hc : 0 < c ∧ c < z.length := hbounds c List.mem_cons_self
    rw [insertGadgets_cons bridge w hwpos z c cs hc]
    simp only [List.length_append, hblen, List.length_take, List.length_cons]
    have hpw' : (cs.map (· - c)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      rw [List.pairwise_cons] at hpw
      exact hpw.right.imp_of_mem fun {a b} ha _ hab => by
        have hca := hpw.left a ha; omega
    have hbounds' : ∀ c' ∈ cs.map (· - c), 0 < c' ∧ c' < (z.drop c).length := by
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨x, hx, rfl⟩
      rw [List.pairwise_cons] at hpw
      have hcx := hpw.left x hx
      have hxb := hbounds x (List.mem_cons_of_mem c hx)
      rw [List.length_drop]; omega
    rw [length_insertGadgets bridge N hblen w hwpos (cs.map (· - c)) (z.drop c) hpw' hbounds',
      List.length_map, List.length_drop, min_eq_left hc.right.le]
    have hmul : (cs.length + 1) * (2 * N + w.length) =
        cs.length * (2 * N + w.length) + (2 * N + w.length) := by ring
    omega
termination_by cs => cs.length
decreasing_by simp

private theorem isWalk_insertGadgets {T : V → V → Prop} (bridge : V → V → List V)
    (hbwalk : ∀ u v, IsWalk T ([u] ++ bridge u v ++ [v]))
    (w : List V) (hwpos : 0 < w.length) (hwwalk : IsWalk T w) :
    ∀ (cs : List ℕ) (z : List V),
      IsWalk T z → cs.Pairwise (· < ·) → (∀ c ∈ cs, 0 < c ∧ c < z.length) →
      IsWalk T (insertGadgets bridge w hwpos z cs) ∧
        ∀ (hz : 0 < z.length),
          ∃ hlen : 0 < (insertGadgets bridge w hwpos z cs).length,
            (insertGadgets bridge w hwpos z cs)[0]'hlen = z[0]'hz
  | [], z, hzwalk, _, _ => by
    rw [insertGadgets_nil]
    exact ⟨hzwalk, fun hz => ⟨hz, rfl⟩⟩
  | c :: cs, z, hzwalk, hpw, hbounds => by
    have hc : 0 < c ∧ c < z.length := hbounds c List.mem_cons_self
    have hpw' : (cs.map (· - c)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      rw [List.pairwise_cons] at hpw
      exact hpw.right.imp_of_mem fun {a b} ha _ hab => by
        have hca := hpw.left a ha; omega
    have hbounds' : ∀ c' ∈ cs.map (· - c), 0 < c' ∧ c' < (z.drop c).length := by
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨x, hx, rfl⟩
      rw [List.pairwise_cons] at hpw
      have hcx := hpw.left x hx
      have hxb := hbounds x (List.mem_cons_of_mem c hx)
      rw [List.length_drop]; omega
    have hleft_walk : IsWalk T (z.take c) :=
      isWalk_of_infix (List.take_prefix c z).isInfix hzwalk
    have hright_walk : IsWalk T (z.drop c) :=
      isWalk_of_infix (List.drop_suffix c z).isInfix hzwalk
    have ih := isWalk_insertGadgets bridge hbwalk w hwpos hwwalk (cs.map (· - c)) (z.drop c)
      hright_walk hpw' hbounds'
    have hright_pos : 0 < (z.drop c).length := by rw [List.length_drop]; omega
    rcases ih.right hright_pos with ⟨hrec_pos, hrec0⟩
    rw [insertGadgets_cons bridge w hwpos z c cs hc]
    let b1 := bridge (z[c - 1]'(by omega)) (w[0]'hwpos)
    let b2 := bridge (w[w.length - 1]'(by omega)) (z[c]'hc.right)
    have hleft_pos : 0 < (z.take c).length := by simp [Nat.min_eq_left hc.right.le]; omega
    have hleft_last : (z.take c)[(z.take c).length - 1]'(by omega) = z[c - 1]'(by omega) := by
      simp [Nat.min_eq_left hc.right.le]
    have h1 : IsWalk T (z.take c ++ b1 ++ w) := by
      refine isWalk_append_bridge_append hleft_walk hwwalk hleft_pos hwpos ?_
      rw [hleft_last]
      exact hbwalk _ _
    have h1_pos : 0 < (z.take c ++ b1 ++ w).length := by simp; omega
    have h1_last : (z.take c ++ b1 ++ w)[(z.take c ++ b1 ++ w).length - 1]'(by omega) =
        w[w.length - 1]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    have hrec0' : (insertGadgets bridge w hwpos (z.drop c) (cs.map (· - c)))[0]'hrec_pos =
        z[c]'hc.right := by
      simpa [List.getElem_drop] using hrec0
    have h2 : IsWalk T ((z.take c ++ b1 ++ w) ++ b2 ++
        insertGadgets bridge w hwpos (z.drop c) (cs.map (· - c))) := by
      refine isWalk_append_bridge_append h1 ih.left h1_pos hrec_pos ?_
      rw [h1_last, hrec0']
      exact hbwalk _ _
    have hassoc : z.take c ++ (b1 ++ w ++ b2) ++
        insertGadgets bridge w hwpos (z.drop c) (cs.map (· - c)) =
        (z.take c ++ b1 ++ w) ++ b2 ++
        insertGadgets bridge w hwpos (z.drop c) (cs.map (· - c)) := by
      simp [List.append_assoc]
    rw [hassoc]
    refine ⟨h2, fun hz => ⟨by simp; omega, ?_⟩⟩
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left hleft_pos, List.getElem_take]
termination_by cs => cs.length
decreasing_by simp

/-- Preimage bound for `insertGadgets`: any output word `y` has at most `(N + w.length) ^ m`
preimages `(z, cs)` where `z` avoids `w` and `cs` is a strictly increasing list of `m` cuts. -/
private theorem card_preimage_insertGadgets
    (bridge : V → V → List V) (N : ℕ) (hblen : ∀ u v, (bridge u v).length = N)
    (w : List V) (hwpos : 0 < w.length)
    (P : List V → Prop) (hP_noW : ∀ z, P z → ¬ (w <:+: z))
    (hP_drop : ∀ z c, P z → P (z.drop c)) :
    ∀ (m r : ℕ) (y : List V) (S : Finset (List V × List ℕ)),
      (∀ p ∈ S, P p.fst ∧ p.fst.length = r ∧ p.snd.length = m ∧ p.snd.Pairwise (· < ·) ∧
        (∀ c ∈ p.snd, 0 < c ∧ c < r) ∧ insertGadgets bridge w hwpos p.fst p.snd = y) →
      S.card ≤ (N + w.length) ^ m := by
  classical
  intro m
  induction m with
  | zero =>
    intro r y S hS
    simp only [pow_zero]
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
    rcases hS p₁ hp₁ with ⟨_, _, hlen₁, _, _, heq₁⟩
    rcases hS p₂ hp₂ with ⟨_, _, hlen₂, _, _, heq₂⟩
    have hnil₁ : p₁.snd = [] := List.eq_nil_of_length_eq_zero hlen₁
    have hnil₂ : p₂.snd = [] := List.eq_nil_of_length_eq_zero hlen₂
    have hz₁ : p₁.fst = y := by simpa [hnil₁, insertGadgets] using heq₁
    have hz₂ : p₂.fst = y := by simpa [hnil₂, insertGadgets] using heq₂
    exact Prod.ext (hz₁.trans hz₂.symm) (hnil₁.trans hnil₂.symm)
  | succ m ih =>
    intro r y S hS
    have hw_at_c : ∀ {z : List V} {c : ℕ} {cs' : List ℕ} (hc : 0 < c ∧ c < z.length),
        ((insertGadgets bridge w hwpos z (c :: cs')).drop (c + N)).take w.length = w := by
      intro z c cs' hc
      rw [insertGadgets_cons bridge w hwpos z c cs' hc]
      have hpref : (z.take c ++ bridge (z[c - 1]'(by omega)) (w[0]'hwpos)).length = c + N := by
        simp [hblen, Nat.min_eq_left hc.right.le]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ← List.append_assoc (z.take c), List.drop_left' hpref, List.take_left]
    have htake_c : ∀ {z : List V} {c : ℕ} {cs' : List ℕ} (hc : 0 < c ∧ c < z.length),
        (insertGadgets bridge w hwpos z (c :: cs')).take c = z.take c := by
      intro z c cs' hc
      rw [insertGadgets_cons bridge w hwpos z c cs' hc, List.append_assoc]
      exact List.take_left' (by simp [Nat.min_eq_left hc.right.le])
    by_cases hSne : S.Nonempty
    · have hexW : ∃ k : ℕ, (y.drop k).take w.length = w := by
        rcases hSne with ⟨⟨z, cs⟩, hmem⟩
        rcases hS ⟨z, cs⟩ hmem with ⟨_, hzr, hcslen, _, hbounds, heq⟩
        dsimp only at hzr hcslen hbounds heq
        cases cs with
        | nil => simp at hcslen
        | cons c cs' =>
          have hc : 0 < c ∧ c < z.length := by
            have := hbounds c List.mem_cons_self; omega
          exact ⟨c + N, heq ▸ hw_at_c hc⟩
      let p₁ : ℕ := Nat.find hexW
      have hp₁_spec : (y.drop p₁).take w.length = w := Nat.find_spec hexW
      have hp₁_min : ∀ k < p₁, (y.drop k).take w.length ≠ w := fun k hk => Nat.find_min hexW hk
      have hc_range : ∀ p ∈ S, ∃ c cs', p.snd = c :: cs' ∧
          p₁ ≤ c + N ∧ c < p₁ + w.length := by
        intro ⟨z, cs⟩ hmem
        rcases hS ⟨z, cs⟩ hmem with ⟨hPz, hzr, hcslen, _, hbounds, heq⟩
        dsimp only at hPz hzr hcslen hbounds heq
        cases cs with
        | nil => simp at hcslen
        | cons c cs' =>
          have hc : 0 < c ∧ c < z.length := by
            have := hbounds c List.mem_cons_self; omega
          refine ⟨c, cs', rfl, ?_, ?_⟩
          · by_contra hlt
            push Not at hlt
            exact hp₁_min (c + N) hlt (heq ▸ hw_at_c hc)
          · by_contra hge
            push Not at hge
            have hprefix : y.take c = z.take c := heq ▸ htake_c hc
            have hw_in_z : w <:+: z := by
              have hsub : w = ((z.take c).drop p₁).take w.length := by
                rw [← hprefix, List.drop_take, List.take_take]
                have hmin : min w.length (c - p₁) = w.length := by omega
                rw [hmin, hp₁_spec]
              have hinf1 : w <:+: z.take c := by
                rw [hsub]
                exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
              exact hinf1.trans (List.take_prefix c z).isInfix
            exact hP_noW z hPz hw_in_z
      let bucket (d : ℕ) : Finset (List V × List ℕ) :=
        S.filter fun p => p.snd.head? = some (p₁ + d - N)
      have hSsub : S ⊆ (Finset.range (N + w.length)).biUnion bucket := by
        intro p hp
        rcases hc_range p hp with ⟨c, cs', hcs, h1, h2⟩
        refine Finset.mem_biUnion.mpr ⟨c + N - p₁, Finset.mem_range.mpr (by omega), ?_⟩
        refine Finset.mem_filter.mpr ⟨hp, ?_⟩
        rw [hcs]
        simp only [List.head?_cons, Option.some.injEq]
        omega
      have hbucket_le : ∀ d ∈ Finset.range (N + w.length),
          (bucket d).card ≤ (N + w.length) ^ m := by
        intro d _
        let c := p₁ + d - N
        let G := 2 * N + w.length
        let mapFn : List V × List ℕ → List V × List ℕ :=
          fun p => (p.fst.drop c, p.snd.tail.map (· - c))
        have hinj : Set.InjOn mapFn (bucket d : Set (List V × List ℕ)) := by
          intro p₁' hp₁' p₂' hp₂' hmap
          have hp₁S := (Finset.mem_filter.mp hp₁').left
          have hp₂S := (Finset.mem_filter.mp hp₂').left
          have hhd₁ := (Finset.mem_filter.mp hp₁').right
          have hhd₂ := (Finset.mem_filter.mp hp₂').right
          rcases hS p₁' hp₁S with ⟨_, hzr₁, _, hpw₁, hbd₁, heq₁⟩
          rcases hS p₂' hp₂S with ⟨_, hzr₂, _, hpw₂, hbd₂, heq₂⟩
          cases hcs₁ : p₁'.snd with
          | nil => simp [hcs₁] at hhd₁
          | cons c₁ cs₁' =>
            cases hcs₂ : p₂'.snd with
            | nil => simp [hcs₂] at hhd₂
            | cons c₂ cs₂' =>
              have hc₁eq : c₁ = c := by simpa [hcs₁] using hhd₁
              have hc₂eq : c₂ = c := by simpa [hcs₂] using hhd₂
              subst hc₁eq hc₂eq
              have hc₁ : 0 < c ∧ c < p₁'.fst.length := by
                have := hbd₁ c (by simp [hcs₁]); omega
              have hc₂ : 0 < c ∧ c < p₂'.fst.length := by
                have := hbd₂ c (by simp [hcs₂]); omega
              have htake₁ : p₁'.fst.take c = y.take c := (heq₁ ▸ hcs₁ ▸ htake_c hc₁).symm
              have htake₂ : p₂'.fst.take c = y.take c := (heq₂ ▸ hcs₂ ▸ htake_c hc₂).symm
              have hdrop_eq : p₁'.fst.drop c = p₂'.fst.drop c := congrArg Prod.fst hmap
              have hz_eq : p₁'.fst = p₂'.fst := by
                rw [← List.take_append_drop c p₁'.fst, ← List.take_append_drop c p₂'.fst,
                  htake₁, htake₂, hdrop_eq]
              have hmap_cs : cs₁'.map (· - c) = cs₂'.map (· - c) := by
                simpa [mapFn, hcs₁, hcs₂] using congrArg Prod.snd hmap
              have hcs_eq : cs₁' = cs₂' := by
                apply List.ext_getElem
                · have := congrArg List.length hmap_cs; simpa using this
                · intro k hk₁ hk₂
                  have hk' : k < (cs₁'.map (· - c)).length := by simpa using hk₁
                  have hget := congrArg (fun l => l[k]?) hmap_cs
                  rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by simpa using hk₂)]
                    at hget
                  simp only [List.getElem_map, Option.some.injEq] at hget
                  rw [hcs₁, List.pairwise_cons] at hpw₁
                  rw [hcs₂, List.pairwise_cons] at hpw₂
                  have hlt₁ := hpw₁.left _ (List.getElem_mem hk₁)
                  have hlt₂ := hpw₂.left _ (List.getElem_mem hk₂)
                  omega
              exact Prod.ext hz_eq (by rw [hcs₁, hcs₂, hcs_eq])
        rw [← Finset.card_image_of_injOn hinj]
        refine ih (r - c) (y.drop (c + G)) ((bucket d).image mapFn) ?_
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hpS := (Finset.mem_filter.mp hp).left
        have hhd := (Finset.mem_filter.mp hp).right
        rcases hS p hpS with ⟨hPz, hzr, hcslen, hpw, hbd, heq⟩
        cases hcs : p.snd with
        | nil => simp [hcs] at hhd
        | cons c₁ cs' =>
          have hc₁eq : c₁ = c := by simpa [hcs] using hhd
          subst hc₁eq
          have hc : 0 < c ∧ c < p.fst.length := by
            have := hbd c (by simp [hcs]); omega
          rw [hcs] at hpw hcslen heq
          rw [List.pairwise_cons] at hpw
          refine ⟨hP_drop p.fst c hPz, by rw [List.length_drop, hzr],
            by simp [mapFn, hcs, List.length_cons] at *; omega, ?_, ?_, ?_⟩
          · simp only [mapFn, hcs, List.tail_cons, List.pairwise_map]
            exact hpw.right.imp_of_mem fun {a b} ha _ hab => by
              have hca := hpw.left a ha; omega
          · intro x hx
            simp only [mapFn, hcs, List.tail_cons, List.mem_map] at hx
            rcases hx with ⟨a, ha, rfl⟩
            have hca := hpw.left a ha
            have hab := hbd a (by simp [hcs, ha])
            omega
          · simp only [mapFn, hcs, List.tail_cons]
            rw [← heq, insertGadgets_cons bridge w hwpos p.fst c cs' hc]
            have hplen : (p.fst.take c ++ (bridge (p.fst[c - 1]'(by omega)) (w[0]'hwpos) ++ w ++
                bridge (w[w.length - 1]'(by omega)) (p.fst[c]'hc.right))).length = c + G := by
              simp [G, hblen, Nat.min_eq_left hc.right.le]; omega
            exact (List.drop_left' hplen).symm
      calc S.card
          ≤ ∑ d ∈ Finset.range (N + w.length), (bucket d).card :=
            (Finset.card_le_card hSsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Finset.range (N + w.length), (N + w.length) ^ m := Finset.sum_le_sum hbucket_le
        _ = (N + w.length) ^ (m + 1) := by
          simp [Finset.sum_const, Finset.card_range, pow_succ, mul_comm]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]

private theorem tendsto_log_blockCount_linear [Finite V] {X : Subshift V} {h : ℝ}
    (ht : Filter.Tendsto (fun n : ℕ => Real.log (X.blockCount n) / n) Filter.atTop (nhds h))
    (a b : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto (fun m : ℕ => Real.log (X.blockCount (a * m + b)) / m)
      Filter.atTop (nhds ((a : ℝ) * h)) := by
  have hsub : Filter.Tendsto (fun m : ℕ => a * m + b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M => ⟨M, fun m hm => by nlinarith⟩
  have h1 := ht.comp hsub
  have h2 : Filter.Tendsto (fun m : ℕ => ((a * m + b : ℕ) : ℝ) / m)
      Filter.atTop (nhds (a : ℝ)) := by
    have hc : Filter.Tendsto (fun m : ℕ => (a : ℝ) + (b : ℝ) / m)
        Filter.atTop (nhds ((a : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hc
    refine hc.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm0]
  have h3 := h1.mul h2
  rw [mul_comm h (a : ℝ)] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hab0 : ((a * m + b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  simp only [Function.comp_def]
  field_simp [hab0]

/-- Combinatorial strict entropy drop for any proper subshift of an essential mixing one-step
Markov shift (requiring no Perron–Frobenius spectral theory). -/
private theorem topEntropy_lt_of_ssubset_markovShift [Finite V] {T : V → V → Prop}
    (hEss : IsEssential T) (hMix : (markovShift T).IsMixing) {Z : Subshift V}
    (hsub : (Z : Set (ℤ → V)) ⊂ (markovShift T : Set (ℤ → V))) :
    Z.topEntropy < (markovShift T).topEntropy := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hYne : ((markovShift T) : Set (ℤ → V)).Nonempty := by
    by_contra h
    have hYe : (markovShift T : Set (ℤ → V)) = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hZe : (Z : Set (ℤ → V)) = ∅ := Set.subset_empty_iff.mp (hYe ▸ hsub.subset)
    exact hsub.not_ge (hZe ▸ hYe ▸ Set.Subset.rfl)
  by_cases hZne : (Z : Set (ℤ → V)).Nonempty
  · rcases Subshift.language_ssubset_of_ssubset hsub with ⟨w, hwY, hwZ⟩
    have hwpos : 0 < w.length := by
      by_contra h0
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rcases hZne with ⟨z, hz⟩
      exact hwZ ⟨z, hz, 0, by simp⟩
    have hwwalk : IsWalk T w := isWalk_of_mem_language_markovShift hwY
    rcases exists_uniform_mixing hEss hMix with ⟨N, hN1, hNmix⟩
    choose bridge hblen hbwalk using fun u v => hNmix u v N le_rfl
    let G : ℕ := 2 * N + w.length
    let Q : ℕ := (N + w.length) * (Nat.card V + 1) ^ G * 2
    have hQ1 : 1 ≤ Q := by
      have h1 : 1 ≤ (Nat.card V + 1) ^ G := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 : 1 ≤ N + w.length := by omega
      dsimp only [Q]
      exact Nat.mul_pos (Nat.mul_pos h2 h1) (by omega)
    have hcount : ∀ m : ℕ, 1 ≤ m →
        Z.blockCount (Q * m + 1) * Q ^ m ≤
          (markovShift T).blockCount ((Q + G) * m + 1) * (N + w.length) ^ m := by
      intro m hm
      let r := Q * m + 1
      let Zfin : Finset (List V) := (Z.blocks_finite r).toFinset
      let Cfin : Finset (Finset (Fin (r - 1))) := Finset.powersetCard m Finset.univ
      let Dom : Finset (List V × List ℕ) :=
        (Zfin ×ˢ Cfin).image fun p =>
          (p.fst, (p.snd.sort (· ≤ ·)).map fun i => i.val + 1)
      let f : List V × List ℕ → List V := fun p => insertGadgets bridge w hwpos p.fst p.snd
      let Yfin : Finset (List V) := ((markovShift T).blocks_finite ((Q + G) * m + 1)).toFinset
      have hDom_card : Dom.card = Z.blockCount r * (Q * m).choose m := by
        have hinj : Set.InjOn (fun p : List V × Finset (Fin (r - 1)) =>
            (p.fst, (p.snd.sort (· ≤ ·)).map fun i => i.val + 1)) (↑(Zfin ×ˢ Cfin)) := by
          intro p₁ _ p₂ _ h
          dsimp only at h
          have h1 : p₁.fst = p₂.fst := (Prod.mk.inj h).left
          have h2 : (p₁.snd.sort (· ≤ ·)).map (fun i : Fin (r - 1) => i.val + 1) =
              (p₂.snd.sort (· ≤ ·)).map (fun i : Fin (r - 1) => i.val + 1) := (Prod.mk.inj h).right
          have hset : p₁.snd = p₂.snd := by
            have hmem_sort : ∀ (S : Finset (Fin (r - 1))) (x : Fin (r - 1)),
                x.val + 1 ∈ (S.sort (· ≤ ·)).map (fun i : Fin (r - 1) => i.val + 1) ↔ x ∈ S := by
              intro S x
              simp only [List.mem_map, Finset.mem_sort, Nat.add_right_cancel_iff]
              exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← Fin.ext hyx], fun hx => ⟨x, hx, rfl⟩⟩
            ext x
            rw [← hmem_sort p₁.snd x, ← hmem_sort p₂.snd x, h2]
          exact Prod.ext h1 hset
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
        have hZcard : Zfin.card = Z.blockCount r := Z.card_toFinset_blocks r
        have hCcard : Cfin.card = (Q * m).choose m := by
          simp [Cfin, r]
        rw [hZcard, hCcard]
      have hDom_props : ∀ p ∈ Dom,
          p.fst ∈ Z.language ∧ p.fst.length = r ∧ p.snd.length = m ∧ p.snd.Pairwise (· < ·) ∧
            (∀ c ∈ p.snd, 0 < c ∧ c < r) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨z, S⟩, hmem, rfl⟩
        rcases Finset.mem_product.mp hmem with ⟨hz, hS⟩
        have hz' : z ∈ Z.blocks r := (Set.Finite.mem_toFinset _).mp hz
        have hSm : S.card = m := (Finset.mem_powersetCard.mp hS).right
        refine ⟨hz'.left, hz'.right, ?_, ?_, ?_⟩
        · simp [Finset.length_sort, hSm]
        · rw [List.pairwise_map]
          exact ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h =>
            Nat.succ_lt_succ (Fin.lt_def.mp (lt_of_le_of_ne h.left h.right))
        · intro c hc
          rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
          exact ⟨by omega, by omega⟩
      have hmaps : ∀ p ∈ Dom, f p ∈ Yfin := by
        intro p hp
        rcases hDom_props p hp with ⟨hzl, hzlen, hcslen, hpw, hbd⟩
        rw [Set.Finite.mem_toFinset]
        have hzwalk : IsWalk T p.fst := isWalk_of_mem_language_markovShift <| by
          rcases hzl with ⟨x, hx, hocc⟩; exact ⟨x, hsub.subset hx, hocc⟩
        have hlen : (f p).length = (Q + G) * m + 1 := by
          have := length_insertGadgets bridge N hblen w hwpos p.snd p.fst hpw
            (by simpa [hzlen] using hbd)
          rw [this, hzlen, hcslen]; dsimp only [r, G]; ring
        have hwalk : IsWalk T (f p) :=
          (isWalk_insertGadgets bridge hbwalk w hwpos hwwalk p.snd p.fst hzwalk hpw
            (by simpa [hzlen] using hbd)).left
        exact ⟨mem_language_markovShift_of_isWalk hEss (by rw [hlen]; omega) hwalk, hlen⟩
      have hfiber : ∀ y ∈ Yfin, (Dom.filter fun p => f p = y).card ≤ (N + w.length) ^ m := by
        intro y _
        refine card_preimage_insertGadgets bridge N hblen w hwpos
          (fun z => z ∈ Z.language)
          (fun z hz hinf => hwZ (Z.mem_language_of_infix hinf hz))
          (fun z c hz => Z.mem_language_of_infix (List.drop_suffix c z).isInfix hz)
          m r y (Dom.filter fun p => f p = y) ?_
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, hfp⟩
        rcases hDom_props p hpD with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, h5, hfp⟩
      have hDom_le : Dom.card ≤ Yfin.card * (N + w.length) ^ m := by
        calc Dom.card
            = ∑ y ∈ Yfin, (Dom.filter fun p => f p = y).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _y ∈ Yfin, (N + w.length) ^ m := Finset.sum_le_sum hfiber
          _ = Yfin.card * (N + w.length) ^ m := by simp
      have hYcard : Yfin.card = (markovShift T).blockCount ((Q + G) * m + 1) :=
        (markovShift T).card_toFinset_blocks ((Q + G) * m + 1)
      calc Z.blockCount r * Q ^ m
          ≤ Z.blockCount r * (Q * m).choose m :=
            Nat.mul_le_mul_left _ (by simpa using Nat.pow_mul_choose_le_choose_mul hQ1 m m)
        _ = Dom.card := hDom_card.symm
        _ ≤ (markovShift T).blockCount ((Q + G) * m + 1) * (N + w.length) ^ m := hYcard ▸ hDom_le
    rcases Subshift.tendsto_log_blockCount_div hZne with ⟨hZ, hhZ, htZ⟩
    rcases Subshift.tendsto_log_blockCount_div hYne with ⟨hY, hhY, htY⟩
    rw [hhZ, hhY, WithBot.coe_lt_coe]
    have hY_le_logV : hY ≤ Real.log (Nat.card V) := by
      have := (markovShift T).topEntropy_le_log_card
      rwa [hhY, WithBot.coe_le_coe] at this
    have htZ_sub := tendsto_log_blockCount_linear htZ Q 1 hQ1
    have htY_sub := tendsto_log_blockCount_linear htY (Q + G) 1 (by omega)
    have hlim_ineq : (Q : ℝ) * hZ + Real.log (Q : ℝ) ≤
        ((Q + G : ℕ) : ℝ) * hY + Real.log ((N + w.length : ℕ) : ℝ) := by
      refine le_of_tendsto_of_tendsto
        (htZ_sub.add tendsto_const_nhds) (htY_sub.add tendsto_const_nhds) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hZpos : (0 : ℝ) < Z.blockCount (Q * m + 1) :=
        Nat.cast_pos.mpr (Z.blockCount_pos_of_nonempty hZne _)
      have hYpos : (0 : ℝ) < (markovShift T).blockCount ((Q + G) * m + 1) :=
        Nat.cast_pos.mpr ((markovShift T).blockCount_pos_of_nonempty hYne _)
      have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
      have hNLpos : (0 : ℝ) < (N + w.length : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log ((Z.blockCount (Q * m + 1) : ℝ) * (Q : ℝ) ^ m) ≤
          Real.log (((markovShift T).blockCount ((Q + G) * m + 1) : ℝ) *
            ((N + w.length : ℕ) : ℝ) ^ m) := by
        refine Real.log_le_log (mul_pos hZpos (pow_pos hQpos m)) ?_
        exact_mod_cast hcount m hm
      rw [Real.log_mul hZpos.ne' (pow_pos hQpos m).ne', Real.log_pow,
        Real.log_mul hYpos.ne' (pow_pos hNLpos m).ne', Real.log_pow] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hmpos.le
      rw [add_div, add_div, mul_div_cancel_left₀ _ hmpos.ne',
        mul_div_cancel_left₀ _ hmpos.ne'] at hdiv
      exact hdiv
    have hVpos : (0 : ℝ) < Nat.card V := by
      rcases hYne with ⟨y, _⟩
      have _ : Nonempty V := ⟨y 0⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hNLpos : (0 : ℝ) < (N + w.length : ℕ) := Nat.cast_pos.mpr (by omega)
    have hV1pos : (0 : ℝ) < ((Nat.card V + 1 : ℕ) : ℝ) ^ G := pow_pos (by positivity) G
    have hlogQ : Real.log (Q : ℝ) = Real.log ((N + w.length : ℕ) : ℝ) +
        (G : ℝ) * Real.log ((Nat.card V + 1 : ℕ) : ℝ) + Real.log 2 := by
      have hQcast : (Q : ℝ) = ((N + w.length : ℕ) : ℝ) * ((Nat.card V + 1 : ℕ) : ℝ) ^ G * 2 := by
        dsimp only [Q]; push_cast; ring
      rw [hQcast, Real.log_mul (mul_pos hNLpos hV1pos).ne' (by norm_num),
        Real.log_mul hNLpos.ne' hV1pos.ne', Real.log_pow]
    have hlogV_lt : Real.log (Nat.card V : ℝ) ≤ Real.log ((Nat.card V + 1 : ℕ) : ℝ) :=
      Real.log_le_log hVpos (Nat.cast_le.mpr (Nat.le_succ _))
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
    have hG : (G : ℝ) * hY ≤ (G : ℝ) * Real.log ((Nat.card V + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (hY_le_logV.trans hlogV_lt) (Nat.cast_nonneg G)
    have hcast : ((Q + G : ℕ) : ℝ) = (Q : ℝ) + G := Nat.cast_add Q G
    rw [hcast] at hlim_ineq
    have : 0 < (Q : ℝ) * (hY - hZ) := by linarith
    nlinarith
  · rw [(Subshift.topEntropy_eq_bot_iff Z).mpr (Set.not_nonempty_iff_eq_empty.mp hZne)]
    rcases Subshift.tendsto_log_blockCount_div hYne with ⟨r, hr, _⟩
    rw [hr]
    exact WithBot.bot_lt_coe r

/-- Every proper subshift of a mixing shift of finite type has strictly smaller topological
entropy ([Lind and Marcus, Corollary 4.4.9][LindMarcus1995]). -/
theorem Subshift.topEntropy_lt_of_ssubset_of_isMixing_isSFT [Finite B] {Z Y : Subshift B}
    (hMix : Y.IsMixing) (hSFT : Y.IsSFT)
    (hsub : (Z : Set (ℤ → B)) ⊂ (Y : Set (ℤ → B))) :
    Z.topEntropy < Y.topEntropy := by
  rcases Y.exists_equiv_essential_markovShift hSFT with ⟨V, hVfin, T, hEss, ⟨e⟩⟩
  have hMixT : (markovShift T).IsMixing := e.isMixing_iff.mp hMix
  let incl : ShiftHom Z Y := ShiftHom.ofOneBlock id fun _ hz => hsub.subset hz
  let g : ShiftHom Z (markovShift T) := e.toFun.comp incl
  have hginj : Function.Injective g := fun z₁ z₂ h => by
    simp only [g, ShiftHom.comp_apply] at h
    have hval := congrArg Subtype.val (e.toFun_injective h)
    simp only [incl, ShiftHom.ofOneBlock_apply, Function.id_comp] at hval
    exact Subtype.ext hval
  rcases g.exists_equiv_image_of_injective hginj with ⟨eg⟩
  have hssub : (g.image : Set (ℤ → V)) ⊂ (markovShift T : Set (ℤ → V)) := by
    refine ⟨g.image_subset, fun hsup => hsub.not_ge fun y hy => ?_⟩
    have hmem : (e.toFun ⟨y, hy⟩).val ∈ g.image := hsup (e.toFun ⟨y, hy⟩).property
    rcases g.mem_image.mp hmem with ⟨z, hz⟩
    simp only [g, ShiftHom.comp_apply] at hz
    have heq : incl z = ⟨y, hy⟩ := e.toFun_injective (Subtype.ext hz)
    have hzy : z.val = y := by
      have := congrArg Subtype.val heq
      simpa only [incl, ShiftHom.ofOneBlock_apply, Function.id_comp] using this
    exact hzy ▸ z.property
  rw [eg.topEntropy_eq, e.topEntropy_eq]
  exact topEntropy_lt_of_ssubset_markovShift hEss hMixT hssub

/-- Necessity direction of Krieger's embedding theorem ([Krieger 1982, Theorem 3][Krieger1982]):
if `X` embeds properly into a mixing SFT `Y`, then `h(X) < h(Y)` and `q_p(X) ≤ q_p(Y)` for
every `p ≥ 1`. -/
theorem Subshift.properlyEmbeds_imp_of_isMixing_isSFT [Finite A] [Finite B]
    {X : Subshift A} {Y : Subshift B} (hMix : Y.IsMixing) (hSFT : Y.IsSFT)
    (hEmb : X.ProperlyEmbeds Y) :
    X.topEntropy < Y.topEntropy ∧
      ∀ p : ℕ, 1 ≤ p → X.leastPeriodCount p ≤ Y.leastPeriodCount p := by
  rcases hEmb with ⟨f, hinj, hnsurj⟩
  refine ⟨?_, fun p _ => f.leastPeriodCount_le_of_injective hinj p⟩
  rcases f.exists_equiv_image_of_injective hinj with ⟨e⟩
  have hssub : (f.image : Set (ℤ → B)) ⊂ (Y : Set (ℤ → B)) := by
    refine ⟨f.image_subset, fun hsup => hnsurj fun y => ?_⟩
    rcases f.mem_image.mp (hsup y.property) with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  rw [e.topEntropy_eq]
  exact Subshift.topEntropy_lt_of_ssubset_of_isMixing_isSFT hMix hSFT hssub

end StrictEntropyNecessity

end Cslib.SymbolicDynamics
