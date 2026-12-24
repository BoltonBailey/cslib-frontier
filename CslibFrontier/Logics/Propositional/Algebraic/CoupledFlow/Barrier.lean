/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Conditioning
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Signals
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Calculus
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Moments

/-!
# A coupled-flow barrier for exact cover by distinct triples

Use two incompatible modular totals. Every supported partial assignment leaves
enough switches free for either repair. In characteristic two use the odd
alphabet for the layer retaining a defect. Otherwise use the binary alphabet.
The two matrices of local counts are positive. Their coprime denominators
yield a signed integral solution by Bézout. The support invariant is stable
under any number of rounds of local exclusions.

## Main results

* `board_barrier` proves survival and joint support from a local interpretation
  on a board meeting the stated size and deletion conditions.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} {L : Board} {k q d r : ℕ}

open scoped Classical in
private noncomputable def owners (o : I → V L) (a : Pattern I d) := a.vars.image o

private theorem owner_le (o : I → V L) (a : Pattern I d) : #(owners o a) ≤ d :=
  card_image_le.trans a.small

variable [Fintype I]

open scoped Classical in
private structure Model (L : Board) (r : ℕ) (H : I → Finset J) (F : Set (Pattern I d))
    (a : Pattern I d) where
  S : Finset (V L)
  b : V L → ZMod r
  z : Flow L (ZMod r)
  owner : I → V L
  bits : Flow L (ZMod r) → I → Bool
  room : Room S (2 * d)
  near : Near S b z
  local_eq : ∀ i x y, (∀ u v, u = owner i ∨ v = owner i → x u v = y u v) → bits x i = bits y i
  pinned : ∀ x, OnPins S (x - z) → matchesOn a (bits x)
  correct : ∀ U : Finset I, #U ≤ 2 * d → ∀ x, Near (S ∪ U.image owner) b x →
    OnPins S (x - z) → Allowed H F a U (bits x)

variable {p : Switch k → V L} {sink : V L} {H : I → Finset J}
    (E : Encoding (view p sink q) H)

private def Works (p : Switch k → V L) (sink : V L) (S : Finset (V L)) (w : State L k q) :=
  Near S (charge p sink 2 (k + 1) w.s) w.x ∧ Near S (charge p sink q k w.s) w.y

open scoped Classical in
private def Safe (a : Pattern I d) :=
  ∃ w, Works p sink (owners E.owner a) w ∧ matchesOn a (E.bits w)

private theorem safe_empty : Safe E (empty I d) := by
  obtain ⟨x, hx⟩ := start (charge p sink 2 (k + 1) ∅)
  obtain ⟨y, hy⟩ := start (charge p sink q k ∅)
  exact ⟨⟨∅, x, y⟩, by simpa [Works, owners, empty] using And.intro hx hy,
    by simp [matchesOn, empty]⟩

private theorem near_at {A : Type} [AddCommGroup A] {S : Finset (V L)} {b : V L → A} {x}
    (h : Near S b x) {v} (hv : v ∈ S) : div x v = b v := by
  obtain ⟨_, g, hg, he⟩ := h
  have hn : v ≠ g := fun e => L.away _ _ hg (e ▸ hv)
  simp [he, defect, pt, hn]

private theorem allowed_of_works {S : Finset (V L)} {F : Set (Pattern I d)}
    (hs : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} {w : State L k q}
    (ha : matchesOn a (E.bits w)) (U : Finset I) (hw : Works p sink (S ∪ U.image E.owner) w) :
    Allowed H F a U (E.bits w) :=
  ⟨ha, fun l hl hu => E.correct l hl w fun _ hi =>
      have mem := mem_union_right S (mem_image_of_mem E.owner (hu hi))
      ⟨hw.1.1, hw.2.1, near_at hw.1 mem, near_at hw.2 mem⟩,
    fun c hc hu hmatch =>
      have sub : owners E.owner c ⊆ S ∪ U.image E.owner :=
        (image_subset_image hu).trans subset_union_right
      hs c hc ⟨w, ⟨hw.1.weaken sub, hw.2.weaken sub⟩, hmatch⟩⟩

private theorem mask_eq {v : V L} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i = v ∨ j = v → x i j = y i j) : mask v x = mask v y :=
  funext fun i => funext fun j => by
    by_cases hij : i = v ∨ j = v <;> simp [mask, hij, h i j]

private theorem pins_kept {a : Pattern I d} {w w' : State L k q} (ha : matchesOn a (E.bits w))
    (hs : Agree (exposed p (owners E.owner a) ∪ exposed p (owners E.owner a)) w.s w'.s)
    (hx : OnPins (owners E.owner a) (w'.x - w.x))
    (hy : OnPins (owners E.owner a) (w'.y - w.y)) : matchesOn a (E.bits w') := fun i hi => by
  have h : E.owner i ∈ owners E.owner a := mem_image_of_mem _ hi
  have on_mask {r' : ℕ} {f g : Flow L (ZMod r')} (hf : OnPins (owners E.owner a) (f - g)) :
      mask (E.owner i) f = mask (E.owner i) g :=
    mask_eq fun u v hu => (onPins_iff _ _ _).mp hf u v (by rcases hu with rfl | rfl <;> simp [h])
  refine Eq.trans (E.local_eq i w' w ?_) (ha i hi)
  simp only [view, State.mk.injEq]
  refine ⟨?_, on_mask hx, on_mask hy⟩
  ext j
  by_cases e : p j = E.owner i
  · have hj := hs j (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, fun hc => L.away _ _ hc (e.symm ▸ h)⟩))
    simp [e, hj]
  · simp [e]

private theorem on_trans {S : Finset (V L)} {x y z : Flow L (ZMod r)}
    (h : OnPins S (z - y)) (f : Fixed S x y) : OnPins S (z - x) :=
  (onPins_iff _ _ _).mpr fun i j he =>
    ((onPins_iff _ _ _).mp h i j he).trans ((onPins_iff _ _ _).mp (same_pins f) i j he)

open scoped Classical in
private theorem conditioned_models (hk : 0 < k) (hq : k < q)
    (hl : 5 * d < L.cap) (hp : ∀ S : Finset (V L), #S ≤ d → #(exposed p S) ≤ k)
    {F : Set (Pattern I d)} (hf : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} (ha : Safe E a) :
    Nonempty (Model L 2 H F a) ∧ Nonempty (Model L q H F a) := by
  obtain ⟨w, hw, hw'⟩ := ha
  let S := owners E.owner a
  have hs : #S ≤ d := owner_le _ _
  have rm : Room S (2 * d) := by
    unfold Room
    omega
  obtain ⟨⟨t, at', ft, y, vy, fy, dy⟩, ⟨u, au, ⟨x, vx, fx, dx⟩, fu⟩⟩ :=
    two_repairs p sink hk hq S S (by constructor <;> omega)
      (by simpa only [union_self] using hp S hs) hw.1 hw.2
  have room {U : Finset I} (hu : #U ≤ 2 * d) :=
    rm.union (U := U.image E.owner) ((card_image_le.trans hu).trans (by omega))
  obtain ⟨g, hg⟩ := intact_nonempty rm
  obtain ⟨z₁, vz₁, fz₁, dz₁⟩ := ft g hg
  obtain ⟨z₂, vz₂, fz₂, dz₂⟩ := fu g hg
  have k₁ (x') (hx : OnPins S (x' - z₁)) : matchesOn a (E.bits ⟨t, x', y⟩) :=
    pins_kept E hw' at' (on_trans hx fz₁) (same_pins fy)
  have k₂ (y') (hy : OnPins S (y' - z₂)) : matchesOn a (E.bits ⟨u, x, y'⟩) :=
    pins_kept E hw' au (same_pins fx) (on_trans hy fz₂)
  exact ⟨⟨⟨S, _, z₁, E.owner, fun x' => E.bits ⟨t, x', y⟩, rm, ⟨vz₁, g, hg, dz₁⟩,
      fun i _ _ he => E.local_eq i _ _ (by simp only [view, mask_eq he]), k₁,
      fun U hu x' hx hp' => allowed_of_works E hf (k₁ x' hp') U ⟨hx, near_exact (room hu) vy dy⟩⟩⟩,
    ⟨⟨S, _, z₂, E.owner, fun y' => E.bits ⟨u, x, y'⟩, rm, ⟨vz₂, g, hg, dz₂⟩,
      fun i _ _ he => E.local_eq i _ _ (by simp only [view, mask_eq he]), k₂,
      fun U hu y' hy hp' => allowed_of_works E hf (k₂ y' hp') U ⟨near_exact (room hu) vx dx, hy⟩⟩⟩⟩

private theorem agree_bits {F : Set (Pattern I d)} {a : Pattern I d} (M : Model L r H F a)
    {U : Finset I} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i ∈ U.image M.owner ∨ j ∈ U.image M.owner → x i j = y i j)
    (i) (hi : i ∈ U) : M.bits x i = M.bits y i :=
  M.local_eq i x y fun _ _ he =>
    h _ _ (by rcases he with rfl | rfl <;> simp [mem_image_of_mem M.owner hi])

private theorem match_dep {F : Set (Pattern I d)} {a : Pattern I d} (M : Model L r H F a)
    (c : Pattern I d) :
    Depends (owners M.owner c) (indicator fun x => matchesOn c (M.bits x)) := fun x y he => by
  have e : matchesOn c (M.bits x) ↔ matchesOn c (M.bits y) :=
    forall₂_congr fun i hi => by rw [agree_bits M he i hi]
  classical
  simp [indicator, e]

open scoped Classical in
private theorem pc_model {K : Type} [Field K] {F : Set (Pattern I d)} {a : Pattern I d}
    [NeZero r] (hr : (r : K) ≠ 0) (ps : List (MvPolynomial I K))
    (h : ∀ p ∈ ps, Input H F a p) :
    Nonempty (Model L r H F a) → ¬ PC.RefutableInDegree ps (2 * d) := by
  rintro ⟨N⟩ ref
  refine over_field hr N.room N.near (fun i x => fieldBit K (N.bits x i)) N.owner
    (fun v _ _ hxy => congrArg (fieldBit K)
      (N.local_eq v _ _ fun i j e => hxy i j (by simpa using e)))
    ps (fun p hp => ?_) ref
  obtain ⟨U, hu, dep, ok⟩ := h p hp
  obtain ⟨g, hg⟩ := intact_nonempty
    (N.room.union (U := U.image N.owner) ((card_image_le.trans hu).trans (by omega)))
  exact ⟨U.image N.owner, card_image_le.trans hu, fun _ _ eq => dep _ _ (agree_bits N eq), g, hg,
    fun x vx dx pinx => ok _ (N.correct U hu x ⟨vx, g, hg, dx⟩ pinx)⟩

private def power (L : Board) := Fintype.card (V L) * Fintype.card (V L)

open scoped Classical in
private theorem moment_model [NeZero r] {F : Set (Pattern I d)} {a : Pattern I d}
    (M : Model L r H F a) :
    ∃ G, Gram H F a (r ^ power L) G := by
  let T (i : Pattern I d) := owners M.owner i
  let f (i : Pattern I d) := Event M.S M.z (fun x => matchesOn i (M.bits x))
  obtain ⟨x, hx⟩ := corrected_pairs M.room M.near T (fun i => Nat.mul_le_mul_left 2 (owner_le _ i))
  have small (i j) : #(T i ∪ T j) ≤ 2 * d :=
    (card_union_le _ _).trans
      ((Nat.add_le_add (owner_le _ i) (owner_le _ j)).trans_eq (two_mul d).symm)
  obtain ⟨c, _, hc⟩ := denominator M.S r
  refine ⟨c • fun u : Pair I d => Counts f x u.1 u.2, pow_pos (NeZero.pos _) _, fun t => by
      simpa only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_sum,
        mul_left_comm (c : ℝ)] using mul_nonneg (Nat.cast_nonneg (α := ℝ) c)
        (counts_positive M.room f x (fun i j => ⟨_, small i j,
          event_local (match_dep M i) subset_union_left,
          event_local (match_dep M j) subset_union_right, (hx i j).2⟩) t),
    fun _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _), fun l => ?_⟩
  let V' (u : Pair I d) := T u.1 ∪ T u.2
  let Ev (u : Pair I d) (y) := both u (M.bits y)
  have V_eq (u : Pair I d) : V' u = (scope u).image M.owner := (image_union ..).symm
  have dep (u : Pair I d) : Depends (V' u) (indicator (Ev u)) := fun y z h => by
    have eq : Ev u y ↔ Ev u z :=
      and_congr
        (forall₂_congr fun j hj => by rw [agree_bits M (V_eq u ▸ h) j (subset_union_left hj)])
        (forall₂_congr fun j hj => by rw [agree_bits M (V_eq u ▸ h) j (subset_union_right hj)])
    simp [indicator, eq]
  rw [show (fun u : Pair I d => Counts f x u.1 u.2) =
        fun u => hits (Event M.S M.z (Ev u)) (x u.1 u.2) from
      funext fun u => congrArg (fun s : Finset _ => (s.card : ℤ))
        (filter_congr fun _ _ => and_and_left.symm),
    map_nsmul, linear_lift M.room M.near V' (fun u => small u.1 u.2) Ev dep
      (fun u => x u.1 u.2) (fun u => (hx u.1 u.2).2) _ _
      (let ⟨U, hu, hd, ok⟩ := l.valid
       ⟨U.image M.owner, card_image_le.trans hu,
        fun m n h => hd m n fun i hi => h i (V_eq i ▸ image_subset_image hi),
        fun y hy pin => ok _ (M.correct U hu y hy pin)⟩), smul_smul, hc]
  rfl

open scoped Classical in
private theorem combine {F : Set (Pattern I d)} {a : Pattern I d} {q s : ℕ} (odd : Odd q)
    {x y : Pair I d → ℤ} (hx : Solves H F a (2 ^ s) x) (hy : Solves H F a (q ^ s) y) :
    ∃ z, Solves H F a 1 z ∧ ∀ i, z i ≠ 0 → x i ≠ 0 ∨ y i ≠ 0 := by
  have he := Nat.gcd_eq_gcd_ab (2 ^ s) (q ^ s)
  rw [((Nat.coprime_two_left.mpr odd).pow s s).gcd_eq_one, Nat.cast_one] at he
  refine ⟨Nat.gcdA (2 ^ s) (q ^ s) • x + Nat.gcdB (2 ^ s) (q ^ s) • y, fun l => by
    rw [map_add, map_zsmul, map_zsmul, hx l, hy l, ← natCast_zsmul, ← natCast_zsmul,
      smul_smul, smul_smul, ← add_smul, mul_comm _ ((2 ^ s : ℕ) : ℤ),
      mul_comm _ ((q ^ s : ℕ) : ℤ), ← he, one_smul, one_smul],
    fun i hi => by
      by_contra! h
      simp [h] at hi⟩

open scoped Classical in
private theorem solves_entry_le_diag {F : Set (Pattern I d)} {a : Pattern I d} {n : ℕ}
    {m : Pair I d → ℤ} (hm : Solves H F a n m) (hnn : ∀ u, 0 ≤ m u) (j k : Pattern I d) :
    m (j, k) ≤ m (j, j) := by
  have hk := hm.marginals j k k.vars k.small Subset.rfl
  have he := hm.marginals j (empty I d) k.vars k.small (empty_subset _)
  dsimp only at hk he
  rw [hm.symm j k, (hm.forget Set.Subset.rfl).anchor j, hk, he]
  refine sum_le_sum fun b _ => ?_
  have h0 : matchesOn (empty I d) (onScope k.vars k.small b).bits := by simp [matchesOn, empty]
  by_cases h : matchesOn k (onScope k.vars k.small b).bits
  · simp [h, h0]
  · simp [h, h0, hnn]

open scoped Classical in
private theorem joint_of_witnesses {P : Pattern I d → Prop} (hn : P (empty I d))
    {q s : ℕ} (odd : Odd q)
    (data : ∀ a, P a → (∃ x, Gram H {i | ¬ P i} a (2 ^ s) x) ∧
      ∃ y, Gram H {i | ¬ P i} a (q ^ s) y) :
    ∃ n G, Gram H {i | ¬ P i} (empty I d) n G ∧
      ∀ a, a ∉ {i | ¬ P i} → ∃ z, Solves H {i | ¬ P i} a 1 z ∧
        ∀ j k, z (j, k) ≠ 0 → 0 < G (j, k) ∧ 0 < G (a, j) := by
  choose X hx using fun a : Subtype P => (data a a.property).1
  choose Y hy using fun a : Subtype P => (data a a.property).2
  let M (t : Subtype P × Bool) := if t.2 then Y t.1 else X t.1
  let N (t : Subtype P × Bool) := if t.2 then q ^ s else 2 ^ s
  have hm : ∀ t : Subtype P × Bool, Gram H {i | ¬ P i} t.1.val (N t) (M t) :=
    fun ⟨i, b⟩ => b.casesOn (hx i) (hy i)
  let G (u : Pair I d) := ∑ t : Subtype P × Bool, M t u
  have pos (t : Subtype P × Bool) (u) (h : M t u ≠ 0) : 0 < G u :=
    sum_pos' (fun i _ => (hm i).2.2.1 u) ⟨t, mem_univ _, lt_of_le_of_ne ((hm t).2.2.1 u) h.symm⟩
  have posPair (t : Subtype P × Bool) (j k) (h : M t (j, k) ≠ 0) :
      0 < G (j, k) ∧ 0 < G (t.1.val, j) := by
    have hlt : 0 < M t (j, k) := lt_of_le_of_ne ((hm t).2.2.1 (j, k)) h.symm
    have hle : M t (j, k) ≤ M t (t.1.val, j) :=
      (solves_entry_le_diag (hm t).2.2.2 (hm t).2.2.1 j k).trans_eq ((hm t).2.2.2.anchor j)
    exact ⟨pos t (j, k) h, pos t (t.1.val, j) (by omega)⟩
  refine ⟨∑ t, N t, G,
      ⟨sum_pos' (fun _ _ => Nat.zero_le _) ⟨(⟨_, hn⟩, false), mem_univ _, (hm _).1⟩,
      fun c => by
        simp only [G, Int.cast_sum, mul_sum]
        rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
        exact sum_nonneg fun t _ => (hm t).2.1 c,
      fun u => sum_nonneg fun t _ => (hm t).2.2.1 u,
      fun l => by
        simpa only [show G = ∑ t, M t from funext fun u => (Finset.sum_apply u univ M).symm,
          map_sum, sum_smul] using sum_congr rfl fun t _ => ((hm t).2.2.2.forget Set.Subset.rfl) l⟩,
    fun a ha => (combine odd (hx ⟨a, Classical.byContradiction ha⟩).2.2.2
      (hy ⟨a, Classical.byContradiction ha⟩).2.2.2).elim fun z ⟨hz, hz'⟩ =>
      ⟨z, hz, fun j k hjk => (hz' (j, k) hjk).elim
        (posPair (⟨a, Classical.byContradiction ha⟩, false) j k)
        (posPair (⟨a, Classical.byContradiction ha⟩, true) j k)⟩⟩

private theorem passes {F : Set (Pattern I d)} {a : Pattern I d} (odd : Odd q)
    (bin : Nonempty (Model L 2 H F a)) (other : Nonempty (Model L q H F a)) : ¬ Reject H F a := by
  obtain ⟨t, rfl⟩ := odd
  have : NeZero (2 * t + 1) := ⟨Nat.succ_ne_zero _⟩
  rintro (⟨K, ps, laws, refute⟩ | ⟨failure⟩ | ⟨failure⟩)
  · by_cases h : (2 : K) = 0
    · exact pc_model (by simp [h]) ps laws other refute
    · exact pc_model (by simpa using h) ps laws bin refute
  · exact failure ⟨_, moment_model bin.some⟩
  · obtain ⟨_, hx⟩ := moment_model bin.some
    obtain ⟨_, hy⟩ := moment_model other.some
    exact (combine ⟨t, rfl⟩ hx.2.2.2 hy.2.2.2).elim fun z ⟨hz, _⟩ => failure ⟨z, hz⟩

/-- The extra conditioning test is obtained by protecting patterns at twice
the requested width. At least half the switches lie in the intact region. -/
public theorem board_barrier {d : ℕ} {L : Board}
    (hn : L.size = 96 * d) (hc : 10 * d < L.cap)
    {I J : Type} [Fintype I] (H : I → Finset J)
    (p : Switch (48 * d) → V L) (hp : Function.Injective p) (sink : V L)
    (E : Encoding (view p sink (48 * d + 1)) H) :
    SurvivesConditioning H d ∧ Joint H d := by
  have := sink.isLt
  have ho : Odd (48 * d + 1) := ⟨24 * d, by omega⟩
  have he (S : Finset (V L)) (hs : #S ≤ 2 * d) : #(exposed p S) ≤ 48 * d := by
    have le : #(exposed p S) ≤ #(univ \ L.core S) := card_le_card_of_injOn p
      (fun i hi => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) hp.injOn
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at le
    have := L.big S (by omega)
    omega
  have models (a : Pattern I (2 * d)) (ha : Safe E a) :=
    conditioned_models E (by omega) (by omega) (by omega) he
      (F := {i | ¬ Safe E i}) (fun _ h => h) ha
  obtain ⟨n, G, hg, signed⟩ := joint_of_witnesses (s := power L) (safe_empty E) ho
    fun a ha => ⟨moment_model (models a ha).1.some, moment_model (models a ha).2.some⟩
  exact survives_conditioning hg signed fun a ha =>
    let ⟨b, u⟩ := models a (Classical.byContradiction ha)
    passes ho b u

end Cslib.Logic.PL.CoupledFlow
