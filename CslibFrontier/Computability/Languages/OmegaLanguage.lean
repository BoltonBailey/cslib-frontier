/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/OmegaLanguage.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Topology.GDelta.Basic
import Cslib.Computability.Languages.Language

/-!
# Topology, quotients, and ω-power algebra of ω-languages

Extends `Cslib.ωLanguage` with core operations, Cantor-topology characterizations, and ω-power
algebraic identities from [Staiger1997] and [Landweber1969]:

1. **Preimages, left quotients, and finite prefixes:** `ωLanguage.preimage` (pullback along a
   letter map), `ωLanguage.leftQuot` (left derivative `u⁻¹ p`), and `ωLanguage.prefixes`
   (`pref(p)`).
2. **Cantor-topology characterizations:** open sets are precisely `l * ⊤`
   (`isOpen_iff_exists_hmul_top`), topological closure coincides with the ω-limit of finite
   prefixes (`closure_eq_prefixes_omegaLim`), and `G_δ` sets are precisely ω-limits `l↗ω`
   (`isGδ_iff_exists_omegaLim`), over arbitrary alphabets (including empty and infinite types).
3. **Letter-map and ω-power algebra:** distributivity of `map` over `⊔`, `⨆`, `*`, and `^ω`, the
   unconditional rotation law `l * (m * l)^ω = (l * m)^ω` (`hmul_mul_omegaPow`), positive-power
   invariance `(l ^ n)^ω = l^ω` (`pow_omegaPow`), and ω-power sum denesting
   `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` (`add_omegaPow`).

## Main definitions

* `Cslib.ωLanguage.preimage`: pullback of an ω-language along a letter map `f : α → β`.
* `Cslib.ωLanguage.leftQuot`: left quotient `{s | u ++ω s ∈ p}` by a finite word `u`.
* `Cslib.ωLanguage.prefixes`: language of finite prefixes `{u | ∃ s, u ++ω s ∈ p}`.

## Main results

* `Cslib.ωLanguage.isOpen_iff_exists_hmul_top`: an ω-language is open iff it equals `l * ⊤`.
* `Cslib.ωLanguage.closure_eq_prefixes_omegaLim`: `p.closure = p.prefixes↗ω`.
* `Cslib.ωLanguage.isGδ_iff_exists_omegaLim`: an ω-language is `G_δ` iff it equals `l↗ω`
  [Landweber1969, Staiger1997].
* `Cslib.ωLanguage.map_omegaPow`: `(l^ω).map f = (Language.map f l)^ω`.
* `Cslib.ωLanguage.hmul_mul_omegaPow`: `l * (m * l)^ω = (l * m)^ω` [Staiger1997].
* `Cslib.ωLanguage.pow_omegaPow`: `(l ^ n)^ω = l^ω` for `0 < n`.
* `Cslib.ωLanguage.add_omegaPow`: `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997].

## References

* [L. H. Landweber, *Decision Problems for ω-Automata*][Landweber1969]
* [L. Staiger, *ω-Languages*][Staiger1997]
-/

public section

namespace Cslib.ωLanguage

open Set Filter ωSequence
open scoped Computability ωSequence ωLanguage

variable {α β γ : Type*}

/-! ### Part 1: Preimages, left quotients, and prefixes -/

/-- Pullback of an ω-language along a letter map `f : α → β`. -/
@[expose] def preimage (f : α → β) (p : ωLanguage β) : ωLanguage α :=
  ⟨ωSequence.map f ⁻¹' p.toSet⟩

@[simp]
theorem mem_preimage (f : α → β) (p : ωLanguage β) (s : ωSequence α) :
    s ∈ p.preimage f ↔ s.map f ∈ p :=
  Iff.rfl

@[simp]
theorem preimage_bot (f : α → β) : (⊥ : ωLanguage β).preimage f = ⊥ := rfl

@[simp]
theorem preimage_top (f : α → β) : (⊤ : ωLanguage β).preimage f = ⊤ := rfl

@[simp]
theorem preimage_sup (f : α → β) (p q : ωLanguage β) :
    (p ⊔ q).preimage f = p.preimage f ⊔ q.preimage f := rfl

@[simp]
theorem preimage_inf (f : α → β) (p q : ωLanguage β) :
    (p ⊓ q).preimage f = p.preimage f ⊓ q.preimage f := rfl

@[simp]
theorem preimage_compl (f : α → β) (p : ωLanguage β) :
    pᶜ.preimage f = (p.preimage f)ᶜ := rfl

@[simp]
theorem preimage_id (p : ωLanguage α) : p.preimage id = p :=
  mem_ext fun _ => by simp only [mem_preimage, ωSequence.map_id]

theorem preimage_comp (g : β → γ) (f : α → β) (p : ωLanguage γ) :
    p.preimage (g ∘ f) = (p.preimage g).preimage f := rfl

/-- The preimage of an ω-limit along a letter map is the ω-limit of the word-map preimage. -/
theorem preimage_omegaLim (f : α → β) (l : Language β) :
    (l↗ω).preimage f = (Language.preimage (List.map f) l)↗ω :=
  mem_ext fun _ => by
    simp only [mem_preimage, mem_omegaLim, Language.mem_preimage, extract_eq_take, ← map_take]

/-- Left quotient (state / derivative) `u⁻¹ p = {s | u ++ω s ∈ p}` of an ω-language `p` by a
finite word `u` [Staiger1997]. -/
@[expose] def leftQuot (u : List α) (p : ωLanguage α) : ωLanguage α :=
  ⟨{s | u ++ω s ∈ p}⟩

@[simp]
theorem mem_leftQuot (u : List α) (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.leftQuot u ↔ u ++ω s ∈ p :=
  Iff.rfl

@[simp]
theorem leftQuot_nil (p : ωLanguage α) : p.leftQuot [] = p := rfl

theorem leftQuot_append (u v : List α) (p : ωLanguage α) :
    p.leftQuot (u ++ v) = (p.leftQuot u).leftQuot v :=
  mem_ext fun _ => by simp only [mem_leftQuot, append_append_ωSequence]

@[simp]
theorem leftQuot_bot (u : List α) : (⊥ : ωLanguage α).leftQuot u = ⊥ := rfl

@[simp]
theorem leftQuot_top (u : List α) : (⊤ : ωLanguage α).leftQuot u = ⊤ := rfl

@[simp]
theorem leftQuot_sup (u : List α) (p q : ωLanguage α) :
    (p ⊔ q).leftQuot u = p.leftQuot u ⊔ q.leftQuot u := rfl

@[simp]
theorem leftQuot_inf (u : List α) (p q : ωLanguage α) :
    (p ⊓ q).leftQuot u = p.leftQuot u ⊓ q.leftQuot u := rfl

@[simp]
theorem leftQuot_compl (u : List α) (p : ωLanguage α) :
    pᶜ.leftQuot u = (p.leftQuot u)ᶜ := rfl

/-- The left quotient of an ω-limit `l↗ω` by `u` is the ω-limit of `Language.preimage (u ++ ·) l`
[Staiger1997]. -/
theorem leftQuot_omegaLim (u : List α) (l : Language α) :
    (l↗ω).leftQuot u = (Language.preimage (u ++ ·) l)↗ω := by
  refine mem_ext fun s => ?_
  simp only [mem_leftQuot, mem_omegaLim, Language.mem_preimage, extract_eq_take]
  conv_lhs => rw [← map_add_atTop_eq_nat u.length, frequently_map]
  simp only [Nat.add_comm _ u.length, ← append_take]

/-- The finite-word prefix language `pref(p) = {u | ∃ s, u ++ω s ∈ p}` of an ω-language `p`
[Staiger1997]. -/
@[expose] def prefixes (p : ωLanguage α) : Language α :=
  {u | ∃ s, u ++ω s ∈ p}

@[simp]
theorem mem_prefixes (p : ωLanguage α) (u : List α) :
    u ∈ p.prefixes ↔ ∃ s, u ++ω s ∈ p :=
  Iff.rfl

/-- `p.prefixes` is closed under taking prefixes. -/
theorem prefixes_of_prefix {p : ωLanguage α} {u v : List α} (huv : u <+: v) (hv : v ∈ p.prefixes) :
    u ∈ p.prefixes :=
  match v, huv, hv with
  | _, ⟨w, rfl⟩, ⟨s, hs⟩ => ⟨w ++ω s, append_append_ωSequence u w s ▸ hs⟩

/-! ### Part 2: Cantor topology and ω-limit characterizations -/

/-- Every ω-language of the form `l * ⊤` is open in the Cantor topology [Staiger1997]. -/
theorem isOpen_hmul_top (l : Language α) : IsOpen (l * (⊤ : ωLanguage α)).toSet := by
  refine (ωSequence.isOpen_iff _).mpr fun _ ⟨x, hx, t, _, h⟩ => h ▸ ⟨x.length, fun y => ?_⟩
  change (x ++ω t).take x.length ++ω y ∈ l * (⊤ : ωLanguage α)
  rw [take_append_of_le_length x.length x t le_rfl, List.take_length]
  exact append_mem_hmul hx (mem_top y)

/-- Every open ω-language equals `(pᶜ.prefixes)ᶜ * ⊤`. -/
theorem isOpen_eq_compl_prefixes_compl_hmul_top {p : ωLanguage α} (hp : IsOpen p.toSet) :
    p = (pᶜ.prefixes)ᶜ * (⊤ : ωLanguage α) := by
  refine mem_ext fun s => ⟨fun hs => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff p.toSet).mp hp s hs
    exact ⟨s.take n, fun ⟨y, hy⟩ => hy (hn y), s.drop n, trivial, append_take_drop n s⟩
  · rintro ⟨x, hx, t, -, rfl⟩
    exact not_not.mp fun hnot => hx ⟨t, hnot⟩

/-- An ω-language is open in the Cantor topology iff it has the form `l * ⊤` [Staiger1997]. -/
theorem isOpen_iff_exists_hmul_top (p : ωLanguage α) :
    IsOpen p.toSet ↔ ∃ l : Language α, p = l * (⊤ : ωLanguage α) :=
  ⟨fun hp => ⟨(pᶜ.prefixes)ᶜ, isOpen_eq_compl_prefixes_compl_hmul_top hp⟩,
    fun ⟨l, hl⟩ => hl ▸ isOpen_hmul_top l⟩

/-- Membership in the topological closure `p.closure` is equivalent to having every finite prefix
extend to an element of `p` [Staiger1997]. -/
theorem mem_closure_iff_forall_take_mem_prefixes (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.closure ↔ ∀ n : ℕ, s.take n ∈ p.prefixes := by
  refine mem_closure_iff.trans ⟨fun h n => ?_, fun h U hU hsU => ?_⟩
  · obtain ⟨_, ht, hp⟩ := h (s.cylinder n) (isOpen_cylinder s n) (by simp [cylinder_def])
    obtain ⟨y, rfl⟩ := cylinder_eq_prepend_range s n ▸ ht
    exact ⟨y, hp⟩
  · obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff U).mp hU s hsU
    obtain ⟨y, hy⟩ := h n
    exact ⟨s.take n ++ω y, hn y, hy⟩

/-- The topological closure of any ω-language equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem closure_eq_prefixes_omegaLim (p : ωLanguage α) : p.closure = p.prefixes↗ω := by
  refine mem_ext fun s => ?_
  rw [mem_closure_iff_forall_take_mem_prefixes, mem_omegaLim, frequently_atTop]
  refine ⟨fun h n => ⟨n, le_rfl, by simpa only [extract_eq_take] using h n⟩, fun h n => ?_⟩
  obtain ⟨m, hnm, hm⟩ := h n
  exact prefixes_of_prefix (take_prefix_take_left n m s hnm) (extract_eq_take ▸ hm)

/-- An ω-language is closed (a safety property) iff it equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem isClosed_iff_eq_prefixes_omegaLim (p : ωLanguage α) :
    IsClosed p.toSet ↔ p = p.prefixes↗ω := by
  rw [← closure_eq_prefixes_omegaLim, ← closure_eq_iff_isClosed, eq_comm, ωLanguage.ext_iff]
  rfl

/-- Monotonicity of `omegaLim`. -/
theorem omegaLim_mono {l₁ l₂ : Language α} (h : l₁ ≤ l₂) : l₁↗ω ≤ l₂↗ω :=
  fun _ hs => hs.mono fun _ hm => h hm

/-- The ω-limit distributes over finite unions. -/
theorem omegaLim_add (l m : Language α) : (l + m)↗ω = l↗ω ⊔ m↗ω :=
  mem_ext fun _ => by simp only [mem_omegaLim, mem_sup, Language.mem_add, frequently_or_distrib]

/-- Every open ω-language `l * ⊤` equals the ω-limit of `l * ⊤` (words with a prefix in `l`)
[Staiger1997]. -/
theorem hmul_top_eq_mul_top_omegaLim (l : Language α) :
    l * (⊤ : ωLanguage α) = (l * (⊤ : Language α))↗ω := by
  refine mem_ext fun s => ?_
  rw [mem_hmul, mem_omegaLim, frequently_atTop]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, t, -, rfl⟩ N
    exact ⟨x.length + N, Nat.le_add_left N x.length,
      (extract_eq_take.trans (append_take N x t).symm) ▸ Language.append_mem_mul hx trivial⟩
  · obtain ⟨n, -, x, hx, v, -, hxv⟩ := h 0
    exact ⟨x, hx, v ++ω s.drop n, trivial, by
      rw [← append_append_ωSequence, show x ++ v = s.extract 0 n from hxv,
        extract_eq_take, append_take_drop]⟩

/-- Every ω-limit `l↗ω` is a `G_δ` set in the Cantor topology [Landweber1969, Staiger1997]. -/
theorem isGδ_omegaLim (l : Language α) : IsGδ (l↗ω).toSet := by
  have heq : (l↗ω).toSet = ⋂ n : ℕ, {s : ωSequence α | ∃ m ≥ n, s.extract 0 m ∈ l} := by
    ext s
    simp only [omegaLim_def, mem_ofPred_eq, frequently_atTop, mem_iInter]
  refine heq ▸ IsGδ.iInter_of_isOpen fun n => (ωSequence.isOpen_iff _).mpr ?_
  rintro s ⟨m, hmn, hm⟩
  exact ⟨m, fun y => ⟨m, hmn, by
    simpa only [extract_eq_take, take_append_of_le_length m (s.take m) y (length_take m s).ge,
      take_take, min_self] using hm⟩⟩

/-- **Landweber's topological characterization of `G_δ` ω-languages:** an ω-language is a `G_δ`
set in the Cantor topology iff it is the ω-limit `l↗ω` of some finite-word language `l`
[Landweber1969, Staiger1997]. -/
theorem isGδ_iff_exists_omegaLim (p : ωLanguage α) :
    IsGδ p.toSet ↔ ∃ l : Language α, p = l↗ω := by
  refine ⟨fun hp => ?_, fun ⟨l, hl⟩ => hl ▸ isGδ_omegaLim l⟩
  classical
  obtain ⟨U, hUopen, hpU⟩ := isGδ_iff_eq_iInter_nat.mp hp
  let V (n : ℕ) : Set (ωSequence α) := ⋂ k ≤ n, U k
  have hVopen (n) : IsOpen (V n) := (Set.finite_le_nat n).isOpen_biInter fun k _ => hUopen k
  have hVanti {a b} (hab : a ≤ b) : V b ⊆ V a :=
    fun _ hs => mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hs k (le_trans hk hab)
  have hVinter : p.toSet = ⋂ n, V n := Set.ext fun _ => by
    simp only [hpU, V, mem_iInter]
    exact ⟨fun h _ k _ => h k, fun h k => h k k le_rfl⟩
  let P (s : ωSequence α) (n m : ℕ) : Prop := n ≤ m ∧ (∀ y, s.take m ++ω y ∈ V n) ∧
    ∀ k, n ≤ k → k < m → ¬ ∀ y, s.take k ++ω y ∈ V n
  let l : Language α := {w | ∃ n ≤ w.length, (∀ y, w ++ω y ∈ V n) ∧
    ∀ k, n ≤ k → k < w.length → ¬ ∀ y, w.take k ++ω y ∈ V n}
  have hl_iff (s : ωSequence α) (m : ℕ) : s.take m ∈ l ↔ ∃ n, P s n m :=
    exists_congr fun n => by grind
  refine ⟨l, mem_ext fun s => ?_⟩
  rw [mem_def, hVinter, mem_iInter, mem_omegaLim, frequently_atTop]
  constructor
  · intro hs N
    obtain ⟨r, hr⟩ := (ωSequence.isOpen_iff (V N)).mp (hVopen N) s (hs N)
    have hex : ∃ m, N ≤ m ∧ ∀ y, s.take m ++ω y ∈ V N := ⟨r + N, Nat.le_add_left N r, fun y => by
      simpa only [take_add, append_append_ωSequence] using hr ((s.drop r).take N ++ω y)⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, extract_eq_take.symm ▸ (hl_iff s _).mpr
      ⟨N, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
        fun k hNk hlt htake => Nat.find_min hex hlt ⟨hNk, htake⟩⟩⟩
  · intro hinf N
    have huniq (n) : {m | P s n m}.Subsingleton := fun _ h₁ _ h₂ =>
      le_antisymm (not_lt.mp fun h => h₁.2.2 _ h₂.1 h h₂.2.1)
        (not_lt.mp fun h => h₂.2.2 _ h₁.1 h h₁.2.1)
    obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).biUnion fun n _ => (huniq n).finite).bddAbove
    obtain ⟨m, hmB, hm⟩ := hinf (B + 1)
    obtain ⟨n, hP⟩ := (hl_iff s m).mp (extract_eq_take ▸ hm)
    have hNn : N ≤ n :=
      not_lt.mp fun hlt => not_lt.mpr (hB (mem_biUnion hlt hP)) (Nat.lt_of_succ_le hmB)
    exact hVanti hNn (by simpa only [append_take_drop] using hP.2.1 (s.drop m))

/-! ### Part 3: Letter-map and ω-power algebra -/

@[simp]
theorem map_bot (f : α → β) : (⊥ : ωLanguage α).map f = ⊥ :=
  ωLanguage.ext (image_empty _)

theorem map_sup (f : α → β) (p q : ωLanguage α) : (p ⊔ q).map f = p.map f ⊔ q.map f :=
  ωLanguage.ext (image_union _ _ _)

theorem map_iSup {ι : Sort*} (f : α → β) (p : ι → ωLanguage α) :
    (⨆ i, p i).map f = ⨆ i, (p i).map f :=
  ωLanguage.ext (by simp only [map_def, iSup_def, toSet_ofSet, image_iUnion])

/-- Letter maps distribute over finite-word concatenation `l * p`. -/
theorem map_hmul (f : α → β) (l : Language α) (p : ωLanguage α) :
    (l * p).map f = l.map f * p.map f := by
  refine mem_ext fun s => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩
    exact ⟨x.map f, ⟨x, hx, rfl⟩, t.map f, ⟨t, ht, rfl⟩, (map_append_ωSequence f x t).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨x ++ω t, ⟨x, hx, t, ht, rfl⟩, map_append_ωSequence f x t⟩

/-- Letter maps distribute over ω-powers [Staiger1997]. -/
theorem map_omegaPow [Inhabited α] [Inhabited β] (f : α → β) (l : Language α) :
    (l^ω).map f = (l.map f)^ω := by
  have hflat (xs : ωSequence (List α)) (hpos : ∀ k, 0 < (xs k).length) :
      xs.flatten.map f = (xs.map (List.map f)).flatten := by
    have hcum : (xs.map (List.map f)).cumLen = xs.cumLen := funext fun k => by induction k <;> grind
    ext n
    have hlt := Nat.segment_upper_bound (cumLen_strictMono hpos) rfl n
    have hlo := Nat.segment_lower_bound (cumLen_strictMono hpos) rfl n
    simp only [get_map, flatten_def, hcum] at hlt ⊢
    rw [getElem!_pos _ _ (by grind), getElem!_pos _ _ (by grind), List.getElem_map]
  refine mem_ext fun s => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨xs, rfl, hxs⟩, rfl⟩
    have hpos (k) : 0 < (xs k).length := List.length_pos_iff.mpr (hxs k).2
    exact ⟨xs.map (List.map f), (hflat xs hpos).symm,
      fun k => (Language.mem_sub_one _).mpr
        ⟨⟨xs k, (hxs k).1, rfl⟩, by simpa using ((Language.mem_sub_one _).mp (hxs k)).2⟩⟩
  · rintro ⟨ys, rfl, hys⟩
    choose u hu hmap using fun k => (hys k).1
    have hne (k) : u k ≠ [] := fun h =>
      ((Language.mem_sub_one _).mp (hys k)).2 (by simpa [h] using (hmap k).symm)
    have hpos (k) : 0 < (u k).length := List.length_pos_iff.mpr (hne k)
    exact ⟨(⟨u⟩ : ωSequence (List α)).flatten,
      ⟨⟨u⟩, rfl, fun k => (Language.mem_sub_one _).mpr ⟨hu k, hne k⟩⟩,
      (hflat ⟨u⟩ hpos).trans (congrArg flatten (ωSequence.ext hmap))⟩

/-- Unconditional ω-power rotation law `l * (m * l)^ω = (l * m)^ω` [Staiger1997]. -/
theorem hmul_mul_omegaPow [Inhabited α] (l m : Language α) :
    l * (m * l)^ω = (l * m)^ω := by
  have hle (l m : Language α) : l * (m * l)^ω ≤ (l * m)^ω :=
    omegaPow_coind fun s ⟨u, hu, t₀, ht₀, hst⟩ => by
      subst hst
      obtain ⟨_, h1, t₁, ht₁, rfl⟩ := omegaPow_le_hmul_omegaPow' (m * l) ht₀
      obtain ⟨⟨v₁, hv₁, w₁, hw₁, rfl⟩, hne⟩ := (Language.mem_sub_one _).mp h1
      by_cases huv : u ++ v₁ = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
        obtain ⟨_, ⟨v₂, hv₂, w₂, hw₂, rfl⟩, t₂, ht₂, rfl⟩ := omegaPow_le_hmul_omegaPow (m * l) ht₁
        exact ⟨w₁ ++ v₂, (Language.mem_sub_one _).mpr ⟨Language.append_mem_mul hw₁ hv₂,
            fun h => hne (by simpa using (List.append_eq_nil_iff.mp h).1)⟩,
          w₂ ++ω t₂, append_mem_hmul hw₂ ht₂, by simp⟩
      · exact ⟨u ++ v₁, (Language.mem_sub_one _).mpr ⟨Language.append_mem_mul hu hv₁, huv⟩,
          w₁ ++ω t₁, append_mem_hmul hw₁ ht₁, by simp⟩
  refine le_antisymm (hle l m) ?_
  calc (l * m)^ω ≤ (l * m) * (l * m)^ω := omegaPow_le_hmul_omegaPow _
    _ = l * (m * (l * m)^ω) := mul_hmul
    _ ≤ l * (m * l)^ω := le_hmul_congr le_rfl (hle m l)

/-- Positive-power invariance of ω-powers: `(l ^ n)^ω = l^ω` for `0 < n` [Staiger1997]. -/
theorem pow_omegaPow [Inhabited α] (l : Language α) {n : ℕ} (hn : 0 < n) :
    (l ^ n)^ω = l^ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine le_antisymm
    ((le_omegaPow_congr (Language.kstar_eq_iSup_pow l ▸ le_iSup (l ^ ·) (k + 1))).trans
      (kstar_omegaPow_eq_omegaPow l).le)
    (omegaPow_coind ?_)
  have hpow (m : ℕ) : l ^ m * l^ω = l^ω := by
    induction m <;> simp [pow_succ, mul_hmul, *]
  have hsub : l ^ k * (l - 1) ≤ l ^ (k + 1) - 1 := fun _ ⟨u, hu, v, hv, h⟩ =>
    h ▸ (Language.mem_sub_one _).mpr ⟨pow_succ l k ▸ Language.append_mem_mul hu hv.1,
      fun h0 => ((Language.mem_sub_one _).mp hv).2 (List.append_eq_nil_iff.mp h0).2⟩
  calc l^ω = l ^ k * l^ω := (hpow k).symm
    _ ≤ l ^ k * ((l - 1) * l^ω) := le_hmul_congr le_rfl (omegaPow_le_hmul_omegaPow' l)
    _ = (l ^ k * (l - 1)) * l^ω := mul_hmul.symm
    _ ≤ (l ^ (k + 1) - 1) * l^ω := le_hmul_congr hsub le_rfl

/-- ω-power sum denesting `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997]. -/
theorem add_omegaPow [Inhabited α] (l m : Language α) :
    (l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω := by
  have hlm : l∗ * m ≤ (l + m)∗ :=
    (mul_le_mul' (kstar_mono le_sup_left) (le_sup_right.trans le_kstar)).trans
      (kstar_mul_kstar _).le
  have hq : (l + m)^ω ⊓ ((l∗ * m - 1) * (l + m)^ω)ᶜ ≤ l^ω :=
    omegaPow_coind fun s ⟨hs, hnot⟩ => by
      obtain ⟨u, hu, t, ht, rfl⟩ := omegaPow_le_hmul_omegaPow' (l + m) hs
      obtain ⟨hulm, hune⟩ := (Language.mem_sub_one _).mp hu
      have hul : u ∈ l := hulm.resolve_right fun hum =>
        hnot ⟨u, (Language.mem_sub_one u).mpr
          ⟨by simpa only [List.nil_append] using
            Language.append_mem_mul (Language.nil_mem_kstar l) hum, hune⟩, t, ht, rfl⟩
      refine ⟨u, (Language.mem_sub_one u).mpr ⟨hul, hune⟩, t, ⟨ht, ?_⟩, rfl⟩
      rintro ⟨_, ⟨⟨a, ha, b, hb, rfl⟩, -⟩, t', ht', rfl⟩
      exact hnot ⟨u ++ (a ++ b),
        (Language.mem_sub_one _).mpr ⟨List.append_assoc u a b ▸ Language.append_mem_mul
            ((mul_kstar_le_kstar : l * l∗ ≤ l∗) (Language.append_mem_mul hul ha)) hb,
          fun h => hune (List.append_eq_nil_iff.mp h).1⟩,
        t', ht', by simp⟩
  have hp : (l + m)^ω ⊓ ((l + m)∗ * l^ω)ᶜ ≤ (l∗ * m)^ω :=
    omegaPow_coind fun s ⟨hs, hnot⟩ => by
      obtain ⟨u, hu, t, ht, rfl⟩ := not_not.mp fun hno =>
        hnot ⟨[], Language.nil_mem_kstar _, s, hq ⟨hs, hno⟩, nil_append_ωSequence s⟩
      refine ⟨u, hu, t, ⟨ht, fun ⟨v, hv, t', ht', heq⟩ => hnot ⟨u ++ v,
        kstar_mul_kstar (l + m) ▸ Language.append_mem_mul (hlm hu.1) hv,
        t', ht', heq ▸ append_append_ωSequence u v t'⟩⟩, rfl⟩
  exact le_antisymm (fun s hs => or_iff_not_imp_right.mpr fun h => hp ⟨hs, h⟩)
    (sup_le ((le_omegaPow_congr hlm).trans (kstar_omegaPow_eq_omegaPow _).le)
      ((le_hmul_congr le_rfl (le_omegaPow_congr le_sup_left)).trans
        (kstar_hmul_omegaPow_eq_omegaPow _).le))

/-! ### Boundary and non-vacuity witnesses -/

private example : IsOpen (⊥ : ωLanguage Empty).toSet :=
  (isOpen_iff_exists_hmul_top ⊥).mpr ⟨0, by simp only [zero_hmul]⟩

private example :
    (({[], [true]} : Language Bool) * (({[false]} : Language Bool) * {[], [true]})^ω) =
    (({[], [true]} : Language Bool) * ({[false]} : Language Bool))^ω :=
  hmul_mul_omegaPow _ _

private example : (({[true]} : Language Bool) ^ 2)^ω = ({[true]} : Language Bool)^ω :=
  pow_omegaPow _ (by decide)

end Cslib.ωLanguage
