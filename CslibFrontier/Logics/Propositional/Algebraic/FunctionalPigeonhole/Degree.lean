/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.FiniteType

/-!
# The degree lower bound for the algebraic functional pigeonhole principle

Over every nontrivial commutative ring, with `n ≥ 1` holes and any number of pigeons, polynomial
calculus has no refutation of `algFPHP m n R` of degree at most `⌈n / 2⌉`
(`Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`). This is Theorem 2.9 of the ECCC
preprint TR97-042 of [ImpagliazzoPudlakSgall1999], stated there over a field, whose proof
simplifies that of Theorem 3.1 of [Razborov1998].

## Proof

The proof follows Section 2 of the preprint. Instead of reducing polynomials modulo the ideal of
the collision products and the Boolean axioms, it reads them as functions on the *matching
points*, the Boolean assignments that put every pigeon in at most one hole and every hole under at
most one pigeon.

* A *condition* asks some pigeons to be in no hole (the source's hole `0`) and some to be in a
  given hole. The indicator of the matching points satisfying it is the image of the source's
  basis element `x_a`.
* A *pigeon dance* moves the pigeons of a condition, one after the other, to a higher free hole.
  The lexicographically least dance moves every pigeon to the least such hole, which gives the
  source's Lemma 2.4; its result determines the condition (Lemma 2.7). A condition on at most
  `⌈n / 2⌉` pigeons dances as soon as its pigeons asked into holes do (Lemma 2.6).
* The indicators of the conditions of size at most `d` whose pigeons asked into holes dance span
  those of all conditions of size at most `d`, by rewriting along the dance. For `d ≤ ⌈n / 2⌉`
  the greedy dance maps these conditions injectively to partial matchings, whose indicators are
  linearly independent, so they form a basis (Proposition 2.8).
* The polynomials whose function lies in the span of the basis elements that ask some pigeon to be
  in no hole contain every axiom, are closed under the multiplication rule up to degree
  `⌈n / 2⌉`, and do not contain `1`.

## Main results

* `Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`: every polynomial calculus
  refutation of `algFPHP m n R` has degree at least `⌈n / 2⌉ + 1`.
* `Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHPWithTwins`: twin-variable `PCR`
  transfer of the `⌈n / 2⌉ + 1` degree lower bound to `algFPHPWithTwins m n R` via the
  degree-preserving `PCR → PC` projection of [AlekhnovichBenSassonRazborovWigderson2002, §4.1].

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*, §4.1][AlekhnovichBenSassonRazborovWigderson2002]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [A. A. Razborov, *Lower bounds for the polynomial calculus*][Razborov1998]
-/

namespace Cslib.Logic.PL.Algebraic

open Finset Function MvPolynomial Submodule

variable {m n : ℕ}

/-! ### Conditions on matchings and pigeon dances -/

/-- A condition on where the pigeons are: `⊥` leaves a pigeon free, and any other value is the
hole it is asked into, where the hole `⊥ : WithBot (Fin n)` means no hole. -/
private abbrev Condition (m n : ℕ) := Fin m → WithBot (WithBot (Fin n))

/-- The source's hole `0`: the pigeon is asked to be in no hole. -/
private abbrev noHole : WithBot (WithBot (Fin n)) := ((⊥ : WithBot (Fin n)) : WithBot _)

/-- The value asking a pigeon into the hole `j`. -/
private abbrev hole (j : Fin n) : WithBot (WithBot (Fin n)) := ((j : WithBot (Fin n)) : WithBot _)

private theorem noHole_lt_hole (j : Fin n) : noHole < hole j :=
  WithBot.coe_lt_coe.2 (WithBot.bot_lt_coe j)

private theorem noHole_le {x : WithBot (WithBot (Fin n))} (hx : x ≠ ⊥) : noHole ≤ x := by
  obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.1 hx
  exact WithBot.coe_le_coe.2 bot_le

/-- No two pigeons are asked into the same hole. -/
private def IsMatching (a : Condition m n) : Prop := ∀ i k, a i = a k → noHole < a i → i = k

/-- The number of pigeons about which the condition asks something. -/
private def size (a : Condition m n) : ℕ := #{i | a i ≠ ⊥}

/-- The condition without the pigeons asked to be in no hole. -/
private def hat (a : Condition m n) : Condition m n := fun i => if a i = noHole then ⊥ else a i

/-- `b` results from a pigeon dance on `a` in which the pigeons before `t` have already moved:
every later pigeon of `a` moves to a higher hole that is not occupied by a pigeon still to move,
and no two pigeons end up in the same hole. -/
private structure IsDance (t : ℕ) (a b : Condition m n) : Prop where
  eq_bot_iff : ∀ i, b i = ⊥ ↔ a i = ⊥
  eq_of_lt : ∀ i : Fin m, (i : ℕ) < t → b i = a i
  lt : ∀ i : Fin m, t ≤ i → a i ≠ ⊥ → a i < b i
  free : ∀ i k : Fin m, t ≤ i → i < k → a i ≠ ⊥ → a k ≠ b i
  matching : IsMatching b

/-- In a greedy dance every pigeon moves to the least hole that is free at its turn. -/
private def IsGreedy (a b : Condition m n) : Prop :=
  ∀ i h, a i ≠ ⊥ → a i < h → (∀ k < i, b k ≠ h) → (∀ k, i < k → a k ≠ h) → b i ≤ h

private theorem IsDance.size_eq {a b : Condition m n} {t : ℕ} (h : IsDance t a b) :
    size b = size a :=
  congrArg card (filter_congr fun i _ => not_congr (h.eq_bot_iff i))

/-- Exchanging the hole taken by a pigeon with a lower free one gives another dance. -/
private theorem IsDance.swap {a b : Condition m n} (hb : IsDance 0 a b) {i : Fin m}
    {h : WithBot (WithBot (Fin n))} (hai : a i ≠ ⊥) (hlt : a i < h) (hhb : h < b i)
    (hbefore : ∀ k < i, b k ≠ h) (hafter : ∀ k, i < k → a k ≠ h) :
    IsDance 0 a (Equiv.swap (b i) h ∘ b) := by
  have h0h : noHole < h := (noHole_le hai).trans_lt hlt
  have h0b : noHole < b i := h0h.trans hhb
  have key (x : WithBot (WithBot (Fin n))) : (Equiv.swap (b i) h x = ⊥ ↔ x = ⊥) ∧
      (noHole < Equiv.swap (b i) h x → noHole < x) := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [ne_bot_of_gt h0h, ne_bot_of_gt h0b]
  refine ⟨fun k => (key _).1.trans (hb.eq_bot_iff k), fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun k _ hak => ?_, fun k l _ hkl hak => ?_, fun k l heq h0 => ?_⟩
  · change a k < Equiv.swap (b i) h (b k)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact hb.matching k i h1 (h1 ▸ h0b) ▸ hlt
    · exact (h2 ▸ hb.lt k (Nat.zero_le _) hak).trans hhb
    · exact hb.lt k (Nat.zero_le _) hak
  · change a l ≠ Equiv.swap (b i) h (b k)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact hafter l (hb.matching k i h1 (h1 ▸ h0b) ▸ hkl)
    · have hik : i < k := lt_of_le_of_ne (le_of_not_gt fun hk => hbefore k hk h2)
        fun hki => h1 (hki ▸ rfl)
      exact hb.free i l (Nat.zero_le _) (hik.trans hkl) hai
    · exact hb.free k l (Nat.zero_le _) hkl hak
  · exact hb.matching k l ((Equiv.swap (b i) h).injective heq) ((key _).2 h0)

/-- A condition that dances has a greedy dance: the lexicographically least one. This is Lemma 2.4
of the source. -/
private theorem exists_isDance_isGreedy {a : Condition m n} :
    (∃ b, IsDance 0 a b) → ∃ b, IsDance 0 a b ∧ IsGreedy a b := by
  classical
  rintro ⟨b₀, hb₀⟩
  obtain ⟨b, hb, hmin⟩ := (univ.filter (IsDance 0 a)).exists_min_image toLex
    ⟨b₀, mem_filter.2 ⟨mem_univ _, hb₀⟩⟩
  have hb := (mem_filter.1 hb).2
  refine ⟨b, hb, fun i h hai hlt hbefore hafter => le_of_not_gt fun hhb =>
    (hmin _ (mem_filter.2 ⟨mem_univ _, hb.swap hai hlt hhb hbefore hafter⟩)).not_gt
      ⟨i, fun k hk => Equiv.swap_apply_of_ne_of_ne (fun heq => hk.ne (hb.matching k i heq
          (heq ▸ (noHole_le hai).trans_lt (hlt.trans hhb)))) (hbefore k hk),
        show Equiv.swap (b i) h (b i) < b i from (Equiv.swap_apply_left (b i) h).symm ▸ hhb⟩⟩

private theorem not_lt_of_isGreedy {a a' b : Condition m n} (ha' : IsMatching a')
    (h : IsDance 0 a b) (h' : IsDance 0 a' b) (hg : IsGreedy a b) {i : Fin m}
    (heq : ∀ k, i < k → a k = a' k) : ¬ a i < a' i := fun hlt => by
  have hai : a i ≠ ⊥ := fun h0 =>
    not_lt_bot ((h'.eq_bot_iff i).1 ((h.eq_bot_iff i).2 h0) ▸ hlt)
  have ha'i : a' i ≠ ⊥ := ne_bot_of_gt hlt
  refine (h'.lt i (Nat.zero_le _) ha'i).not_ge
    (hg i (a' i) hai hlt (fun k hk hbk =>
      if hk0 : a' k = ⊥ then ha'i (hbk.symm.trans ((h'.eq_bot_iff k).2 hk0))
      else h'.free k i (Nat.zero_le _) hk hk0 hbk.symm)
    fun k hk hak =>
      have h2 : a' k = a' i := (heq k hk).symm.trans hak
      hk.ne' (ha' k i h2 (h2 ▸ (noHole_le hai).trans_lt hlt)))

/-- The result of a greedy dance determines the condition. This is Lemma 2.7 of the source. -/
private theorem eq_of_isGreedy {a a' b : Condition m n} (ha : IsMatching a) (ha' : IsMatching a')
    (h : IsDance 0 a b) (h' : IsDance 0 a' b) (hg : IsGreedy a b) (hg' : IsGreedy a' b) :
    a = a' := funext fun i => by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    rcases lt_trichotomy (a i) (a' i) with hlt | heq | hlt
    · exact absurd hlt (not_lt_of_isGreedy ha' h h' hg ih)
    · exact heq
    · exact absurd hlt (not_lt_of_isGreedy ha h' h hg' fun k hk => (ih k hk).symm)

/-- A condition on at most `⌈n / 2⌉` pigeons dances if its pigeons asked into holes do. This is
Lemma 2.6 of the source: the other pigeons take holes that the dance does not use. -/
private theorem exists_isDance_of_hat {a : Condition m n} (hs : size a ≤ (n + 1) / 2)
    (h : ∃ b, IsDance 0 (hat a) b) : ∃ b, IsDance 0 a b := by
  classical
  obtain ⟨b, hb⟩ := h
  set Z : Finset (Fin m) := {i | a i = noHole} with hZ
  set D : Finset (Fin m) := {i | hat a i ≠ ⊥} with hD
  set used := D.image (hat a) ∪ D.image b
  set U : Finset (Fin n) := {j | hole j ∉ used}
  have hhat : ∀ i ∉ Z, hat a i = a i := fun i hi => ite_eq_right fun h => hi (by simpa [hZ] using h)
  have hcard : #Z ≤ #U := by
    have hbad : #{j : Fin n | hole j ∈ used} ≤ 2 * #D :=
      (card_le_card_of_injOn hole (t := used) (fun _ hj => (mem_filter.1 hj).2)
        (WithBot.coe_injective.comp WithBot.coe_injective).injOn).trans
        ((card_union_le _ _).trans (two_mul #D ▸ Nat.add_le_add card_image_le card_image_le))
    have hsplit : #{j : Fin n | hole j ∈ used} + #U = n :=
      (card_filter_add_card_filter_not _).trans (by simp)
    have hZD : #Z + #D ≤ size a :=
      (card_union_of_disjoint (disjoint_left.2 fun i _ _ => by simp_all [hat])).symm.trans_le
        (card_le_card (union_subset (fun i _ => by simp_all)
          fun i _ => by by_cases a i = noHole <;> simp_all [hat]))
    omega
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Z) (β := U) (by simpa using hcard)
  have heU : ∀ z, hole (e z : Fin n) ∉ used := fun z => (mem_filter.1 (e z).property).2
  have hDused (k : Fin m) (hk : k ∉ Z) (h0 : a k ≠ ⊥) : a k ∈ used ∧ b k ∈ used :=
    have hkD : k ∈ D := by simpa [hD, hhat k hk] using h0
    ⟨mem_union_left _ (hhat k hk ▸ mem_image_of_mem _ hkD),
      mem_union_right _ (mem_image_of_mem _ hkD)⟩
  have hZa : ∀ i ∈ Z, a i = noHole := fun i hi => (mem_filter.1 hi).2
  have hbbot : ∀ k ∉ Z, (b k = ⊥ ↔ a k = ⊥) := fun k hk => hhat k hk ▸ hb.eq_bot_iff k
  have hnotb {k : Fin m} (hk : k ∉ Z) (z : Z) (heq : hole (e z : Fin n) = b k) : False :=
    heU z (heq ▸ (hDused k hk fun h => WithBot.coe_ne_bot (heq.trans ((hbbot k hk).2 h))).2)
  refine ⟨fun i => if hi : i ∈ Z then hole (e ⟨i, hi⟩ : Fin n) else b i,
    fun i => by by_cases hi : i ∈ Z <;> simp [hi, hZa, hbbot],
    fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun i _ hai => if hi : i ∈ Z then by simp [hi, hZa i hi]
      else by simpa [hi, hhat i hi] using hb.lt i (Nat.zero_le _) (hhat i hi ▸ hai),
    fun i k _ hik hai hak => ?_, fun i k heq h0 => ?_⟩
  · split_ifs at hak with hi
    · have hk : k ∉ Z := fun hk => (noHole_lt_hole _).ne ((hZa k hk).symm.trans hak)
      exact heU _ (hak ▸ (hDused k hk (hak ▸ WithBot.coe_ne_bot)).1)
    · by_cases hk : k ∈ Z
      · exact ((noHole_le hai).trans_lt (hhat i hi ▸ hb.lt i (Nat.zero_le _) (hhat i hi ▸ hai))).ne
          ((hZa k hk).symm.trans hak)
      · exact hb.free i k (Nat.zero_le _) hik (hhat i hi ▸ hai) ((hhat k hk).trans hak)
  · split_ifs at heq h0 with hi hk hk
    · exact congrArg Subtype.val (e.injective (Subtype.ext
        (WithBot.coe_injective (WithBot.coe_injective heq))))
    · exact (hnotb hk _ heq).elim
    · exact (hnotb hi _ heq.symm).elim
    · exact hb.matching i k heq h0

/-! ### Indicators of conditions on the matching points -/

/-- A matching point: every pigeon is in at most one hole, and no hole holds two pigeons. -/
private abbrev Point (m n : ℕ) :=
  {w : Fin m → WithBot (Fin n) // ∀ i k, w i = w k → w i ≠ ⊥ → i = k}

/-- The matching point satisfies the condition. -/
private def Satisfies (w : Point m n) (a : Condition m n) : Prop :=
  ∀ i, a i ≠ ⊥ → a i = (w.val i : WithBot (WithBot (Fin n)))

variable (R : Type*) [CommRing R]

open Classical in
/-- The indicator of the matching points satisfying a condition, the function of the source's
`x_a`. -/
private noncomputable def indicator (a : Condition m n) : Point m n → R :=
  fun w => if Satisfies w a then 1 else 0

/-- Polynomials as functions on the matching points. -/
private noncomputable def ev : MvPolynomial (Fin m × Fin n) R →ₐ[R] (Point m n → R) :=
  AlgHom.pi fun w => aeval fun v => if w.val v.1 = v.2 then 1 else 0

variable {R}

private theorem satisfies_update_iff {a : Condition m n} {i : Fin m}
    {h : WithBot (WithBot (Fin n))} (hi : a i = ⊥ ∨ a i = h) (hh : h ≠ ⊥) (w : Point m n) :
    Satisfies w (update a i h) ↔ Satisfies w a ∧ h = (w.val i : WithBot (WithBot (Fin n))) := by
  refine ⟨fun s => ?_, fun ⟨s, hw⟩ k hk => ?_⟩
  · have hw : h = (w.val i : WithBot (WithBot (Fin n))) := by simpa using s i (by simpa using hh)
    refine ⟨fun k hk => ?_, hw⟩
    rcases eq_or_ne k i with rfl | hki
    · exact (hi.resolve_left hk).trans hw
    · simpa [update_of_ne hki] using s k (by rwa [update_of_ne hki])
  · rcases eq_or_ne k i with rfl | hki
    · rwa [update_self]
    · exact (update_of_ne hki ..).trans (s k (by rwa [update_of_ne hki] at hk))

private theorem satisfies_single_iff {i : Fin m} {h : WithBot (WithBot (Fin n))} (hh : h ≠ ⊥)
    (w : Point m n) :
    Satisfies w (update ⊥ i h) ↔ h = (w.val i : WithBot (WithBot (Fin n))) :=
  (satisfies_update_iff (.inl rfl) hh w).trans (and_iff_right fun _ hk => absurd rfl hk)

private theorem indicator_bot : indicator R (⊥ : Condition m n) = 1 :=
  funext fun _ => ite_eq_left fun _ hi => absurd rfl hi

/-- The product with the indicator of a single request. -/
private theorem indicator_mul_single (a : Condition m n) (i : Fin m)
    {h : WithBot (WithBot (Fin n))} (hh : h ≠ ⊥) :
    indicator R a * indicator R (update ⊥ i h) =
      if a i = ⊥ ∨ a i = h then indicator R (update a i h) else 0 := by
  classical
  funext w
  split_ifs with hi
  · simp only [indicator, Pi.mul_apply, satisfies_single_iff hh, satisfies_update_iff hi hh]
    split_ifs <;> simp_all
  · simp only [indicator, Pi.mul_apply, satisfies_single_iff hh, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (.inr ((h1 i fun h0 => hi (.inl h0)).trans h2.symm)) hi
    all_goals simp

private theorem indicator_update_bot_mul (a : Condition m n) (i : Fin m)
    {h : WithBot (WithBot (Fin n))} (hh : h ≠ ⊥) :
    indicator R (update a i ⊥) * indicator R (update ⊥ i h) = indicator R (update a i h) := by
  rw [indicator_mul_single _ _ hh, ite_eq_left (.inl (update_self ..)), update_idem]

private theorem indicator_eq_mul_single {a : Condition m n} {i : Fin m} (hi : a i ≠ ⊥) :
    indicator R a = indicator R (update a i ⊥) * indicator R (update ⊥ i (a i)) := by
  rw [indicator_update_bot_mul _ _ hi, update_eq_self]

/-- A pigeon is in no hole exactly when it is in none of the holes. -/
private theorem indicator_single_noHole (i : Fin m) :
    indicator R (update ⊥ i (noHole (n := n))) = 1 - ∑ j, indicator R (update ⊥ i (hole j)) := by
  classical
  funext w
  simp only [indicator, Pi.sub_apply, Pi.one_apply, Finset.sum_apply,
    satisfies_single_iff WithBot.coe_ne_bot, WithBot.coe_inj]
  cases w.val i using WithBot.recBotCoe <;> simp [eq_comm]

/-- No matching point satisfies a condition asking two pigeons into the same hole. -/
private theorem indicator_eq_zero {a : Condition m n} (ha : ¬ IsMatching a) :
    indicator R a = 0 := by
  classical
  funext w
  refine ite_eq_right fun s => ha fun i k heq h0 =>
    w.property i k (WithBot.coe_injective ((s i (ne_bot_of_gt h0)).symm.trans
      (heq.trans (s k (heq ▸ ne_bot_of_gt h0)))))
      fun hw => h0.ne' ((s i (ne_bot_of_gt h0)).trans (congrArg WithBot.some hw))

/-- Reducing every request for no hole, a family of submodules that contains the indicators of the
partial matchings contains all indicators. -/
private theorem indicator_mem_of_matchings (M : ℕ → Submodule R (Point m n → R)) (hM : Monotone M)
    (h : ∀ c : Condition m n, IsMatching c → (∀ i, c i ≠ noHole) → indicator R c ∈ M (size c))
    (a : Condition m n) : indicator R a ∈ M (size a) := by
  classical
  induction hz : #{i | a i = noHole} using Nat.strong_induction_on generalizing a with
  | _ z ih =>
    by_cases hp : ∀ i, a i ≠ noHole
    · by_cases hm : IsMatching a
      · exact h a hm hp
      · exact (indicator_eq_zero (R := R) hm).symm ▸ zero_mem _
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hai : a i ≠ ⊥ := hi ▸ WithBot.coe_ne_bot
    have fewer (x : WithBot (WithBot (Fin n))) (hx : x ≠ noHole) :
        #{k | update a i x k = noHole} < z :=
      hz ▸ card_lt_card ((ssubset_iff_of_subset fun k hk => by
        by_cases hki : k = i <;> simp_all).2 ⟨i, by simp [hi], by simp [hx]⟩)
    have hsize (j : Fin n) : size (update a i (hole j)) = size a :=
      congrArg card (filter_congr fun k _ => by by_cases hki : k = i <;> simp [hki, hai])
    have hexp : indicator R a =
        indicator R (update a i ⊥) - ∑ j, indicator R (update a i (hole j)) := by
      rw [indicator_eq_mul_single hai, hi, indicator_single_noHole, mul_sub, mul_one,
        Finset.mul_sum]
      exact congrArg _ (sum_congr rfl fun j _ => indicator_update_bot_mul a i WithBot.coe_ne_bot)
    have hle : size (update a i ⊥) ≤ size a :=
      card_le_card fun k hk => by by_cases hki : k = i <;> simp_all
    rw [hexp]
    exact sub_mem (hM hle (ih _ (fewer _ WithBot.bot_ne_coe) _ rfl))
      (sum_mem fun j _ => hsize j ▸ ih _ (fewer _ (noHole_lt_hole j).ne') _ rfl)

/-! ### The basis of Proposition 2.8 -/

open Classical in
/-- The conditions of size at most `k` whose pigeons asked into holes dance, the index set of the
source's `B_k`. -/
private noncomputable def dancing (m n k : ℕ) : Finset (Condition m n) :=
  {a | IsMatching a ∧ size a ≤ k ∧ ∃ b, IsDance 0 (hat a) b}

open Classical in
/-- The partial matchings of size at most `k`, the index set of the source's `T_k`. -/
private noncomputable def matchings (m n k : ℕ) : Finset (Condition m n) :=
  {a | IsMatching a ∧ (∀ i, a i ≠ noHole) ∧ size a ≤ k}

private theorem mem_dancing {k : ℕ} {a : Condition m n} :
    a ∈ dancing m n k ↔ IsMatching a ∧ size a ≤ k ∧ ∃ b, IsDance 0 (hat a) b := by
  classical simp [dancing]

private theorem mem_matchings {k : ℕ} {a : Condition m n} :
    a ∈ matchings m n k ↔ IsMatching a ∧ (∀ i, a i ≠ noHole) ∧ size a ≤ k := by
  classical simp [matchings]

variable (R) in
/-- The span of the indicators of the source's `B_k`. -/
private noncomputable def basisSpan (m n k : ℕ) : Submodule R (Point m n → R) :=
  span R (indicator R '' dancing m n k)

variable (R) in
/-- The span of the indicators of the elements of `B_k` that ask some pigeon into no hole, the
source's `B_k - T_k`. -/
private noncomputable def noHoleSpan (m n k : ℕ) : Submodule R (Point m n → R) :=
  span R (indicator R '' {a | a ∈ dancing m n k ∧ ∃ i, a i = noHole})

private theorem dancing_mono : Monotone (dancing m n) := fun _ _ hkl _ ha =>
  have ⟨h1, h2, h3⟩ := mem_dancing.1 ha
  mem_dancing.2 ⟨h1, h2.trans hkl, h3⟩

private theorem basisSpan_mono : Monotone (basisSpan R m n) := fun _ _ hkl =>
  span_mono (Set.image_mono (coe_subset.2 (dancing_mono hkl)))

private theorem noHoleSpan_mono : Monotone (noHoleSpan R m n) := fun _ _ hkl =>
  span_mono (Set.image_mono fun _ ha => ⟨dancing_mono hkl ha.1, ha.2⟩)

private theorem noHoleSpan_le_basisSpan (k : ℕ) : noHoleSpan R m n k ≤ basisSpan R m n k :=
  span_mono (Set.image_mono fun _ ha => mem_coe.2 ha.1)

private theorem size_update_le (a : Condition m n) (i : Fin m) (x : WithBot (WithBot (Fin n))) :
    size (update a i x) ≤ size a + 1 :=
  (card_le_card fun k hk => by by_cases hki : k = i <;> simp_all).trans (card_insert_le i _)

private theorem size_update_bot {a : Condition m n} {i : Fin m} (hi : a i ≠ ⊥) :
    size (update a i ⊥) + 1 = size a := by
  have h : ({k | update a i ⊥ k ≠ ⊥} : Finset (Fin m)) = ({k | a k ≠ ⊥} : Finset _).erase i := by
    ext k
    by_cases hki : k = i <;> simp [hki]
  rw [size, h, card_erase_add_one (by simpa using hi), size]

private theorem isMatching_update {a : Condition m n} (ha : IsMatching a) (i : Fin m)
    {x : WithBot (WithBot (Fin n))} (hx : ¬ noHole < x) : IsMatching (update a i x) := by
  intro k l heq h0
  rcases eq_or_ne k i with rfl | hki
  · exact absurd (by simpa using h0) hx
  rcases eq_or_ne l i with rfl | hli
  · exact absurd (by simpa [heq] using h0) hx
  exact ha k l (by simpa [hki, hli] using heq) (by simpa [hki] using h0)

/-- Asking one more pigeon into no hole turns the span of `B_k` into the span of the elements of
`B_(k+1)` with such a pigeon. -/
private theorem mul_single_noHole_mem {k : ℕ} {f : Point m n → R} (hf : f ∈ basisSpan R m n k)
    (i : Fin m) : f * indicator R (update ⊥ i noHole) ∈ noHoleSpan R m n (k + 1) := by
  refine (span_le (p := (noHoleSpan R m n (k + 1)).comap
      (LinearMap.mulRight R (indicator R (update ⊥ i noHole))))).2 ?_ hf
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨hm, hs, b, hb⟩ := mem_dancing.1 ha
  rw [SetLike.mem_coe, mem_comap, LinearMap.mulRight_apply,
    indicator_mul_single _ _ WithBot.coe_ne_bot]
  split_ifs with hi
  · have hhat : hat (update a i noHole) = hat a := funext fun l => by
      rcases eq_or_ne l i with rfl | hli
      · rcases hi with h | h <;> simp [hat, h]
      · simp [hat, update_of_ne hli]
    exact subset_span ⟨_, ⟨mem_dancing.2 ⟨isMatching_update hm i (lt_irrefl _),
      (size_update_le ..).trans (Nat.succ_le_succ hs), b, hhat ▸ hb⟩, i, update_self ..⟩, rfl⟩
  · exact zero_mem _

private theorem isDance_of_eq_bot {e b : Condition m n} {i : Fin m} (hi : e i = ⊥)
    (h : IsDance (i + 1) e b) : IsDance i e b :=
  have later (k : Fin m) (hk : (i : ℕ) ≤ k) (h0 : e k ≠ ⊥) : (i : ℕ) + 1 ≤ k :=
    Nat.succ_le_of_lt (lt_of_le_of_ne hk fun heq => h0 (Fin.ext heq ▸ hi))
  ⟨h.eq_bot_iff, fun k hk => h.eq_of_lt k (hk.trans (Nat.lt_succ_self _)),
    fun k hk h0 => h.lt k (later k hk h0) h0,
    fun k l hk hkl h0 => h.free k l (later k hk h0) hkl h0, h.matching⟩

/-- Moving the next pigeon to a higher free hole turns a dance from the new position into a dance
from the old one. -/
private theorem isDance_of_update {e b : Condition m n} {i : Fin m}
    {x : WithBot (WithBot (Fin n))} (hi : e i ≠ ⊥) (hx : e i < x) (hfree : ∀ k, i < k → e k ≠ x)
    (h : IsDance (i + 1) (update e i x) b) : IsDance i e b := by
  have hbi : b i = x := by rw [h.eq_of_lt i (Nat.lt_succ_self _), update_self]
  have bot (k : Fin m) : update e i x k = ⊥ ↔ e k = ⊥ := by
    by_cases hki : k = i <;> simp [hki, ne_bot_of_gt hx, hi]
  refine ⟨fun k => (h.eq_bot_iff k).trans (bot k),
    fun k hk => by
      rw [h.eq_of_lt k (hk.trans (Nat.lt_succ_self _)), update_of_ne (Fin.ne_of_lt hk)],
    fun k hk h0 => ?_, fun k l hk hkl h0 => ?_, h.matching⟩
  · rcases eq_or_lt_of_le (show i ≤ k from hk) with rfl | hlt
    · rwa [hbi]
    · simpa only [update_of_ne hlt.ne'] using h.lt k (Nat.succ_le_of_lt hlt) (mt (bot k).1 h0)
  · rcases eq_or_lt_of_le (show i ≤ k from hk) with rfl | hlt
    · exact hbi.symm ▸ hfree l hkl
    · simpa only [update_of_ne (hlt.trans hkl).ne'] using
        h.free k l (Nat.succ_le_of_lt hlt) hkl (mt (bot k).1 h0)

/-- The rewriting rule of the proof of Proposition 2.8: pigeon `i` is in hole `j` exactly when it
is neither in no hole nor in another hole. -/
private theorem indicator_eq_sub_sub_sum {e : Condition m n} {i : Fin m} {j : Fin n}
    (hj : e i = hole j) :
    indicator R e = indicator R (update e i ⊥) -
      indicator R (update e i ⊥) * indicator R (update ⊥ i noHole) -
      ∑ k ∈ univ.erase j, indicator R (update e i (hole k)) := by
  classical
  conv_lhs => rw [← update_eq_self i e, hj, ← indicator_update_bot_mul e i WithBot.coe_ne_bot]
  have hsum : indicator R (update ⊥ i (hole j)) = 1 - indicator R (update ⊥ i noHole) -
      ∑ k ∈ univ.erase j, indicator R (update ⊥ i (hole k)) := by
    rw [indicator_single_noHole, ← add_sum_erase _ _ (mem_univ j)]
    ring
  rw [hsum, mul_sub, mul_sub, mul_one, Finset.mul_sum]
  simp only [indicator_update_bot_mul e i WithBot.coe_ne_bot]

/-- The inner induction of the spanning half of Proposition 2.8, over the pigeon whose turn it is:
a partial matching reached from `c`, from which the dance cannot be completed, is spanned. -/
private theorem indicator_mem_of_not_isDance {c : Condition m n}
    (ih : ∀ e : Condition m n, toColex e < toColex c → IsMatching e → (∀ i, e i ≠ noHole) →
      indicator R e ∈ basisSpan R m n (size e)) (k t : ℕ) (hk : t + k = m)
    (e : Condition m n) (he : IsMatching e) (hp : ∀ i, e i ≠ noHole)
    (hbot : ∀ i, e i = ⊥ ↔ c i = ⊥) (hec : ∀ i : Fin m, t ≤ i → e i = c i)
    (hd : ¬ ∃ b, IsDance t e b) : indicator R e ∈ basisSpan R m n (size c) := by
  classical
  induction k generalizing t e with
  | zero =>
    refine absurd ⟨e, fun _ => Iff.rfl, fun _ _ => rfl, fun i hi => ?_, fun i _ hi => ?_, he⟩ hd
      <;> exact absurd i.isLt (by omega)
  | succ k ihk =>
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, (i : ℕ) = t := ⟨⟨t, by omega⟩, rfl⟩
    by_cases h0 : e i = ⊥
    · exact ihk (i + 1) (by omega) e he hp hbot (fun l hl => hec l (by omega))
        fun ⟨b, hb⟩ => hd ⟨b, isDance_of_eq_bot h0 hb⟩
    obtain ⟨j, hj⟩ : ∃ j, e i = hole j := by
      obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 h0
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hy.symm (hp i)
      | coe j => exact ⟨j, hy.symm⟩
    have hsize : size e = size c := congrArg card (filter_congr fun l _ => not_congr (hbot l))
    have below : ∀ x < e i, toColex (update e i x) < toColex c := fun x hx =>
      ⟨i, fun l (hl : i < l) => (update_of_ne hl.ne' ..).trans (hec l (Fin.val_fin_le.2 hl.le)),
        show update e i x i < c i by rwa [update_self, ← hec i le_rfl]⟩
    have hs' := size_update_bot h0
    have hlow := ih _ (below ⊥ (bot_lt_iff_ne_bot.2 h0)) (isMatching_update he i not_lt_bot)
      fun l => by by_cases hl : l = i <;> simp [hl, hp]
    rw [indicator_eq_sub_sub_sum hj]
    refine sub_mem (sub_mem (basisSpan_mono (by omega) hlow)
        (basisSpan_mono (by omega) (noHoleSpan_le_basisSpan _ (mul_single_noHole_mem hlow i))))
      (sum_mem fun l hl => if hm : IsMatching (update e i (hole l)) then ?_
        else (indicator_eq_zero (R := R) hm).symm ▸ zero_mem _)
    have hbot' (r : Fin m) : update e i (hole l) r = ⊥ ↔ e r = ⊥ := by
      by_cases hr : r = i <;> simp [hr, h0]
    have hp'' (r : Fin m) : update e i (hole l) r ≠ noHole := by
      by_cases hr : r = i <;> simp [hr, hp, (noHole_lt_hole l).ne']
    have hs'' : size (update e i (hole l)) = size c :=
      (congrArg card (filter_congr fun r _ => not_congr (hbot' r))).trans hsize
    rcases lt_trichotomy (hole l) (e i) with hlt | heq | hlt
    · exact hs'' ▸ ih _ (below _ hlt) hm hp''
    · exact absurd (WithBot.coe_injective (WithBot.coe_injective (heq.trans hj)))
        (ne_of_mem_erase hl)
    exact ihk (i + 1) (by omega) _ hm hp'' (fun r => (hbot' r).trans (hbot r))
      (fun r hr => (update_of_ne (Fin.ne_of_gt (by omega)) ..).trans (hec r (by omega)))
      fun ⟨b, hb⟩ => hd ⟨b, isDance_of_update h0 hlt (fun r hr heq =>
        hr.ne' (hm r i (by simp [hr.ne', heq]) (by simp [hr.ne', heq]))) hb⟩

/-- The spanning half of Proposition 2.8 of the source, by induction on partial matchings in
colexicographic order. -/
private theorem indicator_mem_basisSpan_of_matching (c : Condition m n) (hc : IsMatching c)
    (hp : ∀ i, c i ≠ noHole) : indicator R c ∈ basisSpan R m n (size c) := by
  induction c using (Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (toColex : Condition m n → _))).induction with
  | _ c ih =>
    by_cases hd : ∃ b, IsDance 0 c b
    · have hhat : hat c = c := funext fun i => ite_eq_right (hp i)
      exact subset_span ⟨c, mem_dancing.2 ⟨hc, le_rfl, hhat.symm ▸ hd⟩, rfl⟩
    · exact indicator_mem_of_not_isDance (fun e he => ih e he) m 0 (Nat.zero_add _) c hc hp
        (fun _ => Iff.rfl) (fun _ _ => rfl) hd

private theorem indicator_mem_basisSpan (a : Condition m n) :
    indicator R a ∈ basisSpan R m n (size a) :=
  indicator_mem_of_matchings _ basisSpan_mono indicator_mem_basisSpan_of_matching a

private theorem mul_single_mem_basisSpan {k : ℕ} {f : Point m n → R} (hf : f ∈ basisSpan R m n k)
    (i : Fin m) {x : WithBot (WithBot (Fin n))} (hx : x ≠ ⊥) :
    f * indicator R (update ⊥ i x) ∈ basisSpan R m n (k + 1) := by
  refine (span_le (p := (basisSpan R m n (k + 1)).comap
      (LinearMap.mulRight R (indicator R (update ⊥ i x))))).2 ?_ hf
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, mem_comap, LinearMap.mulRight_apply, indicator_mul_single _ _ hx]
  split_ifs
  · exact basisSpan_mono ((size_update_le ..).trans
      (Nat.succ_le_succ (mem_dancing.1 ha).2.1)) (indicator_mem_basisSpan _)
  · exact zero_mem _

/-- The indicators of distinct partial matchings are linearly independent: at the point of a
partial matching, only its subsets are nonzero. -/
private theorem linearIndependent_indicator_matchings (k : ℕ) :
    LinearIndependent R fun c : matchings m n k => indicator R (c : Condition m n) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg c => ?_
  induction hs : size c.val using Nat.strong_induction_on generalizing c with
  | _ s ih =>
    obtain ⟨hm, hp, -⟩ := mem_matchings.1 c.property
    have hw (i : Fin m) (hi : c.val i ≠ ⊥) :
        ((WithBot.unbotD ⊥ (c.val i) : WithBot (Fin n)) : WithBot (WithBot (Fin n))) = c.val i := by
      obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hi
      simp [← hy]
    let w : Point m n := ⟨fun i => WithBot.unbotD ⊥ (c.val i), fun i k heq h0 =>
      have hi : c.val i ≠ ⊥ := fun h => h0 (by simp [h])
      have hk : c.val k ≠ ⊥ := fun h => h0 (heq.trans (by simp [h]))
      hm i k ((hw i hi).symm.trans ((congrArg WithBot.some heq).trans (hw k hk)))
        (lt_of_le_of_ne (noHole_le hi) (hp i).symm)⟩
    have hgw := congrFun hg w
    rw [Finset.sum_apply, sum_eq_single_of_mem c (mem_univ c) fun c' _ hne => ?_] at hgw
    · simpa [indicator, show Satisfies w c.val from fun i hi => (hw i hi).symm] using hgw
    by_cases hc' : Satisfies w c'.val
    swap
    · simp [indicator, ite_eq_right hc']
    have sub (i : Fin m) (hi : c'.val i ≠ ⊥) : c.val i ≠ ⊥ ∧ c'.val i = c.val i :=
      have hi0 : c.val i ≠ ⊥ := fun h =>
        (mem_matchings.1 c'.property).2.1 i (by simpa [w, h] using hc' i hi)
      ⟨hi0, (hc' i hi).trans (hw i hi0)⟩
    have hlt : size c'.val < s := hs ▸ card_lt_card ((ssubset_iff_of_subset fun i hi => by
      simpa using (sub i (by simpa using hi)).1).2 <| by
        by_contra! hsub
        exact hne (Subtype.ext (funext fun i => by
          by_cases hi : c'.val i = ⊥
          · exact hi.trans (Eq.symm (by_contra fun h0 =>
              (by simpa using hsub i (by simpa using h0) : c'.val i ≠ ⊥) hi))
          · exact (sub i hi).2)))
    rw [Pi.smul_apply, ih _ hlt c' rfl, zero_smul]

/-- The greedy dance maps the source's `B_k` injectively into `T_k`, for `k ≤ ⌈n / 2⌉`. -/
private theorem card_dancing_le {k : ℕ} (hk : k ≤ (n + 1) / 2) :
    #(dancing m n k) ≤ #(matchings m n k) := by
  have hex : ∀ a ∈ dancing m n k, ∃ b, IsDance 0 a b ∧ IsGreedy a b := fun a ha =>
    have ⟨_, hs, hd⟩ := mem_dancing.1 ha
    exists_isDance_isGreedy (exists_isDance_of_hat (hs.trans hk) hd)
  choose! D hD hG using hex
  refine card_le_card_of_injOn D (fun a ha =>
    mem_matchings.2 ⟨(hD a ha).matching, fun i hi =>
      have h0 : a i ≠ ⊥ := fun h0 => WithBot.bot_ne_coe (((hD a ha).eq_bot_iff i).2 h0 ▸ hi)
      ((noHole_le h0).trans_lt ((hD a ha).lt i (Nat.zero_le _) h0)).ne' hi,
      (hD a ha).size_eq.trans_le (mem_dancing.1 ha).2.1⟩)
    fun a ha a' ha' h => eq_of_isGreedy (mem_dancing.1 ha).1 (mem_dancing.1 ha').1 (hD a ha)
      (h ▸ hD a' ha') (hG a ha) (h ▸ hG a' ha')

/-- Proposition 2.8 of the source: for `k ≤ ⌈n / 2⌉` the indicators of `B_k` are linearly
independent. -/
private theorem linearIndependent_indicator_dancing [Nontrivial R] {k : ℕ} (hk : k ≤ (n + 1) / 2) :
    LinearIndependent R fun a : dancing m n k => indicator R (a : Condition m n) := by
  have heq : basisSpan R m n k =
      span R (Set.range fun c : matchings m n k => indicator R (c : Condition m n)) := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      refine span_mono ?_ (indicator_mem_of_matchings
        (fun l => span R (indicator R '' matchings m n l))
        (fun _ _ h => span_mono (Set.image_mono fun c hc =>
          have hc' := mem_matchings.1 hc
          mem_matchings.2 ⟨hc'.1, hc'.2.1, hc'.2.2.trans h⟩))
        (fun c hc hp => subset_span ⟨c, mem_matchings.2 ⟨hc, hp, le_rfl⟩, rfl⟩) a)
      rintro _ ⟨c, hc, rfl⟩
      have hc' := mem_matchings.1 hc
      exact ⟨⟨c, mem_matchings.2 ⟨hc'.1, hc'.2.1, hc'.2.2.trans (mem_dancing.1 ha).2.1⟩⟩, rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact basisSpan_mono (mem_matchings.1 c.property).2.2 (indicator_mem_basisSpan _)
  have hmem : ∀ a : dancing m n k, indicator R (a : Condition m n) ∈ basisSpan R m n k :=
    fun a => subset_span ⟨a, a.property, rfl⟩
  refine LinearIndependent.map' (v := fun a => (⟨_, hmem a⟩ : basisSpan R m n k))
    (linearIndependent_of_top_le_span_of_card_le_finrank
      ((span_range_subtype_eq_top_iff _ hmem).2
        (congrArg (span R) (Set.image_eq_range _ _).symm)).ge ?_) _ (ker_subtype _)
  rw [heq, finrank_span_eq_card (linearIndependent_indicator_matchings k),
    Fintype.card_coe, Fintype.card_coe]
  exact card_dancing_le hk

/-- An element of the span of `B_l` that lies in the span of `B_k - T_k` lies in the span of
`B_l - T_l`, for `l ≤ k ≤ ⌈n / 2⌉`. -/
private theorem mem_noHoleSpan_of_mem [Nontrivial R] {k l : ℕ} (hk : k ≤ (n + 1) / 2)
    (hl : l ≤ k) {f : Point m n → R} (hz : f ∈ noHoleSpan R m n k)
    (hf : f ∈ basisSpan R m n l) : f ∈ noHoleSpan R m n l := by
  set v := fun a : dancing m n k => indicator R (a : Condition m n)
  set Z : Set (dancing m n k) := {a | ∃ i, a.val i = noHole}
  set L : Set (dancing m n k) := {a | size a.val ≤ l}
  have hZ : noHoleSpan R m n k = span R (v '' Z) :=
    congrArg (span R) (Set.ext fun _ =>
      ⟨fun ⟨a, ⟨ha, h⟩, he⟩ => ⟨⟨a, ha⟩, h, he⟩, fun ⟨a, h, he⟩ => ⟨a, ⟨a.property, h⟩, he⟩⟩)
  have hL : basisSpan R m n l ≤ span R (v '' L) :=
    span_mono fun _ ⟨a, ha, he⟩ => ⟨⟨a, dancing_mono hl ha⟩, (mem_dancing.1 ha).2.1, he⟩
  have hLZ : span R (v '' (L ∩ Z)) ≤ noHoleSpan R m n l :=
    span_mono fun _ ⟨a, ⟨hs, h⟩, he⟩ =>
      ⟨a, ⟨mem_dancing.2 ⟨(mem_dancing.1 a.property).1, hs,
        (mem_dancing.1 a.property).2.2⟩, h⟩, he⟩
  have hf' := hL hf
  rw [← Set.inter_union_sdiff L Z, Set.image_union, span_union, Submodule.mem_sup] at hf'
  obtain ⟨q, hq, r, hr, rfl⟩ := hf'
  have hrZ : r ∈ span R (v '' Z) := by
    have := sub_mem (hZ ▸ hz) (span_mono (Set.image_mono Set.inter_subset_right) hq)
    rwa [add_sub_cancel_left] at this
  have hr0 : r = 0 := disjoint_def.1 ((linearIndependent_indicator_dancing hk).disjoint_span_image
    (Set.disjoint_sdiff_right : Disjoint Z (L \ Z))) r hrZ hr
  rw [hr0, add_zero]
  exact hLZ hq

/-! ### The lower bound -/

private theorem ev_X (v : Fin m × Fin n) :
    ev R (X v) = indicator R (update ⊥ v.1 (hole v.2)) := by
  classical
  funext w
  simp [ev, indicator, satisfies_single_iff WithBot.coe_ne_bot, eq_comm]

/-- A polynomial of degree `k` is a function in the span of `B_k`. -/
private theorem ev_mem_basisSpan (p : MvPolynomial (Fin m × Fin n) R) :
    ev R p ∈ basisSpan R m n p.totalDegree := by
  classical
  have mono (s : Fin m × Fin n →₀ ℕ) : ev R (monomial s 1) ∈ basisSpan R m n s.degree := by
    rw [← Finsupp.toMultiset_toFinsupp s]
    induction Finsupp.toMultiset s using Multiset.induction_on with
    | empty =>
      simpa [indicator_bot, size] using indicator_mem_basisSpan (R := R) (⊥ : Condition m n)
    | cons v s ih =>
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
        monomial_single_add, pow_one, map_mul, mul_comm, ev_X, map_add, Finsupp.degree_single,
        Nat.add_comm]
      exact mul_single_mem_basisSpan ih _ WithBot.coe_ne_bot
  rw [show ev R p = ∑ s ∈ p.support, ev R (monomial s (p.coeff s)) by rw [← map_sum, ← p.as_sum]]
  refine sum_mem fun s hs => ?_
  rw [show monomial s (p.coeff s) = p.coeff s • monomial s 1 by
      rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  exact smul_mem _ _ (basisSpan_mono (le_totalDegree hs) (mono s))

/-- Every axiom of `algFPHP m n R` is a function in the span of `B_1 - T_1`. -/
private theorem ev_mem_noHoleSpan_one {f : MvPolynomial (Fin m × Fin n) R}
    (hf : f ∈ algFPHP m n R) : ev R f ∈ noHoleSpan R m n 1 := by
  classical
  have collide (v v' : Fin m × Fin n) (hne : v ≠ v') (h : v.1 = v'.1 ∨ v.2 = v'.2) :
      ev R (X v * X v') = 0 := funext fun w => by
    simp only [map_mul, ev, AlgHom.pi_apply, aeval_X, Pi.zero_apply]
    split_ifs with h1 h2
    · rcases h with h | h
      · exact absurd (Prod.ext h (WithBot.coe_injective (h1.symm.trans (h ▸ h2)))) hne
      · exact absurd
          (Prod.ext (w.property _ _ (h1.trans (h ▸ h2.symm)) (h1 ▸ WithBot.coe_ne_bot)) h) hne
    all_goals simp
  rcases mem_algFPHP.1 hf with h | ⟨v, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨i, j, j', hj, rfl⟩ | ⟨i, i', j, hi, rfl⟩
    · rw [show ev R (algPHPPigeonPoly i) = 1 * indicator R (update ⊥ i (noHole (n := n))) by
        simp [algPHPPigeonPoly, sumEqOnePoly, ev_X, indicator_single_noHole]]
      exact mul_single_noHole_mem (k := 0)
        (by simpa [indicator_bot, size] using
          indicator_mem_basisSpan (R := R) (⊥ : Condition m n)) i
    · exact (collide (i, j) (i, j') (by simp [hj.ne]) (.inl rfl)).symm ▸ zero_mem _
    · exact (collide (i, j) (i', j) (by simp [hi.ne]) (.inr rfl)).symm ▸ zero_mem _
  · rw [show ev R (boolAxiom v : MvPolynomial (Fin m × Fin n) R) = 0 from funext fun w => by
      simp only [boolAxiom, map_sub, map_pow, ev, AlgHom.pi_apply, aeval_X, Pi.zero_apply]
      split_ifs <;> simp]
    exact zero_mem _

/-- The multiplication rule preserves the span of `B_d - T_d` in degree `d ≤ ⌈n / 2⌉`. -/
private theorem ev_X_mul_mem_noHoleSpan [Nontrivial R] {d : ℕ} (hd : d ≤ (n + 1) / 2)
    (v : Fin m × Fin n) {p : MvPolynomial (Fin m × Fin n) R} (hp : ev R p ∈ noHoleSpan R m n d)
    (hdeg : (X v * p).totalDegree ≤ d) : ev R (X v * p) ∈ noHoleSpan R m n d := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hsucc : p.totalDegree + 1 ≤ d := by
    obtain ⟨s, hs, heq⟩ := p.support.exists_mem_eq_sup (support_nonempty.2 hp0) Finsupp.degree
    have hle : (Finsupp.single v 1 + s).degree ≤ d :=
      (le_totalDegree ((support_X_mul v p).symm ▸ mem_map_of_mem _ hs)).trans hdeg
    rw [map_add, Finsupp.degree_single, ← heq] at hle
    change p.support.sup Finsupp.degree + 1 ≤ d
    omega
  have hlow : ev R p ∈ noHoleSpan R m n (d - 1) :=
    mem_noHoleSpan_of_mem hd (Nat.sub_le _ _) hp
      (basisSpan_mono (by omega) (ev_mem_basisSpan p))
  rw [map_mul, mul_comm, ev_X]
  refine (span_le (p := (noHoleSpan R m n d).comap
      (LinearMap.mulRight R (indicator R (update ⊥ v.1 (hole v.2)))))).2 ?_ hlow
  rintro _ ⟨a, ⟨ha, i, hi⟩, rfl⟩
  have h0 : a i ≠ ⊥ := hi ▸ WithBot.coe_ne_bot
  have hs := (mem_dancing.1 ha).2.1
  have hs' := size_update_bot h0
  rw [SetLike.mem_coe, mem_comap, LinearMap.mulRight_apply, indicator_eq_mul_single h0, hi,
    mul_right_comm]
  exact noHoleSpan_mono (by omega) (mul_single_noHole_mem
    (mul_single_mem_basisSpan (indicator_mem_basisSpan _) v.1 WithBot.coe_ne_bot) i)

/-- **The degree lower bound for the algebraic functional pigeonhole principle** (Theorem 2.9 of
the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999], and Theorem 3.1 of [Razborov1998]).
Over a nontrivial commutative ring, with `n ≥ 1` holes and any number `m` of pigeons, every
polynomial calculus refutation of `algFPHP m n R` has degree at least `⌈n / 2⌉ + 1`. -/
public theorem le_of_pc_refutableInDegree_algFPHP [Nontrivial R] {d : ℕ} (hn : 1 ≤ n)
    (h : PC.RefutableInDegree (algFPHP m n R) d) : (n + 1) / 2 + 1 ≤ d := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  by_contra! hlt
  have hmem := hls.mem_of_degree_le (d := (n + 1) / 2) (hd.trans (by omega))
    ((noHoleSpan R m n ((n + 1) / 2)).comap (ev R).toLinearMap)
    (fun f hf _ => noHoleSpan_mono (by omega) (ev_mem_noHoleSpan_one hf))
    (fun v p hp hX => ev_X_mul_mem_noHoleSpan le_rfl v hp hX) 1 h1
  rw [mem_comap, AlgHom.toLinearMap_apply, map_one] at hmem
  have hbot : (⊥ : Condition m n) ∈ dancing m n ((n + 1) / 2) :=
    mem_dancing.2 ⟨fun _ _ _ h => absurd h not_lt_bot, by simp [size], ⊥,
      fun _ => by simp [hat], fun _ _ => by simp [hat], fun _ _ h => absurd (by simp [hat]) h,
      fun _ _ _ _ h => absurd (by simp [hat]) h, fun _ _ _ h => absurd h not_lt_bot⟩
  refine (linearIndependent_indicator_dancing (R := R) (m := m) le_rfl).notMem_span_image
    (s := {a | ∃ i, a.val i = noHole}) (x := ⟨⊥, hbot⟩) (by simp) ?_
  rw [indicator_bot]
  exact span_mono (fun | _, ⟨a, ⟨ha, h⟩, rfl⟩ => ⟨⟨a, ha⟩, h, rfl⟩) hmem

/-- **Twin-variable `PCR` transfer of the algebraic functional PHP degree lower bound.**
Over every nontrivial commutative ring, with `n ≥ 1` holes and any number `m` of pigeons, every
twin-variable `PCR` refutation of `algFPHPWithTwins m n R` has degree at least `⌈n / 2⌉ + 1`.
Transferred from the single-variable `PC` lower bound `le_of_pc_refutableInDegree_algFPHP`
(Theorem 2.9 of ECCC TR97-042 of [ImpagliazzoPudlakSgall1999], Theorem 3.1 of [Razborov1998]) via
the degree-preserving `PCR → PC` projection of [AlekhnovichBenSassonRazborovWigderson2002, §4.1]. -/
public theorem le_of_pc_refutableInDegree_algFPHPWithTwins [Nontrivial R] {d : ℕ} (hn : 1 ≤ n)
    (h : PC.RefutableInDegree (algFPHPWithTwins m n R) d) : (n + 1) / 2 + 1 ≤ d :=
  le_of_pc_refutableInDegree_algFPHP hn (refutableInDegree_algFPHPWithTwins_iff.1 h)

end Cslib.Logic.PL.Algebraic
