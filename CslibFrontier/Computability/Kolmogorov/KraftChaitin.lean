/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import CslibFrontier.Foundations.Data.List.Primrec
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Kraft's inequality and the online Kraft–Chaitin theorem

This file develops the quantitative side of binary prefix-free codes for Kolmogorov complexity:

* **Kraft's inequality**: specialization of Mathlib's `InformationTheory.IsPrefixFree` Kraft
  theorems (`Mathlib/InformationTheory/Coding/Kraft.lean`) to binary prefix-free sets and
  `DescriptionMethod.IsPrefixFree`, together with tail and incomparable-prefix bounds needed for
  Chaitin's `Ω`.
* **Executable online Kraft–Chaitin allocator**: given any stream of codeword-length requests
  `reqs : ℕ → Option ℕ` whose finite partial Kraft sums `∑ i < n, 2⁻¹ ^ ℓ_i` stay below `1`,
  `kcTrace` maintains a list of prefix-disjoint available dyadic intervals of pairwise distinct
  lengths (`splitAtLen`, `bestLenLe?`, `splitFrom`), always allocating a codeword of the requested
  length disjoint from all previous allocations and remaining intervals.
* **Kraft–Chaitin theorem** [LiVitanyi2019, ShenUspenskyVereshchagin2017]: any computable stream
  `req : ℕ → Option (ℕ × α)` with Kraft sum at most `1` is realized by a computable prefix-free
  `DescriptionMethod α`, giving `K_U(y) ≤ ℓ + O(1)` for every `U.MinorizesPrefixPartrec`.

## Main definitions

* `Cslib.Kolmogorov.PrefixDisjoint`: prefix incomparability of two binary strings.
* `Cslib.Kolmogorov.splitFrom`, `Cslib.Kolmogorov.bestLenLe?`, `Cslib.Kolmogorov.splitAtLen`,
  `Cslib.Kolmogorov.kcStep`, `Cslib.Kolmogorov.kcAllocList`, `Cslib.Kolmogorov.kcTrace`,
  `Cslib.Kolmogorov.kcCode`: executable online binary Kraft–Chaitin allocator.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.IsPrefixFree.finsetSum_two_inv_pow_length_le_one`,
  `Cslib.Kolmogorov.DescriptionMethod.IsPrefixFree.summable_two_inv_pow_length`,
  `Cslib.Kolmogorov.DescriptionMethod.IsPrefixFree.tsum_two_inv_pow_length_le_one`: binary Kraft's
  inequality for prefix-free description methods.
* `Cslib.Kolmogorov.kcAllocList_eq_some_of_sum_le_one`: correctness of the finite executable
  allocator on any list of lengths with Kraft sum at most `1`.
* `Cslib.Kolmogorov.DescriptionMethod.kraftChaitin_of_sum_le_one`,
  `Cslib.Kolmogorov.DescriptionMethod.kraftChaitin`: construction of a prefix-free computable
  description method realizing any valid computable request stream.
* `Cslib.Kolmogorov.DescriptionMethod.MinorizesPrefixPartrec.kraftChaitin_of_sum_le_one`,
  `Cslib.Kolmogorov.DescriptionMethod.MinorizesPrefixPartrec.kraftChaitin`: `K_U(y) ≤ ℓ + O(1)`
  for any prefix-free minorizing method `U`.

## References

* [L. G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*][Kraft1949]
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators

namespace Cslib.Kolmogorov

/-! ### Prefix-disjointness and Kraft's inequality -/

/-- Two binary words are *prefix-disjoint* when neither is a prefix of the other. -/
@[expose] def PrefixDisjoint (u v : List Bool) : Prop :=
  ¬ (u <+: v) ∧ ¬ (v <+: u)

@[simp]
theorem PrefixDisjoint.symm {u v : List Bool} (h : PrefixDisjoint u v) : PrefixDisjoint v u :=
  ⟨h.2, h.1⟩

theorem PrefixDisjoint.irrefl (u : List Bool) : ¬ PrefixDisjoint u u :=
  fun h => h.1 List.prefix_rfl

theorem PrefixDisjoint.ne {u v : List Bool} (h : PrefixDisjoint u v) : u ≠ v :=
  fun heq => PrefixDisjoint.irrefl v (heq ▸ h)

/-- If `u` is prefix-disjoint with `y` and `x` extends `u`, then `x` is prefix-disjoint with `y`. -/
theorem PrefixDisjoint.of_prefix_left {u x y : List Bool} (huy : PrefixDisjoint u y)
    (hux : u <+: x) : PrefixDisjoint x y :=
  ⟨fun hxy => huy.1 (by trans x <;> assumption), fun hyx =>
    (List.prefix_or_prefix_of_prefix hux hyx).elim huy.1 huy.2⟩

theorem prefixDisjoint_append_false_true (u : List Bool) :
    PrefixDisjoint (u ++ [false]) (u ++ [true]) := by
  constructor <;> intro hp <;> have h' := (List.prefix_append_right_inj u).mp hp <;> simp at h'

theorem isPrefixFree_of_pairwise_prefixDisjoint {L : List (List Bool)}
    (hL : L.Pairwise PrefixDisjoint) : InformationTheory.IsPrefixFree {w | w ∈ L} :=
  fun _ hx _ hy hxy => Decidable.byContradiction fun hne =>
    (@List.Pairwise.forall _ _ _ ⟨fun _ _ => PrefixDisjoint.symm⟩ hL _ hx _ hy hne).1 hxy

theorem nodup_of_pairwise_prefixDisjoint {L : List (List Bool)} (hL : L.Pairwise PrefixDisjoint) :
    L.Nodup :=
  hL.imp fun h => h.ne

namespace DescriptionMethod

-- Summability of `2⁻¹ ^ |w|` over any binary prefix-free set.
private theorem summable_two_inv_pow_length_of_isPrefixFree {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) :
    Summable fun w : S => (2 : ℝ)⁻¹ ^ (w : List Bool).length := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
    hS.summable_one_div_card_pow_length

/-- Adding a prefix `q` incomparable with every member of `S` strictly reserves weight
`2⁻¹ ^ |q|`. -/
theorem tsum_two_inv_pow_length_add_le_one_of_incomparable {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) {q : List Bool}
    (hq : ∀ r ∈ S, ¬ (q <+: r) ∧ ¬ (r <+: q)) :
    (∑' w : S, (2 : ℝ)⁻¹ ^ (w : List Bool).length) + (2 : ℝ)⁻¹ ^ q.length ≤ 1 := by
  have hpf : InformationTheory.IsPrefixFree ({q} ∪ S) := by
    rintro x (rfl | hx) y (rfl | hy) hxy
    exacts [rfl, absurd hxy (hq y hy).1, absurd hxy (hq x hx).2, hS x hx y hy hxy]
  have hle : ∑' w : ↥({q} ∪ S), (2 : ℝ)⁻¹ ^ (w : List Bool).length ≤ 1 := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
      hpf.tsum_one_div_card_pow_length_le_one
  rw [Summable.tsum_union_of_disjoint (f := fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length)
    (Set.disjoint_singleton_left.mpr fun hm => (hq q hm).1 List.prefix_rfl)
    Summable.of_finite (summable_two_inv_pow_length_of_isPrefixFree hS)] at hle
  simpa [tsum_fintype, add_comm] using hle

/-- Any finite prefix subset `T ⊆ S` plus any outside element `p ∈ S \ T` has total weight at most
the full Kraft sum over `S`. -/
theorem finsetSum_add_two_inv_pow_le_tsum_of_notMem {S : Set (List Bool)}
    (hS : InformationTheory.IsPrefixFree S) {T : Finset (List Bool)}
    (hT : (T : Set (List Bool)) ⊆ S) {p : List Bool} (hp : p ∈ S) (hpT : p ∉ T) :
    (∑ w ∈ T, (2 : ℝ)⁻¹ ^ w.length) + (2 : ℝ)⁻¹ ^ p.length ≤
      ∑' w : S, (2 : ℝ)⁻¹ ^ (w : List Bool).length := by
  classical
  have hF : ∑ w ∈ (insert p T).subtype (· ∈ S), (2 : ℝ)⁻¹ ^ (w : List Bool).length =
      (∑ w ∈ T, (2 : ℝ)⁻¹ ^ w.length) + (2 : ℝ)⁻¹ ^ p.length := by
    rw [Finset.sum_subtype_of_mem (f := fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length) fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ hp) (fun h => hT (Finset.mem_coe.mpr h)),
      Finset.sum_insert hpT, add_comm]
  exact hF ▸ (summable_two_inv_pow_length_of_isPrefixFree hS).sum_le_tsum _ fun _ _ => by positivity

/-- **Kraft's inequality** for a finite set of halting programs of a prefix-free method. -/
theorem IsPrefixFree.finsetSum_two_inv_pow_length_le_one {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) {S : Finset (List Bool)} (hS : (S : Set (List Bool)) ⊆ M.haltingSet) :
    ∑ w ∈ S, (2 : ℝ)⁻¹ ^ w.length ≤ 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
    (hM.anti hS).finsetSum_one_div_card_pow_length_le_one

/-- Summability of `2⁻¹ ^ |p|` over the halting domain of a prefix-free description method. -/
theorem IsPrefixFree.summable_two_inv_pow_length {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) :
    Summable fun p : M.haltingSet => (2 : ℝ)⁻¹ ^ (p : List Bool).length :=
  summable_two_inv_pow_length_of_isPrefixFree hM

/-- **Kraft's inequality** for the halting domain of a prefix-free description method. -/
theorem IsPrefixFree.tsum_two_inv_pow_length_le_one {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) :
    ∑' p : M.haltingSet, (2 : ℝ)⁻¹ ^ (p : List Bool).length ≤ 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
    hM.tsum_one_div_card_pow_length_le_one

end DescriptionMethod

/-! ### Executable online binary Kraft–Chaitin allocator -/

/-- Dyadic weight `2⁻¹ ^ |w|` in `ℚ`. -/
@[expose] def wordWeight (w : List Bool) : ℚ := (2 : ℚ)⁻¹ ^ w.length

/-- Total dyadic weight of a list of words in `ℚ`. -/
@[expose] def listWeight (L : List (List Bool)) : ℚ := (L.map wordWeight).sum

@[simp]
theorem listWeight_nil : listWeight [] = 0 := rfl

@[simp]
theorem listWeight_cons (w : List Bool) (L : List (List Bool)) :
    listWeight (w :: L) = wordWeight w + listWeight L := rfl

@[simp]
theorem listWeight_append (L₁ L₂ : List (List Bool)) :
    listWeight (L₁ ++ L₂) = listWeight L₁ + listWeight L₂ := by
  simp [listWeight]

/-- Splits an available prefix `u` down by `d` bits, returning `(codeword, leftoverBlocks)` where
`codeword = u ++ 0^d` has length `|u| + d` and `leftoverBlocks` contains one fresh block of each
length `|u| + 1, ..., |u| + d`. -/
@[expose] def splitFrom : List Bool → ℕ → List Bool × List (List Bool)
  | u, 0 => (u, [])
  | u, d + 1 =>
    let res := splitFrom (u ++ [false]) d
    (res.1, (u ++ [true]) :: res.2)

private theorem splitFrom_fst (u : List Bool) (d : ℕ) :
    (splitFrom u d).1 = u ++ List.replicate d false := by
  induction d generalizing u with
  | zero => simp [splitFrom]
  | succ d ih =>
    simp [splitFrom, ih, List.replicate_succ, List.append_assoc]

private theorem splitFrom_snd_eq (u : List Bool) (d : ℕ) :
    (splitFrom u d).2 = (List.range d).map fun k => u ++ List.replicate k false ++ [true] := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp [splitFrom, ih, List.range_succ_eq_map, List.replicate_succ, List.append_assoc]

private theorem prefix_splitFrom_fst (u : List Bool) (d : ℕ) : u <+: (splitFrom u d).1 :=
  splitFrom_fst u d ▸ List.prefix_append u _

private theorem prefix_of_mem_splitFrom_snd {u w : List Bool} {d : ℕ} (hw : w ∈ (splitFrom u d).2) :
    u <+: w := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp (splitFrom_snd_eq u d ▸ hw)
  simp [List.append_assoc]

private theorem pairwise_prefixDisjoint_splitFrom (u : List Bool) (d : ℕ) :
    ((splitFrom u d).1 :: (splitFrom u d).2).Pairwise PrefixDisjoint := by
  induction d generalizing u with
  | zero => simp [splitFrom]
  | succ d ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp (ih (u ++ [false]))
    simp only [splitFrom, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨(prefixDisjoint_append_false_true u).of_prefix_left (prefix_splitFrom_fst _ d), h1⟩,
      fun w hw => ((prefixDisjoint_append_false_true u).of_prefix_left
        (prefix_of_mem_splitFrom_snd hw)).symm, h2⟩

private theorem weight_splitFrom (u : List Bool) (d : ℕ) :
    wordWeight (splitFrom u d).1 + listWeight (splitFrom u d).2 = wordWeight u := by
  induction d generalizing u with
  | zero => simp [splitFrom]
  | succ d ih =>
    have := ih (u ++ [false])
    simp only [splitFrom, listWeight_cons, wordWeight, List.length_append,
      List.length_singleton, pow_succ] at this ⊢
    linarith

/-- `List.replicate` on `Bool` is primitive recursive. -/
theorem primrec_list_replicate_bool :
    Primrec₂ (fun (n : ℕ) (b : Bool) => List.replicate n b) :=
  Cslib.ForMathlib.Primrec.list_replicate

open Primrec in
private theorem primrec₂_splitFrom : Primrec₂ splitFrom := by
  have hrep := primrec_list_replicate_bool.comp .id (const false)
  refine (pair (list_append.comp fst (hrep.comp snd))
    (list_map (list_range.comp snd)
      (list_append.comp
        (list_append.comp (fst.comp fst) (hrep.comp snd)) (const [true])).to₂)).to₂.of_eq
    fun u d => ?_
  ext <;> simp [splitFrom_fst, splitFrom_snd_eq]

/-- Finds the largest length at most `ℓ` among the available blocks, if any exists. -/
@[expose] def bestLenLe? (ℓ : ℕ) : List (List Bool) → Option ℕ
  | [] => Option.none
  | u :: rest =>
    if u.length ≤ ℓ then
      match bestLenLe? ℓ rest with
      | Option.none => some u.length
      | some b => some (max u.length b)
    else bestLenLe? ℓ rest

private theorem bestLenLe?_eq_none_iff {ℓ : ℕ} {avail : List (List Bool)} :
    bestLenLe? ℓ avail = Option.none ↔ ∀ u ∈ avail, ℓ < u.length := by
  induction avail with
  | nil => simp [bestLenLe?]
  | cons u rest ih =>
    simp only [bestLenLe?, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · cases bestLenLe? ℓ rest <;> simp [Nat.not_lt_of_ge h]
    · simp [ih, Nat.lt_of_not_ge h]

private theorem bestLenLe?_eq_some {ℓ b : ℕ} {avail : List (List Bool)}
    (hb : bestLenLe? ℓ avail = some b) :
    b ≤ ℓ ∧ (∃ u ∈ avail, u.length = b) ∧ ∀ v ∈ avail, v.length ≤ ℓ → v.length ≤ b := by
  induction avail generalizing b with
  | nil => simp [bestLenLe?] at hb
  | cons u rest ih =>
    simp only [bestLenLe?] at hb
    split_ifs at hb with h
    · cases hrest : bestLenLe? ℓ rest with
      | none =>
        have := bestLenLe?_eq_none_iff.mp hrest
        grind
      | some b' =>
        obtain ⟨_, ⟨w, _, _⟩, _⟩ := ih hrest
        grind
    · obtain ⟨_, ⟨w, _, _⟩, _⟩ := ih hb
      grind

open Primrec in
private theorem primrec₂_bestLenLe? : Primrec₂ bestLenLe? := by
  have hstep := ite
    (nat_le.comp (list_length.comp (fst (α := List Bool) |>.comp snd))
      (fst (α := ℕ) (β := List (List Bool)) |>.comp fst))
    (option_casesOn (snd.comp snd) (option_some.comp (list_length.comp (fst.comp snd)))
      (option_some.comp (nat_max.comp (list_length.comp (fst.comp (snd.comp fst))) snd)).to₂)
    (snd.comp snd)
  refine (list_foldr snd (const Option.none) hstep.to₂).to₂.of_eq fun ℓ avail => ?_
  induction avail with
  | nil => rfl
  | cons u rest ih =>
    simp only [bestLenLe?, List.foldr_cons]
    rw [ih]
    split_ifs <;> cases bestLenLe? ℓ rest <;> rfl

/-- Splits the first block in `avail` of length `b` down to length `ℓ`. -/
@[expose] def splitAtLen (ℓ b : ℕ) : List (List Bool) → List (List Bool) × Option (List Bool)
  | [] => ([], Option.none)
  | u :: rest =>
    if u.length = b then
      let res := splitFrom u (ℓ - u.length)
      (rest ++ res.2, some res.1)
    else
      let next := splitAtLen ℓ b rest
      (u :: next.1, next.2)

open Primrec in
private theorem primrec₂_splitAtLen :
    Primrec₂ fun (lb : ℕ × ℕ) (avail : List (List Bool)) => splitAtLen lb.1 lb.2 avail := by
  have hsplit : Primrec fun arg : ((ℕ × ℕ) × List (List Bool)) ×
      (List Bool × List (List Bool) × (List (List Bool) × Option (List Bool))) =>
      splitFrom arg.2.1 (arg.1.1.1 - arg.2.1.length) :=
    primrec₂_splitFrom.comp (fst.comp snd)
      (nat_sub.comp (fst.comp (fst.comp fst)) (list_length.comp (fst.comp snd)))
  have hh := ite (Primrec.eq.comp (list_length.comp (fst.comp snd)) (snd.comp (fst.comp fst)))
    (pair (list_append.comp (fst.comp (snd.comp snd)) (snd.comp hsplit))
      (option_some.comp (fst.comp hsplit)))
    (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp (snd.comp snd))))
      (snd.comp (snd.comp (snd.comp snd))))
  refine (list_rec snd (const ([], Option.none)) hh.to₂).to₂.of_eq fun lb avail => ?_
  induction avail with
  | nil => rfl
  | cons u rest ih => rw [splitAtLen, ← ih]

private theorem splitAtLen_spec {ℓ b : ℕ} {avail : List (List Bool)}
    (hpair : avail.Pairwise PrefixDisjoint)
    (hnodup : (avail.map List.length).Nodup)
    (hble : b ≤ ℓ)
    (hex : ∃ u ∈ avail, u.length = b)
    (hmax : ∀ v ∈ avail, v.length ≤ ℓ → v.length ≤ b) :
    ∃ avail' code,
      splitAtLen ℓ b avail = (avail', some code) ∧
      code.length = ℓ ∧
      (code :: avail').Pairwise PrefixDisjoint ∧
      (avail'.map List.length).Nodup ∧
      listWeight avail' + wordWeight code = listWeight avail ∧
      (∀ x ∈ code :: avail', ∃ u ∈ avail, u <+: x) := by
  have hdecomp : ∀ L, (∃ u ∈ L, u.length = b) → ∃ pre u rest, L = pre ++ u :: rest ∧ u.length = b ∧
      splitAtLen ℓ b L =
        (pre ++ rest ++ (splitFrom u (ℓ - b)).2, some (splitFrom u (ℓ - b)).1) := by
    intro L hL
    induction L with
    | nil => grind
    | cons u rest ih =>
      by_cases hu : u.length = b
      · exact ⟨[], u, rest, rfl, hu, by simp [splitAtLen, hu]⟩
      · obtain ⟨pre, u', rest', rfl, hlen, hsp⟩ := ih (by grind)
        exact ⟨u :: pre, u', rest', rfl, hlen, by simp [splitAtLen, hu, hsp]⟩
  obtain ⟨pre, u, rest, rfl, rfl, hsplit⟩ := hdecomp avail hex
  set others := pre ++ rest
  set res := splitFrom u (ℓ - u.length)
  have hperm : List.Perm (pre ++ u :: rest) (u :: others) := List.perm_middle
  obtain ⟨hp_u, hp_others⟩ := List.pairwise_cons.mp (hpair.perm hperm PrefixDisjoint.symm)
  have hn_others : (others.map List.length).Nodup :=
    (List.nodup_cons.mp ((hperm.map List.length).nodup_iff.mp hnodup)).2
  have hwt : listWeight (pre ++ u :: rest) = wordWeight u + listWeight others :=
    (hperm.map wordWeight).sum_eq
  obtain ⟨hp_res1, hp_res2⟩ :=
    List.pairwise_cons.mp (pairwise_prefixDisjoint_splitFrom u (ℓ - u.length))
  have hp_split : ∀ x ∈ res.1 :: res.2, ∀ v ∈ others, PrefixDisjoint x v := fun x hx v hv =>
    (hp_u v hv).of_prefix_left
      ((List.mem_cons.mp hx).elim (· ▸ prefix_splitFrom_fst u _) prefix_of_mem_splitFrom_snd)
  refine ⟨others ++ res.2, res.1, hsplit,
    by simp [res, splitFrom_fst, Nat.add_sub_of_le hble],
    List.pairwise_cons.mpr ⟨fun v hv => (List.mem_append.mp hv).elim
        (hp_split res.1 (.head _) v) (hp_res1 v),
      List.pairwise_append.mpr ⟨hp_others, hp_res2,
        fun v hv w hw => (hp_split w (.tail _ hw) v hv).symm⟩⟩, ?_, ?_, ?_⟩
  · rw [List.map_append, splitFrom_snd_eq, List.map_map]
    refine List.nodup_append.mpr ⟨hn_others,
      List.nodup_range.map fun _ _ h => by simpa [Function.comp_def] using h,
      fun _ ha _ hc h => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk, hvk⟩ := List.mem_map.mp hc
    simp only [Function.comp_def, List.length_append, List.length_replicate,
      List.length_singleton, List.mem_range] at hk hvk
    have := hmax v (hperm.mem_iff.mpr (.tail _ hv)) (by omega)
    omega
  · rw [hwt, listWeight_append]
    linarith [weight_splitFrom u (ℓ - u.length)]
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    exacts [⟨u, hperm.mem_iff.mpr (.head _), prefix_splitFrom_fst u _⟩,
      ⟨x, hperm.mem_iff.mpr (.tail _ hx), List.prefix_rfl⟩,
      ⟨u, hperm.mem_iff.mpr (.head _), prefix_of_mem_splitFrom_snd hx⟩]

/-- If `avail` has distinct block lengths and total dyadic weight at least `2⁻¹ ^ ℓ`, then at least
one available block has length at most `ℓ`. -/
private theorem exists_length_le_of_inv_pow_le_listWeight {avail : List (List Bool)} {ℓ : ℕ}
    (hnodup : (avail.map List.length).Nodup) (hle : (2 : ℚ)⁻¹ ^ ℓ ≤ listWeight avail) :
    (bestLenLe? ℓ avail).isSome := by
  by_contra hnone
  have hgt := bestLenLe?_eq_none_iff.mp (Option.not_isSome_iff_eq_none.mp hnone)
  set S := (avail.map List.length).toFinset
  set M := max (ℓ + 1) (S.sup id + 1)
  have hsub : S ⊆ Finset.Ico (ℓ + 1) M := fun k hk => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_Ico.mpr ⟨hgt u hu,
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (le_max_right _ _)⟩
  have hgeom := geom_sum_Ico_mul_neg (2 : ℚ)⁻¹ (le_max_left (ℓ + 1) (S.sup id + 1))
  have hsum : listWeight avail ≤ ∑ k ∈ Finset.Ico (ℓ + 1) M, (2 : ℚ)⁻¹ ^ k :=
    (show listWeight avail = ∑ k ∈ S, (2 : ℚ)⁻¹ ^ k from
      ((List.sum_toFinset (fun k => (2 : ℚ)⁻¹ ^ k) hnodup).trans
        (congrArg List.sum (List.map_map ..))).symm).trans_le <|
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hpos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ M := by positivity
  rw [pow_succ] at hgeom
  linarith

/-- One online step of the Kraft–Chaitin allocator. -/
@[expose] def kcStep (avail : List (List Bool)) :
    Option ℕ → List (List Bool) × Option (List Bool)
  | Option.none => (avail, Option.none)
  | some ℓ =>
    match bestLenLe? ℓ avail with
    | Option.none => (avail, Option.none)
    | some b => splitAtLen ℓ b avail

open Primrec in
/-- One online step of the Kraft–Chaitin allocator is primitive recursive. -/
theorem primrec₂_kcStep : Primrec₂ kcStep := by
  have hsome := option_casesOn (primrec₂_bestLenLe?.comp snd fst) (pair fst (const Option.none))
    (primrec₂_splitAtLen.comp (pair (snd.comp fst) snd) (fst.comp fst)).to₂
  refine Primrec₂.mk <| (option_casesOn snd (pair fst (const Option.none))
    (hsome.comp (pair (fst.comp fst) snd)).to₂).of_eq fun arg => ?_
  rcases arg with ⟨avail, _ | ℓ⟩
  · rfl
  · cases h : bestLenLe? ℓ avail <;> simp [kcStep, h]

/-- Loop invariant for the online Kraft–Chaitin allocator: remaining free intervals `avail` and
allocated codewords `allocs` are collectively pairwise prefix-disjoint, all available intervals have
distinct lengths, and total dyadic weight is conserved to `1`. -/
private def KCInv (avail allocs : List (List Bool)) : Prop :=
  (avail ++ allocs).Pairwise PrefixDisjoint ∧
  (avail.map List.length).Nodup ∧
  listWeight avail + listWeight allocs = 1

private theorem kcInv_init : KCInv [[]] [] := by
  simp [KCInv, wordWeight]

private theorem kcStep_some_spec {avail allocs : List (List Bool)} {ℓ : ℕ}
    (hinv : KCInv avail allocs) (hsum : listWeight allocs + (2 : ℚ)⁻¹ ^ ℓ ≤ 1) :
    ∃ avail' code,
      kcStep avail (some ℓ) = (avail', some code) ∧
      code.length = ℓ ∧
      KCInv avail' (code :: allocs) := by
  obtain ⟨hpair_all, hnodup, hweight⟩ := hinv
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (exists_length_le_of_inv_pow_le_listWeight (ℓ := ℓ) hnodup (by linarith))
  obtain ⟨hble, hex, hmax⟩ := bestLenLe?_eq_some hb
  obtain ⟨hp_av, hp_al, hp_cross⟩ := List.pairwise_append.mp hpair_all
  obtain ⟨avail', code, hsp, hlen, hpair', hnodup', hweight', hext⟩ :=
    splitAtLen_spec hp_av hnodup hble hex hmax
  obtain ⟨hp_c, hp_av'⟩ := List.pairwise_cons.mp hpair'
  have hcross {x} (hx : x ∈ code :: avail') {y} (hy : y ∈ allocs) : PrefixDisjoint x y :=
    let ⟨u, hu, hux⟩ := hext x hx
    (hp_cross u hu y hy).of_prefix_left hux
  refine ⟨avail', code, by simp [kcStep, hb, hsp], hlen,
    List.pairwise_append.mpr ⟨hp_av', List.pairwise_cons.mpr ⟨fun _ => hcross (.head _), hp_al⟩,
      fun v hv z hz => (List.mem_cons.mp hz).elim
        (fun h => h ▸ (hp_c v hv).symm) (hcross (.tail _ hv))⟩, hnodup', ?_⟩
  simp only [listWeight_cons]
  linarith

/-- Executable finite Kraft–Chaitin allocator taking a list of target lengths. -/
@[expose] def kcAllocListAux (avail acc : List (List Bool)) :
    List ℕ → Option (List (List Bool))
  | [] => some acc.reverse
  | ℓ :: reqs =>
    match kcStep avail (some ℓ) with
    | (_, Option.none) => Option.none
    | (avail', some code) => kcAllocListAux avail' (code :: acc) reqs

/-- Allocates prefix-free codewords of the specified lengths whenever the Kraft sum is at most
`1`. -/
@[expose] def kcAllocList (reqs : List ℕ) : Option (List (List Bool)) :=
  kcAllocListAux [[]] [] reqs

private theorem kcAllocListAux_eq_some_of_inv {avail acc : List (List Bool)} {reqs : List ℕ}
    (hinv : KCInv avail acc)
    (hsum : listWeight acc + (reqs.map fun ℓ => (2 : ℚ)⁻¹ ^ ℓ).sum ≤ 1) :
    ∃ codes,
      kcAllocListAux avail acc reqs = some codes ∧
      codes.map List.length = acc.reverse.map List.length ++ reqs ∧
      codes.Pairwise PrefixDisjoint := by
  induction reqs generalizing avail acc with
  | nil =>
    exact ⟨acc.reverse, rfl, by simp,
      List.pairwise_reverse.mpr ((List.pairwise_append.mp hinv.1).2.1.imp fun h => h.symm)⟩
  | cons ℓ rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    obtain ⟨avail', code, hkc, hlen, hinv'⟩ := kcStep_some_spec (ℓ := ℓ) hinv (by
      linarith [List.sum_map_nonneg (l := rest) (f := fun k => (2 : ℚ)⁻¹ ^ k)
        fun _ _ => by positivity])
    obtain ⟨codes, hcodes, hmap, hpair⟩ := ih hinv' (by
      simp only [listWeight_cons, wordWeight, hlen]
      linarith)
    exact ⟨codes, by simpa [kcAllocListAux, hkc] using hcodes, by simpa [hlen] using hmap, hpair⟩

/-- Finite executable Kraft–Chaitin correctness: any list of lengths `reqs` with dyadic Kraft sum
at most `1` is realized by a pairwise prefix-disjoint list of codewords of exact lengths `reqs`. -/
theorem kcAllocList_eq_some_of_sum_le_one {reqs : List ℕ}
    (hsum : (reqs.map fun ℓ => (2 : ℚ)⁻¹ ^ ℓ).sum ≤ 1) :
    ∃ codes,
      kcAllocList reqs = some codes ∧
      codes.map List.length = reqs ∧
      codes.Pairwise PrefixDisjoint := by
  simpa [kcAllocList] using kcAllocListAux_eq_some_of_inv kcInv_init (by simpa using hsum)

/-- Online Kraft–Chaitin trace on request stream `reqs : ℕ → Option ℕ`. -/
@[expose] def kcTrace (reqs : ℕ → Option ℕ) : ℕ → List (List Bool) × Option (List Bool)
  | 0 => ([[]], Option.none)
  | n + 1 => kcStep (kcTrace reqs n).1 (reqs n)

/-- The codeword assigned at step `n` by the online Kraft–Chaitin trace. -/
@[expose] def kcCode (reqs : ℕ → Option ℕ) (n : ℕ) : Option (List Bool) :=
  (kcTrace reqs (n + 1)).2

/-- Ghost list of codewords allocated by `kcTrace reqs` strictly before step `n`. -/
private def kcAllocs (reqs : ℕ → Option ℕ) : ℕ → List (List Bool)
  | 0 => []
  | n + 1 =>
    match kcCode reqs n with
    | Option.none => kcAllocs reqs n
    | some w => w :: kcAllocs reqs n

private theorem reqPrefix_eq_listWeight_allocs {reqs : ℕ → Option ℕ}
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match reqs i with | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1) (n : ℕ) :
    KCInv (kcTrace reqs n).1 (kcAllocs reqs n) ∧
      listWeight (kcAllocs reqs n) = ∑ i ∈ Finset.range n,
        (match reqs i with | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) := by
  induction n with
  | zero => exact ⟨kcInv_init, by simp [kcAllocs]⟩
  | succ n ih =>
    obtain ⟨hinv, hweight⟩ := ih
    cases hreq : reqs n with
    | none =>
      exact ⟨by simpa [kcTrace, kcStep, kcAllocs, kcCode, hreq] using hinv,
        by simp [kcAllocs, kcCode, kcTrace, kcStep, Finset.sum_range_succ, hreq, hweight]⟩
    | some ℓ =>
      obtain ⟨avail', code, hkc, hlen, hinv'⟩ := kcStep_some_spec (ℓ := ℓ) hinv (by
        simpa only [Finset.sum_range_succ, hreq, ← hweight] using hbound (n + 1))
      exact ⟨by simpa [kcTrace, kcAllocs, kcCode, hreq, hkc] using hinv',
        by simp [kcAllocs, kcCode, kcTrace, hreq, hkc, wordWeight, hlen, Finset.sum_range_succ,
          hweight, add_comm]⟩

/-- Every request `reqs i = some ℓ` in a stream with partial dyadic Kraft sums at most `1` is
allocated a codeword `kcCode reqs i = some w` of exact length `ℓ`. -/
theorem exists_kcCode_eq_some_of_sum_le_one {reqs : ℕ → Option ℕ}
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match reqs i with | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1)
    {i ℓ : ℕ} (hi : reqs i = some ℓ) :
    ∃ w, kcCode reqs i = some w ∧ w.length = ℓ := by
  obtain ⟨hinv, hweight⟩ := reqPrefix_eq_listWeight_allocs hbound i
  obtain ⟨_, code, hkc, hlen, _⟩ := kcStep_some_spec (ℓ := ℓ) hinv (by
    simpa only [Finset.sum_range_succ, hi, ← hweight] using hbound (i + 1))
  exact ⟨code, by simp [kcCode, kcTrace, hi, hkc], hlen⟩

/-- Distinct steps of `kcCode` produce prefix-disjoint codewords whenever partial dyadic Kraft
sums stay at most `1`. -/
theorem kcCode_prefixDisjoint_of_ne {reqs : ℕ → Option ℕ}
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match reqs i with | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1)
    {i j : ℕ} (hne : i ≠ j) {p q : List Bool}
    (hi : kcCode reqs i = some p) (hj : kcCode reqs j = some q) :
    PrefixDisjoint p q := by
  wlog hlt : i < j generalizing i j p q
  · exact (this hne.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hmono : ∀ {m n}, m ≤ n → p ∈ kcAllocs reqs m → p ∈ kcAllocs reqs n := fun hmn hp => by
    induction hmn with
    | refl => exact hp
    | step _ ih =>
      simp only [kcAllocs]
      cases kcCode reqs _ <;> simp [ih]
  have hp_mem : p ∈ kcAllocs reqs j := hmono hlt (by simp [kcAllocs, hi])
  have hpair := (List.pairwise_append.mp (reqPrefix_eq_listWeight_allocs hbound (j + 1)).1.1).2.1
  simp only [kcAllocs, hj, List.pairwise_cons] at hpair
  exact (hpair.1 p hp_mem).symm

namespace DescriptionMethod

/-- Bounded-step evaluator searching the online Kraft–Chaitin code stream `req` for program `p`. -/
@[expose] def kcStreamEval {α : Type*} (req : ℕ → Option (ℕ × α)) (p : List Bool) : ℕ → Option α
  | 0 => Option.none
  | t + 1 =>
    match kcStreamEval req p t with
    | some x => some x
    | Option.none =>
      if kcCode (fun i => (req i).map Prod.fst) t = some p then (req t).map Prod.snd
      else Option.none

theorem kcStreamEval_mono {α : Type*} (req : ℕ → Option (ℕ × α)) (p : List Bool) :
    ∀ {m n : ℕ} {x : α}, m ≤ n → kcStreamEval req p m = some x → kcStreamEval req p n = some x :=
  fun hmn hm => by
    induction hmn with
    | refl => exact hm
    | step _ ih => simp only [kcStreamEval, ih]

theorem mem_kcStreamEval_iff {α : Type*} (req : ℕ → Option (ℕ × α))
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match (req i).map Prod.fst with
      | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1)
    (p : List Bool) {t : ℕ} {x : α} :
    kcStreamEval req p t = some x ↔
      ∃ i < t, kcCode (fun j => (req j).map Prod.fst) i = some p ∧
        (req i).map Prod.snd = some x := by
  induction t generalizing x with
  | zero => simp [kcStreamEval]
  | succ t ih =>
    simp only [kcStreamEval]
    cases h : kcStreamEval req p t with
    | some y =>
      obtain ⟨i, hit, hcode, hval⟩ := (@ih y).mp h
      refine ⟨fun hxy => ⟨i, hit.trans (Nat.lt_succ_self t), hcode, Option.some.inj hxy ▸ hval⟩,
        fun ⟨j, hjt, hjcode, hjval⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hjt).elim
          (fun hjlt => h.symm.trans (ih.mpr ⟨j, hjlt, hjcode, hjval⟩))
          (fun hjeq => absurd (kcCode_prefixDisjoint_of_ne hbound (hjeq ▸ hit.ne) hcode hjcode)
            (PrefixDisjoint.irrefl p))⟩
    | none =>
      refine ⟨fun hx => ?_, fun ⟨i, hit, hcode, hval⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hit).elim
        (fun hilt => by simpa [h] using ih.mpr ⟨i, hilt, hcode, hval⟩)
        (fun | rfl => by simpa [hcode] using hval)⟩
      split_ifs at hx with hkc
      exact ⟨t, Nat.lt_succ_self t, hkc, hx⟩

open Computable in
/-- Joint computability of `kcStreamEval` across any uniformly computable family of request streams
`req : β → ℕ → Option (ℕ × α)`. -/
theorem computable_kcStreamEval {α β : Type*} [Primcodable α] [Primcodable β]
    {req : β → ℕ → Option (ℕ × α)} (hreq : Computable₂ req) :
    Computable₂ fun (bp : β × List Bool) (t : ℕ) => kcStreamEval (req bp.1) bp.2 t := by
  have hreqs := (option_map hreq (fst.comp snd).to₂).to₂
  have htrace : Computable₂ fun b n => kcTrace (fun i => (req b i).map Prod.fst) n :=
    Computable₂.mk <| (nat_rec snd (const ([[]], Option.none))
      (primrec₂_kcStep.to_comp.comp (fst.comp (snd.comp snd))
        (hreqs.comp (fst.comp fst) (fst.comp snd))).to₂).of_eq fun ⟨b, n⟩ => by
      induction n with
      | zero => rfl
      | succ m ih => exact congrArg (fun st => kcStep st.1 _) ih
  have hkc := (snd.comp (htrace.comp fst (succ.comp snd))).to₂
  have hval := (option_map hreq (snd.comp snd).to₂).to₂
  have hbp : Computable fun arg : ((β × List Bool) × ℕ) × (ℕ × Option α) => arg.1.1 :=
    fst.comp fst
  have hstep := option_casesOn (snd (α := ℕ) (β := Option α) |>.comp snd)
    (cond (Primrec.eq.decide.to_comp.comp (hkc.comp (fst.comp hbp) (fst.comp snd))
        (option_some.comp (snd.comp hbp)))
      (hval.comp (fst.comp hbp) (fst.comp snd)) (const Option.none))
    (option_some.comp snd).to₂
  exact Computable₂.mk <| (nat_rec snd (const Option.none) hstep.to₂).of_eq fun ⟨⟨b, p⟩, n⟩ => by
    induction n with
    | zero => rfl
    | succ m ih =>
      dsimp only at ih ⊢
      rw [ih, kcStreamEval]
      cases kcStreamEval (req b) p m with
      | none =>
        simp only [kcCode, Bool.cond_decide]
        rfl
      | some _ => rfl

/-- Prefix-freeness of the halting domain of `Nat.rfindOpt (kcStreamEval req ·)` whenever partial
dyadic Kraft sums stay at most `1`. -/
theorem isPrefixFree_rfindOpt_kcStreamEval {α : Type*} (req : ℕ → Option (ℕ × α))
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match (req i).map Prod.fst with
      | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1) :
    InformationTheory.IsPrefixFree {p | (Nat.rfindOpt (kcStreamEval req p)).Dom} := by
  intro p₁ h₁ p₂ h₂ hpref
  obtain ⟨t₁, x₁, hx₁⟩ := Nat.rfindOpt_dom.mp h₁
  obtain ⟨t₂, x₂, hx₂⟩ := Nat.rfindOpt_dom.mp h₂
  obtain ⟨i₁, -, hi₁, _⟩ := (mem_kcStreamEval_iff req hbound p₁).mp hx₁
  obtain ⟨i₂, -, hi₂, _⟩ := (mem_kcStreamEval_iff req hbound p₂).mp hx₂
  by_contra hne
  exact (kcCode_prefixDisjoint_of_ne hbound
    (fun h : i₁ = i₂ => hne (Option.some.inj (hi₁.symm.trans (h ▸ hi₂)))) hi₁ hi₂).1 hpref

/-- **Kraft–Chaitin theorem** (finite-partial-sum form) [LiVitanyi2019,
ShenUspenskyVereshchagin2017]: every computable sequence of requests `(ℓ_i, y_i)` whose partial
Kraft sums stay at most `1` is realized by a prefix-free partial recursive `DescriptionMethod α`. -/
theorem kraftChaitin_of_sum_le_one {α : Type*} [Primcodable α] {req : ℕ → Option (ℕ × α)}
    (hreq : Computable req)
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1) :
    ∃ M : DescriptionMethod α,
      M.IsPrefixFree ∧
      (∃ eval : List Bool →. α, Partrec eval ∧ ∀ p x, M.Produces p x ↔ x ∈ eval p) ∧
      ∀ i ℓ y, req i = some (ℓ, y) → ∃ p : List Bool, p.length = ℓ ∧ M.Produces p y := by
  have hbound_rat : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match (req i).map Prod.fst with | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1 :=
    fun n => (Rat.cast_le (K := ℝ)).mp <| (map_sum (Rat.castHom ℝ) _ _).trans_le <|
      (Finset.sum_congr rfl fun i _ => by cases req i <;> simp).trans_le <|
        (hbound n).trans_eq Rat.cast_one.symm
  let M : DescriptionMethod α :=
    { run p := ⟨kcStreamEval req p, fun t _ => kcStreamEval_mono req p (Nat.le_succ t)⟩ }
  have hprod : ∀ p x, M.Produces p x ↔ x ∈ Nat.rfindOpt (kcStreamEval req p) := fun p _ =>
    produces_iff_exists_mem_runFor.trans
      (Nat.rfindOpt_mono fun hmn => kcStreamEval_mono req p hmn).symm
  refine ⟨M, fun p₁ ⟨x₁, h₁⟩ p₂ ⟨x₂, h₂⟩ =>
      isPrefixFree_rfindOpt_kcStreamEval req hbound_rat p₁
        (Part.dom_iff_mem.mpr ⟨x₁, (hprod _ _).mp h₁⟩) p₂
        (Part.dom_iff_mem.mpr ⟨x₂, (hprod _ _).mp h₂⟩),
    ⟨_, Partrec.rfindOpt <| Computable₂.mk <|
      (computable_kcStreamEval (Computable₂.mk (f := fun (_ : Unit) i => req i)
        (hreq.comp .snd))).comp (Computable.pair (.const ()) .fst) .snd, hprod⟩,
    fun i ℓ y hiy => ?_⟩
  obtain ⟨w, hw, hlen⟩ :=
    exists_kcCode_eq_some_of_sum_le_one hbound_rat (i := i) (ℓ := ℓ) (by simp [hiy])
  exact ⟨w, hlen, produces_iff_exists_mem_runFor.mpr ⟨i + 1,
    (mem_kcStreamEval_iff req hbound_rat w).mpr ⟨i, Nat.lt_succ_self i, hw, by simp [hiy]⟩⟩⟩

/-- **Kraft–Chaitin theorem** (`tsum` form) [LiVitanyi2019, ShenUspenskyVereshchagin2017]: every
computable sequence of requests `(ℓ_i, y_i)` whose Kraft sum `∑' i, 2⁻¹ ^ ℓ_i` is summable and
at most `1` is realized by a prefix-free partial recursive `DescriptionMethod α`. -/
theorem kraftChaitin {α : Type*} [Primcodable α] {req : ℕ → Option (ℕ × α)}
    (hreq : Computable req)
    (hsummable : Summable fun i : ℕ =>
      match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ)
    (hbound : ∑' i : ℕ,
      (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1) :
    ∃ M : DescriptionMethod α,
      M.IsPrefixFree ∧
      (∃ eval : List Bool →. α, Partrec eval ∧ ∀ p x, M.Produces p x ↔ x ∈ eval p) ∧
      ∀ i ℓ y, req i = some (ℓ, y) → ∃ p : List Bool, p.length = ℓ ∧ M.Produces p y :=
  kraftChaitin_of_sum_le_one hreq fun n =>
    (hsummable.sum_le_tsum (Finset.range n) fun i _ => by cases req i <;> positivity).trans hbound

/-- Prefix-free minorization form of the **Kraft–Chaitin theorem** (finite partial sums): any
computable request stream `(ℓ_i, y_i)` with partial Kraft sums at most `1` gives
`K_U(y_i) ≤ ℓ_i + c` for a uniform constant `c`. -/
theorem MinorizesPrefixPartrec.kraftChaitin_of_sum_le_one {α : Type*} [Primcodable α]
    {U : DescriptionMethod α} (hU : U.MinorizesPrefixPartrec) {req : ℕ → Option (ℕ × α)}
    (hreq : Computable req)
    (hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1) :
    ∃ c : ℕ, ∀ i ℓ y, req i = some (ℓ, y) → U.ecomplexity y ≤ ℓ + c := by
  obtain ⟨M, hpf, ⟨eval, heval, hprod⟩, hreal⟩ :=
    _root_.Cslib.Kolmogorov.DescriptionMethod.kraftChaitin_of_sum_le_one hreq hbound
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_of_partrec_eval hpf heval hprod
  refine ⟨c, fun i ℓ y hiy => ?_⟩
  obtain ⟨p, hlen, hp⟩ := hreal i ℓ y hiy
  exact (hc y).trans <| add_le_add_left (hlen ▸ M.ecomplexity_le_length hp) (c : ℕ∞)

/-- Prefix-free minorization form of the **Kraft–Chaitin theorem** (`tsum` form). -/
theorem MinorizesPrefixPartrec.kraftChaitin {α : Type*} [Primcodable α]
    {U : DescriptionMethod α} (hU : U.MinorizesPrefixPartrec) {req : ℕ → Option (ℕ × α)}
    (hreq : Computable req)
    (hsummable : Summable fun i : ℕ =>
      match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ)
    (hbound : ∑' i : ℕ,
      (match req i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1) :
    ∃ c : ℕ, ∀ i ℓ y, req i = some (ℓ, y) → U.ecomplexity y ≤ ℓ + c :=
  hU.kraftChaitin_of_sum_le_one hreq fun n =>
    (hsummable.sum_le_tsum (Finset.range n) fun i _ => by cases req i <;> positivity).trans hbound

end DescriptionMethod

end Cslib.Kolmogorov


