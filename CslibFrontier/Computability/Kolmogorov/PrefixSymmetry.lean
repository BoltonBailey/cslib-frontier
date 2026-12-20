/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Data.List.Primrec

/-!
# Conditional prefix-free complexity and exact symmetry of information

This file develops **conditional prefix-free Kolmogorov complexity** `K(y | x)` over
`condUniversalPrefix : ℕ → DescriptionMethod ℕ` and **exact symmetry of information**
[LiVitanyi2019, ShenUspenskyVereshchagin2017], avoiding the `O(log C)` loss present in plain
Kolmogorov complexity (`CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation`).

* **Conditional prefix-free invariance**: `condUniversalPrefix y` parses `codeHeader c ++ p` and
  runs `p` under `ofPrefixCode (c.curry y)`. It is uniformly partial recursive (`IsCondPartrec`),
  prefix-free for every condition `y`, and additively optimal among all partial recursive
  prefix-free conditional methods (`exists_ecomplexity_condUniversalPrefix_le_of_partrec₂`).
* **Prefix-free chain rule**: concatenating a prefix-free program for `x` with a conditional
  prefix-free program for `y` given `x` requires no extra separator overhead, giving
  `K(x, y) ≤ K(x) + K(y | x) + O(1)` (`exists_complexity_universalPrefix_pair_le_add`).
* **Uniform conditional Kraft–Chaitin**: every uniformly computable family of conditional request
  streams `req : ℕ → ℕ → Option (ℕ × ℕ)` with Kraft sum at most `1` for every condition `y` yields
  a single uniform constant `c` with `K(z | y) ≤ ℓ + c` (`condKraftChaitin_of_sum_le_one`).
* **Shortest programs and exact symmetry of information**: defining `shortestPrefixProgram x` (`x*`,
  the earliest halting prefix-free program of minimal length `K(x)` for `x`), we prove condition
  equivalence `|K(y | x, K(x)) - K(y | x*)| ≤ O(1)`
  (`exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgram_le`) and apply
  Levin's coding bound to the marginal semimeasure `x ↦ ∑' y, m(Nat.pair x y)` to obtain exact
  symmetry of information for both `ℕ` and `List Bool`:
  - `|K(x, y) - K(x) - K(y | x, K(x))| ≤ O(1)`,
  - `|K(x, y) - K(x) - K(y | x*)| ≤ O(1)`, and
  - `|I_K(x : y) - I_K(y : x)| ≤ O(1)` (`exists_abs_prefixInformation_symm`).

## Main definitions

* `Cslib.Kolmogorov.DescriptionMethod.condUniversalPrefix`: conditional universal prefix-free
  description method on `ℕ`.
* `Cslib.Kolmogorov.DescriptionMethod.condUniversalPrefixBits`: binary-string version on
  `List Bool`.
* `Cslib.Kolmogorov.DescriptionMethod.shortestPrefixProgram`: canonical shortest prefix-free
  program `x*` for `x : ℕ`.
* `Cslib.Kolmogorov.DescriptionMethod.shortestPrefixProgramBits`: canonical shortest prefix-free
  program `x*` for `x : List Bool` under `universalPrefixBits` (`|x*| = K(x)` for every `x`).
* `Cslib.Kolmogorov.prefixInformation`: prefix algorithmic mutual information
  `I_K(x : y) = K(y) - K(y | x*)`.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_condUniversalPrefix`,
  `Cslib.Kolmogorov.DescriptionMethod.isCondPartrec_condUniversalPrefix`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_condUniversalPrefix_le_of_partrec₂`:
  uniform conditional prefix-free invariance.
* `Cslib.Kolmogorov.DescriptionMethod.condKraftChaitin_of_sum_le_one`: uniform conditional
  Kraft–Chaitin theorem.
* `Cslib.Kolmogorov.DescriptionMethod.exists_complexity_universalPrefix_pair_le_add`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_complexity_universalPrefix_pair_le_add_pair`:
  prefix-free chain rules `K(x, y) ≤ K(x) + K(y | x) + O(1)` and
  `K(x, y) ≤ K(x) + K(y | x, K(x)) + O(1)`.
* `exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgram_le`:
  inter-convertibility `|K(y | x, K(x)) - K(y | x*)| ≤ O(1)`.
* `Cslib.Kolmogorov.DescriptionMethod.exists_abs_complexity_universalPrefix_pair_sub_le`,
  `exists_abs_complexity_universalPrefix_pair_sub_shortestProgram_le`,
  `exists_abs_complexity_universalPrefixBits_pair_sub_shortestProgram_le`:
  **exact symmetry of information** for prefix-free complexity.
* `Cslib.Kolmogorov.exists_prefixInformation_ge`,
  `Cslib.Kolmogorov.exists_abs_prefixInformation_sub_le`,
  `Cslib.Kolmogorov.exists_abs_prefixInformation_symm`: exact symmetry of algorithmic mutual
  information.

## References

* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators Filter Topology

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec

namespace DescriptionMethod

/-! ### Conditional prefix-free universal description method -/

/-- The *conditional universal prefix-free* description method given `y : ℕ`: `parseCodeHeader`
strictly parses `codeHeader c ++ p`, and then runs `p` under `ofPrefixCode (c.curry y)`. -/
def condUniversalPrefix (y : ℕ) : DescriptionMethod ℕ where
  run q := match parseCodeHeader q with
    | Option.none => Computation.empty ℕ
    | some (c, p) => (ofPrefixCode (c.curry y)).run p

@[simp]
theorem condUniversalPrefix_run_codeHeader_append (y : ℕ) (c : Code) (p : List Bool) :
    (condUniversalPrefix y).run (codeHeader c ++ p) = (ofPrefixCode (c.curry y)).run p := by
  simp [condUniversalPrefix, parseCodeHeader_codeHeader_append]

theorem condUniversalPrefix_produces_iff {y : ℕ} {q : List Bool} {x : ℕ} :
    (condUniversalPrefix y).Produces q x ↔
      ∃ c p, parseCodeHeader q = some (c, p) ∧ (ofPrefixCode (c.curry y)).Produces p x := by
  simp only [Produces, condUniversalPrefix]
  rcases parseCodeHeader q with _ | ⟨c, p⟩ <;> simp [Computation.notMem_empty]

theorem condUniversalPrefix_produces_codeHeader_append {y : ℕ} {c : Code} {p : List Bool}
    {x : ℕ} :
    (condUniversalPrefix y).Produces (codeHeader c ++ p) x ↔
      (ofPrefixCode (c.curry y)).Produces p x := by
  rw [Produces, condUniversalPrefix_run_codeHeader_append, Produces]

private theorem complexity_le_complexity_add {α β : Type*} {M : DescriptionMethod α}
    {N : DescriptionMethod β} {w : α} {z : β} {c : ℕ} (hz : N.ecomplexity z ≠ ⊤)
    (h : ∀ q, N.Produces q z → M.ecomplexity w ≤ q.length + c) :
    M.complexity w ≤ N.complexity z + c := by
  obtain ⟨q, hq, hlen⟩ := exists_length_eq_complexity hz
  rw [← hlen]
  exact complexity_le_of_ecomplexity_le (mod_cast h q hq)

/-- For every condition `y`, `condUniversalPrefix y` is prefix-free. -/
theorem isPrefixFree_condUniversalPrefix (y : ℕ) : (condUniversalPrefix y).IsPrefixFree := by
  rintro q₁ ⟨x₁, h₁⟩ q₂ ⟨x₂, h₂⟩ hpref
  obtain ⟨c₁, p₁, hp₁, hprod₁⟩ := condUniversalPrefix_produces_iff.mp h₁
  obtain ⟨c₂, p₂, hp₂, hprod₂⟩ := condUniversalPrefix_produces_iff.mp h₂
  obtain ⟨rfl, hp'⟩ := prefix_of_parseCodeHeader_eq_some hp₁ hp₂ hpref
  have hpeq := isPrefixFree_ofPrefixCode (c₁.curry y) p₁ ⟨x₁, hprod₁⟩ p₂ ⟨x₂, hprod₂⟩ hp'
  rw [← (parseCodeHeader_eq_some_iff.mp hp₁), ← (parseCodeHeader_eq_some_iff.mp hp₂), hpeq]

/-- Joint partial recursive evaluation of `condUniversalPrefix` in `(y, q)`. -/
theorem partrec₂_condUniversalPrefix_eval :
    Partrec₂ fun (y : ℕ) (q : List Bool) =>
      Nat.rfindOpt fun n =>
        (parseCodeHeader q).bind fun cp => (prefixAccepted (cp.1.curry y) n).lookup cp.2 := by
  have hc : Primrec fun arg : ((ℕ × List Bool) × ℕ) × (Code × List Bool) =>
      (arg.2.1.curry arg.1.1.1, arg.2.2) :=
    Primrec.pair
      (Code.primrec₂_curry.comp (Primrec.fst.comp .snd) (Primrec.fst.comp (Primrec.fst.comp .fst)))
      (Primrec.snd.comp .snd)
  exact Partrec.rfindOpt <| (Primrec.option_bind
    (primrec_parseCodeHeader.comp (Primrec.snd.comp .fst))
    (primrec₂_prefixAccepted_lookup.comp hc (Primrec.snd.comp .fst)).to₂).to_comp

theorem isCondPartrec_condUniversalPrefix : IsCondPartrec condUniversalPrefix := by
  refine ⟨_, partrec₂_condUniversalPrefix_eval, fun y q x => ?_⟩
  have hmono {z m n : ℕ} (hmn : m ≤ n) :
      z ∈ ((parseCodeHeader q).bind fun cp => (prefixAccepted (cp.1.curry y) m).lookup cp.2) →
      z ∈ ((parseCodeHeader q).bind fun cp => (prefixAccepted (cp.1.curry y) n).lookup cp.2) := by
    simp only [Option.mem_def, Option.bind_eq_some_iff]
    exact fun ⟨cp, hcp, hlook⟩ => ⟨cp, hcp, lookup_prefixAccepted_mono hmn hlook⟩
  rw [condUniversalPrefix_produces_iff, Nat.rfindOpt_mono hmono]
  simp only [Option.mem_def, Option.bind_eq_some_iff, ofPrefixCode_produces_iff,
    mem_prefixAccepted_iff_lookup, Prod.exists]
  grind

/-- **Uniform conditional prefix-free invariance** for partial recursive decoders: if `f y p` is
jointly partial recursive and prefix-free in `p` for every `y`, then `K(x | y) ≤ |p| + c`
for a uniform constant `c`. -/
theorem exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ {f : ℕ → List Bool →. ℕ}
    (hf : Partrec₂ f) (hpf : ∀ y : ℕ, InformationTheory.IsPrefixFree {p | (f y p).Dom}) :
    ∃ c : ℕ, ∀ y q x, x ∈ f y q → (condUniversalPrefix y).ecomplexity x ≤ q.length + c := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨(codeHeader c).length, fun y q x hx => ?_⟩
  have hiff : ∀ p z, (ofCode (c.curry y)).Produces p z ↔ z ∈ f y p := fun p z => by
    simp [ofCode_produces_iff, Code.eval_curry, hc]
  have hcode_pf : (ofCode (c.curry y)).IsPrefixFree :=
    (hpf y).anti fun p ⟨z, hz⟩ => Part.dom_iff_mem.mpr ⟨z, (hiff p z).mp hz⟩
  exact (ecomplexity_le_length <| condUniversalPrefix_produces_codeHeader_append.mpr <|
    (ofPrefixCode_produces_iff_of_isPrefixFree hcode_pf).mpr ((hiff q x).mpr hx)).trans
    (by rw [List.length_append, Nat.cast_add, add_comm])

/-- Conditional prefix-free invariance for conditional description methods. -/
theorem IsCondPartrec.exists_ecomplexity_condUniversalPrefix_le
    {N : ℕ → DescriptionMethod ℕ} (hN : IsCondPartrec N) (hpf : ∀ y, (N y).IsPrefixFree) :
    ∃ c : ℕ, ∀ y x, (condUniversalPrefix y).ecomplexity x ≤ (N y).ecomplexity x + c := by
  obtain ⟨f, hf, hN_eq⟩ := hN
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ hf fun y =>
    (hpf y).anti fun p h => (Part.dom_iff_mem.mp h).imp fun x => (hN_eq y p x).mpr
  refine ⟨c, fun y x => ?_⟩
  by_cases h : (N y).ecomplexity x = ⊤
  · simp [h]
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity h
  exact hlen ▸ hc y p x ((hN_eq y p x).mp hp)

private theorem exists_ecomplexity_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ y x, (condUniversalPrefix y).ecomplexity x ≤ universalPrefix.ecomplexity x + c :=
  let ⟨f, hf, hU⟩ := isPartrec_universalPrefix
  IsCondPartrec.exists_ecomplexity_condUniversalPrefix_le (N := fun _ => universalPrefix)
    ⟨fun _ q => f q, hf.comp .snd, fun _ => hU⟩ fun _ => isPrefixFree_universalPrefix

/-- Every natural number has finite complexity under `condUniversalPrefix y`. -/
theorem ecomplexity_condUniversalPrefix_ne_top (y x : ℕ) :
    (condUniversalPrefix y).ecomplexity x ≠ ⊤ :=
  let ⟨_, hc⟩ := exists_ecomplexity_condUniversalPrefix_le
  ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨ecomplexity_universalPrefix_ne_top x, ENat.natCast_ne_top _⟩) (hc y x)

@[simp]
theorem natCast_complexity_condUniversalPrefix (y x : ℕ) :
    ((condUniversalPrefix y).complexity x : ℕ∞) = (condUniversalPrefix y).ecomplexity x :=
  natCast_complexity (ecomplexity_condUniversalPrefix_ne_top y x)

/-- Dropping a condition bound in `ℕ`: `K(x | y) ≤ K(x) + c`. -/
theorem exists_complexity_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ y x, (condUniversalPrefix y).complexity x ≤ universalPrefix.complexity x + c :=
  let ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le
  ⟨c, fun y x => complexity_le_of_ecomplexity_le (by simpa using hc y x)⟩

/-- Self-complexity bound: `K(y | y) ≤ c`. -/
theorem exists_complexity_condUniversalPrefix_self_le :
    ∃ c : ℕ, ∀ y : ℕ, (condUniversalPrefix y).complexity y ≤ c := by
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂
    (f := fun y q => ((if q = [] then some y else none : Option ℕ) : Part ℕ))
    (Computable.ofOption (Primrec.ite (Primrec.eq.comp .snd (.const []))
      (Primrec.option_some.comp .fst) (.const none)).to_comp)
    fun _ _ h₁ _ h₂ _ => by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      split_ifs at h₁ h₂ <;> simp_all
  exact ⟨c, fun y => complexity_le_of_ecomplexity_le (by simpa using hc y [] y (by simp))⟩

/-- Computing a computable transformation `φ : ℕ → ℕ` increases prefix-free complexity by at most
a constant: `K(φ x) ≤ K(x) + c`. -/
theorem exists_complexity_universalPrefix_comp_le {φ : ℕ → ℕ} (hφ : Computable φ) :
    ∃ c : ℕ, ∀ x : ℕ, universalPrefix.complexity (φ x) ≤ universalPrefix.complexity x + c := by
  obtain ⟨eval, heval, hU⟩ := isPartrec_universalPrefix
  obtain ⟨c, hc⟩ := minorizesPrefixPartrec_universalPrefix _ (heval.map (hφ.comp .snd).to₂) <|
    isPrefixFree_universalPrefix.anti fun q h =>
      let ⟨_, hx⟩ := Part.dom_iff_mem.mp h
      let ⟨x, hqx, _⟩ := (Part.mem_map_iff _).mp hx
      ⟨x, (hU q x).mpr hqx⟩
  exact ⟨c, fun x => complexity_le_complexity_add (ecomplexity_universalPrefix_ne_top x)
    fun p hp => hc p (φ x) (Part.mem_map φ ((hU p x).mp hp))⟩

/-- Condition-transformation lemma: if a partial recursive function `g : ℕ →. ℕ` maps condition
`y` to condition `x`, then `K(z | y) ≤ K(z | x) + c` uniformly in `y, x, z`. -/
theorem exists_complexity_condUniversalPrefix_le_of_partrec_map {g : ℕ →. ℕ} (hg : Partrec g) :
    ∃ c : ℕ, ∀ y x z, x ∈ g y →
      (condUniversalPrefix y).complexity z ≤ (condUniversalPrefix x).complexity z + c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂
    (f := fun y q => (g y).bind fun x => evalC x q)
    (Partrec.bind (hg.comp .fst) (hevalC.comp .snd (Computable.snd.comp .fst)).to₂)
    fun _ q₁ h₁ q₂ h₂ hpref => by
      obtain ⟨z₁, x₁, hx₁, hq₁⟩ := (Part.dom_iff_mem.mp h₁).imp fun _ => Part.mem_bind_iff.mp
      obtain ⟨z₂, x₂, hx₂, hq₂⟩ := (Part.dom_iff_mem.mp h₂).imp fun _ => Part.mem_bind_iff.mp
      obtain rfl := Part.mem_unique hx₁ hx₂
      exact isPrefixFree_condUniversalPrefix x₁ q₁ ⟨z₁, (hC x₁ q₁ z₁).mpr hq₁⟩
        q₂ ⟨z₂, (hC x₁ q₂ z₂).mpr hq₂⟩ hpref
  exact ⟨c, fun y x z hx => complexity_le_complexity_add
    (ecomplexity_condUniversalPrefix_ne_top x z)
    fun q hq => hc y q z (Part.mem_bind_iff.mpr ⟨x, hx, (hC x q z).mp hq⟩)⟩

/-- Conditional computable postprocessing: `K(φ y z | y) ≤ K(z | y) + c`. -/
theorem exists_complexity_condUniversalPrefix_comp_le {φ : ℕ → ℕ → ℕ} (hφ : Computable₂ φ) :
    ∃ c : ℕ, ∀ y z : ℕ,
      (condUniversalPrefix y).complexity (φ y z) ≤ (condUniversalPrefix y).complexity z + c := by
  obtain ⟨evalC, hevalC, hC⟩ := isCondPartrec_condUniversalPrefix
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂
    (f := fun y q => (evalC y q).map (φ y))
    (hevalC.map (hφ.comp (Computable.fst.comp .fst) .snd).to₂) fun y =>
      (isPrefixFree_condUniversalPrefix y).anti fun q h =>
        let ⟨_, hw⟩ := Part.dom_iff_mem.mp h
        let ⟨z, hz, _⟩ := (Part.mem_map_iff _).mp hw
        ⟨z, (hC y q z).mpr hz⟩
  exact ⟨c, fun y z => complexity_le_complexity_add (ecomplexity_condUniversalPrefix_ne_top y z)
    fun q hq => hc y q (φ y z) (Part.mem_map (φ y) ((hC y q z).mp hq))⟩

/-- Binary-string conditional universal prefix-free description method. -/
@[expose] noncomputable def condUniversalPrefixBits (y : List Bool) :
    DescriptionMethod (List Bool) :=
  (condUniversalPrefix (encode y)).map fun n => (decode (α := List Bool) n).getD []

theorem isPrefixFree_condUniversalPrefixBits (y : List Bool) :
    (condUniversalPrefixBits y).IsPrefixFree :=
  (isPrefixFree_condUniversalPrefix (encode y)).map _

private theorem ecomplexity_condUniversalPrefixBits_le_encode (y x : List Bool) :
    (condUniversalPrefixBits y).ecomplexity x ≤
      (condUniversalPrefix (encode y)).ecomplexity (encode x) := by
  simpa [condUniversalPrefixBits, encodek] using
    (condUniversalPrefix (encode y)).ecomplexity_map_le
      (fun n => (decode (α := List Bool) n).getD []) (encode x)

theorem ecomplexity_condUniversalPrefixBits_ne_top (y x : List Bool) :
    (condUniversalPrefixBits y).ecomplexity x ≠ ⊤ :=
  ne_top_of_le_ne_top (ecomplexity_condUniversalPrefix_ne_top (encode y) (encode x))
    (ecomplexity_condUniversalPrefixBits_le_encode y x)

@[simp]
theorem natCast_complexity_condUniversalPrefixBits (y x : List Bool) :
    ((condUniversalPrefixBits y).complexity x : ℕ∞) =
      (condUniversalPrefixBits y).ecomplexity x :=
  natCast_complexity (ecomplexity_condUniversalPrefixBits_ne_top y x)

private theorem exists_complexity_universalPrefix_comp_universalPrefixBits_le
    {ψ : List Bool → ℕ} (hψ : Computable ψ) :
    ∃ c : ℕ, ∀ x : List Bool,
      universalPrefix.complexity (ψ x) ≤ universalPrefixBits.complexity x + c := by
  obtain ⟨c, hc⟩ := exists_complexity_universalPrefix_comp_le <|
    hψ.comp (Computable.option_getD .decode (.const ([] : List Bool)))
  refine ⟨c, fun x => ?_⟩
  obtain ⟨p, hp, hlen⟩ := exists_length_eq_complexity (ecomplexity_universalPrefixBits_ne_top x)
  obtain ⟨n, hpn, rfl⟩ := map_produces_iff.mp hp
  exact (hc n).trans <| Nat.add_le_add_right
    (hlen ▸ complexity_le_of_ecomplexity_le (ecomplexity_le_length hpn)) c

private theorem complexity_universalPrefixBits_le_encode (x : List Bool) :
    universalPrefixBits.complexity x ≤ universalPrefix.complexity (encode x) :=
  complexity_le_of_ecomplexity_le <| by
    simpa [universalPrefixBits, encodek] using
      universalPrefix.ecomplexity_map_le (fun n => (decode (α := List Bool) n).getD []) (encode x)

private theorem exists_complexity_condBits_encode_le_condUniversalPrefixBits :
    ∃ c : ℕ, ∀ y x : List Bool,
      (condUniversalPrefix (encode y)).complexity (encode x) ≤
        (condUniversalPrefixBits y).complexity x + c := by
  obtain ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_comp_le (φ := fun _ n =>
    encode ((decode (α := List Bool) n).getD [])) <|
    (Primrec.encode.to_comp.comp (Computable.option_getD .decode (.const []))).comp .snd
  refine ⟨c, fun y x => ?_⟩
  obtain ⟨p, hp, hlen⟩ :=
    exists_length_eq_complexity (ecomplexity_condUniversalPrefixBits_ne_top y x)
  obtain ⟨n, hpn, rfl⟩ := map_produces_iff.mp hp
  exact (hc (encode y) n).trans <| Nat.add_le_add_right
    (hlen ▸ complexity_le_of_ecomplexity_le (ecomplexity_le_length hpn)) c

private theorem complexity_condUniversalPrefixBits_le_encode (y x : List Bool) :
    (condUniversalPrefixBits y).complexity x ≤
      (condUniversalPrefix (encode y)).complexity (encode x) :=
  complexity_le_of_ecomplexity_le <| by
    simpa using ecomplexity_condUniversalPrefixBits_le_encode y x

/-! ### Prefix-free chain rule -/

private theorem primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) :=
  (Primrec.list_getElem?.comp hf (Primrec.list_findIdx hf hp)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons hd tl ih => cases h : p a hd <;> simp [List.findIdx_cons, h, ih]

private theorem IsPrefixFree.eq_of_prefix {α : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) {p₁ p₂ r : List Bool} {x₁ x₂ : α} (h₁ : M.Produces p₁ x₁)
    (h₂ : M.Produces p₂ x₂) (hp₁ : p₁ <+: r) (hp₂ : p₂ <+: r) : p₁ = p₂ :=
  (List.prefix_or_prefix_of_prefix hp₁ hp₂).elim (hM p₁ ⟨x₁, h₁⟩ p₂ ⟨x₂, h₂⟩)
    fun h => (hM p₂ ⟨x₂, h₂⟩ p₁ ⟨x₁, h₁⟩ h).symm

private def chainPairStep (key : List Bool × ℕ → ℕ) (r : List Bool) (n : ℕ) : Option ℕ :=
  ((universalPrefixTable n).find? fun px => decide (px.1 <+: r)).bind fun px =>
    (parseCodeHeader (r.drop px.1.length)).bind fun cp =>
      ((prefixAccepted (cp.1.curry (key px)) n).lookup cp.2).map fun y => Nat.pair px.2 y

private theorem primrec₂_chainPairStep {key : List Bool × ℕ → ℕ} (hkey : Primrec key) :
    Primrec₂ (chainPairStep key) :=
  Primrec₂.mk <| Primrec.option_bind
    (primrec_list_find? (primrec_universalPrefixTable.comp .snd) <| Primrec₂.mk <|
      Primrec.list_isPrefix.decide.comp (Primrec.fst.comp .snd) (Primrec.fst.comp .fst)) <|
    Primrec₂.mk <| Primrec.option_bind
      (primrec_parseCodeHeader.comp <| Primrec.list_drop.comp
        (Primrec.list_length.comp (Primrec.fst.comp .snd)) (Primrec.fst.comp .fst)) <|
      Primrec₂.mk <| Primrec.option_map
        (primrec₂_prefixAccepted_lookup.comp
          (Primrec.pair
            (Code.primrec₂_curry.comp (Primrec.fst.comp .snd) (hkey.comp (Primrec.snd.comp .fst)))
            (Primrec.snd.comp .snd))
          (Primrec.snd.comp (Primrec.fst.comp .fst)))
        (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .fst))) .snd)

private theorem exists_complexity_universalPrefix_pair_le_add_key
    {key : List Bool × ℕ → ℕ} (hkey : Primrec key) :
    ∃ c : ℕ, ∀ (p : List Bool) (x y : ℕ), universalPrefix.Produces p x →
      universalPrefix.complexity (Nat.pair x y) ≤
        p.length + (condUniversalPrefix (key (p, x))).complexity y + c := by
  let evalChain : List Bool →. ℕ := fun r => Nat.rfindOpt (chainPairStep key r)
  have hmono {r : List Bool} {z m n : ℕ} (hmn : m ≤ n) (hz : z ∈ chainPairStep key r m) :
      z ∈ chainPairStep key r n := by
    simp only [chainPairStep, Option.mem_def, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hz ⊢
    obtain ⟨px, hm, cp, hcp, y, hy, rfl⟩ := hz
    obtain ⟨_, htail⟩ := universalPrefixTable_prefix hmn
    exact ⟨px, by rw [← htail, List.find?_append, hm, Option.some_or],
      cp, hcp, y, lookup_prefixAccepted_mono hmn hy, rfl⟩
  have hspec {r : List Bool} {z : ℕ} (hz : z ∈ evalChain r) :
      ∃ p x y, p <+: r ∧ universalPrefix.Produces p x ∧
        (condUniversalPrefix (key (p, x))).Produces (r.drop p.length) y := by
    obtain ⟨n, hn⟩ := (Nat.rfindOpt_mono hmono).mp hz
    simp only [chainPairStep, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨⟨p, x⟩, hm, ⟨c, q⟩, hcp, y, hy, rfl⟩ := hn
    exact ⟨p, x, y, by simpa using List.find?_some hm,
      mem_universalPrefixTable_produces (List.mem_of_find?_eq_some hm),
      condUniversalPrefix_produces_iff.mpr
        ⟨c, q, hcp, ofPrefixCode_produces_iff.mpr ⟨n, mem_prefixAccepted_iff_lookup.mpr hy⟩⟩⟩
  have hpf : InformationTheory.IsPrefixFree {r | (evalChain r).Dom} := fun _ h₁ _ h₂ hpref => by
    obtain ⟨p₁, x₁, y₁, ⟨s₁, rfl⟩, hx₁, hy₁⟩ := hspec (Part.dom_iff_mem.mp h₁).choose_spec
    obtain ⟨p₂, x₂, y₂, ⟨s₂, rfl⟩, hx₂, hy₂⟩ := hspec (Part.dom_iff_mem.mp h₂).choose_spec
    obtain rfl := isPrefixFree_universalPrefix.eq_of_prefix hx₁ hx₂
      ((List.prefix_append p₁ s₁).trans hpref) (List.prefix_append p₂ s₂)
    obtain rfl := hx₁.unique hx₂
    simpa using isPrefixFree_condUniversalPrefix (key (p₁, x₁)) _ ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩
      (hpref.drop p₁.length)
  obtain ⟨c, hc⟩ := minorizesPrefixPartrec_universalPrefix evalChain
    (Partrec.rfindOpt (primrec₂_chainPairStep hkey).to_comp) hpf
  refine ⟨c, fun p x y hp => ?_⟩
  obtain ⟨q, hq, hqlen⟩ :=
    exists_length_eq_complexity (ecomplexity_condUniversalPrefix_ne_top (key (p, x)) y)
  obtain ⟨n₁, hn₁⟩ := produces_iff_exists_mem_universalPrefixTable.mp hp
  obtain ⟨c₀, q₀, hcp₀, hq₀⟩ := condUniversalPrefix_produces_iff.mp hq
  obtain ⟨n₂, hn₂⟩ := ofPrefixCode_produces_iff.mp hq₀
  obtain ⟨⟨p', x'⟩, hmatch⟩ := Option.isSome_iff_exists.mp <|
    (List.find?_isSome (p := fun px : List Bool × ℕ => decide (px.1 <+: p ++ q))).mpr
      ⟨(p, x), (universalPrefixTable_prefix (le_max_left n₁ n₂)).subset hn₁,
        decide_eq_true (List.prefix_append p q)⟩
  have hx' := mem_universalPrefixTable_produces (List.mem_of_find?_eq_some hmatch)
  obtain rfl := isPrefixFree_universalPrefix.eq_of_prefix hp hx' (List.prefix_append p q)
    (by simpa using List.find?_some hmatch)
  obtain rfl := hp.unique hx'
  have hstep : Nat.pair x y ∈ chainPairStep key (p ++ q) (max n₁ n₂) := by
    simp only [chainPairStep, hmatch, Option.bind_some, List.drop_left, hcp₀,
      Option.mem_def, Option.map_eq_some_iff]
    exact ⟨y, mem_prefixAccepted_iff_lookup.mp
      ((prefixAccepted_prefix (c₀.curry (key (p, x))) (le_max_right n₁ n₂)).subset hn₂), rfl⟩
  rw [← hqlen, ← List.length_append]
  exact complexity_le_of_ecomplexity_le <|
    mod_cast hc (p ++ q) (Nat.pair x y) ((Nat.rfindOpt_mono hmono).mpr ⟨max n₁ n₂, hstep⟩)

/-- **Prefix-free chain rule** (no logarithmic overhead): `K(x, y) ≤ K(x) + K(y | x) + c`
[LiVitanyi2019, ShenUspenskyVereshchagin2017]. -/
theorem exists_complexity_universalPrefix_pair_le_add :
    ∃ c : ℕ, ∀ x y : ℕ,
      universalPrefix.complexity (Nat.pair x y) ≤
        universalPrefix.complexity x + (condUniversalPrefix x).complexity y + c :=
  let ⟨c, hc⟩ := exists_complexity_universalPrefix_pair_le_add_key .snd
  ⟨c, fun x y =>
    let ⟨p, hp, hlen⟩ := exists_length_eq_complexity (ecomplexity_universalPrefix_ne_top x)
    hlen ▸ hc p x y hp⟩

/-- Prefix-free chain rule conditioned on `(x, K(x))`: `K(x, y) ≤ K(x) + K(y | x, K(x)) + c`. -/
theorem exists_complexity_universalPrefix_pair_le_add_pair :
    ∃ c : ℕ, ∀ x y : ℕ,
      universalPrefix.complexity (Nat.pair x y) ≤
        universalPrefix.complexity x +
          (condUniversalPrefix (Nat.pair x (universalPrefix.complexity x))).complexity y + c :=
  let ⟨c, hc⟩ := exists_complexity_universalPrefix_pair_le_add_key
    (Primrec₂.natPair.comp .snd (Primrec.list_length.comp .fst))
  ⟨c, fun x y =>
    let ⟨p, hp, hlen⟩ := exists_length_eq_complexity (ecomplexity_universalPrefix_ne_top x)
    hlen ▸ hc p x y hp⟩

/-! ### Uniform conditional Kraft–Chaitin theorem -/

/-- **Uniform conditional Kraft–Chaitin theorem**: any jointly computable family of request
streams `req : ℕ → ℕ → Option (ℕ × ℕ)` with Kraft sum at most `1` for every condition `y` yields
one constant `c` with `K(z | y) ≤ ℓ + c` whenever `req y i = some (ℓ, z)`. -/
theorem condKraftChaitin_of_sum_le_one {req : ℕ → ℕ → Option (ℕ × ℕ)} (hreq : Computable₂ req)
    (hbound : ∀ y n : ℕ, ∑ i ∈ Finset.range n,
      (match req y i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1) :
    ∃ c : ℕ, ∀ y i ℓ z, req y i = some (ℓ, z) → (condUniversalPrefix y).ecomplexity z ≤ ℓ + c := by
  have hbound_rat : ∀ y n : ℕ, ∑ i ∈ Finset.range n,
      (match (req y i).map Prod.fst with
      | Option.none => (0 : ℚ) | some ℓ => (2 : ℚ)⁻¹ ^ ℓ) ≤ 1 := fun y n => by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_sum, Rat.cast_one]
    exact (Finset.sum_congr rfl fun i _ => by cases req y i <;> simp).trans_le (hbound y n)
  let eval : ℕ → List Bool →. ℕ := fun y p => Nat.rfindOpt (kcStreamEval (req y) p)
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversalPrefix_le_of_partrec₂ (f := eval)
    (Partrec.rfindOpt (computable_kcStreamEval hreq))
    fun y => isPrefixFree_rfindOpt_kcStreamEval (req y) (hbound_rat y)
  refine ⟨c, fun y i ℓ z hiy => ?_⟩
  obtain ⟨w, hw, hlen⟩ :=
    exists_kcCode_eq_some_of_sum_le_one (hbound_rat y) (i := i) (ℓ := ℓ) (by simp [hiy])
  simpa [hlen] using hc y w z <|
    (Nat.rfindOpt_mono fun hmn => kcStreamEval_mono (req y) w hmn).mpr
      ⟨i + 1, (mem_kcStreamEval_iff (req y) (hbound_rat y) w).mpr
        ⟨i, Nat.lt_succ_self i, hw, by simp [hiy]⟩⟩

/-! ### Canonical shortest programs `x*` and condition equivalence -/

private def firstProgByCand {α : Type*} [DecidableEq α] (φ : ℕ → α) (x : α) (k n : ℕ) :
    Option (List Bool) :=
  ((universalPrefixTable n).find? fun py => decide (φ py.2 = x ∧ py.1.length = k)).map Prod.fst

private theorem primrec_firstProgByCand {α : Type*} [Primcodable α] [DecidableEq α]
    {φ : ℕ → α} (hφ : Primrec φ) :
    Primrec fun arg : (α × ℕ) × ℕ => firstProgByCand φ arg.1.1 arg.1.2 arg.2 :=
  Primrec.option_map₁ .fst |>.comp <|
    primrec_list_find? (primrec_universalPrefixTable.comp .snd) <| Primrec₂.mk <|
      ((Primrec.eq.comp (hφ.comp (Primrec.snd.comp .snd))
          (Primrec.fst.comp (Primrec.fst.comp .fst))).and
        (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp .snd))
          (Primrec.snd.comp (Primrec.fst.comp .fst)))).decide

private theorem firstProgByCand_spec {α : Type*} [DecidableEq α] {φ : ℕ → α}
    {x : α} {k n : ℕ} {p : List Bool} (h : firstProgByCand φ x k n = some p) :
    (∃ y, universalPrefix.Produces p y ∧ φ y = x) ∧ p.length = k := by
  obtain ⟨⟨p', y'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hy, hlen⟩ : φ y' = x ∧ p'.length = k := by simpa using List.find?_some hfind
  exact ⟨⟨y', mem_universalPrefixTable_produces (List.mem_of_find?_eq_some hfind), hy⟩, hlen⟩

private theorem exists_firstProgByCand_of_produces {α : Type*} [DecidableEq α] {φ : ℕ → α}
    {x : α} {k : ℕ} {p : List Bool} (hp : ∃ y, universalPrefix.Produces p y ∧ φ y = x)
    (hlen : p.length = k) :
    ∃ n p', firstProgByCand φ x k n = some p' := by
  obtain ⟨y, hpy, hyx⟩ := hp
  obtain ⟨n, hn⟩ := produces_iff_exists_mem_universalPrefixTable.mp hpy
  exact ⟨n, Option.isSome_iff_exists.mp <| Option.isSome_map.trans <|
    List.find?_isSome.mpr ⟨(p, y), hn, by simp [hyx, hlen]⟩⟩

private noncomputable def firstProgBySearch {α : Type*} [DecidableEq α] (φ : ℕ → α) (xk : ℕ) :
    Part (List Bool) :=
  Nat.rfindOpt (firstProgByCand φ (φ xk.unpair.1) xk.unpair.2)

private theorem partrec_firstProgBySearch {α : Type*} [Primcodable α] [DecidableEq α]
    {φ : ℕ → α} (hφ : Primrec φ) :
    Partrec (firstProgBySearch φ) :=
  Partrec.rfindOpt <| ((primrec_firstProgByCand hφ).comp <|
    ((hφ.comp (Primrec.fst.comp (Primrec.unpair.comp .fst))).pair
      (Primrec.snd.comp (Primrec.unpair.comp .fst))).pair .snd).to_comp

private theorem mem_firstProgBySearch_iff {α : Type*} [Primcodable α] [DecidableEq α]
    {φ : ℕ → α} (hφ_enc : ∀ x, φ (encode x) = x) {x : α} {k : ℕ} {p : List Bool} :
    p ∈ firstProgBySearch φ (Nat.pair (encode x) k) ↔ ∃ n, firstProgByCand φ x k n = some p := by
  have hmono : ∀ {z : List Bool} {m n : ℕ}, m ≤ n →
      z ∈ firstProgByCand φ x k m → z ∈ firstProgByCand φ x k n := fun hmn hz => by
    obtain ⟨_, htail⟩ := universalPrefixTable_prefix hmn
    rw [Option.mem_def, firstProgByCand] at hz ⊢
    rw [← htail, List.find?_append, Option.map_or, hz, Option.some_or]
  simpa [firstProgBySearch, hφ_enc] using Nat.rfindOpt_mono hmono

private theorem dom_firstProgBySearch_complexity {α : Type*} [Primcodable α] [DecidableEq α]
    (M : DescriptionMethod α) {φ : ℕ → α} (hφ_enc : ∀ x, φ (encode x) = x)
    (hprod : ∀ p x, M.Produces p x ↔ ∃ y, universalPrefix.Produces p y ∧ φ y = x)
    (hfin : ∀ x, M.ecomplexity x ≠ ⊤) (x : α) :
    (firstProgBySearch φ (Nat.pair (encode x) (M.complexity x))).Dom :=
  let ⟨p, hp, hplen⟩ := exists_length_eq_complexity (hfin x)
  let ⟨n, p', hn⟩ := exists_firstProgByCand_of_produces ((hprod p x).mp hp) hplen
  Part.dom_iff_mem.mpr ⟨p', (mem_firstProgBySearch_iff hφ_enc).mpr ⟨n, hn⟩⟩

private noncomputable def shortestProgBy {α : Type*} [Primcodable α] [DecidableEq α]
    (M : DescriptionMethod α) (φ : ℕ → α) (hφ_enc : ∀ x, φ (encode x) = x)
    (hprod : ∀ p x, M.Produces p x ↔ ∃ y, universalPrefix.Produces p y ∧ φ y = x)
    (hfin : ∀ x, M.ecomplexity x ≠ ⊤) (x : α) : List Bool :=
  (firstProgBySearch φ (Nat.pair (encode x) (M.complexity x))).get
    (dom_firstProgBySearch_complexity M hφ_enc hprod hfin x)

private theorem shortestProgBy_spec {α : Type*} [Primcodable α] [DecidableEq α]
    (M : DescriptionMethod α) (φ : ℕ → α) (hφ_enc : ∀ x, φ (encode x) = x)
    (hprod : ∀ p x, M.Produces p x ↔ ∃ y, universalPrefix.Produces p y ∧ φ y = x)
    (hfin : ∀ x, M.ecomplexity x ≠ ⊤) (x : α) :
    M.Produces (shortestProgBy M φ hφ_enc hprod hfin x) x ∧
      (shortestProgBy M φ hφ_enc hprod hfin x).length = M.complexity x :=
  let ⟨_, hn⟩ := (mem_firstProgBySearch_iff hφ_enc).mp
    (Part.get_mem (dom_firstProgBySearch_complexity M hφ_enc hprod hfin x))
  let ⟨h1, h2⟩ := firstProgByCand_spec hn
  ⟨(hprod _ x).mpr h1, h2⟩

private theorem exists_abs_complexity_condUniversalPrefix_pair_sub_shortestProgBy_le
    {α : Type*} [Primcodable α] [DecidableEq α]
    (M : DescriptionMethod α) {φ : ℕ → α} (hφ : Primrec φ) (hφ_enc : ∀ x, φ (encode x) = x)
    (hprod : ∀ p x, M.Produces p x ↔ ∃ y, universalPrefix.Produces p y ∧ φ y = x)
    (hfin : ∀ x, M.ecomplexity x ≠ ⊤) :
    ∃ c : ℕ, ∀ (x : α) (z : ℕ),
      |((condUniversalPrefix (Nat.pair (encode x) (M.complexity x))).complexity z : ℤ) -
        (condUniversalPrefix (encode (shortestProgBy M φ hφ_enc hprod hfin x))).complexity z| ≤
          c := by
  obtain ⟨evalU, hevalU, hU⟩ := isPartrec_universalPrefix
  obtain ⟨c₁, hc₁⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map <|
    (partrec_firstProgBySearch hφ).map (Primrec.encode.to_comp.comp .snd).to₂
  have hdec : Computable fun m : ℕ => (decode (α := List Bool) m).getD [] :=
    Computable.option_getD .decode (.const [])
  obtain ⟨c₂, hc₂⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map <|
    (hevalU.comp hdec).map <| (Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (hφ.to_comp.comp .snd))
      (Primrec.list_length.to_comp.comp (hdec.comp .fst))).to₂
  refine ⟨max c₁ c₂, fun x z => abs_le.mpr ?_⟩
  have hspec := shortestProgBy_spec M φ hφ_enc hprod hfin x
  have := hc₁ (Nat.pair (encode x) (M.complexity x))
    (encode (shortestProgBy M φ hφ_enc hprod hfin x)) z
    (Part.mem_map encode (Part.get_mem (dom_firstProgBySearch_complexity M hφ_enc hprod hfin x)))
  obtain ⟨n, hpn, hnx⟩ := (hprod _ x).mp hspec.1
  have := hc₂ (encode (shortestProgBy M φ hφ_enc hprod hfin x))
    (Nat.pair (encode x) (M.complexity x)) z
    ((Part.mem_map_iff _).mpr ⟨n, by simpa using (hU _ n).mp hpn, by simp [hnx, hspec.2]⟩)
  omega

/-- Canonical shortest prefix-free program `x*` for `x : ℕ` (the earliest halting program of
length `K(x)` producing `x` in `universalPrefixTable`). -/
noncomputable def shortestPrefixProgram (x : ℕ) : List Bool :=
  shortestProgBy universalPrefix id (fun _ => rfl)
    (fun _ _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, hy⟩ => hy ▸ h⟩)
    ecomplexity_universalPrefix_ne_top x

theorem universalPrefix_produces_shortestPrefixProgram (x : ℕ) :
    universalPrefix.Produces (shortestPrefixProgram x) x :=
  (shortestProgBy_spec _ _ _ _ _ x).1

@[simp]
theorem length_shortestPrefixProgram (x : ℕ) :
    (shortestPrefixProgram x).length = universalPrefix.complexity x :=
  (shortestProgBy_spec _ _ _ _ _ x).2

/-- Inter-convertibility of conditioning on `(x, K(x))` versus conditioning on `x*`:
`|K(z | x, K(x)) - K(z | x*)| ≤ c`. -/
theorem exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgram_le :
    ∃ c : ℕ, ∀ x z : ℕ,
      |((condUniversalPrefix (Nat.pair x (universalPrefix.complexity x))).complexity z : ℤ) -
        (condUniversalPrefix (encode (shortestPrefixProgram x))).complexity z| ≤ c :=
  exists_abs_complexity_condUniversalPrefix_pair_sub_shortestProgBy_le universalPrefix Primrec.id
    (fun _ => rfl) (fun _ _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, hy⟩ => hy ▸ h⟩)
    ecomplexity_universalPrefix_ne_top

/-- Canonical shortest prefix-free program `x*` for `x : List Bool` under `universalPrefixBits`
(the earliest halting program of length `universalPrefixBits.complexity x` producing `x` in
`universalPrefixTable`). -/
noncomputable def shortestPrefixProgramBits (x : List Bool) : List Bool :=
  shortestProgBy universalPrefixBits (fun m => (decode (α := List Bool) m).getD [])
    (fun x => by simp [encodek]) (fun _ _ => map_produces_iff)
    ecomplexity_universalPrefixBits_ne_top x

theorem universalPrefixBits_produces_shortestPrefixProgramBits (x : List Bool) :
    universalPrefixBits.Produces (shortestPrefixProgramBits x) x :=
  (shortestProgBy_spec _ _ _ _ _ x).1

@[simp]
theorem length_shortestPrefixProgramBits (x : List Bool) :
    (shortestPrefixProgramBits x).length = universalPrefixBits.complexity x :=
  (shortestProgBy_spec _ _ _ _ _ x).2

private theorem exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgramBits_le :
    ∃ c : ℕ, ∀ (x : List Bool) (z : ℕ),
      |((condUniversalPrefix
          (Nat.pair (encode x) (universalPrefixBits.complexity x))).complexity z : ℤ) -
        (condUniversalPrefix (encode (shortestPrefixProgramBits x))).complexity z| ≤ c :=
  exists_abs_complexity_condUniversalPrefix_pair_sub_shortestProgBy_le universalPrefixBits
    (Primrec.option_getD.comp .decode (.const [])) (fun x => by simp [encodek])
    (fun _ _ => map_produces_iff) ecomplexity_universalPrefixBits_ne_top

/-! ### Exact symmetry of information -/

private def prefixTableNew (i : ℕ) : Option (List Bool × ℕ) :=
  if (universalPrefixTable (i + 1)).length = (universalPrefixTable i).length then Option.none
  else universalPrefixCand i

private theorem primrec_prefixTableNew : Primrec prefixTableNew :=
  Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp (primrec_universalPrefixTable.comp .succ))
      (Primrec.list_length.comp primrec_universalPrefixTable))
    (.const none) primrec_universalPrefixCand

private theorem prefixTableNew_eq_some_iff {i : ℕ} {pz : List Bool × ℕ}
    (h : prefixTableNew i = some pz) :
    pz ∈ universalPrefixTable (i + 1) ∧ pz ∉ universalPrefixTable i := by
  dsimp only [prefixTableNew] at h
  split_ifs at h with hlen
  rw [universalPrefixTable, Nat.distinctValues, h] at hlen ⊢
  dsimp only at hlen ⊢
  split_ifs at hlen ⊢ with hmem
  · exact absurd rfl hlen
  · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), hmem⟩

private theorem exists_prefixTableNew_of_produces {p : List Bool} {z : ℕ}
    (hp : universalPrefix.Produces p z) :
    ∃ i : ℕ, prefixTableNew i = some (p, z) := by
  classical
  obtain ⟨_, hn⟩ := produces_iff_exists_mem_universalPrefixTable.mp hp
  have hex : ∃ j, universalPrefixCand j = some (p, z) :=
    (Nat.mem_distinctValues.mp hn).imp fun _ => And.right
  refine ⟨Nat.find hex, ?_⟩
  have hnot : (p, z) ∉ Nat.distinctValues universalPrefixCand (Nat.find hex) := fun h =>
    let ⟨_, hj, hfj⟩ := Nat.mem_distinctValues.mp h
    Nat.find_min hex hj hfj
  simp [prefixTableNew, universalPrefixTable, Nat.distinctValues, Nat.find_spec hex, hnot]

private def symProgs (x n : ℕ) : List (List Bool) :=
  ((universalPrefixTable n).filter fun pz => decide (pz.2.unpair.1 = x)).map Prod.fst

private def symReq (c₁ xk i : ℕ) : Option (ℕ × ℕ) :=
  (prefixTableNew i).bind fun pz =>
    if pz.2.unpair.1 = xk.unpair.1 ∧
        codeScaledSum (symProgs xk.unpair.1 (i + 1)) * 2 ^ xk.unpair.2 ≤
          2 ^ (codeMaxLen (symProgs xk.unpair.1 (i + 1)) + c₁) then
      some (pz.1.length + c₁ - xk.unpair.2, pz.2.unpair.2)
    else Option.none

private theorem primrec₂_symProgs : Primrec₂ symProgs :=
  have hR : PrimrecRel fun (pz : List Bool × ℕ) (x : ℕ) => pz.2.unpair.1 = x :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .fst))) .snd
  Primrec₂.mk <| Primrec.list_map
    (hR.listFilter.comp (primrec_universalPrefixTable.comp .snd) .fst)
    (Primrec.fst.comp .snd).to₂

private theorem primrec₂_symReq (c₁ : ℕ) : Primrec₂ (symReq c₁) := by
  have hx : Primrec fun a : (ℕ × ℕ) × (List Bool × ℕ) => a.1.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp .fst))
  have hk : Primrec fun a : (ℕ × ℕ) × (List Bool × ℕ) => a.1.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .fst))
  have hprogs := primrec₂_symProgs.comp hx (Primrec.succ.comp (Primrec.snd.comp .fst))
  exact Primrec₂.mk <| Primrec.option_bind (primrec_prefixTableNew.comp .snd) <| Primrec₂.mk <|
    Primrec.ite
      ((Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .snd))) hx).and <|
        Primrec.nat_le.comp
          (Primrec.nat_mul.comp (primrec_codeScaledSum.comp hprogs) (primrec_two_pow.comp hk))
          (primrec_two_pow.comp
            (Primrec.nat_add.comp (primrec_codeMaxLen.comp hprogs) (.const c₁))))
      (Primrec.option_some.comp <| Primrec.pair
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp .snd)) (.const c₁)) hk)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp .snd))))
      (.const none)

private theorem mem_symProgs_iff {x n : ℕ} {w : List Bool} :
    w ∈ symProgs x n ↔ ∃ z, (w, z) ∈ universalPrefixTable n ∧ z.unpair.1 = x := by
  simp [symProgs]

private theorem nodup_symProgs (x n : ℕ) : (symProgs x n).Nodup :=
  (nodup_map_fst_universalPrefixTable n).sublist (List.filter_sublist.map Prod.fst)

private theorem sum_symProgs_le_iff {c₁ x k n : ℕ} :
    codeScaledSum (symProgs x n) * 2 ^ k ≤ 2 ^ (codeMaxLen (symProgs x n) + c₁) ↔
      ∑ w ∈ (symProgs x n).toFinset, (2 : ℝ)⁻¹ ^ w.length ≤ (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ k := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [natCast_codeScaledSum,
    ← List.sum_toFinset (fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length) (nodup_symProgs x n),
    pow_add, mul_right_comm, mul_comm ((2 : ℝ) ^ codeMaxLen (symProgs x n)),
    mul_le_mul_iff_left₀ (by positivity), inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]

private theorem symScaled_mul_le_of_universalMarginal {c₁ x n : ℕ}
    (hmarg : ∑' y : ℕ, universalPrefix.universalProb (Nat.pair x y) ≤
      (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ universalPrefix.complexity x) :
    codeScaledSum (symProgs x n) * 2 ^ universalPrefix.complexity x ≤
      2 ^ (codeMaxLen (symProgs x n) + c₁) := by
  classical
  refine sum_symProgs_le_iff.mpr ?_
  have hT (w : (symProgs x n).toFinset) : ∃ y, universalPrefix.Produces w.val (Nat.pair x y) :=
    let ⟨z, hz, hzx⟩ := mem_symProgs_iff.mp (List.mem_toFinset.mp w.property)
    ⟨z.unpair.2, (hzx ▸ Nat.pair_unpair z : Nat.pair x z.unpair.2 = z).symm ▸
      mem_universalPrefixTable_produces hz⟩
  let e : (symProgs x n).toFinset ↪
      (y : ℕ) × {p : List Bool // universalPrefix.Produces p (Nat.pair x y)} :=
    ⟨fun w => ⟨(hT w).choose, w.val, (hT w).choose_spec⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q => q.2.val) h)⟩
  rw [← Finset.sum_attach (symProgs x n).toFinset fun w => (2 : ℝ)⁻¹ ^ w.length]
  exact (Finset.sum_map _ e fun q => (2 : ℝ)⁻¹ ^ q.2.val.length).symm.trans_le <|
    ((summable_universalPrefix_produces_pair x).sum_le_tsum _ fun _ _ => by positivity).trans <|
      ((summable_universalPrefix_produces_pair x).tsum_sigma' fun _ =>
        isPrefixFree_universalPrefix.summable_universalProb_program _).trans_le hmarg

private theorem symReq_sum_le_one (c₁ xk n : ℕ) :
    ∑ i ∈ Finset.range n,
      (match symReq c₁ xk i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1 := by
  classical
  set x := xk.unpair.1
  set k := xk.unpair.2
  rw [← Finset.sum_filter_of_ne (p := fun i => (symReq c₁ xk i).isSome) fun i _ h => by
    cases h' : symReq c₁ xk i <;> simp [h'] at h ⊢]
  set I := (Finset.range n).filter fun i => (symReq c₁ xk i).isSome
  rcases I.eq_empty_or_nonempty with hI | hne
  · simp [hI]
  have hsym {i : ℕ} (hi : i ∈ I) : ∃ p z, prefixTableNew i = some (p, z) ∧ z.unpair.1 = x ∧
      codeScaledSum (symProgs x (i + 1)) * 2 ^ k ≤
        2 ^ (codeMaxLen (symProgs x (i + 1)) + c₁) ∧
      symReq c₁ xk i = some (p.length + c₁ - k, z.unpair.2) := by
    obtain ⟨⟨_, _⟩, hseq⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    obtain ⟨⟨p, z⟩, hpt, hite⟩ := Option.bind_eq_some_iff.mp hseq
    split_ifs at hite with hg
    obtain ⟨rfl, rfl⟩ := Option.some.inj hite
    exact ⟨p, z, hpt, hg.1, hg.2, hseq⟩
  let i₀ := I.max' hne
  obtain ⟨_, _, _, _, hi₀_guard, _⟩ := hsym (Finset.max'_mem I hne)
  let prog (i : ℕ) : List Bool := ((prefixTableNew i).map Prod.fst).getD []
  have hprog_mem {i : ℕ} (hi : i ∈ I) : prog i ∈ (symProgs x (i₀ + 1)).toFinset := by
    obtain ⟨p, z, hpt, hzx, -, -⟩ := hsym hi
    simpa [prog, hpt] using List.mem_toFinset.mpr (mem_symProgs_iff.mpr ⟨z,
      (universalPrefixTable_prefix (Nat.succ_le_succ (Finset.le_max' I i hi))).subset
        (prefixTableNew_eq_some_iff hpt).1, hzx⟩)
  have hne_lt {a b : ℕ} {p : List Bool} {za zb : ℕ} (hab : a < b)
      (ha : prefixTableNew a = some (p, za)) (hb : prefixTableNew b = some (p, zb)) : False :=
    (prefixTableNew_eq_some_iff hb).2 <|
      (mem_universalPrefixTable_produces (prefixTableNew_eq_some_iff ha).1).unique
        (mem_universalPrefixTable_produces (prefixTableNew_eq_some_iff hb).1) ▸
      (universalPrefixTable_prefix (Nat.succ_le_of_lt hab)).subset (prefixTableNew_eq_some_iff ha).1
  have hinj : Set.InjOn prog I := fun i hi j hj hp => by
    obtain ⟨pi, _, hpti, -, -, -⟩ := hsym hi
    obtain ⟨pj, _, hptj, -, -, -⟩ := hsym hj
    obtain rfl : pi = pj := by simpa [prog, hpti, hptj] using hp
    exact le_antisymm (le_of_not_gt fun h => hne_lt h hptj hpti)
      (le_of_not_gt fun h => hne_lt h hpti hptj)
  set C : ℝ := (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ k
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < C)
  rw [mul_one, Finset.mul_sum]
  calc ∑ i ∈ I, C * (match symReq c₁ xk i with
          | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ)
      ≤ ∑ i ∈ I, (2 : ℝ)⁻¹ ^ (prog i).length := Finset.sum_le_sum fun i hi => by
        obtain ⟨p, _, hpt, -, -, hseq⟩ := hsym hi
        rw [hseq, show prog i = p by simp [prog, hpt], mul_assoc, ← pow_add]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num)
            (show p.length + c₁ ≤ k + (p.length + c₁ - k) by omega)) (by positivity)).trans_eq <|
          by rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    _ = ∑ w ∈ I.image prog, (2 : ℝ)⁻¹ ^ w.length :=
        (Finset.sum_image (f := fun w : List Bool => (2 : ℝ)⁻¹ ^ w.length) hinj).symm
    _ ≤ ∑ w ∈ (symProgs x (i₀ + 1)).toFinset, (2 : ℝ)⁻¹ ^ w.length :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hi => hprog_mem hi)
          fun _ _ _ => by positivity
    _ ≤ C := sum_symProgs_le_iff.mp hi₀_guard

/-- **Hard direction of prefix-free symmetry of information**:
`K(x) + K(y | x, K(x)) ≤ K(x, y) + c` [LiVitanyi2019, ShenUspenskyVereshchagin2017]. -/
theorem exists_complexity_universalPrefix_add_condUniversalPrefix_le :
    ∃ c : ℕ, ∀ x y : ℕ,
      universalPrefix.complexity x +
          (condUniversalPrefix (Nat.pair x (universalPrefix.complexity x))).complexity y ≤
        universalPrefix.complexity (Nat.pair x y) + c := by
  obtain ⟨c₁, hmarg⟩ := exists_le_two_pow_mul_universalPrefix_of_isLowerSemicomputable
    (fun _ => tsum_nonneg fun _ => universalProb_nonneg _ _)
    isPrefixFree_universalPrefix.summable_universalProb_marginal
    isPrefixFree_universalPrefix.tsum_universalProb_pair_le_one
    isLowerSemicomputable_universalProb_marginal
  obtain ⟨c_kc, hkc⟩ := condKraftChaitin_of_sum_le_one (primrec₂_symReq c₁).to_comp
    (symReq_sum_le_one c₁)
  obtain ⟨c_fst, hfst⟩ :=
    exists_complexity_universalPrefix_comp_le (Primrec.fst.comp .unpair).to_comp
  refine ⟨c₁ + c_kc + c_fst, fun x y => ?_⟩
  obtain ⟨p, hp, hp_nat⟩ :=
    exists_length_eq_complexity (ecomplexity_universalPrefix_ne_top (Nat.pair x y))
  obtain ⟨i, hi⟩ := exists_prefixTableNew_of_produces hp
  have hcond := complexity_le_of_ecomplexity_le ((Nat.cast_add (R := ℕ∞) _ _).symm ▸ hkc
    (Nat.pair x (universalPrefix.complexity x)) i (p.length + c₁ - universalPrefix.complexity x) y
    (by simp [symReq, hi, symScaled_mul_le_of_universalMarginal (n := i + 1) (hmarg x)]))
  have hkx := hfst (Nat.pair x y)
  simp only [Nat.unpair_pair] at hkx
  omega

/-- **Exact symmetry of information** for `universalPrefix` conditioned on `(x, K(x))`
[LiVitanyi2019, ShenUspenskyVereshchagin2017]: `|K(x, y) - K(x) - K(y | x, K(x))| ≤ c`. -/
theorem exists_abs_complexity_universalPrefix_pair_sub_le :
    ∃ c : ℕ, ∀ x y : ℕ,
      |(universalPrefix.complexity (Nat.pair x y) : ℤ) -
        universalPrefix.complexity x -
        (condUniversalPrefix (Nat.pair x (universalPrefix.complexity x))).complexity y| ≤ c :=
  let ⟨c₁, h₁⟩ := exists_complexity_universalPrefix_pair_le_add_pair
  let ⟨c₂, h₂⟩ := exists_complexity_universalPrefix_add_condUniversalPrefix_le
  ⟨max c₁ c₂, fun x y => abs_le.mpr (by
    have := h₁ x y
    have := h₂ x y
    omega)⟩

/-- **Exact symmetry of information** for `universalPrefix` conditioned on canonical shortest
programs `x* = shortestPrefixProgram x`: `|K(x, y) - K(x) - K(y | x*)| ≤ c`. -/
theorem exists_abs_complexity_universalPrefix_pair_sub_shortestProgram_le :
    ∃ c : ℕ, ∀ x y : ℕ,
      |(universalPrefix.complexity (Nat.pair x y) : ℤ) -
        universalPrefix.complexity x -
        (condUniversalPrefix (encode (shortestPrefixProgram x))).complexity y| ≤ c :=
  let ⟨c₁, h₁⟩ := exists_abs_complexity_universalPrefix_pair_sub_le
  let ⟨c₂, h₂⟩ := exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgram_le
  ⟨c₁ + c₂, fun x y => abs_le.mpr (by
    have := abs_le.mp (h₁ x y)
    have := abs_le.mp (h₂ x y)
    omega)⟩

private theorem exists_abs_complexity_universalPrefixBits_pair_sub_natPair_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      |(universalPrefixBits.complexity (selfDelimitingCode x ++ y) : ℤ) -
        universalPrefix.complexity (Nat.pair (encode x) (encode y))| ≤ c := by
  obtain ⟨c_unpair, hc_unpair⟩ := exists_complexity_universalPrefix_comp_universalPrefixBits_le
    (ψ := fun s =>
      Nat.pair (encode (decodeSelfDelimiting s).1) (encode (decodeSelfDelimiting s).2)) <|
    Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (Computable.fst.comp primrec_decodeSelfDelimiting.to_comp))
      (Primrec.encode.to_comp.comp (Computable.snd.comp primrec_decodeSelfDelimiting.to_comp))
  have hx : Primrec fun z : ℕ => (decode (α := List Bool) z.unpair.1).getD [] :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp .unpair)) (.const [])
  have hbits := Turing.PartrecToTM2.primrec_bits.comp (Primrec.list_length.comp hx)
  obtain ⟨c_pair, hc_pair⟩ := exists_complexity_universalPrefix_comp_le
    (φ := fun z => encode (selfDelimitingCode ((decode (α := List Bool) z.unpair.1).getD []) ++
      (decode (α := List Bool) z.unpair.2).getD [])) <|
    ((Primrec.encode.comp <| Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_list_replicate_bool.comp (Primrec.list_length.comp hbits) (.const true))
        (Primrec.list_cons.comp (.const false) (Primrec.list_append.comp hbits hx)))
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp .unpair)) (.const []))).of_eq
      fun _ => by simp [selfDelimitingCode, Nat.size_eq_bits_len]).to_comp
  refine ⟨max c_unpair c_pair, fun x y => abs_le.mpr ?_⟩
  have : universalPrefix.complexity (Nat.pair (encode x) (encode y)) ≤
      universalPrefixBits.complexity (selfDelimitingCode x ++ y) + c_unpair := by
    simpa using hc_unpair (selfDelimitingCode x ++ y)
  have : universalPrefixBits.complexity (selfDelimitingCode x ++ y) ≤
      universalPrefix.complexity (Nat.pair (encode x) (encode y)) + c_pair :=
    (complexity_universalPrefixBits_le_encode _).trans <| by
      simpa [encodek] using hc_pair (Nat.pair (encode x) (encode y))
  omega

private theorem exists_complexity_condUniversalPrefix_map_snd_le {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ C : ℕ, ∀ x k z : ℕ,
      (condUniversalPrefix (Nat.pair x k)).complexity z ≤
        (condUniversalPrefix (Nat.pair x (f k))).complexity z + C :=
  let ⟨C, hC⟩ := exists_complexity_condUniversalPrefix_le_of_partrec_map <|
    Partrec.some.comp (Primrec₂.natPair.comp (Primrec.fst.comp .unpair)
      (hf.comp (Primrec.snd.comp .unpair))).to_comp
  ⟨C, fun x k z => by simpa only [Nat.unpair_pair] using hC (Nat.pair x k) _ z (Part.mem_some _)⟩

private theorem exists_abs_complexity_condUniversalPrefix_second_shift_le (B : ℕ) :
    ∃ M : ℕ, ∀ x k₁ k₂ z : ℕ, k₁ ≤ k₂ → k₂ ≤ k₁ + B →
      |((condUniversalPrefix (Nat.pair x k₁)).complexity z : ℤ) -
        (condUniversalPrefix (Nat.pair x k₂)).complexity z| ≤ M := by
  choose C_add hC_add using fun d =>
    exists_complexity_condUniversalPrefix_map_snd_le (Primrec.nat_add.comp .id (.const d))
  choose C_sub hC_sub using fun d =>
    exists_complexity_condUniversalPrefix_map_snd_le (Primrec.nat_sub.comp .id (.const d))
  refine ⟨∑ d ∈ Finset.range (B + 1), (C_add d + C_sub d), fun x k₁ k₂ z hle hbd => abs_le.mpr ?_⟩
  have := Finset.single_le_sum (f := fun d => C_add d + C_sub d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (show k₂ - k₁ < B + 1 by omega))
  have hlo := hC_add (k₂ - k₁) x k₁ z
  have hhi := hC_sub (k₂ - k₁) x k₂ z
  simp only [id_eq, show k₁ + (k₂ - k₁) = k₂ by omega, show k₂ - (k₂ - k₁) = k₁ by omega] at hlo hhi
  omega

/-- **Exact symmetry of information** for binary strings (`universalPrefixBits`,
`condUniversalPrefixBits`) with self-delimiting pair encoding `selfDelimitingCode x ++ y`,
conditioned on `shortestPrefixProgramBits x`:
`|K(x̂ y) - K(x) - K(y | x*)| ≤ c`. -/
theorem exists_abs_complexity_universalPrefixBits_pair_sub_shortestProgram_le :
    ∃ c : ℕ, ∀ x y : List Bool,
      |(universalPrefixBits.complexity (selfDelimitingCode x ++ y) : ℤ) -
        universalPrefixBits.complexity x -
        (condUniversalPrefixBits (shortestPrefixProgramBits x)).complexity y| ≤ c := by
  obtain ⟨c_pair, hpair⟩ := exists_abs_complexity_universalPrefixBits_pair_sub_natPair_le
  obtain ⟨c₁, h₁⟩ := exists_abs_complexity_universalPrefix_pair_sub_le
  obtain ⟨c₂, h₂⟩ :=
    exists_complexity_universalPrefix_comp_universalPrefixBits_le Primrec.encode.to_comp
  obtain ⟨c₃, h₃⟩ := exists_complexity_condBits_encode_le_condUniversalPrefixBits
  obtain ⟨c₄, h₄⟩ :=
    exists_abs_complexity_condUniversalPrefix_pair_sub_shortestPrefixProgramBits_le
  obtain ⟨M, hM⟩ := exists_abs_complexity_condUniversalPrefix_second_shift_le c₂
  refine ⟨c_pair + c₁ + c₂ + c₃ + c₄ + M, fun x y => abs_le.mpr ?_⟩
  have := abs_le.mp (hpair x y)
  have := abs_le.mp (h₁ (encode x) (encode y))
  have hx_lo := h₂ x
  have hx_hi := complexity_universalPrefixBits_le_encode x
  have := abs_le.mp (hM (encode x) _ _ (encode y) hx_hi hx_lo)
  have := abs_le.mp (h₄ x (encode y))
  have := h₃ (shortestPrefixProgramBits x) y
  have := complexity_condUniversalPrefixBits_le_encode (shortestPrefixProgramBits x) y
  omega

end DescriptionMethod

/-! ### Prefix algorithmic mutual information and its symmetry -/

open DescriptionMethod

/-- **Prefix algorithmic mutual information** `I_K(x : y) = K(y) - K(y | x*)` for `x, y : ℕ`
[LiVitanyi2019, ShenUspenskyVereshchagin2017]. -/
@[expose] noncomputable def prefixInformation (x y : ℕ) : ℤ :=
  universalPrefix.complexity y -
    (condUniversalPrefix (encode (shortestPrefixProgram x))).complexity y

/-- Prefix algorithmic information is bounded below by `-O(1)`. -/
theorem exists_prefixInformation_ge :
    ∃ c : ℕ, ∀ x y : ℕ, -(c : ℤ) ≤ prefixInformation x y :=
  let ⟨c, hc⟩ := exists_complexity_condUniversalPrefix_le
  ⟨c, fun x y => by
    have := hc (encode (shortestPrefixProgram x)) y
    unfold prefixInformation
    omega⟩

/-- `I_K(x : y) = K(x) + K(y) - K(x, y) ± O(1)`. -/
theorem exists_abs_prefixInformation_sub_le :
    ∃ c : ℕ, ∀ x y : ℕ,
      |prefixInformation x y - (universalPrefix.complexity x +
        universalPrefix.complexity y - universalPrefix.complexity (Nat.pair x y) : ℤ)| ≤ c :=
  let ⟨c, hc⟩ := exists_abs_complexity_universalPrefix_pair_sub_shortestProgram_le
  ⟨c, fun x y => abs_le.mpr (by
    have := abs_le.mp (hc x y)
    unfold prefixInformation
    omega)⟩

/-- **Exact symmetry of algorithmic mutual information** for prefix-free complexity
[LiVitanyi2019, ShenUspenskyVereshchagin2017]: `|I_K(x : y) - I_K(y : x)| ≤ c`. -/
theorem exists_abs_prefixInformation_symm :
    ∃ c : ℕ, ∀ x y : ℕ, |prefixInformation x y - prefixInformation y x| ≤ c := by
  obtain ⟨c, hc⟩ := exists_abs_prefixInformation_sub_le
  obtain ⟨d, hd⟩ := exists_complexity_universalPrefix_comp_le
    (Primrec₂.natPair.comp (Primrec.snd.comp .unpair) (Primrec.fst.comp .unpair)).to_comp
  refine ⟨2 * c + d, fun x y => abs_le.mpr ?_⟩
  have := abs_le.mp (hc x y)
  have := abs_le.mp (hc y x)
  have h1 := hd (Nat.pair x y)
  have h2 := hd (Nat.pair y x)
  simp only [Nat.unpair_pair] at h1 h2
  omega

end Cslib.Kolmogorov
