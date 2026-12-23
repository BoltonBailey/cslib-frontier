/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Combination
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.TypeStar

/-!
# Pure ciphers

A secrecy system is a family of enciphering maps `T : K → M ≃ C`, one for each key, each key with
a probability. [Shannon1949Secrecy], §7, p. 674, calls it **pure** when every key is equally
likely and, for any keys `i, j, k`, the map `Tᵢ Tⱼ⁻¹ Tₖ` (encipher with `k`, decipher with `j`,
encipher with `i`) is again `Tₛ` for some key `s`. The first part of this file is about the maps
alone (`IsPure`); the second gives the keys their probabilities, as deterministic `EncScheme`s
(`EncScheme.ofEquiv gen T`), and is about Shannon's full definition (`IsPureSystem`).

## Main definitions

* `IsPure`: the condition on the maps (`isPure_iff`).
* `encDec`: enciphering with one key and deciphering with another, a map of the messages.
* `messageGroup`: the group of the maps `Tⱼ⁻¹ Tᵢ` of a pure cipher.
* `prodSystem`: the product of two families of maps.
* `cryptogramClass`: the cryptograms of a message under every key.
* `EncScheme.ofEquiv`: a family of maps with a key law, as a deterministic `EncScheme`. The
  `EncScheme.product` of two of them is `EncScheme.ofEquiv` of their `prodSystem`
  (`EncScheme.product_ofEquiv`).
* `IsPureSystem`: a pure system, pure maps and equally likely keys.

## Main results

* `isPure_iff_range`: Theorem 5 (p. 678) for the maps. `isPure_iff_mul` is purity in the
  endomorphic case `M = C`, where the maps are permutations, and `isPure_of_closed` is the remark
  after Theorem 1 (p. 674): an endomorphic family closed under products and inverses is pure.
* `mem_messageGroup`, `card_messageGroup`: Theorem 1 (p. 674). The maps `Tⱼ⁻¹ Tᵢ` of a pure
  cipher form a group, with as many elements as there are different maps `Tᵢ`.
* `range_prodSystem_self`: a cipher whose maps form a group is idempotent, as sets of maps (§6,
  p. 672).
* `isPure_prod_of_commute`: Theorem 2 (p. 674) for the maps, for ciphers whose maps commute one
  with another.
* `mem_cryptogramClass_of_mem_orbit`, `symm_mem_orbit`, `cryptogramClass_eq_of_mem_orbit`,
  `card_orbit_eq_card_cryptogramClass`, `card_orbit_dvd`, `cryptogramClass_eq_or_disjoint`:
  Theorem 3 (p. 675), parts (1), (2) and (3). The message residue classes are the orbits of
  `messageGroup`, and two cryptogram classes are equal or disjoint;
  enciphering a class with any key gives the corresponding cryptogram class, and deciphering comes
  back; a class and its cryptogram class are the same size, which divides the number of maps.
* `card_maps_mul_card_orbit`: Theorem 3 (4) (p. 676). A message goes to each cryptogram of its
  cryptogram class under the same number of maps, the number of maps divided by the size of the
  class.
* `isPureSystem_iff_map`: Theorem 5 (p. 678) with the weights. `Tᵢ Tⱼ⁻¹ T = T` for the law `T` of
  the enciphering map gives back the equal key probabilities as well as the purity of the maps.
* `EncScheme.posteriorMsgDist_ofEquiv_eq`: Theorem 4 (p. 676), for the messages. In a pure system
  the posterior law of the messages does not depend on the key.
* `EncScheme.mutualInfo_jointDist_ofEquiv`: a pure system with distinct maps and a uniform key
  leaks exactly the residue class of the message. For every prior, `I(M; C) = H(class of M)`: the
  messages of one class have the same cryptogram law
  (`EncScheme.ciphertextDist_ofEquiv_eq_of_mem_orbit`), and a cryptogram determines the class of
  its message. So the ciphertext reveals at most `log₂` of the number of classes
  (`EncScheme.mutualInfo_jointDist_ofEquiv_le`), and the message equivocation is
  `H(M | C) = H(M) - H(class of M)` (`EncScheme.conditionalEntropy_jointDist_swap_ofEquiv`).
  [Shannon1949Secrecy] says this informally (§1, p. 659), and it follows from the computation of
  `H(E)` before Theorem 11 (§12, p. 689), but the identity is not stated there; here it combines
  Theorem 3 with `mutualInfo_bind_eq_entropy_map`.
* `not_isPureSystem_prod_self`: Theorem 2 as stated, for pure ciphers that commute as systems, is
  false. A pure cipher on three letters with two keys commutes with itself, but its square is not
  pure.

## Differences from [Shannon1949Secrecy]

* Theorem 2 is proved for ciphers whose maps commute one with another, a sufficient condition for
  the second line of its proof, and only for the maps (`IsPure`), not the equal key
  probabilities. For ciphers that commute as systems it is false (`not_isPureSystem_prod_self`).
* Idempotence (§6, p. 672) is `T T = T` for weighted systems; `range_prodSystem_self` proves it for
  the sets of maps.
* Shannon groups keys that give the same map, adding their probabilities (§6, p. 671), and counts
  "different keys" in Theorem 1; his proof of Theorem 5 uses one term for each map. The results
  with key probabilities take distinct keys to distinct maps (`Function.Injective T`), and
  Theorems 1 and 3 count the different maps.
* The decipherment half of Theorem 3 (4) is not formalized.
* Theorem 4's second half, that the posterior probabilities of the keys are the same values in a
  different order, is not formalized.
* Theorem 5 is for weighted systems in Shannon. `isPure_iff_range` is its statement for the maps
  alone, without the weights.

## References

* [C. E. Shannon, *Communication Theory of Secrecy Systems*][Shannon1949Secrecy], §6 and §7, with
  §1 (p. 659) and §12 (p. 689) for what a pure cipher leaks.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

section Maps

variable {K L M C : Type*}

/-- **A pure cipher**, for the maps ([Shannon1949Secrecy], §7, p. 674): for any keys `i, j, k`,
enciphering with `k`, deciphering with `j` and enciphering with `i` is enciphering with some one key
`s`. -/
def IsPure (T : K → M ≃ C) : Prop :=
  ∀ i j k, ∃ s, (T k).trans ((T j).symm.trans (T i)) = T s

/-- **Theorem 5** ([Shannon1949Secrecy], §7, p. 678), for the maps: a cipher is pure exactly when,
for any two of its maps, `Tᵢ Tⱼ⁻¹ T = T` as sets of maps. Purity gives `⊆`; for `⊇`, `Tₛ` is `Tᵢ
Tⱼ⁻¹ Tₖ` with `Tₖ = Tⱼ Tᵢ⁻¹ Tₛ`, which purity makes a map of the cipher. (Shannon's theorem also
gets the equal key probabilities back from the condition on weighted systems:
`isPureSystem_iff_map`.) -/
theorem isPure_iff_range (T : K → M ≃ C) :
    IsPure T ↔ ∀ i j, Set.range (fun k => (T k).trans ((T j).symm.trans (T i))) = Set.range T := by
  constructor
  · intro hT i j
    apply Set.Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      obtain ⟨s, hs⟩ := hT i j k
      exact ⟨s, hs.symm⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨k, hk⟩ := hT j i s
      refine ⟨k, ?_⟩
      ext x
      simp [← hk]
  · intro h i j k
    obtain ⟨s, hs⟩ := (h i j).subset ⟨k, rfl⟩
    exact ⟨s, hs.symm⟩

/-- Purity unfolded: every `Tᵢ Tⱼ⁻¹ Tₖ` is some `Tₛ`. -/
theorem isPure_iff {T : K → M ≃ C} :
    IsPure T ↔ ∀ i j k, ∃ s, (T k).trans ((T j).symm.trans (T i)) = T s := by
  rfl

/-- In the endomorphic case, purity says `Tᵢ Tⱼ⁻¹ Tₖ` is some `Tₛ`, as a product of
permutations. -/
theorem isPure_iff_mul {T : K → Equiv.Perm M} :
    IsPure T ↔ ∀ i j k, ∃ s, T i * (T j)⁻¹ * T k = T s := by
  rfl

/-- **An endomorphic cipher whose maps form a group is pure** ([Shannon1949Secrecy], §7, p. 674,
after Theorem 1). -/
theorem isPure_of_closed {T : K → Equiv.Perm M} (hmul : ∀ i j, ∃ k, T i * T j = T k)
    (hinv : ∀ i, ∃ j, (T i)⁻¹ = T j) : IsPure T := by
  rw [isPure_iff_mul]
  intro i j k
  obtain ⟨j', hj'⟩ := hinv j
  obtain ⟨a, ha⟩ := hmul i j'
  obtain ⟨s, hs⟩ := hmul a k
  exact ⟨s, by rw [hj', ha, hs]⟩

/-! ### Theorem 1: the group of a pure cipher -/

/-- Enciphering with `i` and deciphering with `j`: Shannon's `Tⱼ⁻¹ Tᵢ`, a map of the message
space to itself. -/
def encDec (T : K → M ≃ C) (i j : K) : Equiv.Perm M := (T i).trans (T j).symm

variable {T : K → M ≃ C}

theorem encDec_eq (i j : K) : encDec T i j = (T i).trans (T j).symm := by
  rfl

@[simp]
theorem encDec_apply (i j : K) (m : M) : encDec T i j m = (T j).symm (T i m) := by
  rfl

@[simp]
theorem encDec_self (i : K) : encDec T i i = 1 := Equiv.self_trans_symm _

@[simp]
theorem inv_encDec (i j : K) : (encDec T i j)⁻¹ = encDec T j i := by
  rfl

theorem IsPure.encDec_mul (hT : IsPure T) (i j k l : K) :
    ∃ s, encDec T k l * encDec T i j = encDec T s l := by
  obtain ⟨s, hs⟩ := hT k j i
  refine ⟨s, ?_⟩
  ext x
  simp only [encDec, Equiv.Perm.mul_apply, Equiv.trans_apply, ← hs]

/-- **Theorem 1** ([Shannon1949Secrecy], §7, p. 674): the maps `Tⱼ⁻¹ Tᵢ` of a pure cipher form a
group. -/
def messageGroup [Nonempty K] (hT : IsPure T) : Subgroup (Equiv.Perm M) where
  carrier := {g | ∃ i j, encDec T i j = g}
  mul_mem' := by
    rintro _ _ ⟨k, l, rfl⟩ ⟨i, j, rfl⟩
    obtain ⟨s, hs⟩ := hT.encDec_mul i j k l
    exact ⟨s, l, hs.symm⟩
  one_mem' := ⟨Classical.arbitrary K, Classical.arbitrary K, encDec_self _⟩
  inv_mem' := by
    rintro _ ⟨i, j, rfl⟩
    exact ⟨j, i, (inv_encDec i j).symm⟩

/-- The group of a pure cipher consists exactly of the maps `Tⱼ⁻¹ Tᵢ`. -/
theorem mem_messageGroup [Nonempty K] (hT : IsPure T) {g : Equiv.Perm M} :
    g ∈ messageGroup hT ↔ ∃ i j, encDec T i j = g :=
  Iff.rfl

theorem encDec_mem_messageGroup [Nonempty K] (hT : IsPure T) (i j : K) :
    encDec T i j ∈ messageGroup hT :=
  ⟨i, j, rfl⟩

/-- **Theorem 1, the order** ([Shannon1949Secrecy], §7, p. 674): the group of a pure cipher has as
many elements as there are different enciphering maps. -/
theorem card_messageGroup [Nonempty K] (hT : IsPure T) :
    Nat.card (messageGroup hT) = Nat.card (Set.range T) := by
  let i₀ := Classical.arbitrary K
  let f : Set.range T → messageGroup hT := fun e =>
    ⟨e.val.trans (T i₀).symm, by
      obtain ⟨s, hs⟩ := e.prop
      exact ⟨s, i₀, by rw [encDec, hs]⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, _⟩ ⟨b, _⟩ h
      have h' : a.trans (T i₀).symm = b.trans (T i₀).symm := congrArg Subtype.val h
      exact Subtype.ext (by
        ext x
        simpa using congrArg (fun e : Equiv.Perm M => T i₀ (e x)) h')
    · rintro ⟨_, i, j, rfl⟩
      obtain ⟨s, hs⟩ := hT i₀ j i
      refine ⟨⟨T s, s, rfl⟩, Subtype.ext ?_⟩
      ext x
      simp [f, encDec, ← hs]
  exact (Nat.card_eq_of_bijective f hf).symm

/-! ### Theorem 2: products -/

/-- The product of two secrecy systems: encipher with `T`, then with `R` ([Shannon1949Secrecy], §6,
p. 671). -/
def prodSystem {N : Type*} (T : K → M ≃ N) (R : L → N ≃ C) : K × L → M ≃ C :=
  fun kl => (T kl.fst).trans (R kl.snd)

@[simp]
theorem prodSystem_apply {N : Type*} (T : K → M ≃ N) (R : L → N ≃ C) (kl : K × L) :
    prodSystem T R kl = (T kl.fst).trans (R kl.snd) := by
  rfl

/-- **Idempotence**, for the maps ([Shannon1949Secrecy], §6, p. 672): if the maps of an endomorphic
cipher are closed under products and contain the identity, enciphering twice gives the same maps as
enciphering once: `T T = T`, as sets of maps. -/
theorem range_prodSystem_self {T : K → Equiv.Perm M} (hmul : ∀ i j, ∃ k, T i * T j = T k)
    (hone : ∃ k, T k = 1) : Set.range (prodSystem T T) = Set.range T := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨k, hk⟩ := hmul j i
    exact ⟨k, by rw [← hk]; rfl⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hone
    refine ⟨(i, k), ?_⟩
    change T k * T i = T i
    rw [hk, one_mul]

/-- **Theorem 2, for maps that commute** ([Shannon1949Secrecy], §7, p. 674): if every map of the
pure cipher `T` commutes with every map of the pure cipher `R`, the maps of their product are
pure. -/
theorem isPure_prod_of_commute {T : K → Equiv.Perm M} {R : L → Equiv.Perm M} (hT : IsPure T)
    (hR : IsPure R) (hc : ∀ k l, Commute (T k) (R l)) : IsPure (prodSystem T R) := by
  rw [isPure_iff_mul] at *
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  obtain ⟨s₁, hs₁⟩ := hT a₁ b₁ c₁
  obtain ⟨s₂, hs₂⟩ := hR a₂ b₂ c₂
  refine ⟨(s₁, s₂), ?_⟩
  have e : ∀ k l, (prodSystem T R (k, l) : Equiv.Perm M) = R l * T k := fun _ _ => rfl
  rw [e, e, e, e, ← hs₁, ← hs₂]
  -- `T a₁ (T b₁)⁻¹` commutes with every `R` and its inverse
  have hX₁ : Commute (T a₁ * (T b₁)⁻¹) (R b₂)⁻¹ :=
    (hc a₁ b₂).inv_right.mul_left (hc b₁ b₂).inv_inv
  have hX₂ : Commute (T a₁ * (T b₁)⁻¹) (R c₂) := (hc a₁ c₂).mul_left (hc b₁ c₂).inv_left
  calc R a₂ * T a₁ * (R b₂ * T b₁)⁻¹ * (R c₂ * T c₁)
      = R a₂ * (T a₁ * (T b₁)⁻¹ * (R b₂)⁻¹) * R c₂ * T c₁ := by group
    _ = R a₂ * ((R b₂)⁻¹ * (T a₁ * (T b₁)⁻¹)) * R c₂ * T c₁ := by rw [hX₁.eq]
    _ = R a₂ * (R b₂)⁻¹ * (T a₁ * (T b₁)⁻¹ * R c₂) * T c₁ := by group
    _ = R a₂ * (R b₂)⁻¹ * (R c₂ * (T a₁ * (T b₁)⁻¹)) * T c₁ := by rw [hX₂.eq]
    _ = R a₂ * (R b₂)⁻¹ * R c₂ * (T a₁ * (T b₁)⁻¹ * T c₁) := by group

/-! ### Theorem 3: residue classes -/

/-- The cryptograms of a message: its encipherments under every key. Shannon's cryptogram residue
class corresponding to the message's class. -/
def cryptogramClass (T : K → M ≃ C) (m : M) : Set C := Set.range fun k => T k m

@[simp]
theorem mem_cryptogramClass {m : M} {c : C} : c ∈ cryptogramClass T m ↔ ∃ k, T k m = c := by
  rfl

variable [Nonempty K] (hT : IsPure T)

/-- **Theorem 3 (2)**: enciphering any message of the residue class of `m`, with any key, gives
a cryptogram of `m`'s cryptogram class. -/
theorem mem_cryptogramClass_of_mem_orbit {m m' : M}
    (h : m' ∈ MulAction.orbit (messageGroup hT) m) (k : K) : T k m' ∈ cryptogramClass T m := by
  obtain ⟨⟨_, i, j, rfl⟩, rfl⟩ := h
  obtain ⟨s, hs⟩ := hT k j i
  exact ⟨s, by simp [encDec, ← hs]⟩

/-- **Theorem 3 (2), deciphering**: deciphering any cryptogram of `m`'s class, with any key, gives
a message of `m`'s residue class. -/
theorem symm_mem_orbit {m : M} {c : C} (hc : c ∈ cryptogramClass T m) (k : K) :
    (T k).symm c ∈ MulAction.orbit (messageGroup hT) m := by
  obtain ⟨i, rfl⟩ := hc
  exact ⟨⟨encDec T i k, encDec_mem_messageGroup hT i k⟩, rfl⟩

/-- Messages of one residue class have the same cryptogram class. -/
theorem cryptogramClass_eq_of_mem_orbit {m m' : M}
    (h : m' ∈ MulAction.orbit (messageGroup hT) m) :
    cryptogramClass T m' = cryptogramClass T m := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact mem_cryptogramClass_of_mem_orbit hT h k
  · rintro _ ⟨k, rfl⟩
    exact mem_cryptogramClass_of_mem_orbit hT (MulAction.mem_orbit_symm.1 h) k

omit [Nonempty K] in
include hT in
/-- **Theorem 3 (1), for the cryptograms**: two cryptogram classes are equal or disjoint. -/
theorem cryptogramClass_eq_or_disjoint (m m' : M) :
    cryptogramClass T m = cryptogramClass T m' ∨
      Disjoint (cryptogramClass T m) (cryptogramClass T m') := by
  refine (Set.disjoint_or_nonempty_inter _ _).symm.imp (fun ⟨c, hc, hc'⟩ => ?_) id
  obtain ⟨k', hk'⟩ := mem_cryptogramClass.1 hc'
  have : Nonempty K := ⟨k'⟩
  have h := symm_mem_orbit hT hc k'
  rw [← hk', Equiv.symm_apply_apply] at h
  exact (cryptogramClass_eq_of_mem_orbit hT h).symm

/-- **Theorem 3 (3)**: a residue class has as many messages as its cryptogram class has
cryptograms. -/
theorem card_orbit_eq_card_cryptogramClass (m : M) :
    Nat.card (MulAction.orbit (messageGroup hT) m) = Nat.card (cryptogramClass T m) := by
  let i₀ := Classical.arbitrary K
  let f : MulAction.orbit (messageGroup hT) m → cryptogramClass T m := fun x =>
    ⟨T i₀ x, mem_cryptogramClass_of_mem_orbit hT x.prop i₀⟩
  refine Nat.card_eq_of_bijective f ⟨fun x y h => Subtype.ext ((T i₀).injective
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨_, k, rfl⟩
  exact ⟨⟨(T i₀).symm (T k m), symm_mem_orbit hT ⟨k, rfl⟩ i₀⟩, Subtype.ext (by simp [f])⟩

/-- **Theorem 3 (3), divisibility**: the size of a residue class divides the number of different
enciphering maps. -/
theorem card_orbit_dvd (m : M) :
    Nat.card (MulAction.orbit (messageGroup hT) m) ∣ Nat.card (Set.range T) := by
  rw [← card_messageGroup hT, Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  exact Subgroup.index_dvd_card _

/-- The maps taking `m` to `T k m` are the maps `T k g` for `g` in the stabilizer of `m`. -/
private def mapsToEquivStabilizer (m : M) (k : K) :
    {e // e ∈ Set.range T ∧ e m = T k m} ≃ MulAction.stabilizer (messageGroup hT) m where
  toFun e := ⟨⟨e.val.trans (T k).symm, by
      obtain ⟨s, hs⟩ := e.prop.1
      exact ⟨s, k, by rw [encDec, hs]⟩⟩, by
    rw [MulAction.mem_stabilizer_iff]
    change (T k).symm (e.val m) = m
    rw [e.prop.2, Equiv.symm_apply_apply]⟩
  invFun g := ⟨g.val.val.trans (T k), by
      obtain ⟨i, j, hij⟩ := g.val.prop
      obtain ⟨s, hs⟩ := hT k j i
      refine ⟨s, ?_⟩
      rw [← hs, ← hij]
      rfl, by
    have hg : g.val.val m = m := MulAction.mem_stabilizer_iff.1 g.prop
    simp_all⟩
  left_inv e := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv g := Subtype.ext (Subtype.ext (Equiv.ext fun x => by simp))

/-- **Theorem 3 (4)** ([Shannon1949Secrecy], §7, p. 676): a message `m` goes to each cryptogram of
its cryptogram class under the same number of maps; that number times the size of `m`'s residue
class is the number of maps. -/
theorem card_maps_mul_card_orbit {m : M} {c : C} (hc : c ∈ cryptogramClass T m) :
    Nat.card {e // e ∈ Set.range T ∧ e m = c} *
        Nat.card (MulAction.orbit (messageGroup hT) m) = Nat.card (Set.range T) := by
  obtain ⟨k, rfl⟩ := hc
  rw [Nat.card_congr (mapsToEquivStabilizer hT m k), Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer, Subgroup.card_mul_index, card_messageGroup]

end Maps

section Weighted

/-! ### Weighted systems

Shannon's systems also carry a probability for each key. Here they are deterministic `EncScheme`s,
`EncScheme.ofEquiv gen T`, with key law `gen` and maps `T`. Shannon groups keys with the same map
(§6, p. 671), so the theorems below take distinct keys to distinct maps (`Function.Injective T`).
Without that, a map written twice is twice as likely, and a pure system can fail Theorem 5's
condition: with keys `a`, `b`, `c`, `Tₐ = T_b = 1` and `T_c` an involution, `T_c T_a⁻¹` swaps the
probabilities `2/3` and `1/3`. -/

open EncScheme Cslib.Probability.PMF

universe u

variable {K M C : Type u}

/-- The secrecy system with maps `T` and key law `gen`, as a deterministic `EncScheme`. -/
@[expose] noncomputable def EncScheme.ofEquiv (gen : PMF K) (T : K → M ≃ C) : EncScheme M K C :=
  EncScheme.ofPure gen (fun k m => T k m) (fun k c => (T k).symm c) fun k m =>
    (T k).symm_apply_apply m

/-- The cryptogram of `m` is the image of the key law under `k ↦ T k m`. -/
@[simp]
theorem EncScheme.ciphertextDist_ofEquiv (gen : PMF K) (T : K → M ≃ C) (m : M) :
    (ofEquiv gen T).ciphertextDist m = gen.map (T · m) :=
  rfl

/-- **Products** ([Shannon1949Secrecy], §6, p. 671): the product of two systems as `EncScheme`s,
enciphering with the first and then the second under independent keys, is the system of the
products of their maps (`prodSystem`), with the keys' joint law. -/
theorem EncScheme.product_ofEquiv {L N : Type u} (gen : PMF K) (T : K → M ≃ N) (gen' : PMF L)
    (R : L → N ≃ C) :
    (ofEquiv gen T).product (ofEquiv gen' R) =
      ofEquiv (gen.bind fun k => gen'.map (k, ·)) (prodSystem T R) := by
  simp only [EncScheme.product, ofEquiv, EncScheme.ofPure, PMF.pure_bind]
  rfl

/-- The product of two systems with uniform keys has a uniform key on pairs. -/
theorem EncScheme.product_ofEquiv_uniformOfFintype {L N : Type u} [Fintype K] [Nonempty K]
    [Fintype L] [Nonempty L] (T : K → M ≃ N) (R : L → N ≃ C) :
    (ofEquiv (uniformOfFintype K) T).product (ofEquiv (uniformOfFintype L) R) =
      ofEquiv (uniformOfFintype (K × L)) (prodSystem T R) := by
  rw [product_ofEquiv, uniformOfFintype_prod]

/-- **A pure system** ([Shannon1949Secrecy], §7, p. 674): the maps are pure and every key is equally
likely. -/
@[expose] def IsPureSystem [Fintype K] [Nonempty K] (gen : PMF K) (T : K → M ≃ C) : Prop :=
  gen = uniformOfFintype K ∧ IsPure T

/-- With distinct maps, `Tₖ ↦ Tᵢ Tⱼ⁻¹ Tₖ` permutes the keys of a pure cipher. -/
private theorem exists_perm_of_isPure [Finite K] {T : K → M ≃ C} (hT : IsPure T)
    (hinj : Function.Injective T) (i j : K) :
    ∃ σ : Equiv.Perm K, ∀ k, (T k).trans ((T j).symm.trans (T i)) = T (σ k) := by
  choose s hs using hT i j
  have hs_inj : Function.Injective s := by
    intro a b hab
    apply hinj
    have h := ((hs a).trans (congrArg T hab)).trans (hs b).symm
    ext x
    simpa using congrArg (fun e : M ≃ C => T j ((T i).symm (e x))) h
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs_inj), hs⟩

/-- **Theorem 5** ([Shannon1949Secrecy], §7, p. 678), with the weights. Write `T` for the law of the
enciphering map, Shannon's weighted sum of the maps. A system with distinct maps is pure exactly
when `Tᵢ Tⱼ⁻¹ T = T` for any two of its maps: the condition gives back both the purity of the maps
and the equal key probabilities. -/
theorem isPureSystem_iff_map [Fintype K] [Nonempty K] {gen : PMF K} {T : K → M ≃ C}
    (hinj : Function.Injective T) :
    IsPureSystem gen T ↔
      ∀ i j, (gen.map T).map (fun e => e.trans ((T j).symm.trans (T i))) = gen.map T := by
  have hφ (X : C ≃ C) : Function.Injective fun e : M ≃ C => e.trans X := fun a b h => by
    ext x
    simpa using congrArg (fun e : M ≃ C => X.symm (e x)) h
  constructor
  · rintro ⟨rfl, hT⟩ i j
    obtain ⟨σ, hσ⟩ := exists_perm_of_isPure hT hinj i j
    ext e
    rw [PMF.map_comp, uniformOfFintype_map_apply, uniformOfFintype_map_apply]
    congr 2
    exact Nat.card_congr (σ.subtypeEquiv fun k => by
      change (T k).trans _ = e ↔ T (σ k) = e
      rw [hσ])
  · intro H
    -- `Tᵢ Tⱼ⁻¹` carries the map `Tⱼ` to `Tᵢ` and keeps the law, so `Tᵢ` and `Tⱼ` are as likely
    have hgen (i j : K) : gen i = gen j := by
      have h1 : (T j).trans ((T j).symm.trans (T i)) = T i := by
        ext x
        simp
      rw [← map_apply_of_injective gen hinj i, ← map_apply_of_injective gen hinj j]
      conv_lhs => rw [← h1, ← H i j]
      exact map_apply_of_injective _ (hφ _) _
    have hu : gen = uniformOfFintype K := eq_uniformOfFintype_of_forall_eq hgen
    refine ⟨hu, fun i j k => ?_⟩
    have hk : T k ∈ (gen.map T).support :=
      (PMF.mem_support_map_iff ..).2 ⟨k, hu ▸ mem_support_uniformOfFintype k, rfl⟩
    have h2 : (T k).trans ((T j).symm.trans (T i)) ∈
        ((gen.map T).map fun e => e.trans ((T j).symm.trans (T i))).support :=
      (PMF.mem_support_map_iff ..).2 ⟨T k, hk, rfl⟩
    rw [H i j, PMF.mem_support_map_iff] at h2
    obtain ⟨s, -, hs⟩ := h2
    exact ⟨s, hs.symm⟩

/-- **Theorem 4** ([Shannon1949Secrecy], §7, p. 676), for the messages: in a pure system the a
posteriori probabilities of the messages do not depend on the key. A message enciphered with any two
keys gives two cryptograms with the same posterior law of messages, whatever the prior. -/
theorem EncScheme.posteriorMsgDist_ofEquiv_eq [Fintype K] [Nonempty K] {gen : PMF K} {T : K → M ≃ C}
    (hT : IsPureSystem gen T) (hinj : Function.Injective T) (msgDist : PMF M) (m : M) (i j : K)
    (hi : T i m ∈ ((ofEquiv gen T).marginalCiphertextDist msgDist).support)
    (hj : T j m ∈ ((ofEquiv gen T).marginalCiphertextDist msgDist).support) :
    (ofEquiv gen T).posteriorMsgDist msgDist (T i m) hi =
      (ofEquiv gen T).posteriorMsgDist msgDist (T j m) hj := by
  obtain ⟨rfl, hT⟩ := hT
  obtain ⟨σ, hσ⟩ := exists_perm_of_isPure hT hinj j i
  have hc (m' : M) : (ofEquiv (uniformOfFintype K) T).ciphertextDist m' (T i m) =
      (ofEquiv (uniformOfFintype K) T).ciphertextDist m' (T j m) := by
    rw [ciphertextDist_ofEquiv, uniformOfFintype_map_apply, uniformOfFintype_map_apply]
    congr 2
    exact Nat.card_congr (σ.subtypeEquiv fun k => by
      rw [← hσ k]
      simp [Equiv.symm_apply_eq])
  ext m'
  simp only [EncScheme.posteriorMsgDist_apply, EncScheme.jointDist_eq, hc,
    ← EncScheme.jointDist_tsum_fst]

/-- With distinct maps, `Tₖ ↦ Tₖ Tⱼ⁻¹ Tᵢ` permutes the keys of a pure cipher. -/
private theorem exists_perm_of_isPure' [Finite K] {T : K → M ≃ C} (hT : IsPure T)
    (hinj : Function.Injective T) (i j : K) :
    ∃ σ : Equiv.Perm K, ∀ k, (T i).trans ((T j).symm.trans (T k)) = T (σ k) := by
  choose s hs using fun k => isPure_iff.1 hT k j i
  have hs_inj : Function.Injective s := by
    intro a b hab
    apply hinj
    have h := ((hs a).trans (congrArg T hab)).trans (hs b).symm
    ext x
    simpa using congrArg (fun e : M ≃ C => e ((T i).symm (T j x))) h
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs_inj), hs⟩

/-- In a pure system with distinct maps, messages of one residue class have the same cryptogram
law. -/
theorem EncScheme.ciphertextDist_ofEquiv_eq_of_mem_orbit [Fintype K] [Nonempty K]
    {T : K → M ≃ C} (hT : IsPure T) (hinj : Function.Injective T) {m m' : M}
    (h : m' ∈ MulAction.orbit (messageGroup hT) m) :
    (ofEquiv (uniformOfFintype K) T).ciphertextDist m' =
      (ofEquiv (uniformOfFintype K) T).ciphertextDist m := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  obtain ⟨i, j, rfl⟩ := (mem_messageGroup hT).1 hg
  obtain ⟨σ, hσ⟩ := exists_perm_of_isPure' hT hinj i j
  ext c
  rw [ciphertextDist_ofEquiv, ciphertextDist_ofEquiv, uniformOfFintype_map_apply,
    uniformOfFintype_map_apply]
  congr 2
  exact Nat.card_congr (σ.subtypeEquiv fun k => by
    change T k (encDec T i j m) = c ↔ T (σ k) m = c
    rw [encDec_apply, ← hσ k]; rfl)

/-- **A pure cipher leaks exactly the residue class of the message.** -/
theorem EncScheme.mutualInfo_jointDist_ofEquiv [Fintype K] [Nonempty K] [Finite M] [Finite C]
    {T : K → M ≃ C} (hT : IsPure T) (hinj : Function.Injective T) (msgDist : PMF M) :
    mutualInfo ((ofEquiv (uniformOfFintype K) T).jointDist msgDist) =
      entropy (msgDist.map (Quotient.mk (MulAction.orbitRel (messageGroup hT) M))) := by
  let i₀ := Classical.arbitrary K
  refine mutualInfo_bind_eq_entropy_map msgDist _ _
    (fun c => Quotient.mk (MulAction.orbitRel (messageGroup hT) M) ((T i₀).symm c))
    (fun m m' h => ?_) (fun m c hc => ?_)
  · exact ciphertextDist_ofEquiv_eq_of_mem_orbit hT hinj (Quotient.exact h)
  · rw [ciphertextDist_ofEquiv, PMF.mem_support_map_iff] at hc
    obtain ⟨k, -, rfl⟩ := hc
    exact Quotient.sound (symm_mem_orbit hT (mem_cryptogramClass.2 ⟨k, rfl⟩) i₀)

/-- The ciphertext of a pure cipher reveals at most `log₂` of the number of residue classes. -/
theorem EncScheme.mutualInfo_jointDist_ofEquiv_le [Fintype K] [Nonempty K] [Finite M] [Finite C]
    {T : K → M ≃ C} (hT : IsPure T) (hinj : Function.Injective T) (msgDist : PMF M) :
    mutualInfo ((ofEquiv (uniformOfFintype K) T).jointDist msgDist) ≤
      Real.logb 2 (Nat.card (MulAction.orbitRel.Quotient (messageGroup hT) M)) := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (messageGroup hT) M)
  rw [mutualInfo_jointDist_ofEquiv hT hinj, Nat.card_eq_fintype_card]
  exact entropy_le_log_card _

/-- **Message equivocation of a pure cipher**: `H(M | C) = H(M) - H(class of M)`. -/
theorem EncScheme.conditionalEntropy_jointDist_swap_ofEquiv [Fintype K] [Nonempty K] [Finite M]
    [Finite C] {T : K → M ≃ C} (hT : IsPure T) (hinj : Function.Injective T) (msgDist : PMF M) :
    conditionalEntropy (((ofEquiv (uniformOfFintype K) T).jointDist msgDist).map Prod.swap) =
      entropy msgDist -
        entropy (msgDist.map (Quotient.mk (MulAction.orbitRel (messageGroup hT) M))) := by
  set J := (ofEquiv (uniformOfFintype K) T).jointDist msgDist
  have h := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (J.map Prod.swap)
  rw [mutualInfo_map_swap, mutualInfo_jointDist_ofEquiv hT hinj, PMF.map_comp,
    show (Prod.snd ∘ Prod.swap : M × C → M) = Prod.fst from rfl] at h
  have hfst : J.map Prod.fst = msgDist := map_fst_bind_pair _ _
  rw [hfst] at h
  linarith

/-- **Theorem 2 fails for ciphers that commute only as systems** ([Shannon1949Secrecy], §7, p. 674,
"The product of two pure ciphers which commute is pure"). On three letters, the cipher with the two
maps `(1 2)` and the rotation `x ↦ x + 1`, equally likely, is pure. As a system it commutes with
itself, but its square, under two independent keys and so a uniform key on pairs, is not pure (the
square as an `EncScheme` is `product_ofEquiv_uniformOfFintype`). Its four maps are distinct, so no
keys merge, and they are not a group, as a pure cipher's maps through the identity would be.
Shannon's proof starts from `TᵢRⱼ = RₗTₘ`, an interchange of maps; its second line also moves a
map of `T` past an inverse `Rₗ⁻¹` and an inverse `Tₖ⁻¹` past a map of `R`, which that does not
give. -/
theorem not_isPureSystem_prod_self :
    ∃ T : Bool → Equiv.Perm (Fin 3), Function.Injective T ∧
      Function.Injective (prodSystem T T) ∧ IsPureSystem (uniformOfFintype Bool) T ∧
      ¬IsPureSystem (uniformOfFintype (Bool × Bool)) (prodSystem T T) := by
  refine ⟨fun b => if b then finRotate 3 else Equiv.swap 1 2, by decide, by
    unfold prodSystem; decide, ⟨rfl, by unfold IsPure; decide⟩, fun h => absurd h.2 ?_⟩
  unfold IsPure prodSystem
  decide

end Weighted

end Cslib.Crypto.Protocols.PerfectSecrecy
