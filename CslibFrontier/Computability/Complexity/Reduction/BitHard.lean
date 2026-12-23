/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Bit-string hardness and completeness for semantic complexity classes

Semantic complexity classes (`UP`, `TFNP`, `DisjointNP`, `DisjointCoNP`, and probabilistic or
interactive classes such as `BPP`, `RP`, `ZPP`, and `SZK`) impose a global semantic condition on
the instance type `α`—such as witness uniqueness, totality, disjointness, or bounded error.
Quantifying hardness over arbitrary encodings `enc : α ↪ List Bool`, as in
`Cslib.Complexity.HardUnder`, admits promise subtypes `α = {x // Promise x}`, smuggling uncheckable
promises into the class and collapsing completeness (for example, collapsing `DisjointNP` to `NP`,
`TFNP` to `FNP`, and `UP` to `PromiseUP`) [Razborov1994], [Pudlak2017], [Goldreich2006].

Accordingly, `Cslib.Complexity.BitHardUnder` and `Cslib.Complexity.BitCompleteUnder` quantify
hardness over bit-string problems (`𝒞 encBits`), and concrete specializations cover language
classes (`Cslib.Complexity.BitPolyTimeHard`, `Cslib.Complexity.BitPolyTimeComplete`),
promise-problem classes (`Cslib.Complexity.BitPromiseHard`, `Cslib.Complexity.BitPromiseComplete`),
and search classes (`Cslib.Complexity.BitSearchHard`, `Cslib.Complexity.BitSearchComplete`). For
each specialization, a dedicated `*_of_decoder` theorem transfers hardness to any instance type `α`
equipped with a polynomial-time `Turing.MultiTapeTM.Decoder` by pulling problems back along
`D.decode`.

## Main definitions

* `Cslib.Complexity.BitHardUnder`, `Cslib.Complexity.BitCompleteUnder`: bit-string hardness and
  completeness for a class under an encoding-indexed reducibility.
* `Cslib.Complexity.BitPolyTimeHard`, `Cslib.Complexity.BitPolyTimeComplete`: bit-string hardness
  and completeness for language classes under `PolyTimeReducible`.
* `Cslib.Complexity.PromiseProblem.preimage`, `Cslib.Complexity.BitPromiseHard`,
  `Cslib.Complexity.BitPromiseComplete`: pullback of a promise problem and bit-string hardness and
  completeness for promise classes under `PromiseProblem.PolyTimeReducible`.
* `Cslib.Complexity.BitSearchHard`, `Cslib.Complexity.BitSearchComplete`: bit-string hardness and
  completeness for search classes under `SearchReducible`.

## Main results

* `Cslib.Complexity.polyTimeReducible_image`: every encoded problem reduces to its bit-string
  image along its encoding.
* `Cslib.Complexity.polyTimeReducible_preimage_decode`,
  `Cslib.Complexity.BitPolyTimeHard.polyTimeReducible_of_decoder`: decoder-pullback transfer for
  language classes.
* `Cslib.Complexity.BitPromiseHard.polyTimeReducible_of_decoder`: decoder-pullback transfer for
  promise classes.
* `Cslib.Complexity.preimage_mem_TFNP`,
  `Cslib.Complexity.BitSearchHard.searchReducible_of_decoder`,
  `Cslib.Complexity.BitSearchComplete.TFNP_subset_FPSearch_iff`: pullback closure of `TFNP`,
  decoder-pullback transfer for search classes, and the `TFNP ⊆ FPSearch` characterization for a
  bit-string `TFNP`-complete problem on a `Decoder`-equipped encoding.

## References

* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [P. Pudlák, *Incompleteness in the finite domain*][Pudlak2017]
* [A. A. Razborov, *On provably disjoint NP-pairs*][Razborov1994]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

universe u v w

/-! ### Generic bit-string hardness and completeness -/

section Generic

variable {P : Type → Type u} {Q : Type v} {Q' : Type w}

/-- `B` is **bit-string hard** for the class `𝒞` under the reducibility `R`: every bit-string
problem in `𝒞 encBits` reduces to `B`, in that `R encBits A B`.

Unlike `HardUnder`, this avoids quantifying over arbitrary promise subtypes `α ↪ List Bool`, which
would collapse semantic classes (`UP`, `TFNP`, `DisjointNP`, `DisjointCoNP`, `BPP`, `RP`, `ZPP`).
Use the specialization transfer theorems (`BitPolyTimeHard.polyTimeReducible_of_decoder`,
`BitPromiseHard.polyTimeReducible_of_decoder`, `BitSearchHard.searchReducible_of_decoder`) to
transfer hardness to any instance type with a polynomial-time `Decoder`. -/
@[expose] def BitHardUnder (R : ∀ {α : Type}, (α ↪ List Bool) → P α → Q → Prop)
    (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (P α)) (B : Q) : Prop :=
  ∀ A ∈ 𝒞 encBits, R encBits A B

/-- `B` is **bit-string complete** for the class `𝒞` under the reducibility `R`: it belongs to
`𝒞 encB` and is bit-string hard for `𝒞` under `R`. -/
@[expose] def BitCompleteUnder {β : Type} (R : ∀ {α : Type}, (α ↪ List Bool) → P α → P β → Prop)
    (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (P α)) (encB : β ↪ List Bool) (B : P β) : Prop :=
  B ∈ 𝒞 encB ∧ BitHardUnder @R @𝒞 B

/-- **Bit-string hardness transfers along a reduction** `S B C` that composes with `R`-reductions
to `B` into `R'`-reductions to `C`. -/
theorem BitHardUnder.trans {R : ∀ {α : Type}, (α ↪ List Bool) → P α → Q → Prop}
    {R' : ∀ {α : Type}, (α ↪ List Bool) → P α → Q' → Prop}
    {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (P α)}
    {S : Q → Q' → Prop} {B : Q} {C : Q'}
    (hRS : ∀ A : P (List Bool), R encBits A B → S B C → R' encBits A C)
    (hB : BitHardUnder @R @𝒞 B) (hBC : S B C) : BitHardUnder @R' @𝒞 C :=
  fun A hA => hRS A (hB A hA) hBC

end Generic

/-! ### Language classes under `PolyTimeReducible` -/

section Language

variable {α β γ : Type}

/-- `B` is **bit-string hard** for the language class `𝒞` under polynomial-time many-one
reductions: every bit-string language in `𝒞 encBits` reduces in polynomial time to `B`. -/
@[expose] def BitPolyTimeHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    (encB : β ↪ List Bool) (B : Set β) : Prop :=
  BitHardUnder (fun enc => PolyTimeReducible enc encB) @𝒞 B

/-- `B` is **bit-string complete** for the language class `𝒞` under polynomial-time many-one
reductions: it belongs to `𝒞 encB` and is bit-string hard for `𝒞`. -/
@[expose] def BitPolyTimeComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    (encB : β ↪ List Bool) (B : Set β) : Prop :=
  BitCompleteUnder (fun enc => PolyTimeReducible enc encB) @𝒞 encB B

/-- Bit-string hardness for a language class transfers along a polynomial-time reduction. -/
theorem BitPolyTimeHard.trans {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {B : Set β} {C : Set γ}
    (hB : BitPolyTimeHard 𝒞 encB B) (hBC : PolyTimeReducible encB encC B C) :
    BitPolyTimeHard 𝒞 encC C :=
  BitHardUnder.trans (fun _ h h' => h.trans h') hB hBC

/-- Every encoded problem reduces in polynomial time to its bit-string image along `enc`. -/
theorem polyTimeReducible_image (enc : α ↪ List Bool) (A : Set α) :
    PolyTimeReducible enc encBits A (enc '' A) :=
  ⟨enc, id'.of_enc_eq fun _ => rfl, fun _ => enc.injective.mem_set_image.symm⟩

/-- Pulling back a language along a total decoder reduces the pullback to the language. -/
theorem polyTimeReducible_preimage_decode {encA : α ↪ List Bool} (D : Decoder encA) (A : Set α) :
    PolyTimeReducible encBits encA (D.decode ⁻¹' A) A :=
  ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩

private theorem polyTimeReducible_to_preimage_decode {encA : α ↪ List Bool} (D : Decoder encA)
    (A : Set α) : PolyTimeReducible encA encBits A (D.decode ⁻¹' A) :=
  ⟨encA, id'.of_enc_eq fun _ => rfl, fun _ => by simp only [Set.mem_preimage, D.decode_enc]⟩

/-- Any language `A` on a `Decoder`-equipped instance type whose pullback along `D.decode` belongs
to `𝒞 encBits` reduces in polynomial time to every `BitPolyTimeHard 𝒞` language `B`. -/
theorem BitPolyTimeHard.polyTimeReducible_of_decoder
    {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hB : BitPolyTimeHard 𝒞 encB B) (D : Decoder encA)
    (hpull : D.decode ⁻¹' A ∈ 𝒞 encBits) :
    PolyTimeReducible encA encB A B :=
  (polyTimeReducible_to_preimage_decode D A).trans (hB (D.decode ⁻¹' A) hpull)

end Language

/-! ### Promise classes under `PromiseProblem.PolyTimeReducible` -/

section Promise

variable {α β γ : Type}

/-- Pullback of a promise problem along a function `f : γ → α`. -/
@[expose] def PromiseProblem.preimage {α γ : Type*} (f : γ → α) (X : PromiseProblem α) :
    PromiseProblem γ where
  yes := f ⁻¹' X.yes
  no := f ⁻¹' X.no
  disjoint := X.disjoint.preimage f

/-- `Y` is **bit-string hard** for the promise-problem class `𝒞` under
`PromiseProblem.PolyTimeReducible`: every bit-string promise problem in `𝒞 encBits` reduces in
polynomial time to `Y`. -/
@[expose] def BitPromiseHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (PromiseProblem α))
    (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitHardUnder (fun enc => PromiseProblem.PolyTimeReducible enc encB) @𝒞 Y

/-- `Y` is **bit-string complete** for the promise-problem class `𝒞` under
`PromiseProblem.PolyTimeReducible`: it belongs to `𝒞 encB` and is bit-string hard for `𝒞`. -/
@[expose] def BitPromiseComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (PromiseProblem α))
    (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitCompleteUnder (fun enc => PromiseProblem.PolyTimeReducible enc encB) @𝒞 encB Y

/-- Bit-string hardness for a promise-problem class transfers along a promise reduction. -/
theorem BitPromiseHard.trans {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (PromiseProblem α)}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hY : BitPromiseHard 𝒞 encB Y) (hYZ : PromiseProblem.PolyTimeReducible encB encC Y Z) :
    BitPromiseHard 𝒞 encC Z :=
  BitHardUnder.trans (fun _ h h' => h.trans h') hY hYZ

/-- A promise problem on a `Decoder`-equipped instance type reduces in polynomial time to its
pullback along `D.decode` via `encA`. -/
theorem PromiseProblem.polyTimeReducible_to_preimage_decode {encA : α ↪ List Bool}
    (D : Decoder encA) (X : PromiseProblem α) :
    PromiseProblem.PolyTimeReducible encA encBits X (X.preimage D.decode) :=
  ⟨encA, id'.of_enc_eq fun _ => rfl,
    fun _ hx => by simpa only [PromiseProblem.preimage, Set.mem_preimage, D.decode_enc] using hx,
    fun _ hx => by simpa only [PromiseProblem.preimage, Set.mem_preimage, D.decode_enc] using hx⟩

/-- Any promise problem `X` on a `Decoder`-equipped instance type whose pullback along `D.decode`
belongs to `𝒞 encBits` reduces in polynomial time to every `BitPromiseHard 𝒞` problem `Y`. -/
theorem BitPromiseHard.polyTimeReducible_of_decoder
    {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (PromiseProblem α)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {X : PromiseProblem α} {Y : PromiseProblem β}
    (hY : BitPromiseHard 𝒞 encB Y) (D : Decoder encA)
    (hpull : X.preimage D.decode ∈ 𝒞 encBits) :
    PromiseProblem.PolyTimeReducible encA encB X Y :=
  (PromiseProblem.polyTimeReducible_to_preimage_decode D X).trans (hY (X.preimage D.decode) hpull)

end Promise

/-! ### Search classes under `SearchReducible` -/

section Search

variable {α β γ : Type}

/-- `T` is **bit-string hard** for the search-problem class `𝒞` under polynomial-time search
reductions: every bit-string search problem in `𝒞 encBits` reduces to `T`. -/
@[expose] def BitSearchHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (T : β → List Bool → Prop) : Prop :=
  BitHardUnder (fun enc => SearchReducible enc encB) @𝒞 T

/-- `T` is **bit-string complete** for the search-problem class `𝒞` under polynomial-time search
reductions: it belongs to `𝒞 encB` and is bit-string hard for `𝒞`.

For semantic classes such as `TFNP`, classical membership also requires `encB = encBits`, a
polynomial-time `Decoder encB`, or `Set.range encB ∈ P encBits`, so that totality is not hidden
inside an uncheckable promise subtype `encB` (see `BitSearchComplete.TFNP_subset_FPSearch_iff`). -/
@[expose] def BitSearchComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop))
    (encB : β ↪ List Bool) (T : β → List Bool → Prop) : Prop :=
  BitCompleteUnder (fun enc => SearchReducible enc encB) @𝒞 encB T

/-- Bit-string hardness for a search-problem class transfers along a search reduction. -/
theorem BitSearchHard.trans {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop)}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {T : β → List Bool → Prop} {U : γ → List Bool → Prop}
    (hT : BitSearchHard 𝒞 encB T) (hTU : SearchReducible encB encC T U) :
    BitSearchHard 𝒞 encC U :=
  BitHardUnder.trans (fun _ h h' => h.trans h') hT hTU

private theorem preimage_mem_FNP {encA : α ↪ List Bool} {encC : γ ↪ List Bool}
    {S : α → List Bool → Prop} {f : γ → α} (hf : ComputableInPolyTime f encC encA)
    (hS : S ∈ FNP encA) : (fun u w => S (f u) w) ∈ FNP encC := by
  obtain ⟨⟨p, hp⟩, V, hV, hSV⟩ := mem_FNP.1 hS
  have hreenc : ComputableInPolyTime (fun u : γ => encA (f u)) encC encBits :=
    hf.of_enc_eq fun _ => rfl
  obtain ⟨c, d, hlen⟩ := hreenc.polyBounded_length.exists_le
  let q : Polynomial ℕ := .C c * (.X + 1) ^ d
  refine mem_FNP.2 ⟨⟨p.comp q, fun u w hw => ?_⟩, fun uw => V (f uw.1, uw.2),
    hV.comp ((hf.comp (fst encC encBits)).prod (snd encC encBits)), fun u w => hSV (f u) w⟩
  rw [Polynomial.eval_comp]
  exact (hp (f u) w hw).trans (p.eval_mono (by simpa [q] using hlen u))

/-- Pulling back a `TFNP` search problem along a polynomial-time function stays in `TFNP`. -/
theorem preimage_mem_TFNP {encA : α ↪ List Bool} {encC : γ ↪ List Bool}
    {S : α → List Bool → Prop} {f : γ → α} (hf : ComputableInPolyTime f encC encA)
    (hS : S ∈ TFNP encA) : (fun u w => S (f u) w) ∈ TFNP encC :=
  ⟨preimage_mem_FNP hf hS.1, fun u => hS.2 (f u)⟩

private theorem searchReducible_to_preimage_decode {encA : α ↪ List Bool} (D : Decoder encA)
    (S : α → List Bool → Prop) :
    SearchReducible encA encBits S (fun u w => S (D.decode u) w) :=
  ⟨encA, Prod.snd, id'.of_enc_eq fun _ => rfl, snd encA encBits,
    fun _ ⟨w, hw⟩ => ⟨w, by simpa only [D.decode_enc] using hw⟩,
    fun _ _ hw => by simpa only [D.decode_enc] using hw⟩

/-- Any search problem `S` on a `Decoder`-equipped instance type whose pullback along `D.decode`
belongs to `𝒞 encBits` reduces via `SearchReducible` to every `BitSearchHard 𝒞` problem `T`. -/
theorem BitSearchHard.searchReducible_of_decoder
    {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {S : α → List Bool → Prop} {T : β → List Bool → Prop}
    (hT : BitSearchHard 𝒞 encB T) (D : Decoder encA)
    (hpull : (fun u w => S (D.decode u) w) ∈ 𝒞 encBits) :
    SearchReducible encA encB S T :=
  (searchReducible_to_preimage_decode D S).trans (hT (fun u w => S (D.decode u) w) hpull)

/-- A bit-string `TFNP`-complete problem on a `Decoder`-equipped encoding is in `FPSearch`
exactly when all of `TFNP encBits` is. Requiring a `Decoder encB` rules out promise-subtype
encodings whose totality is hidden in an uncheckable range. -/
theorem BitSearchComplete.TFNP_subset_FPSearch_iff {β : Type} {encB : β ↪ List Bool}
    {T : β → List Bool → Prop} (hT : BitSearchComplete @TFNP encB T) (D : Decoder encB) :
    T ∈ FPSearch encB ↔ TFNP encBits ⊆ FPSearch encBits :=
  ⟨fun hTFP _ hR => (hT.2 _ hR).mem_FPSearch hR.1 hTFP,
    fun hsub => (searchReducible_to_preimage_decode D T).mem_FPSearch hT.1.1
      (hsub (preimage_mem_TFNP D.computableInPolyTime hT.1))⟩

end Search

end Cslib.Complexity
