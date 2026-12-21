/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.LaurentGuesses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryAddresses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PublicTorusGuesses
import CslibFrontier.Probability.PMF.Map

/-!
# The geometric count of the native torus entry choices

The native draw order is identified with the axis, prime-coordinate and comparison
word types of the Cartier entry evaluator. The caller's shared exponent words determine
the unsigned box test and the matrix indices delivered to the evaluator.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.BitString Cslib.Probability CartierRow Turing.MultiTapeTM

/-- The entry read from the caller's boxed words and the ordered geometric guess bits. -/
@[expose] def TorusEntryAddresses.entry {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (read : ℕ → Bool)
    (bits : Fin (c * (b * k) + k) → Fin 2) : PublicTorusEntry :=
  (addr.layout axis b k).read fixed
    (Sum.elim read fun s => finTwoEquiv (bits ((torusDrawOrder c b k).symm s)))

/-- Reindex a native draw vector as canonical little-endian torus words and a comparison word. -/
def torusDrawWordsEquiv {ι : Type*} {c b k : ℕ} (e : Option ι ≃ Fin c) :
    (Fin (c * (b * k) + k) → Fin 2) ≃
      ((Option ι → Fin b → BitString k) × BitString k) :=
  let points := (Equiv.curry (Fin c) (Fin b × Fin k) Bool).trans
    (e.symm.arrowCongr (Equiv.curry (Fin b) (Fin k) Bool))
  ((torusDrawOrder c b k).arrowCongr finTwoEquiv).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (points.prodCongr (Equiv.refl _)))

/-- The copies in the caller's address map supply the boxed exponents and basis indices. -/
structure TorusEntryAddresses.Reads {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (read : ℕ → Bool) : Prop where
  /-- Little-endian source basis index. -/
  sourceBasis : List.ofFn (read ∘ addr.sourceBasis) = fixed.source
  /-- Little-endian target basis index. -/
  targetBasis : List.ofFn (read ∘ addr.targetBasis) = fixed.target
  /-- Little-endian shifted source exponents. -/
  source : ∀ l, List.ofFn (read ∘ addr.source l) = (axis l).source
  /-- Little-endian shifted target exponents. -/
  target : ∀ l, List.ofFn (read ∘ addr.target l) = (axis l).target
  /-- Little-endian monomial exponents. -/
  monomial : ∀ l, List.ofFn (read ∘ addr.monomial l) = (axis l).monomial

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] {p a b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The fixed axis parameters are computed from the actual geometric box at this entry. -/
@[expose] noncomputable def torusEntryAxis {c : ℕ} (e : Option ι ≃ Fin c)
    (u S H I M : ℕ) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ) (l : Fin c) : PublicTorusAxis :=
  let N := Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ
  publicTorusAxisOfBits (entryCoordinateOfIndices (p ^ u) S N H i j μ (e.symm l)) I M []

/-- The native memory and draw layout generates the literal public inputs of the geometric
checker once the caller has written the two boxed indices and the monomial words. -/
theorem TorusEntryAddresses.entry_eq_publicTorusEntryOfGuesses {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
    (bits : Fin (c * (b * Nat.clog 2 p) + Nat.clog 2 p) → Fin 2) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    addr.Reads axis fixed read →
      addr.entry axis fixed b (Nat.clog 2 p) read bits =
        publicTorusEntryOfGuesses e B u S H W I M V i j μ
          (torusDrawWordsEquiv e bits).1 code (torusDrawWordsEquiv e bits).2 := by
  intro fixed axis hRead
  have hSource := hRead.sourceBasis
  have hTarget := hRead.targetBasis
  simp only [fixed, publicTorusEntryOfGuesses, Function.comp_def] at hSource hTarget
  simp only [TorusEntryAddresses.entry, PublicTorusLayout.read, TorusEntryAddresses.layout,
    PublicAxisLayout.read, List.map_ofFn, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    hSource, hTarget, fixed, publicTorusEntryOfGuesses]
  congr 1
  apply congrArg List.ofFn
  funext l
  have hm := hRead.monomial l
  have hs := hRead.source l
  have ht := hRead.target l
  simp only [Function.comp_def] at hs ht hm
  have point (a : Option ι) (d : Fin b) : (torusDrawWordsEquiv e bits).1 a d =
      fun z => finTwoEquiv (bits ((torusDrawOrder c b (Nat.clog 2 p)).symm (.inl (e a, d, z)))) :=
    rfl
  simp only [hs, ht, hm, axis, torusEntryAxis, publicTorusAxisOfBits, point, Equiv.apply_symm_apply]

/-- The precompiled entry template depends on the shared addresses and the field circuit.
The selected matrix indices and monomial change only the words stored at those addresses. -/
theorem TorusEntryAddresses.nativePins_eq {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ)
    (i j i' j' : Index ι (Fin a) H) (μ μ' : Option ι → ℕ) :
    let pins (x y : Index ι (Fin a) H) (m : Option ι → ℕ) :=
      let fixed := publicTorusEntryOfGuesses e B u S H W I M V x y m
        (fun _ _ _ => false) code (fun _ => false)
      let axis := torusEntryAxis (k := k) (p := p) e u S H I M x y m
      (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
    pins i j μ = pins i' j' μ' := by
  simp only [PublicTorusLayout.nativePins, PublicTorusLayout.pins, TorusEntryAddresses.layout,
    PublicAxisLayout.pins, List.flatMap_def, List.map_ofFn, Function.comp_def,
    publicTorusEntryOfGuesses,
    rawTorusEntryOfGuesses, rawTorusEntryOfIndices, torusEntryAxis, publicTorusAxisOfBits,
    entryCoordinateOfIndices]

/-- Every canonical entry query has the same frame length as the compiled pin template. -/
theorem TorusEntryAddresses.nativePins_length_eq {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p)) (guess : BitString (Nat.clog 2 p)) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    let s := Nat.clog 2 p
    let pins := (addr.layout axis b s).nativePins fixed torusReadOrDraw
    pins.length = (encPublicTorusEntry
      (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess)).length := by
  intro fixed axis s pins
  change ((addr.layout axis b s).nativePins fixed torusReadOrDraw).length = _
  rw [PublicTorusLayout.nativePins, List.length_map,
    ← List.length_map (f := Sum.elim (fun _ => false) id), PublicTorusLayout.map_pins]
  simp only [encPublicTorusEntry_apply, encPublicTorusEntryFields, Cslib.Encoding.length_encProd,
    PublicTorusLayout.read, TorusEntryAddresses.layout, PublicAxisLayout.read, s, axis, fixed,
    publicTorusEntryOfGuesses, torusEntryAxis, publicTorusAxisOfBits, rawTorusEntryOfGuesses,
    rawTorusEntryOfIndices, encBits_apply, List.length_ofFn, length_lowBits,
    Turing.MultiTapeTM.length_encList, List.map_ofFn, Function.comp_def, encPublicTorusAxis_apply,
    encPublicTorusAxisFields]

/-- The true mass of the native address path is the Cartier choice count divided by the size
of the full binary guess box, including the invalid field words discarded by the checker. -/
theorem TorusEntryAddresses.accept_mass {c I M : ℕ}
    (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
    (hI : 2 * H < 2 ^ I) (hM : ∀ l, μ l < 2 ^ M)
    (hcode : ∀ z guess,
      (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
        decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) :
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    let s := Nat.clog 2 p
    let R := c * (b * s) + s
    addr.Reads axis fixed read →
      ((PMF.uniformOfFintype (Fin R → Fin 2)).map
        fun bits => (addr.entry axis fixed b s read bits).raw.accepts) true =
          (Nat.card (BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j) :
            ENNReal) / 2 ^ R := by
  classical
  intro fixed axis s R hRead
  let entry := addr.entry axis fixed b s read
  have h (bits : Fin R → Fin 2) : (entry bits).raw.accepts = true ↔
      (rawTorusEntryOfGuesses e B u S H W V i j μ
        (torusDrawWordsEquiv e bits).1 code (torusDrawWordsEquiv e bits).2).accepts = true := by
    rw [show entry bits = _ from addr.entry_eq_publicTorusEntryOfGuesses e B u S H W V i j μ
      code read bits hRead, publicTorusEntryOfGuesses_raw e B u S W I M V i j μ _ code _ hI hM]
  let equiv := ((torusDrawWordsEquiv e).subtypeEquiv h).trans
    (rawTorusEntryChoicesEquiv e B u S H W V g i j μ code hcode)
  rw [PMF.uniformOfFintype_map_apply, Nat.card_congr equiv]
  simp only [R, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Cslib.Circuits.Arithmetic.ParseTable

end
