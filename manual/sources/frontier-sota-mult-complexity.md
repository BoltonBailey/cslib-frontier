<a id="boyarperalta2008"></a>
## boyarperalta2008

Joan Boyar and René Peralta.
"Tight Bounds for the Multiplicative Complexity of Symmetric Functions."
Theoretical Computer Science, 396(1-3):223–246, 2008.
Secondary citation, cited via arXiv:2612.22834v1; original journal text not separately inspected (journal article cited via Section 3.1, Lemma 3.1, p. 5 of `BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026`).
`CslibFrontier/Foundations/Combinatorics/AffineDisperser/Directional.lean` formalizes the `CausalQuadraticSystem` algebraic step of the iterated `s`-gate affine-restriction theorem (`exists_affineSubspace_of_mulSteps`), prior to bridging to `{⊕, ∧, 1}` circuits in `Cslib.Circuits.Boolean.Zhegalkin`.

<a id="braulovchukhinkulikovlevitskiilevtsovmihajlinsmal2026"></a>
## braulovchukhinkulikovlevitskiilevtsovmihajlinsmal2026

Grigorii Braulov, Nikolai Chukhin, Alexander S. Kulikov, Maksim Levitskii, Georgie Levtsov, Ivan Mihajlin, and Alexander V. Smal.
"Explicit Lower Bounds on Multiplicative Complexity." arXiv:2612.22834v1 [cs.CC], 14 December 2026, https://arxiv.org/abs/2612.22834 . Checked directly against arXiv:2612.22834v1 (Section 2, p. 4; Section 3.1, Lemma 3.1 and Corollary 3.2 on p. 5, Lemma 3.4 on p. 6, and Theorem 1.1 proof on pp. 6–7; Section 3.2, Corollary 1.2 Step 3 on p. 7).
`CslibFrontier/Foundations/Combinatorics/AffineDisperser/Directional.lean` formalizes the foundational theory of directional derivatives (`directionalDerivative`), codomain-polymorphic affinity on `𝔽₂`-affine subspaces (`IsAffineOn`), `k`-directional affine dispersers (`IsDirectionalAffineDisperser`) with a function-level `Bool` bridge (`boolFnToZMod2`, `zmod2FnToBool`, `IsBoolDirectionalAffineDisperser`) built on `Cslib.BitString.bitEquiv` and `Cslib.BitString.bitStringEquivZMod2`, invariance under injective affine embeddings (`isDirectionalAffineDisperser_comp_injective_affineMap`, `isDirectionalAffineDisperser_comp_affineEquiv`), hyperplane substitution (`hyperplaneEmbed`, `range_hyperplaneEmbed`, `isDirectionalAffineDisperser_restrictHyperplane`), unconditional `O(log n)` counting existence (`card_directionalDerivative_const_on_le`, `exists_isDirectionalAffineDisperser_of_pow_gt`, `kLog`, `exists_isDirectionalAffineDisperser_log`, `kLog_lt_half`), the `CausalQuadraticSystem` algebraic step of the 4-case two-point-preserving quadratic linearization engine (`exists_affineHyperplane_mem_pair_mul_eq_affine`, `CausalQuadraticSystem`, `exists_affineSubspace_mem_pair_of_quadSteps`, `exists_affineSubspace_mem_pair_of_mulSteps`), and the `CausalQuadraticSystem` algebraic pigeonhole bottleneck bound for decomposed directional affine dispersers (`le_of_isDirectionalAffineDisperser_decomp`), prior to bridging to `{⊕, ∧, 1}` circuits in `Cslib.Circuits.Boolean.Zhegalkin`.

<a id="gryaznovpudlaktalebanfard2022"></a>
## gryaznovpudlaktalebanfard2022

Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard.
"Linear Branching Programs and Directional Affine Extractors."
In 37th Computational Complexity Conference (CCC 2022), volume 234 of LIPIcs, pages 4:1–4:16, Schloss Dagstuhl — Leibniz-Zentrum für Informatik, 2022.
Secondary citation, cited via arXiv:2612.22834v1; original proceedings text not separately inspected (cited via Section 2, p. 4 of `BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026`).
`CslibFrontier/Foundations/Combinatorics/AffineDisperser/Directional.lean` formalizes `IsDirectionalAffineDisperser` following the definition quoted in Section 2, p. 4 of `BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026`.
