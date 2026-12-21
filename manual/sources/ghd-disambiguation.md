<a id="dahiyagoosharmshatamihatamilovettyuan2026"></a>
## dahiyagoosharmshatamihatamilovettyuan2026

Yogesh Dahiya, Mika Göös, Nathaniel Harms, Hamed Hatami, Pooya Hatami, Shachar Lovett, and Weiqiang Yuan.
"Communication Complexity of Disambiguations of Gap Hamming Distance." arXiv:2611.32837v1 [cs.CC], 24 November 2026, https://arxiv.org/abs/2611.32837 (bibliography key `DahiyaGoosHarmsHatamiHatamiLovettYuan2026`).
Checked directly against arXiv:2611.32837v1 (Section 1 notation, p. 3; Section 3, pp. 5–6; Section 4, p. 7).
[BinaryEntropy.lean](../../CslibFrontier/Foundations/Probability/BinaryEntropy.lean) provides base-2 binary entropy `binaryEntropy` and elementary Bernoulli Pinsker bounds including `binaryEntropy_le_one_sub_sq_div_four`.
[UniformCoupling.lean](../../CslibFrontier/Probability/UniformCoupling.lean) provides general sequential maximal uniform coupling building blocks (`uniformCoupling`, `uniformCouplingDist`, `expectedHammingDist_le_sqrt`, `collisionProb_hybridLaw_le`, `prob_condProb_gt_le`, `bernoulliAverage_expectedHammingDist_restrict`, `bernoulliAverage_expectedHammingDist_restrict_le`) motivated by Section 3 (pp. 5–6) and Section 4 (p. 7) of arXiv:2611.32837v1.
[NoiseRectangle.lean](../../CslibFrontier/Foundations/BooleanAnalysis/NoiseRectangle.lean) provides general hypercontractive rectangle noise-correlation building blocks (`noisePairExpect_eq_bernoulliAverage_combine`, `abs_rectNoiseCorr_sub_rectUnifProd_le_abs`, `rectNoiseCorr_dev_le_negMulLog`, `rectPartitionNoiseCorr_bound`) motivated by Section 4 (p. 7) of arXiv:2611.32837v1.

<a id="marton1986"></a>
## marton1986

Katalin Marton.
"A simple proof of the blowing-up lemma."
*IEEE Transactions on Information Theory*, 32(3):445–446, 1986 (bibliography key `Marton1986`). https://doi.org/10.1109/TIT.1986.1057176 . Secondary citation, cited via arXiv:2611.32837v1; original journal text not separately inspected (cited via Section 3, p. 5 of `DahiyaGoosHarmsHatamiHatamiLovettYuan2026` for the sequential maximal uniform coupling construction).
[UniformCoupling.lean](../../CslibFrontier/Probability/UniformCoupling.lean) formalizes the discrete sequential maximal coupling `uniformCoupling` on the Boolean cube.
