# Proof map for axes

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25584766).
Each of the nine numbered statements has a proof. The [comparison map](statements.md) gives the 36 targets and three further checks. The links below also cover the intermediate reductions and extensions.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | How many primes can a single class contain? | `th:BT`, `th:rough` | Theorems 1.1 and 1.2 proved |
| 2 | An even moment of modular fractions | `th:moment` | Theorem 2.1 proved, both endpoint conventions |
| 3 | Comparison with earlier estimates | Supporting argument | Historical comparisons and references |
| 4 | A real frequency in the moment | `prop:real` | Proposition 4.1 proved |
| 5 | Two bounds from geometric sums | `lem:point`, `lem:near` | Lemmas 5.1 and 5.2 proved |
| 6 | The complementary modulus | `prop:coprime` | Proposition 6.1 and induction verified |
| 7 | Denominators with a common prime | `lem:shrink` | Lemma 7.1 and the full induction proved |
| 8 | Taking both maxima before averaging | Supporting argument | Both interval maxima proved |
| 9 | A bilinear remainder in an arithmetic progression | `th:bilin` | Theorem 9.1 proved |
| 10 | The sieve and the choice of moment | Supporting argument | Both sieve applications proved |

## Verified components

- [Seed](../ModularFractions/Seed.lean)
- [Choice](../ModularFractions/Choice.lean)

- [Row](../ModularFractions/Row.lean) and [Geometric](../ModularFractions/Geometric.lean) verify (geom). [Shape](../ModularFractions/Shape.lean) defines (An) and (Fr) using a Bézout coefficient for the modular inverse.
- [Primitive](../ModularFractions/Primitive.lean) and [RowExcess](../ModularFractions/RowExcess.lean) open the coprimality condition. [ModularProduct](../ModularFractions/ModularProduct.lean) gives (nearest) in signed form, with [ProductGrid](../ModularFractions/ProductGrid.lean) counting the products.
- [Pointwise](../ModularFractions/Pointwise.lean) and [TwoSums](../ModularFractions/TwoSums.lean) prove Lemma 5.1 as `point_estimate` and `weighted_estimates`. [Allowance](../ModularFractions/Allowance.lean) supplies uniform constants for every positive exponent.

- [Window](../ModularFractions/Window.lean) handles all endpoint conventions. [SampleKernel](../ModularFractions/SampleKernel.lean) gives a finite majorant. [RealProduct](../ModularFractions/RealProduct.lean) and [SampleProfile](../ModularFractions/SampleProfile.lean) prove the one-variable estimate.
- [FractionLists](../ModularFractions/FractionLists.lean) models ordered lists with repetitions. [Proximity](../ModularFractions/Proximity.lean) proves `proximity` and the original Lemma 5.2 as `count_near`. The error estimates following (near) are separate from that lemma.

- [Residues](../ModularFractions/Residues.lean), [RowChange](../ModularFractions/RowChange.lean) and [PowerChange](../ModularFractions/PowerChange.lean) verify the residue permutation and the exact sum, including the Möbius coefficients.
- [Average](../ModularFractions/Average.lean), [Budget](../ModularFractions/Budget.lean) and [Shrink](../ModularFractions/Shrink.lean) prove Lemma 7.1 as `shrink`. The premise `NormBound` is the same-order assumption (K) from this lemma.

- [FractionProduct](../ModularFractions/FractionProduct.lean), [FractionScale](../ModularFractions/FractionScale.lean) and [NonzeroOrthogonality](../ModularFractions/NonzeroOrthogonality.lean) give the numerator identities and the local factors of (firstzero) and (secondzero).
- [HarmonicComparison](../ModularFractions/HarmonicComparison.lean) proves both forms of (harm). [DivisorSwitch](../ModularFractions/DivisorSwitch.lean) performs the exact divisor involution and bounds the remaining difference.
- [RadiusCost](../ModularFractions/RadiusCost.lean) and [SwitchLoss](../ModularFractions/SwitchLoss.lean) prove (errd) and (errq) with explicit factors. [WeightedSwitch](../ModularFractions/WeightedSwitch.lean) derives `Shape.weighted_switch` with an arbitrary positive exponent, uniform over the original domain.

- [PairCharacter](../ModularFractions/PairCharacter.lean), [EdgeFactors](../ModularFractions/EdgeFactors.lean) and [Decoupling](../ModularFractions/Decoupling.lean) separate the pairs in §6 via `pair_average`, `rowFactor_bound` and `remove_pairs`.

- [FourierFamily](../ModularFractions/FourierFamily.lean) and [FourierRecovery](../ModularFractions/FourierRecovery.lean) give uniform product decay (`Signals.Family.rapid`) and iterated inversion (`Signals.Family.exact_recovery`) for a compact parameter set.
- [SwitchFunction](../ModularFractions/SwitchFunction.lean), [CommonFrequency](../ModularFractions/CommonFrequency.lean), [FrequencyBlock](../ModularFractions/FrequencyBlock.lean) and [ListWeight](../ModularFractions/ListWeight.lean) give (ftswitch) with its stated scaling in `Shape.DenRange.separate`. The same coefficient has the bound in `Signals.speed`. [BlockSupport](../ModularFractions/BlockSupport.lean) gives both signs on one range of positive divisors and the hypotheses of the block estimate.
- [ListHull](../ModularFractions/ListHull.lean), [ListCut](../ModularFractions/ListCut.lean) and [ListPhase](../ModularFractions/ListPhase.lean) specialize the weighted switch to the sparse rows and identify the product of the transformed factors in (product) via `Shape.Profile.compare` and `Shape.log_expansion`.

- [EvenPower](../ModularFractions/EvenPower.lean), [ListIntegral](../ModularFractions/ListIntegral.lean) and [MomentSplit](../ModularFractions/MomentSplit.lean) give `Shape.Characters.split` and `Shape.Profile.reduction` for the whole moment. The latter keeps the shared-denominator term unchanged and bounds the switching error uniformly.
- [SwitchedLists](../ModularFractions/SwitchedLists.lean) and [ListOrder](../ModularFractions/ListOrder.lean) identify a free signed sum for arbitrary multipliers (`Shape.Profile.free_moduli`) with an iterated integral of the product (`Shape.separated_sum` for each sign, fixed nonzero residue and modulus). The Fourier parameters are shared by all lists in the sum.

- [DyadicSwitch](../ModularFractions/DyadicSwitch.lean) handles the modulus 1 and the final incomplete dyadic block. [BlockIntegral](../ModularFractions/BlockIntegral.lean) and [BlockControl](../ModularFractions/BlockControl.lean) prove `Shape.Profile.to_product`. The bound required in `Shape.ProductEstimate` is exactly the one real integral (product), after the substitution $t=Su$, with arbitrary subranges of a dyadic block.

- [ScalePoint](../ModularFractions/ScalePoint.lean) and [ProductPower](../ModularFractions/ProductPower.lean) control the entire real line. [ProductNormalize](../ModularFractions/ProductNormalize.lean) gives `Shape.normalized_product` after separating the divisor loss from the normalized rows. Its only remaining analytic input is the lower moment with a quartic weight.

- [SlabLayers](../ModularFractions/SlabLayers.lean), [Dilation](../ModularFractions/Dilation.lean), [LowerEnergy](../ModularFractions/LowerEnergy.lean) and [HybridBase](../ModularFractions/HybridBase.lean) give `Signals.weighted_of_slabs`, `Shape.Hybrid.weighted` and `Shape.hybrid_zero`. The induction hypothesis used for the positive product has a sharp real window and a sharp modulus interval.

- [BlockBudget](../ModularFractions/BlockBudget.lean), [BlockLoss](../ModularFractions/BlockLoss.lean) and [BlockEstimate](../ModularFractions/BlockEstimate.lean) control all three terms with one polynomial scale. [Coprime](../ModularFractions/Coprime.lean) proves Proposition 6.1 as `Shape.Profile.coprime`. Its left side is the original pairwise contribution before changing modulus. Its only moment hypothesis is `Shape.Hybrid (k-1)`, supplied for $k=1$ by `Shape.hybrid_zero`.

- [EdgeGrid](../ModularFractions/EdgeGrid.lean) and [Incidence](../ModularFractions/Incidence.lean) identify the iterated sums of `pair_contraction` with finite products of label sets and bound each least common multiple fibre. [MarkedVertex](../ModularFractions/MarkedVertex.lean) proves `Graph.marked_contraction` with one exceptional factor.

- [PairMobius](../ModularFractions/PairMobius.lean), [PairRows](../ModularFractions/PairRows.lean) and [PairSum](../ModularFractions/PairSum.lean) give `Graph.sieve`, `Shape.independent_eq` and `Shape.discrepancy_eq`. [PairTail](../ModularFractions/PairTail.lean) controls the discrepancy for rough rows with `Shape.discrepancy_tail`.

- [Mean](../ModularFractions/Mean.lean) and [IndependentMean](../ModularFractions/IndependentMean.lean) integrate the difference from the pairwise contribution, with explicit integrability conditions. [Jensen](../ModularFractions/Jensen.lean) and [SquarePower](../ModularFractions/SquarePower.lean) reduce the positive square-function estimates to bounds on the individual moment norms.

- [StarSeries](../ModularFractions/StarSeries.lean) proves summability and vanishing tails. [TailPower](../ModularFractions/TailPower.lean), [TailSplit](../ModularFractions/TailSplit.lean), [TailChoice](../ModularFractions/TailChoice.lean) and [TailAverage](../ModularFractions/TailAverage.lean) prove `Shape.Choice.integrate`. This leaves the long-divisor square moment and the pairwise term outside an explicit quarter of the putative bound.

- [Moderate](../ModularFractions/Moderate.lean), [PowerCost](../ModularFractions/PowerCost.lean), [LongMoment](../ModularFractions/LongMoment.lean) and [OneLabel](../ModularFractions/OneLabel.lean) integrate the estimates of §5 under a polynomial moment condition on the averaging measure. [RoughBound](../ModularFractions/RoughBound.lean) closes the induction step on rows with rough denominators, uniformly in the initial scale bound.

- [SmoothSplit](../ModularFractions/SmoothSplit.lean), [SmoothWeight](../ModularFractions/SmoothWeight.lean), [LongLabel](../ModularFractions/LongLabel.lean) and [Reassemble](../ModularFractions/Reassemble.lean) restore all coefficients. `Shape.Profile.induction_step` gives the desired bound for any family of positive measures with the prescribed Fourier transform and a uniform polynomial moment estimate, under the preceding order of the sharp-interval bound.

- **Proposition 4.1.** [HybridMoment](../ModularFractions/HybridMoment.lean) proves `Shape.hybrid_dyadic` and `Shape.hybrid_smooth` for all positive orders. [WindowMeasure](../ModularFractions/WindowMeasure.lean), [WindowGrowth](../ModularFractions/WindowGrowth.lean) and [WindowMoment](../ModularFractions/WindowMoment.lean) recover the normalized integral in the paper. [Autocorrelation](../ModularFractions/Autocorrelation.lean) and [Majorants](../ModularFractions/Majorants.lean) supply the two smooth majorants used in `Shape.hybrid_all`.

- [Reproduce](../ModularFractions/Reproduce.lean), [Trace](../ModularFractions/Trace.lean) and [Total](../ModularFractions/Total.lean) recover the bound at zero real frequency in §8. [CommonSigns](../ModularFractions/CommonSigns.lean) obtains one choice of signs for all residues by successive applications of the parallelogram identity. [TreeGrid](../ModularFractions/TreeGrid.lean) and [TreeCover](../ModularFractions/TreeCover.lean) adapt the binary grid of the Numerators project to both axes.

- [MaximalGrid](../ModularFractions/MaximalGrid.lean) proves a general moment inequality for an interval chosen separately at each pair of indices. [DenominatorBlocks](../ModularFractions/DenominatorBlocks.lean) applies it with the common signs to obtain `Maxima.denominator_max` at any positive order and with the short-row budget.

- [IntervalVariation](../ModularFractions/IntervalVariation.lean) proves that restriction to a single interval preserves the original variation bound. [Panels](../ModularFractions/Panels.lean) and [Side](../ModularFractions/Side.lean) apply this to the signed cells, including the identity with the original clipped sums.

- [LevelBudget](../ModularFractions/LevelBudget.lean), [NumeratorLevel](../ModularFractions/NumeratorLevel.lean) and [ReducedMaxima](../ModularFractions/ReducedMaxima.lean) establish the reduced, one-sign part of the maximal theorem. `Maxima.reduced_max` allows arbitrary denominators with N ≥ H ≥ 1 and Q ≥ 1/2 if the epsilon loss is charged to 3 + Q + H + N.

- [Contract](../ModularFractions/Contract.lean), [CommonDivisor](../ModularFractions/CommonDivisor.lean), [SplitGCD](../ModularFractions/SplitGCD.lean), [DivisorCost](../ModularFractions/DivisorCost.lean), [TotalPower](../ModularFractions/TotalPower.lean) and [Unreduced](../ModularFractions/Unreduced.lean) remove the coprimality condition between numerator and denominator. `Maxima.pair_max` permits independent choices on the two signs.

- **Theorem 2.1.** [SignedIntervals](../ModularFractions/SignedIntervals.lean), [Rectangles](../ModularFractions/Rectangles.lean) and [Peak](../ModularFractions/Peak.lean) realize the supremum by finite interval choices made separately at each (q,x). [Endpoint](../ModularFractions/Endpoint.lean) treats the optional left endpoint. [ModularMoment](../ModularFractions/ModularMoment.lean) gives `Maxima.modular_moment` and `Maxima.modular_moment_closed`, including k = 1 with the denominator maximum only.

- [Powers](../ModularFractions/Powers.lean), [LatticeMass](../ModularFractions/LatticeMass.lean) and [LatticeTail](../ModularFractions/LatticeTail.lean) expand a power of a geometric sum on a finite cyclic grid. Its mass is constant and positive, and each summand away from the central cell is small.
- [LatticeCells](../ModularFractions/LatticeCells.lean), [LatticeCover](../ModularFractions/LatticeCover.lean), [LatticeSqueeze](../ModularFractions/LatticeSqueeze.lean) and [FiniteEnvelope](../ModularFractions/FiniteEnvelope.lean) sandwich the discrepancy of an arbitrary half-open interval between two centered sums on this grid (`Bilinear.Accurate.envelope`).

- [BalancedGrain](../ModularFractions/BalancedGrain.lean), [PrefixAbel](../ModularFractions/PrefixAbel.lean), [SideRows](../ModularFractions/SideRows.lean), [SidePrefix](../ModularFractions/SidePrefix.lean) and [PointBound](../ModularFractions/PointBound.lean) take out the zero frequency, identify consecutive prefixes, and bound a centered grid component by the closed maximum of Theorem 2.1.

- [PaddedSegment](../ModularFractions/PaddedSegment.lean) and [GridSum](../ModularFractions/GridSum.lean) handle every moving upper endpoint `u/n` for a fixed choice of `u`.

- [ComplexBracket](../ModularFractions/ComplexBracket.lean), [ShiftError](../ModularFractions/ShiftError.lean), [Progression](../ModularFractions/Progression.lean) and [BlockDiscrepancy](../ModularFractions/BlockDiscrepancy.lean) pass from the real bracket to arbitrary complex weights. `count_progression` gives a bijection with the exact positive multiples in (9.1). `Piece.estimate` controls their weighted discrepancy for fixed `q,m` and variable interval and endpoint.

- [LabelInjection](../ModularFractions/LabelInjection.lean), [SampledPairs](../ModularFractions/SampledPairs.lean), [BilinearRange](../ModularFractions/BilinearRange.lean) and [SamplePower](../ModularFractions/SamplePower.lean) sample different nonzero residues for each admissible pair at fixed modulus. `power_bound` combines Hölder with the closed endpoint version of Theorem 2.1.

- [BlockLength](../ModularFractions/BlockLength.lean), [BlockMesh](../ModularFractions/BlockMesh.lean), [MeshSaving](../ModularFractions/MeshSaving.lean), [IntervalSup](../ModularFractions/IntervalSup.lean) and [BlockSums](../ModularFractions/BlockSums.lean) choose the number of grid points. They control the actual supremum over all real endpoints and denominator subintervals on each block.

- [DyadicBlocks](../ModularFractions/DyadicBlocks.lean), [JointBlocks](../ModularFractions/JointBlocks.lean) and [ClassMaximum](../ModularFractions/ClassMaximum.lean) reassemble the full range including `m=n=1`. The supremum over all real endpoints and subintervals lies inside the `m` sum. The maximum over reduced classes lies outside it.
- [SmoothingExponent](../ModularFractions/SmoothingExponent.lean), [SavingRange](../ModularFractions/SavingRange.lean) and [ProgressionMoment](../ModularFractions/ProgressionMoment.lean) give `Bilinear.bilinear_progressions` (Theorem 9.1) and `Bilinear.bilinear_saving` (the stronger exponent).

- [IwaniecLinearSieve](../ModularFractions/IwaniecLinearSieve) ports the parts of Jason Davies’s formalization needed for the Rosser inequalities, the two main-term comparisons, Theorem 4 of Iwaniec (1971), Mertens’ product formula and the constants in the delay equations. See [NOTICE](../NOTICE) for revisions and credits.

- [Separated](../ModularFractions/Separated.lean), [NaturalOrder](../ModularFractions/NaturalOrder.lean), [RankOrder](../ModularFractions/RankOrder.lean) and [SeparationRules](../ModularFractions/SeparationRules.lean) separate Boolean combinations of one-variable comparisons exactly. A strict comparison costs at most `1+2 log X` in the sum of absolute coefficients.
- [PrimeWord](../ModularFractions/PrimeWord.lean), [SmallPrefix](../ModularFractions/SmallPrefix.lean) and [PrimeSplit](../ModularFractions/PrimeSplit.lean) split every Rosser divisor into two factors within the prescribed budgets and bound the length of the list of large-prime decisions.

- [SplitTest](../ModularFractions/SplitTest.lean), [RosserThreshold](../ModularFractions/RosserThreshold.lean), [RunOrder](../ModularFractions/RunOrder.lean), [RunCost](../ModularFractions/RunCost.lean) and [WordCost](../ModularFractions/WordCost.lean) prove the exact separation cost for a whole list of decisions, including an unbounded small-prime suffix.
- [WordRange](../ModularFractions/WordRange.lean) and [RosserMatrix](../ModularFractions/RosserMatrix.lean) prove the bijection with the Rosser support and the signed matrix identity. [ErrorTransfer](../ModularFractions/ErrorTransfer.lean) and [RosserSaving](../ModularFractions/RosserSaving.lean) transfer Theorem 9.1 to the full remainder for each sign. See `Rosser.error_saving`.

- [RosserLimits](../ModularFractions/RosserLimits.lean) and [MainConstants](../ModularFractions/MainConstants.lean) give the leading constants from the imported inequalities. [TotientCut](../ModularFractions/TotientCut.lean) and [NormalizedSieve](../ModularFractions/NormalizedSieve.lean) make the main terms uniform in the modulus after normalization by `φ(q) log X`.
- [IntervalSieve](../ModularFractions/IntervalSieve.lean) and [IntervalBounds](../ModularFractions/IntervalBounds.lean) evaluate the multiple counts and apply the upper and lower inequalities. [SievedIntervals](../ModularFractions/SievedIntervals.lean) treats all four endpoint conventions. [JointExcess](../ModularFractions/JointExcess.lean) combines the two deviations in one summable majorant.

- [MomentChoice](../ModularFractions/MomentChoice.lean), [MomentCurve](../ModularFractions/MomentCurve.lean) and [MomentOptimum](../ModularFractions/MomentOptimum.lean) give existence of a branch, the endpoint agreement, optimality and the coefficient bound.
- [JointExceptional](../ModularFractions/JointExceptional.lean), [SieveWindow](../ModularFractions/SieveWindow.lean), [SievePowers](../ModularFractions/SievePowers.lean) and [MomentLimit](../ModularFractions/MomentLimit.lean) prove the exception estimate and the extension. [PrimeBounds](../ModularFractions/PrimeBounds.lean) gives Theorems 1.1 and 1.2 in `BrunTitchmarsh.prime_bound` and `BrunTitchmarsh.rough_bound`.

- [IntervalExcess](../ModularFractions/IntervalExcess.lean) gives the all-interval excess estimate. [PrimeModuli](../ModularFractions/PrimeModuli.lean) compares the exception count with the prime moduli in the same block. [NumericalValues](../ModularFractions/NumericalValues.lean) and [FewFactors](../ModularFractions/FewFactors.lean) cover Table 1, the strict decimals and the possible cube at the endpoint.
- [CutoffCover](../ModularFractions/CutoffCover.lean), [CommonSet](../ModularFractions/CommonSet.lean) and [UniformRough](../ModularFractions/UniformRough.lean) prove the simultaneous extension in `BrunTitchmarsh.uniform`.

- [IntroSamples](../ModularFractions/IntroSamples.lean) treats the §2 sampling estimate for all admissible arrays and checks the ratio of powers used to choose the level. [PulseRows](../ModularFractions/PulseRows.lean) gives the example with independent windows and [ZeroExample](../ModularFractions/ZeroExample.lean) proves the lower bound for the omitted residue and the numerical divisor example.

All nine numbered results are proved in Lean 4.37.1. The proof of the two sieve bounds uses the Rosser sieve and exact separation of its remainder.
