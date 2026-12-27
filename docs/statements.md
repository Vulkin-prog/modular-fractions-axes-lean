# Independent comparison of the statements

[Article and library map](proof-map.md) · [Proof changes](changes.md) · [Configuration](../comparator.json)

The 36 names in `AxesRecord` cover every numbered result in one comparison.
The corresponding library theorems use `Axes`. The independent file imports
only Mathlib. In the solution, the parameters, row bounds, interval predicates,
finite maxima and hypotheses are transferred field by field. The links show
the statement, the application and the proof in the library.

The extra declarations make the endpoint variants, sampling estimate and
consequences explicit. The interval maximum requires a nonempty finite set.
Its proof, `Maxima.ranges_nonempty`, is included in the comparison. The
identity of the data and definitions in the two files is also checked with
[scripts/Constants.lean](../scripts/Constants.lean).

| Statement | Result | Derivation | Library |
| --- | --- | --- | --- |
| [AxesRecord.BrunTitchmarsh.prime_bound](../AxesChallenge.lean#L66) | Theorem 1.1. Prime bound for all reduced classes and long intervals. | [proof](../AxesSolution.lean#L77) | [PrimeBounds](../ModularFractions/PrimeBounds.lean#L29) |
| [AxesRecord.BrunTitchmarsh.rough_bound](../AxesChallenge.lean#L73) | Theorem 1.2. The same exceptional set for primes and rough numbers. | [proof](../AxesSolution.lean#L86) | [PrimeBounds](../ModularFractions/PrimeBounds.lean#L43) |
| [AxesRecord.BrunTitchmarsh.uniform](../AxesChallenge.lean#L82) | Extension of 1.2. One exceptional set for every cutoff D/4 ≤ z ≤ D/2. | [proof](../AxesSolution.lean#L97) | [UniformRough](../ModularFractions/UniformRough.lean#L34) |
| [AxesRecord.BrunTitchmarsh.tradeoff](../AxesChallenge.lean#L92) | Explicit range of δ in terms of b. | [proof](../AxesSolution.lean#L109) | [MomentLimit](../ModularFractions/MomentLimit.lean#L34) |
| [AxesRecord.BrunTitchmarsh.branches](../AxesChallenge.lean#L97) | Existence of a moment order throughout the claimed range. | [proof](../AxesSolution.lean#L118) | [MomentChoice](../ModularFractions/MomentChoice.lean#L33) |
| [AxesRecord.BrunTitchmarsh.common_endpoint](../AxesChallenge.lean#L99) | Agreement of the levels at the common endpoint. | [proof](../AxesSolution.lean#L122) | [MomentCurve](../ModularFractions/MomentCurve.lean#L83) |
| [AxesRecord.BrunTitchmarsh.Branch.optimal](../AxesChallenge.lean#L102) | The selected moment maximizes the level exponent. | [proof](../AxesSolution.lean#L126) | [MomentOptimum](../ModularFractions/MomentOptimum.lean#L57) |
| [AxesRecord.BrunTitchmarsh.Branch.chord_iff](../AxesChallenge.lean#L106) | Equality in the smooth comparison precisely at the endpoints. | [proof](../AxesSolution.lean#L131) | [MomentCurve](../ModularFractions/MomentCurve.lean#L65) |
| [AxesRecord.BrunTitchmarsh.total_excess](../AxesChallenge.lean#L116) | The estimate following Theorem 1.1. | [proof](../AxesSolution.lean#L142) | [IntervalExcess](../ModularFractions/IntervalExcess.lean#L47) |
| [AxesRecord.BrunTitchmarsh.prime_fraction](../AxesChallenge.lean#L121) | The exceptional proportion among prime moduli tends to zero. | [proof](../AxesSolution.lean#L154) | [PrimeModuli](../ModularFractions/PrimeModuli.lean#L107) |
| [AxesRecord.BrunTitchmarsh.few_factors](../AxesChallenge.lean#L126) | A general form of the endpoint observation after Theorem 1.2. | [proof](../AxesSolution.lean#L160) | [FewFactors](../ModularFractions/FewFactors.lean#L38) |
| [AxesRecord.BrunTitchmarsh.possible_cube](../AxesChallenge.lean#L130) | The only possible exception to the two-factor conclusion. | [proof](../AxesSolution.lean#L165) | [FewFactors](../ModularFractions/FewFactors.lean#L54) |
| [AxesRecord.BrunTitchmarsh.table](../AxesChallenge.lean#L136) | All eight rows of Table 1. | [proof](../AxesSolution.lean#L172) | [NumericalValues](../ModularFractions/NumericalValues.lean#L28) |
| [AxesRecord.BrunTitchmarsh.examples](../AxesChallenge.lean#L146) | Strict decimal inequalities at the two sample exponents. | [proof](../AxesSolution.lean#L185) | [NumericalValues](../ModularFractions/NumericalValues.lean#L54) |
| [AxesRecord.BrunTitchmarsh.cube_range](../AxesChallenge.lean#L149) | Admissibility of the cube-root threshold for ω below 8/15. | [proof](../AxesSolution.lean#L189) | [NumericalValues](../ModularFractions/NumericalValues.lean#L60) |
| [AxesRecord.Maxima.ranges_nonempty](../AxesChallenge.lean#L189) | The set for the maximum is nonempty. | [proof](../AxesSolution.lean#L244) | [Peak](../ModularFractions/Peak.lean#L49) |
| [AxesRecord.Maxima.modular_moment](../AxesChallenge.lean#L216) | Theorem 2.1, including the second moment. | [proof](../AxesSolution.lean#L281) | [ModularMoment](../ModularFractions/ModularMoment.lean#L41) |
| [AxesRecord.Maxima.modular_moment_closed](../AxesChallenge.lean#L220) | Theorem 2.1 with the optional left endpoint. | [proof](../AxesSolution.lean#L287) | [ModularMoment](../ModularFractions/ModularMoment.lean#L55) |
| [AxesRecord.Maxima.both_maxima](../AxesChallenge.lean#L225) | Extension to arbitrary N with loss in the joint scale. | [proof](../AxesSolution.lean#L294) | [Peak](../ModularFractions/Peak.lean#L90) |
| [AxesRecord.Maxima.closed_maxima](../AxesChallenge.lean#L229) | The extension including the left endpoint. | [proof](../AxesSolution.lean#L300) | [Endpoint](../ModularFractions/Endpoint.lean#L98) |
| [AxesRecord.Maxima.pair_max](../AxesChallenge.lean#L249) | Independent numerator and denominator choices on the two sides of zero. | [proof](../AxesSolution.lean#L322) | [Unreduced](../ModularFractions/Unreduced.lean#L65) |
| [AxesRecord.Bilinear.intro_bound](../AxesChallenge.lean#L270) | The sampling inequality of §2 in power form. | [proof](../AxesSolution.lean#L346) | [IntroSamples](../ModularFractions/IntroSamples.lean#L83) |
| [AxesRecord.Bilinear.intro_ratio](../AxesChallenge.lean#L275) | Identity giving the constraint on the first sieve length. | [proof](../AxesSolution.lean#L354) | [IntroSamples](../ModularFractions/IntroSamples.lean#L113) |
| [AxesRecord.Examples.bands_panel](../AxesChallenge.lean#L286) | Verification of the independent interval example. | [proof](../AxesSolution.lean#L366) | [PulseRows](../ModularFractions/PulseRows.lean#L45) |
| [AxesRecord.Examples.large_zero](../AxesChallenge.lean#L294) | Size of the extra contribution of the zero residue at equal lengths. | [proof](../AxesSolution.lean#L376) | [ZeroExample](../ModularFractions/ZeroExample.lean#L60) |
| [AxesRecord.Examples.complementary_example](../AxesChallenge.lean#L300) | The numerical complementary-divisor example. | [proof](../AxesSolution.lean#L384) | [ZeroExample](../ModularFractions/ZeroExample.lean#L87) |
| [AxesRecord.point_estimate](../AxesChallenge.lean#L383) | Lemma 5.1, the estimate on multiples of a prescribed divisor. | [proof](../AxesSolution.lean#L486) | [Pointwise](../ModularFractions/Pointwise.lean#L92) |
| [AxesRecord.weighted_estimates](../AxesChallenge.lean#L389) | Lemma 5.1, the two divisor-weighted estimates. | [proof](../AxesSolution.lean#L496) | [TwoSums](../ModularFractions/TwoSums.lean#L81) |
| [AxesRecord.count_near](../AxesChallenge.lean#L396) | Lemma 5.2, with a different real interval for every index and denominator. | [proof](../AxesSolution.lean#L507) | [Proximity](../ModularFractions/Proximity.lean#L83) |
| [AxesRecord.Shape.hybrid_dyadic](../AxesChallenge.lean#L465) | Proposition 4.1 on a dyadic block of moduli. | [proof](../AxesSolution.lean#L578) | [HybridMoment](../ModularFractions/HybridMoment.lean#L78) |
| [AxesRecord.Shape.hybrid_smooth](../AxesChallenge.lean#L470) | Proposition 4.1 for smooth modulus weights. | [proof](../AxesSolution.lean#L587) | [HybridMoment](../ModularFractions/HybridMoment.lean#L69) |
| [AxesRecord.Shape.Profile.coprime](../AxesChallenge.lean#L500) | Proposition 6.1 under its stated lower-order moment hypothesis. | [proof](../AxesSolution.lean#L621) | [Coprime](../ModularFractions/Coprime.lean#L57) |
| [AxesRecord.shrink](../AxesChallenge.lean#L514) | Lemma 7.1, shortening to denominators divisible by r. | [proof](../AxesSolution.lean#L648) | [Shrink](../ModularFractions/Shrink.lean#L76) |
| [AxesRecord.Bilinear.bilinear_progressions](../AxesChallenge.lean#L542) | Theorem 9.1 with the published exponent. | [proof](../AxesSolution.lean#L679) | [ProgressionMoment](../ModularFractions/ProgressionMoment.lean#L89) |
| [AxesRecord.Bilinear.bilinear_saving](../AxesChallenge.lean#L548) | The full open range of exponents obtained by the finite-grid proof. | [proof](../AxesSolution.lean#L688) | [ProgressionMoment](../ModularFractions/ProgressionMoment.lean#L77) |
| [AxesRecord.Bilinear.seventeenth](../AxesChallenge.lean#L554) | A single improved choice for every moment order. | [proof](../AxesSolution.lean#L697) | [ProgressionMoment](../ModularFractions/ProgressionMoment.lean#L97) |

## Additional checks

The [intermediate audit](../scripts/Intermediate.lean) checks three more
steps. [DependencyAudit.lean](../scripts/DependencyAudit.lean) follows
all the constants reached by the comparison statements and proofs.

| Result | Declaration |
| --- | --- |
| Power saving for the signed Rosser remainder | [Axes.Rosser.error_saving](../ModularFractions/RosserSaving.lean#L76) |
| Exact separated signed matrix | [Axes.Rosser.Room.matrix](../ModularFractions/RosserMatrix.lean#L49) |
| Induction for the hybrid moment | [Axes.Shape.hybrid_all](../ModularFractions/HybridMoment.lean#L53) |
