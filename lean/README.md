# Lean verification

The examples use Lean 4.37.0-rc1 and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

| File | Verification scope |
| --- | --- |
| [OriginalWindowMellin.lean](OriginalWindowMellin.lean) | The original window's transform and its nonvanishing factor for Re(s) > 0, the actual Möbius transform for Re(s) > 1, and inversion on Re(s) = 2 for every positive scale. |
| [LocalSquare.lean](LocalSquare.lean) | The finite negative-square inequality for the same-bin estimate and the three rational exponents in its error budget. |
| [ExactProductPairs.lean](ExactProductPairs.lean) | Exact integer product identities, rational cutoff comparisons, and finite cancellation. |
| [NearbyProductPairs.lean](NearbyProductPairs.lean) | Rational short-bin and error exponents and the finite signed weight-difference identity. |
| [SemiprimeBins.lean](SemiprimeBins.lean) | The enlarged-bin cutoff and exponent bounds. |
| [RoughSemiprimes.lean](RoughSemiprimes.lean) | The balanced demand constant and the rational capacity margin. |
| [SmallPrimeFilter.lean](SmallPrimeFilter.lean) | The exact product identity and the cutoff error exponents. |
| [FixedSmallPart.lean](FixedSmallPart.lean) | The fixed-part sign identity and rational short-interval margins. |
| [BracketingWeights.lean](BracketingWeights.lean) | Conditional affine cancellation and the quadratic bound. |
| [RoughTripleLayer.lean](RoughTripleLayer.lean) | The two-neighbor injection and the endpoint and global exponent comparisons. |
| [rough_triple_capacity.py](rough_triple_capacity.py) | Exact rational demand and reserve certificates, including a 0.31-unit uniform final margin. |
| [DirectedPartners.lean](DirectedPartners.lean) | One-sided Taylor comparison, exact fractional debit, and conditional Hall injection. |
| [RoughFourPrimeLayer.lean](RoughFourPrimeLayer.lean) | The two-component end budgets, actual donor debit, and rational exponent and capacity checks. |
| [MarkedQuinticDebits.lean](MarkedQuinticDebits.lean) | Conditional actual-debit and boundary inequalities. |
| [AdaptiveQuinticMesh.lean](AdaptiveQuinticMesh.lean) | Exponent bounds for the two spacing tails and the variable mesh. |
| [RoughQuinticLayer.lean](RoughQuinticLayer.lean) | Rolle's theorem for derivative zeros, monotone pairing, and the middle-scale margin and cost comparisons. |
| [RoughSixPrimeLayer.lean](RoughSixPrimeLayer.lean) | Actual donor debits and the rational window and total-error exponents. |
| [rough_six_prime_capacity.py](rough_six_prime_capacity.py) | Exact rational capacity checks for all four matchings. |
| [RoughRowObstruction.lean](RoughRowObstruction.lean) | The real moment sign, exponent gap, and lower bound on the signed residual. |
| [JointRoughRows.lean](JointRoughRows.lean) | Divisor-mark signs, the signed upper-bound implication, and the scale calculation. |
| [FullGridCompensation.lean](FullGridCompensation.lean) | Finite sieve reindexing, prime-power Möbius coefficients, and the signed compensation identity. |
| [CompleteSquarefreeRow.lean](CompleteSquarefreeRow.lean) | Local sieve coefficients and rational endpoint and scale calculations. |
| [OuterFrequencyBudget.lean](OuterFrequencyBudget.lean) | Phase expansion, polynomial lengths, and rational power comparisons. |
| [CentralMellinBand.lean](CentralMellinBand.lean) | The compact rectangle, the Gaussian contour exponents, and the conditional Mertens exponent. |
| [ReciprocalScaleBudget.lean](ReciprocalScaleBudget.lean) | Rational contour exponents, the square-scale interval, and the local sign cancellation. |
| [LongFreeFactor.lean](LongFreeFactor.lean) | The finite convolution algebra and the free-factor error exponents. |
| [SecondFreeEndpoints.lean](SecondFreeEndpoints.lean) | Endpoint equivalences, the pair strip, and rational budget and witness exponents. |
| [AveragedFactorEndpoints.lean](AveragedFactorEndpoints.lean) | Mixed cutoff coefficients and rational Gaussian tail and support checks. |

Run these commands from a directory where you can create a mathlib checkout. Replace the example path with the absolute path to this repository.

```sh
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
lake exe cache get
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/OriginalWindowMellin.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/LocalSquare.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/ExactProductPairs.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/NearbyProductPairs.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/SemiprimeBins.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughSemiprimes.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/SmallPrimeFilter.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/FixedSmallPart.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/BracketingWeights.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughTripleLayer.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/DirectedPartners.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughFourPrimeLayer.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/MarkedQuinticDebits.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/AdaptiveQuinticMesh.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughQuinticLayer.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughSixPrimeLayer.lean
python3 /path/to/riemann-hypothesis-mobius-window/lean/rough_triple_capacity.py
python3 /path/to/riemann-hypothesis-mobius-window/lean/rough_six_prime_capacity.py
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/RoughRowObstruction.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/JointRoughRows.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/FullGridCompensation.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/CompleteSquarefreeRow.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/OuterFrequencyBudget.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/CentralMellinBand.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/ReciprocalScaleBudget.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/LongFreeFactor.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/SecondFreeEndpoints.lean
lake env lean -DwarningAsError=true /path/to/riemann-hypothesis-mobius-window/lean/AveragedFactorEndpoints.lean
```

The written [research update](../releases/v0.3/notes.html) gives the analytic tail estimate, the fixed-band obstruction, and the local arithmetic argument. The independent one-sided estimate remains open.

The [product-pairing update](../releases/v0.4/notes.html) gives the written support, injectivity, and prime-fiber arguments.

The [nearby-product update](../releases/v0.5/notes.html) gives the written prime counts, old-partner exclusion, and sum of the actual weight differences.

The [rough semiprime update](../releases/v0.6/notes.html) gives the written sieve count, the partner capacities, and their weighted sum.

The [completed semiprime-layer update](../releases/v0.7/notes.html) gives the written filter and the fixed-small-part pairing.

The [rough triple update](../releases/v0.8/notes.html) gives the written sieve, full-grid estimate, and original-window summation.

The [rough four-prime update](../releases/v0.9/notes.html) gives the two directed payments and the full prime-count bound. The exact rational script includes both rough layers.

The [rough five-prime update](../releases/v0.10/notes.html) gives the written variation bound and the full five-prime settlement. The exact script includes all of these capacity tables.

The [rough six-prime update](../releases/v0.11/notes.html) gives the uniform count in a fixed product bin and the four matching steps.

The [rough-row obstruction update](../releases/v0.12/notes.html) gives the analytic density and its application to an actual positive block.

The [joint rough-row update](../releases/v0.13/notes.html) gives the three prime-measure replacements and the original-scale signed upper bound.

The [completed lattice update](../releases/v0.14/notes.html) gives the screened moment, the physical endpoint estimates, and the genuine smaller-prime complement.

The [complete squarefree row update](../releases/v0.15/notes.html) gives the arithmetic rearrangements, multiplier tails, and Mellin model test.

The [outer Fourier bound](../releases/v0.16/notes.html) gives the smoothing, coprimality truncation, and uniform mean square estimates for the actual sector.

The [central Mellin band update](../releases/v0.17/notes.html) gives the finite-rectangle proof and the unit-frequency interpolation argument.

The [reciprocal square-scale update](../releases/v0.18/notes.html) gives the simultaneous cutoffs and exact coefficient recombination.

The [long free factor update](../releases/v0.19/notes.html) gives the exact moment and the grid comparison on the physical window.

The [second free factor update](../releases/v0.20/notes.html) gives the actual endpoint primitive and a positive subfamily.

The [short divisor update](../releases/v0.21/notes.html) uses an exact split in the two free factors and a higher-order grid estimate. [ExchangeFreeFactors.lean](ExchangeFreeFactors.lean) and [ShortDivisorMesh.lean](ShortDivisorMesh.lean) check the finite splits, preserved divisibility, and exponent budgets. The analytic estimates and sign families are proved in the written update.

[FixedProductFibers.lean](FixedProductFibers.lean) checks the finite assignment identity, the full-group sign coefficient bound, and the cutoff budgets used in the [divisor progression update](../releases/v0.22/notes.html).

[PrimeAllocation.lean](PrimeAllocation.lean) and [TwoShortProgressions.lean](TwoShortProgressions.lean) check the signs, multiplicative identities, and parameters of the [two-progression update](../releases/v0.23/notes.html).

[JointMarkedTail.lean](JointMarkedTail.lean) checks the exponent and ratio comparisons in the [joint divisor update](../releases/v0.24/notes.html).

[UniformDiagonalRecovery.lean](UniformDiagonalRecovery.lean) checks arithmetic budgets for the [uniform diagonal update](../releases/v0.25/notes.html).

[UnequalIndexRecovery.lean](UnequalIndexRecovery.lean) checks the arithmetic budgets for the [unequal index and overlap update](../releases/v0.26/notes.html).

[CompositeOverlapRecovery.lean](CompositeOverlapRecovery.lean) checks arithmetic budgets for the [outer divisor update](../releases/v0.27/notes.html).
