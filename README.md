# Riemann Hypothesis · Möbius Window Research

Can cancellation in the Möbius function lead to a proof of the Riemann Hypothesis? We study this question through the Möbius function's signed average against its original smooth window.

The baseline derives bounds for the original window and square cutoff from pinned arithmetic results of Alpöge and Claude. Our current goal is an independent one-sided bound at exponent $3/4$, using the actual Möbius coefficients and retaining the window, signs, and cutoff $R=\lfloor Y^{1/4}\rfloor$ for every sufficiently large real $Y$. This milestone remains open.

**[Read the technical report](https://substratumlabs.ai/riemann-hypothesis-mobius-window/report/technical-report.html)** · [Follow the roadmap](#roadmap) · [Preview the proof constellation](#proof-constellation)

## Roadmap

| Stage | Status | What it establishes |
| :--- | :--- | :--- |
| **Reproduce the baseline** | Documented | Follow the pinned arithmetic inputs through zeta nonvanishing to the original window bounds and square cutoff. The report explains the scope of Lean verification. |
| **Prove the independent $3/4$ bound** | In progress | Replace the shared arithmetic inputs with estimates for the actual Möbius coefficients. Combine the signed terms at the same scale with the original cutoff. |
| **Work toward the critical line** | Planned | Seek a bound at exponent $1/2+\varepsilon$ for every $\varepsilon>0$. Control the square tail when passing from the truncated sum to the full Möbius window, then use the Mellin transform and the functional equation to connect the estimate to the zeta zeros. |

## Public materials

| Material | What it covers |
| :--- | :--- |
| [Research homepage](https://substratumlabs.ai/riemann-hypothesis-mobius-window/) | An overview of the Möbius-window approach and its three research stages. |
| [Technical report](https://substratumlabs.ai/riemann-hypothesis-mobius-window/report/technical-report.html) · [PDF](https://substratumlabs.ai/riemann-hypothesis-mobius-window/report/technical-report.pdf) | The baseline argument, the arithmetic results it uses, and the scope of verification. |
| [Changing the outer divisor in diagonal recovery](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.27/notes.html) | A uniform original-window comparison retaining the marked prime. |
| [Proof constellation v0.27](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.27/) · [Versioned event record](releases/v0.27/history.jsonl) | Replay the new diagonal recovery. |
| [Unequal grid indices and squarefree companions](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.26/notes.html) | The original carry-through for unequal indices and a squarefree recovery of a selected overlap. |
| [Proof constellation v0.26](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.26/) · [Versioned event record](releases/v0.26/history.jsonl) | Replay the new signed comparisons. |
| [Uniform diagonal recovery](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.25/notes.html) | A uniform original-window comparison with uniquely assigned companions. |
| [Proof constellation v0.25](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.25/) · [Versioned event record](releases/v0.25/history.jsonl) | Replay the uniform recovery estimate. |
| [Joint divisor tails and signed recovery](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.24/notes.html) | A joint cutoff for all divisor overlaps and a same-window cancellation of selected blocks. |
| [Proof constellation v0.24](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.24/) · [Versioned event record](releases/v0.24/history.jsonl) | Replay the joint cutoff and local signed recovery. |
| [Two short divisor progressions](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.23/notes.html) | The outer allocation obstruction and a second moving cutoff in the original square band. |
| [Proof constellation v0.23](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.23/) · [Versioned event record](releases/v0.23/history.jsonl) | Replay the two new results. |
| [Fixed products and short divisor progressions](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.22/notes.html) | Complete fixed-product sign groups and a moving cutoff on each divisor progression. |
| [Proof constellation v0.22](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.22/) · [Versioned event record](releases/v0.22/history.jsonl) | Replay exact within-product cancellation, the full-group obstruction and the progression estimate. |
| [Short divisors and the signed remainder](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.21/notes.html) | A high-order grid estimate and two oversized sign families in the actual remaining sum. |
| [Proof constellation v0.21](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.21/) · [Versioned event record](releases/v0.21/history.jsonl) | Replay the exchange of free factors, the divisor-grid estimate, and the sign obstruction. |
| [The second free factor and its endpoints](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.20/notes.html) | An averaged cutoff expansion that pays the complete second long-free-factor block. |
| [Proof constellation v0.20](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.20/) · [Versioned event record](releases/v0.20/history.jsonl) | Replay the complete-window estimate and the endpoint test. |
| [Settling the long free factor](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.19/notes.html) | The exact short-factor convolution, a vanishing moment, and the genuine lattice error. |
| [Proof constellation v0.19](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.19/) · [Versioned event record](releases/v0.19/history.jsonl) | Replay the long-free-factor estimate and its remaining signed block. |
| [Localizing the reciprocal square scale](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.18/notes.html) | Simultaneous physical and frequency cutoffs with exact same-spacing cancellation. |
| [Proof constellation v0.18](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.18/) · [Versioned event record](releases/v0.18/history.jsonl) | Replay the reciprocal-series localization and coefficient identity. |
| [The central Mellin band and the one-slot test](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.17/notes.html) | A Gaussian contour estimate and a conditional implication for the Mertens function. |
| [Proof constellation v0.17](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.17/) · [Versioned event record](releases/v0.17/history.jsonl) | Replay the fixed-height estimate and the unit-frequency test. |
| [Bounding the outer high frequencies](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.16/notes.html) | A power budget for the two Fourier tails with the genuine Möbius coefficients retained. |
| [Proof constellation v0.16](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.16/) · [Versioned event record](releases/v0.16/history.jsonl) | Replay the physical endpoint, squarefree row, and outer frequency steps. |
| [Completing the squarefree row](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.15/notes.html) | Exact sieve reversal, a finite multiplier range on the full wide-ratio sector, and a Mellin test of the frozen density model. |
| [Proof constellation v0.15](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.15/) · [Versioned event record](releases/v0.15/history.jsonl) | Replay the completed squarefree row and the limit of freezing the outer densities. |
| [Completing the screened lattice sum](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.14/notes.html) | The positive excess from completing the lattice and its cancellation by genuine smaller-prime terms. |
| [Proof constellation v0.14](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.14/) · [Versioned event record](releases/v0.14/history.jsonl) | Replay the completed lattice obstruction and the arithmetic complement. |
| [A signed estimate across rough rows](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.13/notes.html) | Three rough densities combine to give a negative block containing the earlier positive rows. |
| [Proof constellation v0.13](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.13/) · [Versioned event record](releases/v0.13/history.jsonl) | Replay the transition from row-by-row pairing to a joint estimate. |
| [A limit of pairing within rough rows](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.12/notes.html) | A complete rough block whose net contribution exceeds the target budget. |
| [Proof constellation v0.12](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.12/) · [Versioned event record](releases/v0.12/history.jsonl) | Replay the full-weight obstruction to settling these rows in isolation. |
| [Settling the rough six-prime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.11/notes.html) | Last-prime counts in each product bin, one joint debit for old partners, and the full rough six-prime estimate. |
| [Proof constellation v0.11](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.11/) · [Versioned event record](releases/v0.11/history.jsonl) | Replay the exceptional-set transfer and the complete rough six-prime settlement. |
| [Settling the rough five-prime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.10/notes.html) | Zero positive error on monotone moves, bounded curvature near stationary points, and the full rough five-prime estimate. |
| [Proof constellation v0.10](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.10/) · [Versioned event record](releases/v0.10/history.jsonl) | Replay the derivative-zero estimate and the complete rough five-prime settlement. |
| [Settling the rough four-prime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.9/notes.html) | One-sided pairing, whole-partner debits, and the bound for all rough four-prime terms in the retained sector. |
| [Proof constellation v0.9](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.9/) · [Versioned event record](releases/v0.9/history.jsonl) | Replay the directional matching and the full four-prime estimate. |
| [Settling the rough triple layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.8/notes.html) | The raised spacing cutoff and the estimate for all rough three-prime terms in the retained wide-ratio sector. |
| [Proof constellation v0.8](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.8/) · [Versioned event record](releases/v0.8/history.jsonl) | Replay the even-grid, two-sided pairing, and full rough-triple estimates. |
| [Completing the semiprime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.7/notes.html) | The exact small-prime filter and the fixed-part pairing that settles the remaining semiprimes in the retained sector. |
| [Proof constellation v0.7](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.7/) · [Versioned event record](releases/v0.7/history.jsonl) | Replay the filter and fixed-part estimate with their dependencies. |
| [Settling the rough semiprime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.6/notes.html) | The sieve bound and two partner pools settle the rough semiprime layer in the retained sector. |
| [Proof constellation v0.6](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.6/) · [Versioned event record](releases/v0.6/history.jsonl) | Replay the rough semiprime estimate and its dependencies. |
| [Nearby products settle the prime layer](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.5/notes.html) | A short-interval pairing with the actual weight error below the three-quarters budget in the retained sector. |
| [Proof constellation v0.5](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.5/) · [Versioned event record](releases/v0.5/history.jsonl) | Replay the nearby-product estimate and the steps that led to it. |
| [Exact product pairing and the surviving prime terms](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.4/notes.html) | Disjoint exact cancellations and a prime-layer obstruction within the retained signed sum. |
| [Proof constellation v0.4](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.4/) · [Versioned event record](releases/v0.4/history.jsonl) | Replay three new nodes on the grid reduction, exact pairing, and prime terms. |
| [December 2026 research update](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.3/notes.html) | Mellin inversion, the fixed-band obstruction, and a same-bin arithmetic estimate. |
| [Lean sources and verification instructions](lean/README.md) | The standalone original-window inversion and the finite checks for the same-bin estimate and exact product pairing. |
| [Proof constellation v0.3](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.3/) · [Versioned event record](releases/v0.3/history.jsonl) | Replay the expanded proof history and inspect what remains open. |
| [Proof constellation v0.2](https://substratumlabs.ai/riemann-hypothesis-mobius-window/releases/v0.2/) · [Versioned event record](releases/v0.2/history.jsonl) | A fixed snapshot of the proof dependencies, partial estimates, and obstacles recorded along the way. |

## Proof constellation

[Download the repository](https://github.com/substratum-labs/riemann-hypothesis-mobius-window/archive/refs/heads/main.zip), extract it, and open [index.html](index.html) in your browser. Select a star to see the result, its evidence, and the remaining obligation. Use **Replay** to follow the recorded steps in order.
