# Moments of modular fractions and the Brun–Titchmarsh inequality for almost all moduli

[Zenodo v1](https://doi.org/10.5281/zenodo.25584766) · [Hexagon](https://hexagonmath.org/2612.06898v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/axes-sources.zip)

PDF SHA-256 · `7a867ae10faac00f3c518fa91c85f0799c444a3d8fa753f62b90ebfff9edbcc9`

## Lean formalization in progress

The formalization targets the hybrid even moments with a real frequency, the bilinear progression remainder, and the two uniform sieve bounds.

Propositions 4.1 and 6.1 and Lemmas 5.1, 5.2 and 7.1 are proved, including the full induction on the moment order. The four theorems on the two maxima, bilinear progressions and prime counts remain open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies the standard additive phase and a bound for the divisor count in positive powers of the argument. These proofs are independent of the zero results in that repository.
