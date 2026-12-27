# Moments of modular fractions and the Brun–Titchmarsh inequality for almost all moduli

[Zenodo v1](https://doi.org/10.5281/zenodo.25584766) · [Hexagon](https://hexagonmath.org/2612.06898v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/axes-sources.zip)

PDF SHA-256 · `7a867ae10faac00f3c518fa91c85f0799c444a3d8fa753f62b90ebfff9edbcc9`

## Lean formalization

The formalization targets the hybrid even moments with a real frequency, the bilinear progression remainder, and the two uniform sieve bounds.

All nine numbered results are proved in Lean 4.37.1. The proof of the two sieve bounds uses the Rosser sieve and exact separation of its remainder. The [statement map](docs/statements.md) lists all 36 targets for a single Palomar comparison. It links each claim to its proof.

[Statements](AxesChallenge.lean) · [Proofs](AxesSolution.lean) · [Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
bash scripts/check.sh
```

The comparison file imports only Mathlib. All 36 proof placeholders in it are
listed in [comparator.json](comparator.json). The solution file independently
defines the objects and proves all 36 statements without importing the
comparison file. The script checks the statement texts, compares the
elaborated declarations in both views of the modules, traces dependencies
and audits the axioms of the targets and three intermediate results.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
An independent check of the exported proofs is available with `lake comparator`
on a supported Linux system.

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies the standard additive phase and a bound for the divisor count in positive powers of the argument. These proofs are independent of the zero results in that repository.

The §10 port of [Jason Davies’s formalization of Iwaniec’s 1971 work](https://github.com/jasondavies/iwaniec-linear-sieve/tree/84dfeff69393f31bbdcd126531f0ad8976069dad) uses the ordinary strong prime number theorem from [EHWindows](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/tree/4efb3b705af54850a096b06076dcd656c5898155/LeanLab/PNTPort/StrongPNT) and the proof of Mertens’ product formula from the Elliott repository. The 1971 source supplies the Rosser sieve and its main term. The bilinear treatment of the remainders is developed separately here.
