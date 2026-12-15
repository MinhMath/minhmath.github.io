# Markoff multiplicity under the abc conjecture

Current manuscript: [Uniqueness of Markoff numbers, Hexagon v5](https://hexagonmath.org/2612.00839v5). This directory contains the earlier bound argument; a complete Lean proof of v5 is not included here.

Lean formalization of the main theorem of *A uniform bound for Markoff multiplicity under the abc conjecture* by Nhat Minh Doan.

The combined theorem is `MarkoffABC.markoff_multiplicity_under_abc` in `MarkoffABC/MainTheorem.lean`. It proves both assertions for the number of sorted positive integral Markoff triples with a prescribed maximum.

- If the rational abc inequality holds at any exponent strictly between 1 and 4/3, the multiplicity is uniformly bounded.
- If the rational abc inequality holds at exponent 1 + 10⁻⁸ with constant K, the multiplicity is at most 499 for maxima greater than (3K)²⁰⁰⁰⁰⁰. The underlying declaration `eventual_bound` also covers equality with the threshold.

## Build

Use Lean 4.24.0 and the mathlib revision pinned in `lakefile.toml`.

```sh
lake update
lake exe cache get
lake build
```

The main declarations print their dependencies. The uniform bound uses the standard Lean axioms. The numerical checks for the bound of 499 use `native_decide`, which trusts the compiler. The rational abc inequality is an explicit hypothesis of both bounds.

## Proof structure

| Step | Declarations and files |
| --- | --- |
| Markoff descent, sorted points, and the four-point inequality | `Arithmetic.lean`, `Points.lean`, `Quadruples.lean` |
| Finite averages of the four-point inequality | `Sampling.lean` |
| Exact masses for distinct selections and cuts | `Windows.lean`, `WindowCuts.lean` |
| Uniform bound | `Uniform.lean` |
| Weighted choices on 500 positions, including both endpoint reflections | `Certificate.lean`, `EndpointAverage.lean`, `ChoiceAverage.lean`, `Eventual.lean` |

For uniform boundedness, the formalization uses a short consecutive block found by telescoping the spans of disjoint blocks. It compares exact binomial counts for sampling without replacement to the with-replacement score. For 499, it uses the manuscript's weights, mirror symmetry, and endpoint choices, then checks their exact rational score and gap estimates.

The auxiliary three-representation and obstruction propositions have separate algebraic checks. The main theorem is the scope of this formalization.

## Later improvement (10 December 2026)

A subsequent Lean development verifies the eventual conditional bound of 487 at the abc exponent 1 + 10⁻⁸ and threshold (K/75)¹⁰⁴⁰⁵. See the [verification update](https://minhmath.github.io/markoff-abc-487.html). This directory still contains the original uniform boundedness and 499 development for [Hexagon v1](https://hexagonmath.org/2612.00839v1); it has not been replaced by the later private source.

