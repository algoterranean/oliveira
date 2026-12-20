# Feasibly Constructive Circuit Lower Bounds in PV₁

**Parity and Monotone Clique via Deterministic Compression**

[Read the paper](paper/feasible-circuit-lower-bounds.pdf) · [LaTeX source](paper/feasible-circuit-lower-bounds.tex) · [Lean theorem statements](src/FeasibleLowerBounds/Oliveira.lean)

This repository contains the manuscript and its standalone Lean 4 formalization. The Lean sources are in [`src/FeasibleLowerBounds`](src/FeasibleLowerBounds), under the module namespace `FeasibleLowerBounds`. The project builds from this directory.

## Results

The three summary theorems in [`FeasibleLowerBounds.Internal.Oliveira`](src/FeasibleLowerBounds/Oliveira.lean) pair finite derivability in the encoded PV₁ theory with a lower bound in every model of the fragment and a corresponding theorem about ordinary circuits. The same threshold applies to all three conclusions of each theorem.

| Question | Lean theorem | Lower bound for sufficiently large n |
| --- | --- | --- |
| Oliveira 4.3 | `theorem43` | For fixed d and ℓ, parity needs more than n^ℓ internal gates at AND/OR output depth at most d. |
| Oliveira 4.4 | `theorem44` | For arbitrary finite fan-in, monotone k-clique needs more than n^ℓ gates for k = ℓ + max(2, ℓ) + 2. |
| Oliveira 4.4, binary | `theorem44_binary` | For binary monotone gates, k = max(2, ℓ) + 1 suffices. |

See the [statement guide](OLIVEIRA.md) for conventions and prior work, the [parity guide](PARITY.md) for refuters and fixed-modulus targets, and the [theory correspondence](CORRESPONDENCE.md) for the exact axiom schemes and transfer. Section 7 of the paper maps its results to the verified declarations.

## Reproduce the Lean checks

Install [Elan](https://github.com/leanprover/elan) and Git. The toolchain and dependency versions are pinned in `lean-toolchain` and `lake-manifest.json`. The first build needs network access to fetch dependencies. From the repository root run

```sh
lake build FeasibleLowerBounds
lake env lean Audit.lean
lake env lean ParitySmoke.lean
lake env lean Smoke.lean
lake env lean OliveiraSmoke.lean
```

[Audit.lean](Audit.lean) reports the dependencies of 913 declarations and rejects unexpected Lean axioms in the three summary theorems. The smoke tests exercise small cases and malformed inputs. The lower bounds follow from the formal proofs.

## Build the paper

With XeLaTeX and latexmk installed, run

```sh
latexmk -xelatex -halt-on-error -outdir=build paper/feasible-circuit-lower-bounds.tex
```

The PDF's code links point to the `main` branch of this repository. The proof of finite derivability uses classical completeness. No serialized proof tree or bound on its length is claimed.
