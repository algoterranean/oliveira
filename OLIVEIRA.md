# Oliveira 4.3 and 4.4 in Lean

Start with [Oliveira.lean](src/FeasibleLowerBounds/Oliveira.lean). Names below are relative
to `FeasibleLowerBounds.Internal.Oliveira`. Each row gives one theorem, with the same
threshold N in all three of its conclusions.

| [Oliveira, p. 14](https://arxiv.org/pdf/2504.04416#page=14) | Lean | Consequence for a correct circuit when n ≥ N |
| --- | --- | --- |
| 4.3, parity | [`theorem43 d ℓ`](src/FeasibleLowerBounds/Oliveira.lean#L18) | An ordered AND/OR/NOT circuit of output depth at most d computing odd Hamming weight has more than n^ℓ internal gates. |
| 4.4, finite fan-in | [`theorem44 ℓ`](src/FeasibleLowerBounds/Oliveira.lean#L34) | A monotone circuit computing k-clique has more than n^ℓ gates for k = ℓ + max(2, ℓ) + 2. |
| 4.4, binary | [`theorem44_binary ℓ`](src/FeasibleLowerBounds/Oliveira.lean#L48) | For fan-in two the same conclusion holds for k = max(2, ℓ) + 1. |

For example, ℓ = 3 gives a cubic bound for 8-clique with unrestricted fan-in
and for 4-clique with binary gates. The larger parameter pays for a
polynomial expansion. There is no claim of optimality.

The 4.3 provability result has a prior proof. [Chen, Li, Oliveira and
Williams, Theorem 1.7](https://arxiv.org/pdf/2602.09302#page=58) establish
the worst-case parity result for lengths using a deterministic switching
argument. The Lean development uses the [restriction and compression
construction](PARITY.md). It does not import that theorem. This guide
makes no priority claim for either problem.

## What the proof objects certify

1. **Derivability.** [`Bound φ`](src/FeasibleLowerBounds/OliveiraSentence.lean) contains
   `FirstOrderProof.Proves PV₁ φ` and existence of a finite subset of
   `Fragment` from which φ is derivable. The theory is the [first-order
   transcription](src/FeasibleLowerBounds/JerabekTheory.lean) of [Jeřábek, Definitions 2.1
   and 2.2](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2).
   The smaller fragment uses open basic induction and atomic polynomial
   induction. See the [correspondence guide](CORRESPONDENCE.md).
2. **Meaning in models.** The sentences have the form
   `∀ circuit words, premise → ∃ x, error`. The single existential word
   is an assignment or graph. Neither the search procedure nor a purported
   trace is a free input. [`lower_iff`](src/FeasibleLowerBounds/OliveiraSentence.lean) checks
   the quantifier scopes and both directions of translation. The three
   [size equivalences](src/FeasibleLowerBounds/OliveiraBounds.lean) identify satisfaction
   with strict gate-count inequalities for every correct circuit in the
   model. `Bound.models` uses soundness on the finite support.
3. **Ordinary circuits.** [`Ordinary.meaning`](src/FeasibleLowerBounds/OliveiraSound.lean)
   applies soundness to the natural-number interpretation and recovers
   the test on lengths and bits. The ordinary inequalities follow from
   those very derivations. There is no hypothesis that a hypothetical
   counterexample circuit is produced by a feasible machine.

The constants d, ℓ, k and N are external natural numbers. Each choice
gives a separate finite theorem. Inputs, gate counts and tables may be
nonstandard. The number n is supplied as the length of a word, the
usual Log convention. In 4.3 n counts variables. In 4.4 it counts
vertices. All claims concern sufficiently large lengths.

## 4.3 with depth measured at the output

The six words encode width, gate count, a predecessor matrix, NOT and
AND flags, and the output index. Sources comprise n input bits and the
two constants. Gates refer to earlier wires. NOT has one predecessor.
Each AND or OR contributes one to depth. NOT contributes zero, including
when several NOTs occur consecutively. All internal gates count toward
size. If the assignment word has fewer than n significant bits, padding
restores all n positions.

* [`Cone.total`](src/FeasibleLowerBounds/OliveiraScan.lean) computes a trace of **every**
  original gate by a topological scan. Its update reads only earlier
  positions. The scan needs no depth hypothesis. [`Ordered.unique`](src/FeasibleLowerBounds/OrderedUnique.lean)
  gives uniqueness at all valid wires.
* [`Cone.agrees`](src/FeasibleLowerBounds/OliveiraCone.lean) compares that trace with
  the signed network after 2d+1 rounds. At a logic gate of depth at most d,
  the children have a smaller depth budget. A NOT gate preserves the
  budget and points backwards. The proof masks both traces to wires
  of depth at most d, then uses open induction on agreement of prefixes.
  No condition on the depth of unused gates enters the comparison.
* [`Cone.sentence`](src/FeasibleLowerBounds/OliveiraOutput.lean) uses the sequential scan.
  `Cone.Computes` is independently defined by existence of a correct trace
  of the original gates on every assignment. `computes_iff` proves their
  agreement. [`Cone.proof`](src/FeasibleLowerBounds/Oliveira43.lean) transfers the
  restriction argument to this test for either polarity of every fixed
  modulus a ≥ 2. Odd parity uses a = 2 and complementation.
* [`Ordinary.valid_iff` and `outputVerified`](src/FeasibleLowerBounds/OliveiraVerified.lean)
  check the packed premise against the inductive depth judgment on
  ordinary DAGs and produce an n-bit list with an incorrect output.
  [`problem43`](src/FeasibleLowerBounds/OliveiraParity.lean) is the all-wire variant.
  The [machine and replay results](PARITY.md) use that stronger input
  test. Their time bounds have not been extended here to the relaxed
  validation rule.

## 4.4 with shared gates and arbitrary finite fan-in

A graph is represented by a symmetric n-by-n bit matrix with zero
diagonal. The error test requires both simplicity and disagreement on
**the same graph**. [`Ordinary.encode` and `clique`](src/FeasibleLowerBounds/OliveiraGraph.lean)
relate this test to arbitrary simple graphs on the first n vertices and
k-element vertex sets. Both orientations of an edge read the same value.

The [binary sentence](src/FeasibleLowerBounds/OliveiraClique.lean) handles boards with
two ports per gate and a separate output port. The original inductive
circuit indexes the newest gate by zero. [Renumbering](src/FeasibleLowerBounds/OliveiraNumbering.lean)
reverses indices within each prefix. [Port evaluation](src/FeasibleLowerBounds/OliveiraBoard.lean)
and [`Chrono.output`](src/FeasibleLowerBounds/OliveiraBinary.lean) preserve the result on
every simple graph, including outputs wired directly to a source.

For arbitrary fan-in the [seven words](src/FeasibleLowerBounds/WideClaim.lean) give n,
the charged gate count g, last slot b, gate flags, references, source
enable bits and source vertex sets. Rows 0 through g−1 are gates.
A separate output row g can even perform an extra AND or OR. Each row
uses slots 0 through b. Each slot reads the first indicated earlier
gate or falls back to its local source, a constant or edge.

* [`Wide.Circuit.gate`](src/FeasibleLowerBounds/WideLayout.lean) is a direct universal or
  existential test over slots. [`Wide.evaluated`, `unique` and `correct`](src/FeasibleLowerBounds/WideSemantics.lean)
  prove that a trace exists, is unique on valid rows and yields the same
  answer as binary expansion. The [row induction](src/FeasibleLowerBounds/WideFold.lean)
  works for nonstandard fan-in. Earlier gate values are shared.
* [`Wide.size_bound`](src/FeasibleLowerBounds/WideSize.lean) charges exactly (g+1)(b+1)
  binary gates. For g ≤ n^ℓ, b ≤ n²+g+2 and n ≥ 10 this is at most
  n^(ℓ+max(2,ℓ)+1). Applying the binary theorem at that exponent gives
  k = ℓ+max(2,ℓ)+2. [`wide_iff`](src/FeasibleLowerBounds/OliveiraWide.lean) proves the
  resulting sentence equivalent to failure of a correct circuit under
  the original direct gate semantics.
* The slot bound accommodates **every** ordinary finite set of input
  wires. [`Ordinary.inject`](src/FeasibleLowerBounds/OliveiraSlots.lean) assigns distinct
  indices to constants, edge pins and gate references. Unused slots
  receive the neutral constant, including for empty AND and OR.
  [Packing](src/FeasibleLowerBounds/OliveiraPacking.lean) sends an arbitrary output pin
  to a singleton OR. [`DAG.accepts_iff`](src/FeasibleLowerBounds/OliveiraDAG.lean)
  preserves the answers of the ordinary DAG, whose evaluation uses
  finite sets directly.

## Verification and scope

From the repository root run

```sh
lake build
lake env lean Audit.lean
lake env lean OliveiraSmoke.lean
lake env lean ParitySmoke.lean
lake env lean Smoke.lean
```

[OliveiraSmoke](OliveiraSmoke.lean) distinguishes an output of depth one
from a deeper unused gate and checks the size cutoff, both empty gates
and a direct edge output with no gates. [Audit](Audit.lean) reports
913 declarations and fails if any of the three summary theorems depends
on a Lean axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The proof uses classical completeness to establish existence of finite
first-order derivations. It supplies neither serialized proof trees nor
a bound on their length. The transcription and correspondence to the
published conventions remain matters for external review. No hardness
assumption is used. These are restricted circuit lower bounds and do
not decide P versus NP or its independence from PV₁.
