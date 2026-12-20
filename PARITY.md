# Parity and MOD q

This guide accompanies *Feasibly Constructive Circuit Lower Bounds in PV₁*. The named refuter and verifier results are in [NamedRefuter](src/FeasibleLowerBounds/NamedRefuter.lean) and [TermCertificate](src/FeasibleLowerBounds/TermCertificate.lean).

For the existential lower bound, see [Oliveira 4.3](OLIVEIRA.md). The
[output-depth theorem](src/FeasibleLowerBounds/Oliveira.lean) permits deeper unused gates.
The named executable results below use the depth test on all wires.
The parity provability question was already answered by
[Chen, Li, Oliveira and Williams, Theorem 1.7](https://arxiv.org/pdf/2602.09302#page=58).

| Draft | Lean entry point |
| --- | --- |
| Theorem 1.1, odd Hamming weight | `FeasibleLowerBounds.Internal.Restriction.Named.parity d ℓ` |
| Corollary 4.1, Hamming weight divisible by fixed q ≥ 2 | `FeasibleLowerBounds.Internal.Restriction.Named.modular d ℓ q hq` |
| §8, machine bounds for generation and independent replay | `FeasibleLowerBounds.TermTime.Certificate.verified d ℓ q invert hq` |
| Theorem 1.2 and Corollary 1.3, binary monotone clique | [`Jerabek.explicit_proof` and `Jerabek.oliveira`](src/FeasibleLowerBounds/JerabekProof.lean) in the [clique development](CORRESPONDENCE.md) |

For each fixed standard d, ℓ and q, Lean proves the existence of a standard threshold N and a polynomial clock exponent b. For every marker word z of length n ≥ N and every ordered circuit G on n inputs with at most n^ℓ internal gates and AND/OR depth at most d, the refuter returns exactly n bits on which G disagrees with the target. Take q = 2 and `invert = true` for parity. Take `invert = false` for divisibility by q. The modulus belongs to the target function. The circuit basis consists of AND, OR, NOT and constants.

The same N occurs in the machine result and the universal sentence. The derivation covers all models of the encoded theory, including nonstandard input lengths and numbers of gates. No hardness, independence or true-universal-theory hypothesis enters the result. These restricted-circuit lower bounds do not establish P versus NP independence. Historical priority and identification with external problem statements are separate questions for review.

## Reading the formal result

`Named.Result` combines the following guarantees.

* **Sentence and proof.** [`Named.claim`](src/FeasibleLowerBounds/NamedSymbol.lean) universally closes a first-order implication. Its antecedent checks the threshold, gate cap, output index and circuit. Its consequent applies a test to the six inputs and two explicitly named six-place functions, `Named.refuter` and `Named.log`. [`Named.check`](src/FeasibleLowerBounds/NamedTest.lean) takes the assignment and trace as free arguments. It checks the assignment width, every original gate equation and the designated mismatch.
* **Axiom support.** `proof` has type `FirstOrderProof.Proves PV₁ ...`. The field `finite` supplies a finite subset of the [Jeřábek fragment](CORRESPONDENCE.md) with a derivation of the same claim. The fragment uses open basic induction and atomic polynomial induction. [`Named.equivalent`](src/FeasibleLowerBounds/NamedSymbol.lean) proves equivalence with the compiled open statement in every fragment model. [`Named.readback`](src/FeasibleLowerBounds/NamedRefuter.lean) derives the guarantee for the actual symbol interpretations.
* **Machine and standard semantics.** The `binary` field is [`Bridge.Verified`](src/FeasibleLowerBounds/TermEndToEnd.lean). Its `correct` field states disagreement using the original `Parity.DAG.eval` and `DAG.target`. Its `machine` field gives a multitape machine with time and space bounded by (m+2)^b on every input of encoded length m. The same field bundle gives the default and exact length guarantees.

The arithmetic proof uses [ground completeness](src/FeasibleLowerBounds/Completeness.lean) and [first-order completeness](src/FeasibleLowerBounds/FirstOrderComplete.lean). Lean proves existence of a finite derivation in the specified calculus. It does not export a serialized proof tree or a numerical estimate of the proof size. The parameters are external standard integers. There is no single internal assertion quantifying over arbitrary depths, exponents and moduli.

## Binary interface for the named functions

Names in this section are relative to `FeasibleLowerBounds.TermTime`. The machine takes two bit lists. Its first input z supplies n by its length. The second is [`Raw.code`](src/FeasibleLowerBounds/TermBinary.lean) of five values, in order.

| Field | Encoding and meaning |
| --- | --- |
| g | Unary number of internal gates |
| T | Binary row-major matrix of incoming edges, bit i·s+j for edge j → i |
| K | Binary NOT mask. A NOT row has exactly one predecessor |
| A | Binary AND mask. An unmarked logic gate is OR |
| I | Unary output index |

There are s = n+2+g wires. Wires n and n+1 are false and true. Each gate can reference only earlier wires. The circuit depth bound covers all wires, including unused gates. The check ignores flags and matrix entries irrelevant to the corresponding gate kind. The three binary fields allow implicit high zeroes. Products use Cslib's `encProd` framing.

* [`Bridge.pack`](src/FeasibleLowerBounds/TermMatrix.lean) encodes an ordinary DAG. [`Bridge.packed_size`](src/FeasibleLowerBounds/TermSize.lean) bounds the complete framed input by 2s²+7s+5 bits. [`Bridge.valid_iff`](src/FeasibleLowerBounds/TermValidity.lean) proves that, on an ordered DAG, validation is equivalent to the threshold, gate bound and original inductive depth test. The hypothesis that the DAG is ordered matters because packing a malformed abstract DAG could discard out-of-range edges.
* [`Raw.guarded`](src/FeasibleLowerBounds/TermGuard.lean) checks canonical framing by re-encoding, bounds the matrix and mask lengths, and tests the arithmetic and circuit premises. On failure it returns n zero bits. On success it pads the result of the arithmetic term to exactly n bits, least significant bit first. [`Bridge.agrees`](src/FeasibleLowerBounds/TermEvaluation.lean) identifies the output bit of any satisfying trace with the DAG evaluator. [`Bridge.target`](src/FeasibleLowerBounds/TermTarget.lean) identifies the internal divisibility test with the finite Hamming-weight definition.
* [`TermTime.string`](src/FeasibleLowerBounds/TermTime.lean) proves polynomial-time computability of every fixed source string term in a polynomial-time environment. The proof covers bounded search, comprehension and [truncated recursion](src/FeasibleLowerBounds/TermRecursion.lean). [`Agreement.string`](src/FeasibleLowerBounds/TermAgreement.lean) identifies evaluation on ordinary naturals with evaluation on the compiler's tagged indices. [`Agreement.symbol` and `Agreement.accepted`](src/FeasibleLowerBounds/TermSymbol.lean) connect the one-sorted function symbols to the binary implementation, including exact equality of the assignment value.
* [`Certificate.report` and `Certificate.replay`](src/FeasibleLowerBounds/TermCertificate.lean) produce and check an n-bit list and a binary gate trace. Replay checks the list length, all gate equations and the mismatch without generating a restriction. `replay_sound` applies to any submitted pair for a packed ordered DAG, even below the threshold. `verified` gives polynomial time and space for both operations, including decoding, and acceptance of the generated report on valid inputs. A report on a rejected input contains the zero assignment and zero trace. Replay is an independent witness check, so a default pair might still pass if it happens to witness disagreement.

The machine-existence theorems have the polynomial form (m+2)^b with existential exponents for the fixed programs. The thresholds and exponents have no evaluated numerical values here. The definitions use noncomputable Lean constructions and Cslib's machine semantics. A separate executable implementation follows.

## Executable reference implementation

All names in this section are relative to `FeasibleLowerBounds.Parity`. Given a list of bits `z`, put `n = z.length`. Let `c = Binary.Codec.circuit.put G` for an ordered DAG with at most `n^ℓ` gates and AND/OR depth at most `d`. For every fixed `d, ℓ` and modulus `q ≥ 2`, Lean proves there is a standard threshold independent of the circuit. Above it the following functions return a pair of bit lists.

| Call | Target bit |
| --- | --- |
| `Binary.acRefuter d ℓ 2 true z c` | Odd Hamming weight |
| `Binary.acRefuter d ℓ q false z c` | Hamming weight divisible by q |

The first list has length n. The original circuit disagrees with the target on that assignment. The second list encodes the trace and the same assignment. The trace passes `Binary.check` on the normalized circuit. `Binary.sound` proves disagreement for **any** accepted binary certificate, without an asymptotic assumption. `DAG.eval_normal` transfers that conclusion to the original ordered circuit. This is a certificate of a concrete counterexample, distinct from a formal arithmetic derivation.

### Representation choices

* Wires below n are inputs. Wires n and n+1 are false and true. Gate j has index n+2+j. The order test rejects forward references and invalid outputs, even in unused gates. AND and OR accept arbitrary finite input sets, including the empty set.
* [`DAG.Depth`](src/FeasibleLowerBounds/ParityNormalize.lean) counts AND and OR. Cancel adjacent NOTs by redirecting a gate's computation to the earlier operation. A copied source uses a unary OR. Normalization preserves the number of gates and the value at each wire. The normalized depth including NOTs is at most D = 2d+1. The lower-level [`DAG.parity_correct` and `DAG.mod_correct`](src/FeasibleLowerBounds/ParityRefuter.lean) take a bound on total depth directly.
* Internally a signed literal has index 2i+b. Finite sets use canonical sorted enumeration for serialization. [The codec](src/FeasibleLowerBounds/ParityBinary.lean) uses unary addresses and length prefixes. Re-encoding rejects noncanonical sets, and decoding checks that the entire input was consumed. Invalid binary inputs return n zero bits and no trace. The numeric threshold is existential. On small valid inputs the generator can return an uncertified answer.
* The program computes gates at successive depth bounds. It builds local truth tables on demand and proves stabilization for the shared DAG. The final standard construction needs only two completions even for MOD q. If the base weight is divisible by q, add one. Otherwise add q minus the residue. The internal proof uses the draft's q probes.

## Standard proof map

| Draft | Lean statements and result |
| --- | --- |
| §3.1 | [`Selection.avoid`](src/FeasibleLowerBounds/ExactScores.lean) uses a product of remaining weight sums and selects a child below its budget. [`CliqueColoring`](src/FeasibleLowerBounds/Coloring.lean) supplies the product identity and simultaneous choices for disjoint alternatives. |
| §3.2 | [`Signed.greedy_spec`](src/FeasibleLowerBounds/SignedLink.lean) counts both signs per variable. [`Signed.checked`](src/FeasibleLowerBounds/SignedCompression.lean) proves soundness of replay, including proper cores, disjoint projected petals, terminal link bounds and exactness on hits. Singleton cores remain in the family. |
| §3.3 | [`Blocks.average`](src/FeasibleLowerBounds/SparseScore.lean) proves score conservation. [`Blocks.select`](src/FeasibleLowerBounds/SparseBlocks.lean) proves one retained position per block, no tail positions, and intersection size below t for every support. |
| §§4.2–4.3 | [`Signed.freeze`](src/FeasibleLowerBounds/PetalRequests.lean) finds a fully true removed petal outside the retained set at each step. [`table_iff`](src/FeasibleLowerBounds/ParityDNF.lean), [`DAG.raw_spec`](src/FeasibleLowerBounds/ParityCircuit.lean) and [`DAG.advance`](src/FeasibleLowerBounds/ParityLayer.lean) give exact evaluation on all completions, including skip connections. |
| §§4.1, 4.4 | [`DAG.eventually_space`](src/FeasibleLowerBounds/ParityBounds.lean) supplies a single threshold for every layer. [`DAG.layers` and `DAG.pair`](src/FeasibleLowerBounds/ParityFinish.lean) prove the support invariant and the final disagreement. |
| §§6.4, 8.1 | [`Budget.all_layers`](src/FeasibleLowerBounds/ParityCosts.lean) bounds the generated scan domains and scores. [`Binary.Size.trace_le` and `polynomial`](src/FeasibleLowerBounds/ParityLengths.lean) bound the serialized length of every accepted trace under the gate cap. [`Binary.certified`](src/FeasibleLowerBounds/ParityCertified.lean) combines the binary guarantees for total depth. |

[Frame validation](src/FeasibleLowerBounds/ParityFrame.lean) reads the retained set, preset bits and gate logs. It recomputes the raw families and checks the replacements, a frozen petal for every replacement, and the remaining support sizes. It runs neither the greedy compressor nor the two assignment selectors. [Trace replay](src/FeasibleLowerBounds/ParityTrace.lean) reconstructs the state from the initial input and rejects missing or extra layers.

The work measure counts subset-key visits, block-word evaluations and the allotted literal positions in candidate petal scores. It omits costs such as sorting, table addressing, recursive recomputation, decoding and arithmetic on the underlying representation. A proof of polynomial encoded length alone cannot establish the time bound of `acRefuter`.

## First-order results and their hypotheses

Names here are relative to `FeasibleLowerBounds.Internal.Restriction`. [`ParityDerivation`](src/FeasibleLowerBounds/ParityDerivation.lean) turns an open formula over an all-string input context into a universal sentence. `readback` interprets it in any model of the existing fragment. `lift_proof` uses the existing ground calculus and classical first-order completeness. The target is `FirstOrderProof.Proves Word.Bootstrap.Jerabek.PV₁`. These are existence proofs of finite derivations. No external proof-checker file is emitted.

| Statement | Proved scope |
| --- | --- |
| `derivations` | For fixed d, ℓ and spare-coordinate count, one standard threshold proves the [space inequalities](src/FeasibleLowerBounds/ParitySpace.lean) in all layers. The two input markers supply n and the gate count. [Iterated roots](src/FeasibleLowerBounds/ParityRoot.lean) and [polynomial bounds in the bit length](src/FeasibleLowerBounds/ParityPolynomial.lean) are proved internally. |
| [`Weighted.Data.proof`](src/FeasibleLowerBounds/WeightedScan.lean) | Given the represented caps and strict weighted-sum inequality, bounded minimization selects a valid child below the specified score. [`Weighted.Plan.derive`](src/FeasibleLowerBounds/WeightedLoop.lean) verifies iteration given initialization, score, update-width, invariant and terminal proofs. |
| [`Script.derive`](src/FeasibleLowerBounds/LocalCompilation.lean) | A version of Proposition 7.1 for a fixed finite tree of record terms, branch tests, weighted scans and extraction. Each application must discharge its verification obligations in every VPV model. |
| [`SignedPetals.Problem.proof`](src/FeasibleLowerBounds/SignedPetalProof.lean) | Given a proper core, row-width bound, larger-link cap B and link count above B·2·r·P, return exactly P rows with variable-disjoint petals. The [factor two](src/FeasibleLowerBounds/SignedIncidence.lean) accounts for the two signs. The [loop](src/FeasibleLowerBounds/SignedSelection.lean) allows nonstandard P. |
| [`SignedReduce.table_proof`](src/FeasibleLowerBounds/SignedTableProof.lean) | For each fixed width r ≥ 1, take an explicit row-major table of N distinct rows of width at most r, w columns, and demand P ≥ 2. The input bit length is at most Nw. [Search](src/FeasibleLowerBounds/SignedReduction.lean) supplies the violating key and [bounded iteration](src/FeasibleLowerBounds/SignedIteration.lean) ends with all link bounds and at most (r+1)(2rP)^r rows. |
| [`SignedReduce.Value.table_proof`](src/FeasibleLowerBounds/SignedExact.lean) | Under the table hypotheses and `allHits`, the final DNF agrees with the input DNF on a supplied literal mask. The formula checks an actual selected row with every off-core literal true at each active replacement. The mask is fixed before induction. The joint restriction below supplies the mask for the circuit application. |
| [`Flip.Task.proof`](src/FeasibleLowerBounds/ParityExtraction.lean) | Given enough active positions and agreement of a supplied open circuit test on the q [probes](src/FeasibleLowerBounds/ParityProbes.lean), the selector returns a disagreement. [`Flip.change`](src/FeasibleLowerBounds/ResidueFlip.lean) proves the modular arithmetic. The length marker supplies the padded width. |

The width parameter is named `q` inside `SignedReduce`. It is unrelated to the modulus of `Flip`. For a restriction schedule of depth D and size exponent ℓ use r = t−1, t = 2^D(K+2), K = 2 max(1,ℓ)+5 and P = 2^r (K+1)|n| + r+1.

## How the first-order construction closes the layer invariant

The following statements are relative to `FeasibleLowerBounds.Internal.Restriction`.

1. **Sparse choice.** [`Sparse.proof`](src/FeasibleLowerBounds/BlockProof.lean) selects one of the b positions in each of b consecutive blocks ranked within the active mask. It selects nothing in the tail. With H supports of size at most B, the initial budget is H·B^t < b^t. The [power potential](src/FeasibleLowerBounds/BlockPotential.lean) for a support with h hits and m remaining active positions in that support is b^j m^(t−j), where j = min(h,t). Once the support gets t hits its contribution is b^t. If a positions in the current block belong to the support and k remain afterwards, the sum of the b child contributions is at most b times the parent contribution. For h < t, write r = t−h. After dividing out the common factors the bound follows from k^r + a·k^(r−1) ≤ (k+a)^r. Lean proves it with products and inequalities. Bounded minimization and [the loop invariant](src/FeasibleLowerBounds/BlockLoop.lean) keep the total strictly below b^t. This replaces the draft's separated-tuple enumeration in the internal proof.
2. **Signed requests.** [`PolarScan.proof`](src/FeasibleLowerBounds/SignedChoiceProof.lean) handles signs varying with position. [Projection](src/FeasibleLowerBounds/SignedProjection.lean) maps each literal 2i+sign to variable i. [The loss bound](src/FeasibleLowerBounds/SignedLoss.lean) charges dirty petals to distinct retained variables within a single request. [`Bundle.proof`](src/FeasibleLowerBounds/SignedBundleProof.lean) applies a common assignment to all histories and gives the required hits on every completion. Different requests may overlap.
3. **One restriction for all gates.** [`Joint.proof`](src/FeasibleLowerBounds/SignedLayerProof.lean) includes the final supports and the petal unions in one sparse instance. It proves the reduced tables have small support and agree with the original tables on completions. [`Schedule.uniform_ready`](src/FeasibleLowerBounds/SignedSchedule.lean) supplies one standard threshold for all rounds. [`Schedule.parity` and `Schedule.modular`](src/FeasibleLowerBounds/SignedThreshold.lean) specialize to a designated signed DNF.
4. **Shared circuit.** [Enumeration](src/FeasibleLowerBounds/SignedEnumeration.lean) and [child expansion](src/FeasibleLowerBounds/SignedChildren.lean) construct the raw signed rows. [`Patch.compose`](src/FeasibleLowerBounds/SignedFrame.lean) and [`Frame.step`](src/FeasibleLowerBounds/SignedAdvance.lean) propagate agreement for an arbitrary completion. [`Network.probes`](src/FeasibleLowerBounds/SignedLayers.lean) uses the final spare coordinates. [`Network.parity` and `Network.modular`](src/FeasibleLowerBounds/SignedNetworkProof.lean) treat fixed-round networks.
5. **Arbitrary NOT chains.** [The chain scan](src/FeasibleLowerBounds/NegationScan.lean) records an endpoint and polarity. [`Ordered.settle`](src/FeasibleLowerBounds/OrderedDepth.lean) proves stabilization with 2d+1 rounds for d AND/OR levels. The argument allows nonstandard lengths of NOT chains. [`Ordered.faithful`](src/FeasibleLowerBounds/OrderedTrace.lean) proves the original equations and [`Ordered.unique`](src/FeasibleLowerBounds/OrderedUnique.lean) proves uniqueness on all in-range wires. [`Ordered.certify`](src/FeasibleLowerBounds/OrderedRefuter.lean) absorbs the two constants and n input wires into a polynomial upper bound on the total wire count. The public premise continues to bound the g internal gates by n^ℓ.
6. **Named outputs.** [`Ordered.parity` and `Ordered.modular`](src/FeasibleLowerBounds/OrderedRefuter.lean) give universal first-order derivations for the compiled test. [`Named.expanded`](src/FeasibleLowerBounds/NamedTest.lean) splits off the conclusion as a verifier on two supplied words. [`Named.result`](src/FeasibleLowerBounds/NamedRefuter.lean) supplies the named version together with its machine guarantee.

## Verification boundaries

The executable reference program and the machine-certified construction have different encodings and histories. Both prove disagreement with the same abstract DAG semantics. Their assignments need not coincide. The reference implementation's replay checks compression logs, while the machine-certified replay checks only the resulting gate trace and assignment. The polynomial machine bound applies to the latter generator and verifier. No full operation count for the executable list implementation is claimed. The results supply a proof for the stated circuit representation and a variant of the draft's construction. They do not certify every line of the draft, classify priority or produce an external proof-checker file.

## Reproduction

Run from the repository root with the pinned project dependencies.

```sh
lake build
lake env lean Smoke.lean
lake env lean ParitySmoke.lean
lake env lean OliveiraSmoke.lean
lake env lean Audit.lean
```

[ParitySmoke](ParitySmoke.lean) checks all 512 families of consistent terms over two variables, nontrivial compressions, corrupt logs, a failed frozen petal, a reversed shared-gate trace, a NOT chain, constants, and malformed circuits and bit streams. The asymptotic claims come from the theorems. The tests do not require their very large thresholds.

[Audit](Audit.lean) checks 913 distinct declarations. The audited results use only `propext`, `Classical.choice` and `Quot.sound` among Lean axioms. These are kernel dependencies. The object theory for the named claims is the one specified in [JerabekTheory](src/FeasibleLowerBounds/JerabekTheory.lean).
