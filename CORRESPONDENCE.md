# How the formal calculus transfers to PV₁

## Significance

For example, take ℓ = 3. For all sufficiently large vertex counts supplied as
lengths, the proof gives a graph on which any proposed monotone circuit with
at most n³ binary gates gets 4-CLIQUE wrong. More generally choose
$k=\max(2,\ell)+1$ for each fixed $\ell\ge1$. The result is unconditional
for the encoding below. It addresses [Oliveira's Open Problem 4.4](https://arxiv.org/pdf/2504.04416#page=14).

There are two achievements here. The [standard construction](src/FeasibleLowerBounds/Constructor.lean)
finds the error in deterministic polynomial time. The [first-order result](src/FeasibleLowerBounds/JerabekProof.lean)
puts a proof of correctness for the internal construction in weak arithmetic.
[Müller and Pich, revised report, p. 54](https://eccc.weizmann.ac.il/report/2017/144/revision/1/download/#page=54)
discuss both challenges. On the positive side a bound on the number of
sets lost at each gate lets the algorithm find a missed clique. On the
negative side the algorithm precolors an output term and satisfies many
color requests at once. An integer score can only decrease or stay fixed
as colors are chosen. This produces a false acceptance on a colorable graph.
See §§4 and 5 of the manuscript.

The [lower-bound sentences](OLIVEIRA.md) remove the selector from
the statement and also cover arbitrary finite fan-in. The latter uses
$k=\ell+\max(2,\ell)+2$ after expanding to binary gates.

The result concerns monotone circuits. It settles neither P versus NP nor
independence from PV₁. The manuscript remains a proposed resolution subject
to review of the formal statement, encodings and priority.

## What the transfer theorem says

The namespace below is `FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek`. The source
judgment `Calculus.Provable` comes from `FeasibleLowerBounds.Internal.Word.Bootstrap`.
For any one-sorted program `t` of arity nine, we prove

```text
Calculus.Provable t  →  FirstOrderProof.Proves Fragment (assertion t)
FirstOrderProof.Proves Fragment (assertion t)  →  FirstOrderProof.Proves PV₁ (assertion t)
```

Here the arrows denote the successive implications `fragment_transfer` and
weakening by `fragment_subset`. The composite is `transfer`. The result
translates provability in the direction needed for the lower bounds. It does not assert
that every PV₁ proof can be expressed in the source calculus.

`assertion t` is the universal closure of the equation equating the compiled
term to $S0$. It is a Mathlib `L.Sentence`. The theorem `universal` checks its
syntactic class. The two induction schemes used as axioms are presented in
implication form and can themselves contain quantifiers.

## Which PV₁?

[Oliveira, §2.2.1](https://arxiv.org/pdf/2504.04416#page=4) explicitly cites
Jeřábek's 2006 formulation as equivalent. The transcription follows
[Jeřábek, Definitions 2.1 and 2.2](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2).
The signature and theory build without importing the refuter or its calculus.

| Source | First-order transcription | File |
| --- | --- | --- |
| §2, basic language | Zero, successor, addition, multiplication, right shift, binary length, smash and the relation ≤. Equality is logical. | [JerabekLanguage](src/FeasibleLowerBounds/JerabekLanguage.lean) |
| Def. 2.1, basic axioms | The twelve displayed axioms, universally closed. The last has two conclusions under the same nonzero guard. | [JerabekTheory](src/FeasibleLowerBounds/JerabekTheory.lean) |
| Def. 2.1, IND | `Pred.Sharp` restricts terms to the basic language. A bound $x\le |t|$ uses a term in the outer context. The induction step goes from $x$ to $Sx$. | [JerabekFormula](src/FeasibleLowerBounds/JerabekFormula.lean), [JerabekInduction](src/FeasibleLowerBounds/JerabekInduction.lean) |
| Def. 2.2, signature | `Symbol.name` names an arbitrary term in a finite context. `Symbol.recursion` takes the initial, even, odd and bound symbols. | [JerabekLanguage](src/FeasibleLowerBounds/JerabekLanguage.lean) |
| Def. 2.2, equations | Naming, unconditional output bound, guarded initial value and two guarded steps. Only the even step requires a nonzero predecessor. | [JerabekTheory](src/FeasibleLowerBounds/JerabekTheory.lean), [JerabekRules](src/FeasibleLowerBounds/JerabekRules.lean) |
| Def. 2.2, PIND | `Pred.QF` allows the extended language, with no quantifiers. The induction step goes from the binary half of $x$ to $x$. | [JerabekInduction](src/FeasibleLowerBounds/JerabekInduction.lean), [JerabekTheory](src/FeasibleLowerBounds/JerabekTheory.lean) |

Implication and falsity generate the classical connectives. Sharply bounded
existential quantification can be expressed by negating a bounded universal.
`Pred.truth` and `induction_iff` verify the variable bindings and semantics.

**A smaller list of permitted induction instances suffices.** `Fragment` uses
the same non-induction axioms. For IND it requires a formula that is both
`Sharp` and `QF`. For PIND it accepts only an equality or a weak inequality
between extended terms. Lean proves literal set inclusion in `PV₁`.
This bounds the schemes used by this argument. It establishes no strict
separation of the two theories.

## Why every model supplies the source assumptions

1. [JerabekParameters](src/FeasibleLowerBounds/JerabekParameters.lean) turns the parameters
   of a source induction predicate into a finite tuple of variables.
   Their values may be nonstandard. [JerabekBase](src/FeasibleLowerBounds/JerabekBase.lean)
   derives the elementary axioms and the required induction from sentences.
2. [JerabekCompiler](src/FeasibleLowerBounds/JerabekCompiler.lean) handles composition by
   naming the outer term. Source recursion takes the index first. The
   published recursion takes the parameter vector first. The step translation
   converts $(\vec x,y,z)$ to $(y,z,\vec x)$ and the bound translation
   converts $(\vec x,y)$ to $(y,\vec x)$.
3. [JerabekReduct](src/FeasibleLowerBounds/JerabekReduct.lean) constructs `Presentation M`
   for each model of `Fragment`. Every step equation still has its bound
   premise. There is no assumption that a failed guard has a particular
   outcome. The two atomic PIND instances supply the source rule.
4. [JerabekConsequence](src/FeasibleLowerBounds/JerabekConsequence.lean) applies source
   soundness to this interpretation. Thus each translated equation holds
   in every model of the indicated theory.

## From model validity to a finite proof

[FirstOrderProof](src/FeasibleLowerBounds/FirstOrderProof.lean) defines an inductive derivation
for an arbitrary first-order language and theory in the indicated universes.
It uses theory leaves, equality and congruence, universal instantiation,
Henkin counterexample terms, propositional tautologies and modus ponens.
`Proves` asks for a derivation of a sentence. The tautology rule ranges over
propositional valuations and cannot import first-order validity as a premise.

[FirstOrderSound](src/FeasibleLowerBounds/FirstOrderSound.lean) interprets the auxiliary terms
by choosing counterexamples when they exist. [FirstOrderComplete](src/FeasibleLowerBounds/FirstOrderComplete.lean)
constructs a model from the quotient of ground terms by equality in a
consistent valuation. The truth lemma and propositional compactness give
`FirstOrderProof.proof_iff`. The rule `Proves.support` isolates a finite set
of theory sentences by induction on the proof.

As a check against vacuity, [JerabekNat](src/FeasibleLowerBounds/JerabekNat.lean) and
[JerabekStandard](src/FeasibleLowerBounds/JerabekStandard.lean) interpret the full theory on
ordinary naturals. They use the minimum with the bound when necessary.
`Standard.run_eq` proves agreement with the source numerical interpreter
on every program. `consistent` and `zero_ne_one` rule out proofs of falsity
and of the translated zero-equals-one assertion.

## Reading the conclusion

* `explicit_proof` applies to each $q=k-1\ge2$ with the explicit size test
  $c_k s |n|^k<n^k$ and the threshold in [Estimate](src/FeasibleLowerBounds/Estimate.lean).
* `oliveira` chooses one standard threshold $N$ for the finite proof and
  the guarantee in all models. The exponent is external. The length $n$ and
  circuit may be nonstandard. `fragment_finite` gives a finite subset of
  the restricted axioms sufficient for that exponent.
* `powers_iff` and `explicit_iff` identify the two sentences on every input
  tuple. [Inputs](src/FeasibleLowerBounds/Inputs.lean) uses two length markers, the gate
  tags, two wiring strings and two pairs of source masks and entries.
  Its `supply` and `read_eq` show that every internal board can be supplied.
  [Board.error](src/FeasibleLowerBounds/Board.lean) checks simplicity and disagreement on
  the same output graph. [Graph](src/FeasibleLowerBounds/Graph.lean) defines simplicity and
  the clique predicate.

The Lean argument proves existence of a finite derivation by classical
completeness. It gives no serialized Cook proof or proof-size bound. A
human reader must still compare the transcription with the publication.
The internal development uses a row-major matrix and framed unary wire
addresses. The manuscript counts one graph bit for each unordered pair of distinct vertices.
[WideSemantics](src/FeasibleLowerBounds/WideSemantics.lean) proves the unbounded fan-in
reduction even in nonstandard models. [OliveiraBinary](src/FeasibleLowerBounds/OliveiraBinary.lean)
connects the inductive binary circuit to the internal board on every simple
graph. A byte-level conversion between the manuscript and Lean encodings
and equality of the two selectors on every input remain outside this proof.

## Reproduction

Run from the repository root.

```sh
lake build FeasibleLowerBounds.JerabekTheory
lake build FeasibleLowerBounds
lake env lean Audit.lean
lake env lean Smoke.lean
```
