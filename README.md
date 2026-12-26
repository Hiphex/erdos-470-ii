# Infinitely many primitive weird numbers

There are infinitely many primitive weird numbers. This answers the second
question in [Erdős problem 470][problem]. A positive integer is *weird* if its
positive proper divisors sum to more than the integer itself and no subset of
those divisors sums exactly to it. A weird number is *primitive* if none of
its positive proper divisors is weird.

## Lean statement

The declaration `StatementCheck.exact_target` is the sole theorem selected by
[`comparator.json`](comparator.json). [`Challenge.lean`](Challenge.lean) gives
the statement and [`Solution.lean`](Solution.lean) connects it to the proof in
[`Weird470/Elementary470.lean`](Weird470/Elementary470.lean).

```lean
theorem StatementCheck.exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird}
```

Mathlib's `Nat.Weird` means abundant and non-pseudoperfect. Abundance is a
strict inequality between the number and the sum of its proper divisors.
Pseudoperfectness means that the number is positive and some finite subset
of its proper divisors sums to it, with each divisor counted once. Mathlib
takes the proper divisors of zero to be empty, so zero fails the strict
abundance test. The statement is definitionally the same as the pinned
Formal Conjectures statement with its primitive weirdness predicate unfolded.
The proof uses Mathlib and the local development. [Formal Conjectures][catalogue]

The theorem has no mathematical hypotheses. The permitted Lean axioms are
`propext`, `Classical.choice` and `Quot.sound`. The Challenge contains an
intentional proof placeholder for the comparison. The proof development also
gives a constant $c>0$ such that for all sufficiently large $N$, the count of
primitive weird numbers up to $N$ with exactly three distinct prime factors is
at least $cN^{1/3}/\log N$. The comparison covers the infinitude theorem. The
construction uses even numbers, and the existence of an odd weird number in
part (i) lies outside its scope.

## Reproduce the Lean checks

From this branch's root, with Elan installed, run

```sh
lake exe cache get
lake build Solution
lake env lean --stdin < verification-input.txt
lake build Challenge Solution
```

The first build checks the proof on its own. The next command prints the
theorems, definitions and axiom dependencies shown in the [local check
record](verification.txt). The final build also compiles the statement
template. Its one intentional `sorry` is confined to `Challenge.lean`.
The solution imports the proof directly and never imports the template.
The GitHub [preflight workflow](.github/workflows/palomar-preflight.yml)
runs Palomar's comparison separately.

## Proof and prior work

The proof constructs numbers $n=2^k p q$ with distinct odd primes $p<q$. It
uses the excess $\sigma(n)-2n$, where $\sigma(n)$ is the sum of all positive
divisors of $n$. A subset of the proper divisors sums to $n$ exactly when
its complement sums to the excess. A residue calculation rules out that
second sum for primes in appropriate paired intervals. The same construction
forces every proper divisor of $n$ to be deficient. The analytic part proves
a local variance bound for a smoothed count of primes. This supplies
enough usable pairs of intervals to construct infinitely many examples.
[Proof guide][guide]

Benkoski and Erdős studied weird and pseudoperfect numbers. Melfi later
studied the family $2^k p q$ and obtained infinitude from a conjectural
bound on consecutive prime gaps. The present proof uses its own subset-sum
criterion for this family and establishes the required supply of primes
inside its proof. [Benkoski and Erdős][benkoski], [Melfi][melfi]

Amato, Hasler, Melfi and Parton separately proved infinitude under the
Riemann hypothesis and showed under that hypothesis how to prescribe any
number of distinct prime factors starting at three. Their companion Lean
formalization is registered as PALOMAR-2026-12-24-000296. The result submitted
here is unconditional infinitude. [Conditional paper][amato],
[Conditional formalization][amato-lean], [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000296&version=1)

## Provenance and checks

This branch contains the substantive Lean development ported from the
original Lean 4.33.1 repository to Lean 4.35.0. The pinned original contains
a recorded fresh Lean kernel replay and its axiom report. Its research draft
develops a parallel mathematical argument with some different analytic
choices. [Original development][original], [Research draft][draft],
[Recorded replay][replay], [Axiom report][axioms]

[@Hiphex][maintainer] initiated and directed the investigation, published the
work, and maintains the project. OpenAI Codex developed the mathematical
argument, wrote the Lean formalization and parallel research draft, and
carried out the project-side checks. Codex also performed the port and prepared
the comparison. The verification record cited above is the project's own
machine-checking record.

The files in this verification snapshot are licensed under the [Apache License 2.0](LICENSE).

[problem]: https://www.erdosproblems.com/470
[catalogue]: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean#L28-L52
[guide]: https://github.com/Hiphex/erdos-470-ii/blob/d38da1eac959ef7865a84dcc9d487f1026452b6c/guide.md
[benkoski]: https://doi.org/10.1090/S0025-5718-1974-0347726-9
[melfi]: https://doi.org/10.1016/j.jnt.2014.07.024
[amato]: https://hexagonmath.org/pdf/2612.06524v1
[amato-lean]: https://github.com/parton69/primitive-weird-numbers-rh/tree/1cc46e6e60b5aea775291dc987021dd24e2db947
[original]: https://github.com/Hiphex/erdos-470-ii/tree/d38da1eac959ef7865a84dcc9d487f1026452b6c
[draft]: https://github.com/Hiphex/erdos-470-ii/blob/d38da1eac959ef7865a84dcc9d487f1026452b6c/elementary.pdf
[replay]: https://github.com/Hiphex/erdos-470-ii/blob/d38da1eac959ef7865a84dcc9d487f1026452b6c/lean/replay.txt
[axioms]: https://github.com/Hiphex/erdos-470-ii/blob/d38da1eac959ef7865a84dcc9d487f1026452b6c/lean/statement.txt
[maintainer]: https://github.com/Hiphex
