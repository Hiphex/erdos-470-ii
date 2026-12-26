# Infinitely many primitive weird numbers

**Erdős problem 470(ii), 26 December 2026**

[Read the paper (PDF)](elementary.pdf) · [Walk through the argument](guide.md) · [Check the Lean proof](lean/README.md) · [See the theorem and axioms](lean/statement.txt)

A positive integer is *weird* if its proper divisors add up to more than the integer, yet no subset of distinct proper divisors adds up to it. It is *primitive* if none of its proper divisors is weird.

**Theorem.** There are infinitely many primitive weird numbers. More precisely, for some constant $c>0$ and all sufficiently large $N$, at least $cN^{1/3}/\log N$ of the integers up to $N$ are primitive weird numbers with exactly three distinct prime factors.

The proof constructs numbers of the form $2^k p q$ with $p<q$ odd primes. The [guide](guide.md) starts with an explicit example and explains how an obstruction to a subset sum leads to a question about primes in pairs of short intervals. The full argument proves the required estimate for primes. It does not assume the Riemann hypothesis or any prime-gap conjecture.

## What has been checked

The [main file](lean/Elementary470.lean) proves the following statement using Mathlib's predicates.

~~~lean
theorem exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.Elementary.erdos_470_ii
~~~

The [modular development](lean/README.md) has 181 Lean files. It compiles without importing the open problem. The [recorded run](lean/replay.txt) includes a fresh replay through Lean's kernel. The [axiom report](lean/statement.txt) lists only the standard propext, Classical.choice and Quot.sound for the theorem. See the [verification instructions](lean/README.md) for the pinned Lean and Mathlib versions.

The [single-file version](catalogue/README.md) also checks the exact type of the [Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean#L28-L52). The [short-window refinement](clusters/README.md) has a separate formal proof and replay.

The [paper](elementary.pdf) is a parallel research draft. Some analytic choices differ from the formal proof. The Lean checks apply to the formal statements. They leave the exposition and the parallel argument open to review. The repository includes the [TeX source](elementary.tex) and [SHA-256 checksums](SHA256SUMS.txt).

## Scope and context

This is the infinitude question in [Erdős problem 470](https://www.erdosproblems.com/470), also listed by [Left to Solve](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii). All the examples constructed by using powers of two are even. The existence of an odd weird number in part (i) remains unresolved here.

The construction builds on the family studied by [Melfi](https://doi.org/10.1016/j.jnt.2014.07.024). See also [Amato, Hasler, Melfi and Parton](https://hexagonmath.org/pdf/2612.06524v1#page=1) for work under the Riemann hypothesis on prescribing the number of prime factors. The theorem here concerns infinitude and a lower count for three distinct prime factors.

## Project credit

Published by [@Hiphex](https://github.com/Hiphex), who initiated and directed the investigation. OpenAI Codex developed the mathematical argument, wrote the Lean formalization and paper, and ran the checks. This is an AI-generated research contribution. Independent verification and mathematical review are welcome. No priority or prize claim is made here.
