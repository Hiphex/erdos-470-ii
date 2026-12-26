# Infinitely many primitive weird numbers

**[Erdős problem 470(ii)](https://www.erdosproblems.com/470) · 26 December 2026**

[Proof guide](guide.md) · [Lean theorem](lean/Elementary470.lean#L56-L64) · [Reproduce the checks](lean/README.md) · [Research draft (PDF)](elementary.pdf)

A positive integer is *weird* if its proper divisors sum to more than the number, yet no subset of them sums to the number. It is *primitive* if none of its proper divisors is weird.

**Theorem.** There are infinitely many primitive weird numbers. The proof is unconditional. It constructs even numbers of the form $2^k p q$ with $p<q$ odd primes. The existence of an odd weird number, part (i), remains open here.

The [counting theorem](lean/Elementary470.lean#L24-L29) gives a lower bound. For some constant $c>0$ and all sufficiently large $N$, at least $cN^{1/3}/\log N$ integers up to $N$ are primitive weird numbers with [exactly three distinct prime factors](lean/statement.txt#L28-L29).

## Verification status

| Check | Scope and evidence |
| --- | --- |
| Lean 4.33.1 on `main` | Both the infinitude and counting theorems passed the project's [fresh kernel replay](lean/replay.txt#L491-L494). The [axiom report](lean/statement.txt#L13-L21) lists only `propext`, `Classical.choice` and `Quot.sound`. |
| Lean 4.35.0 for Palomar | The [verification snapshot](https://github.com/Hiphex/erdos-470-ii/tree/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca) passed both [project preflight](https://github.com/Hiphex/erdos-470-ii/actions/runs/51977833744) and [Palomar’s own run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51980036941). Lean, con-ron and NanoDa accepted the infinitude proof. [Reports and reproduction steps](verification/README.md). |
| [Left to Solve](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii) | [Pull request #377552](https://github.com/lefttosolve2/open-math-agents/pull/377552) supplies a prime-pair result for an existing reduction. A decision is pending. |
| Manuscript | The [PDF](elementary.pdf) is a research draft. Its parallel argument awaits independent mathematical review. |

## How to check the argument

The [main proof](lean/Elementary470.lean) uses Mathlib's definitions directly.

~~~lean
theorem exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.Elementary.erdos_470_ii
~~~

The [guide](guide.md) starts with an example and explains how a constraint on divisor sums leads to a question about nearby primes. The [arithmetic reduction](lean/Bridge.lean#L251-L257) takes a [local prime estimate](lean/Bridge.lean#L58-L68) as a hypothesis. The [final file](lean/Elementary470.lean#L17-L22) proves that estimate and supplies it to the reduction. No assumption about the Riemann hypothesis or gaps between consecutive primes is needed.

The [181-module proof](lean/README.md) compiles independently of the problem catalogue. A [single-file version](catalogue/README.md) checks the exact type of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean#L28-L52). A [short-window extension](clusters/README.md) has its own [replay](clusters/replay.txt).

## How the draft differs

The [draft's local estimate](elementary.tex#L49-L54) counts primes on both sides of most centers for a range of widths. Lean uses a [variance bound](lean/VarianceTarget.lean#L16-L23) for a [weighted prime count](lean/Variance.lean#L25-L32) on one side, at a specific width for each scale. The [guide](guide.md) follows the Lean argument. The draft's broader estimate needs its own review.

[TeX source](elementary.tex) · [SHA-256 checksums](SHA256SUMS.txt)

## Earlier work and the contribution here

[Melfi](https://doi.org/10.1016/j.jnt.2014.07.024) studied the family $2^k p q$ and obtained infinitude assuming a bound on prime gaps.

An earlier route to part (ii) follows from two published Lean results.

1. [Amato, Hasler, Melfi and Parton](https://hexagonmath.org/pdf/2612.06524v1#page=1) proved that, given the Riemann hypothesis (RH), there is a primitive weird number with exactly $r$ distinct prime factors for every $r\ge 3$. Their [Lean theorem](https://github.com/parton69/primitive-weird-numbers-rh/blob/1cc46e6e60b5aea775291dc987021dd24e2db947/Solution.lean#L14-L24), [registered on 24 December](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000296&version=1), explicitly includes infinitude.
2. A [Lean proof of RH](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L1-L4) was already available. It proves the exact Mathlib proposition `RiemannHypothesis` that their theorem takes as input. See [Andrew Sutherland’s verification record](https://math.mit.edu/~drew/shortgrh/).

Together those results imply part (ii). This comparison uses their published statements and verification records. This project did not rebuild the two external proofs together.

The proof here avoids RH. It fixes the number of distinct prime factors at three and gives a lower bound on how many such primitive weird numbers occur up to $N$.

## Project credit

[@Hiphex](https://github.com/Hiphex) initiated and directed the investigation and maintains this repository. OpenAI Codex developed the mathematical argument, wrote the Lean formalization and research draft, and ran the project checks. No priority or prize claim is made here.
