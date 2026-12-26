# Replaying the proof of Erdős 470(ii)

**There are infinitely many primitive weird numbers.** A number is weird when its proper divisors sum to more than the number, yet no subset of them sums to it. A weird number is primitive when none of its proper divisors is weird.

Start with [Elementary470.lean](Elementary470.lean). Its last theorem is a second spelling of the target using Mathlib's own natural numbers, proper divisors and weirdness predicate.

~~~lean
theorem exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.Elementary.erdos_470_ii
~~~

[The short output](statement.txt) shows the definitions and assumptions Lean prints. The conclusion has **no hypotheses**. The only axioms in its dependency chain are the usual propext, Classical.choice and Quot.sound. The 181 local Lean files import Std, Mathlib and one another. They do not import the open problem or use a theorem about how primes behave in short intervals as a premise.

## Reproduction

Use Python 3.10 or newer, elan, Lean 4.33.1 and a compiled checkout of [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, give the script the path to the Mathlib checkout or to a project that has that build in its Lake dependencies.

~~~sh
python3 -u -B verify.py --mathlib-root /path/to/project --kernel
~~~

If the correct Mathlib and its dependencies are already on LEAN_PATH, omit the path argument. The script needs the matching lean and leanchecker commands. Use the pinned revision for an exact replay. Other library revisions may change theorem names or tactics.

[verify.py](verify.py) checks the import closure against the supplied sources, builds every file in a new temporary directory, prints source hashes and checks the axiom reports. The last option asks Lean's own leanchecker to reconstruct the declarations, including imported dependencies, in a fresh environment. This is a further consistency check with the same kernel implementation. All modules should build without warnings. The recorded [full replay](replay.txt) includes the toolchain version and SHA-256 digests of all 181 sources.

## Other statements in the file

* **three_prime_lower_bound** proves that, for some $c>0$ and all sufficiently large $N$, there are at least $cN^{1/3}/\log N$ primitive weird numbers up to $N$ having exactly three **distinct** prime factors. This includes high powers of 2.
* **many_per_base** proves that every sufficiently large positive integer $m$ satisfying $\sigma(m)=2m-1$ gives at least $c' m/\log m$ distinct primitive weird numbers $mpq$ with $p,q$ prime, $3m<p<4m$, $4m-2<q<5m$ and $p<q$. Their prime gaps satisfy $(q-p)^3\le m^2$. Here $c'>0$ is independent of $m$.
* **local_prime_theorem** supplies the needed local estimate for primes. Its inputs have all been discharged.
* **odd_of_odd_bases** is a separate conditional implication. Arbitrarily large odd bases with $\sigma(m)=2m-1$ would yield an odd weird number. This hypothesis is unresolved and plays no role in part (ii).

The proof gives no practical threshold for the estimates. [Bridge.lean](Bridge.lean) also verifies two individual examples directly. For a walk through the proof, see the [proof guide](../guide.md).
