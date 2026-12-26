# Left to Solve and the original Formal Conjectures target

[The single proof file](proofs/Erdos470.erdos_470.parts.ii.lean) uses the [catalogue problem](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii) exactly as stated. It includes all local lemmas in dependency order, imports the original [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean#L28-L52) and ends with

~~~lean
theorem OMA.solution : type_of% @Erdos470.erdos_470.parts.ii :=
  Erdos470.Elementary.erdos_470_ii
~~~

The referenced declaration supplies the type only. Its proof in the upstream catalogue is a placeholder. [The check](check.txt) prints the axioms actually used by the new proof, then repeats the test for a statement written in terms of Mathlib's predicates. Both have just propext, Classical.choice and Quot.sound. No placeholder enters either proof. The separate [modular version](../lean/README.md) compiles without importing any conjecture file.

**Equivalence.** In the original source PrimitiveWeird means that the number is weird and every proper divisor fails to be weird. In Mathlib, Nat.Weird means abundant and not pseudoperfect. Abundance says the proper divisors sum to more than the number. Pseudoperfection for a positive number says a finite subset of proper divisors sums to the number. Membership in the set therefore gives exactly the two conditions in the English question, and conversely each primitive weird number belongs. Zero is not abundant. Set.Infinite asserts infinitude of this very set.

## Local check

Use Lean 4.33.1 and a checkout of [Formal Conjectures at 9097e2f9](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with FormalConjecturesUtil and the pinned dependencies built. From this directory run

~~~sh
python3 -u -B check.py /path/to/formal-conjectures
~~~

The script checks the SHA-256 digest of the imported source, rebuilds it in a new temporary directory, compiles the unmodified proof under the module name Catalogue and audits it in another file. Expect seven warnings from the seven placeholders in the original problem file. The solution and the audit should have none. The expected revision of Mathlib is 0df444a360eaa60ab8c11dca51a86af692955474.

The file is larger than the default size limit for a single Left to Solve proof. The exact-target check above is independent of the registry submission process. This repository contains the argument end to end, including all the mathematics used in the proof.
