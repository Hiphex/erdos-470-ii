import SmoothLink
import HCancel

/-!
# Erdős problem 470(ii)

The theorem erdos_470_ii has no hypotheses. All estimates on primes
are proved in the imported modules. The conditional assertion on odd
bases at the end is a separate consequence.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
open Transfer

theorem local_prime_theorem : Erdos470.LocalPrimes :=
  local_primes (variance_of_periodic periodicRoughCancellation)

/-- There are infinitely many primitive weird numbers. -/
theorem erdos_470_ii : Set.Infinite Erdos470.PrimitiveWeird :=
  infinite_of_localPrimes local_prime_theorem

/-- Lower bound for primitive weird numbers having exactly three prime factors
when counted without multiplicity. -/
theorem three_prime_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^((1:ℝ)/3) ≤ C * log (N:ℝ) * (three N).card :=
  three_of_periodic periodicRoughCancellation

theorem many_per_base :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, (∑ d ∈ m.divisors, d)+1 = 2*m →
      ∃ T : Finset ℕ, (m:ℝ) ≤ C * log (m:ℝ) * T.card ∧
        ∀ n ∈ T, PrimitiveWeird n ∧ n ≤ 25*m^3 ∧ ∃ p q, Family m p q ∧ m*p*q = n :=
  count_values (variance_of_periodic periodicRoughCancellation)

/-- Part (i) follows if there are arbitrarily large odd almost-perfect numbers. -/
theorem odd_of_odd_bases
    (hb : ∀ M, ∃ m : ℕ, M ≤ m ∧ Odd m ∧ (∑ d ∈ m.divisors, d)+1 = 2*m) :
    ∃ n : ℕ, n.Weird ∧ Odd n :=
  odd_of_localPrimes local_prime_theorem hb

#check erdos_470_ii
#check three_prime_lower_bound
#check many_per_base
#check odd_of_odd_bases
#print axioms local_prime_theorem
#print axioms erdos_470_ii
#print axioms three_prime_lower_bound
#print axioms many_per_base
#print axioms odd_of_odd_bases

end Erdos470.Elementary
end

namespace StatementCheck

/-- Explicit statement using only Mathlib's original predicates. -/
theorem exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.Elementary.erdos_470_ii

#check exact_target
#print axioms exact_target
#print Erdos470.PrimitiveWeird
#print Nat.Weird
#print Nat.Pseudoperfect
#print Nat.Abundant
#print Erdos470.Elementary.Transfer.three
#print Erdos470.Elementary.Transfer.Family

end StatementCheck
