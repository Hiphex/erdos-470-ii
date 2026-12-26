import ShortAll
import ProdCancel
import ProdNorm
import SmoothTest
import LocalCounts

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}


theorem tests_of_periodic (h : PeriodicRoughCancellation) : TestPrimes :=
  testPrimes (comparison_of_small (smallFactors_of_periodic h).1)
    (oscillation_of_small (smallFactors_of_periodic h).2)

theorem variance_of_periodic (h : PeriodicRoughCancellation) : LocalVariance :=
  local_variance (tests_of_periodic h)

theorem infinite_of_periodic (h : PeriodicRoughCancellation) :
    Set.Infinite Erdos470.PrimitiveWeird :=
  infinite_of_localPrimes (local_primes (variance_of_periodic h))

theorem three_of_periodic (h : PeriodicRoughCancellation) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
       (N:ℝ)^((1:ℝ)/3) ≤ C * log (N:ℝ) * (three N).card :=
  count_three (variance_of_periodic h)

#check infinite_of_periodic
#print axioms tests_of_periodic
#print axioms variance_of_periodic
#print axioms infinite_of_periodic
#print axioms three_of_periodic

end Transfer
end Erdos470.Elementary
end
