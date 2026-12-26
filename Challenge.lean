module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.NumberTheory.FactorisationProperties

public section

/-- There are infinitely many weird natural numbers with no weird proper divisor. -/
theorem StatementCheck.exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} := by
  sorry
