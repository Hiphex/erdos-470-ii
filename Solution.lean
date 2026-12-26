module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.NumberTheory.FactorisationProperties
import Weird470.Elementary470

public section

theorem StatementCheck.exact_target :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.Elementary.erdos_470_ii
