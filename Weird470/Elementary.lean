module

public import Weird470.Cyclic
public import Weird470.UpperSieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Real Finset PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def Rough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n
open scoped Classical in
def rho (z n : ℕ) : ℝ := if Rough z n then 1 else 0

def band (X : ℕ) (a b : ℝ) := Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊

def harmonic (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (rho z n : ℂ) * ξ n * phase (u * log (n:ℝ)) / n

def divisorSum (R : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R with d ∣ n, c d

def average (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 R, c d / d

def atDenom (R : ℕ) (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R with r ∣ d, c d / d

def energy (R : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 R, (r.totient:ℝ) * (atDenom R c r)^4

structure Majorant (R : ℕ) (c : ℕ → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ divisorSum R c n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  mean : average R c ≤ C
  fourth : energy R c ≤ C

end Erdos470.Elementary
end
