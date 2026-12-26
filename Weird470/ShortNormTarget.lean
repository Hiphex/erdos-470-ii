module

public import Weird470.ShortTarget

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


def TestComparison : Prop :=
  ∀ {e B ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ B → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ‖against X (compareTest X H u v B)‖ ≤ ε

def TestOscillation : Prop :=
  ∀ {e T ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
      let f := short X H u v ((p:ℝ)/q) β
      ‖against X f - total X f‖ ≤ ε

def TestPrimes : Prop :=
  ∀ {e T ε : ℝ}, 0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X →
      let f := short X H u v ((p:ℝ)/q) β
      ‖against X f - total X f‖ ≤ ε

end Transfer
end Erdos470.Elementary
end
