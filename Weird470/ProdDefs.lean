module

public import Weird470.Elementary

/-!
# Sampled Dirichlet polynomials

The frequency convention is in turns. The grid has step δ/(10 log X).
Endpoints are included for the geometric sums and may be assigned weight zero
in a Fejér mean.
-/

@[expose] public section

open Filter Real Finset PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

def gridScale (X : ℕ) (δ : ℝ) : ℝ := (10 / δ) * log (X : ℝ)
def gridRadius (X : ℕ) (δ : ℝ) : ℕ :=
  ⌊gridScale X δ * (X : ℝ) ^ (0.34 : ℝ) / 3⌋₊
def prodGrid (X : ℕ) (δ : ℝ) : Finset ℤ :=
  Icc (-(gridRadius X δ : ℤ)) (gridRadius X δ : ℤ)
def gridArg (X : ℕ) (δ θ : ℝ) (j : ℤ) : ℝ := θ + (j : ℝ) / gridScale X δ

def gridPoly (X : ℕ) (δ a b : ℝ) (ξ : ℕ → ℂ) (θ : ℝ) (j : ℤ) : ℂ :=
  harmonic X ⌊(X : ℝ) ^ δ⌋₊ a b ξ (gridArg X δ θ j)

def prodKernel (X : ℕ) (b c v : ℝ) : ℂ :=
  ∑ n ∈ band X b c, phase (v * log (n : ℝ)) / n

/-- The kernel used on short segments of the frequency grid in §4.2. -/
def HasProdKernel (b c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ v : ℝ, |v| ≤ (X : ℝ) ^ (0.34 : ℝ) →
    ‖prodKernel X b c v‖ ≤
      C * (log (X : ℝ) / (1 + |v|) + Real.sqrt |v| / (X : ℝ) ^ b)

/-- Sums over the large values of one factor, without a logarithmic loss. -/
def HasProdLarge (δ a b : ℝ) (ξ : ℕ → ℂ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    (∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
      ∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ j‖,
        ‖gridPoly X δ a b ξ θ j‖^3 ≤ C) ∧
    (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
      ∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ j‖ ∧
        t ≤ |gridArg X δ θ j|, ‖gridPoly X δ a b ξ θ j‖^3 ≤ ε)

/-- The two sampled estimates in (13), with independent twists for the factors. -/
def HasProdMean {k : ℕ} (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
    ∑ j ∈ prodGrid X δ, ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖ ≤ C) ∧
  (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
    ∑ j ∈ prodGrid X δ with t ≤ |gridArg X δ θ j|,
      ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖ ≤ ε)

end Erdos470.Elementary
end
