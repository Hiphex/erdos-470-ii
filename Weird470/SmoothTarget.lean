module

public import Weird470.TransferCost
public import Weird470.WeightedTarget

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


open PrimeReduction.Lattice

def onScale (X H : ℕ) (e : ℝ) :=
  (X:ℝ)^((2:ℝ)/3-e) ≤ H ∧ (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e/2)

def rescale (H : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℂ := (g n : ℂ) / H

def SmallBilinear : Prop :=
  ∀ {δ ε : ℝ} {K : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
  ∃ (e : ℝ) (T : ℕ), 0 < e ∧ e ≤ 0.001 ∧ 1 ≤ T ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
      onScale X H e → Window X (3*H) g 192 L → L ≤ 10^8*(H:ℝ)/X →
      RationalWaves X (3*H) T g →
      ∀ k < K, log (X:ℝ) *
        ‖multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.64:ℝ)⌋₊ (k+1) (rescale H g)‖ ≤ ε

end Transfer
end Erdos470.Elementary
end
