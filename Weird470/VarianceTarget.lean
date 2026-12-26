module

public import Weird470.SmoothTarget
public import Weird470.Variance

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


open Erdos470.Smoothing

def width (X H : ℕ) := X/(1000*H)
def radius (X H : ℕ) := (width X H+2)/2

def LocalVariance : Prop :=
  ∃ e : ℝ, 0 < e ∧ e ≤ 0.001 ∧
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, onScale X H e →
      100000*(∑ y ∈ centers X H,
        (fluct X H (width X H) (triangle (radius X H)) y)^2) ≤ (H:ℝ)

end Transfer
end Erdos470.Elementary
end
