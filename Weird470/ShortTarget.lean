module

public import Weird470.TransferDefs
public import Weird470.Cyclic

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


open PrimeReduction.Cyclic

def shortPhase (X : ℕ) (c β : ℝ) (n : ℕ) :=
  phase (c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X))

def short (X H u v : ℕ) (c β : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc u v then shortPhase X c β n / H else 0

def broad (X : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ioc X ⌊exp B * (X:ℝ)⌋₊ then 1/(n:ℂ) else 0

def compareTest (X H u v : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  short X H u v 0 0 n - (((v:ℝ)-u)/((H:ℝ)*B) : ℝ) * broad X B n

structure LocalRange (X H u v : ℕ) (e : ℝ) : Prop where
  lower : (X:ℝ)^(0.665:ℝ) ≤ H
  upper : (H:ℝ) ≤ (X:ℝ)^((2:ℝ)/3-e)
  left : X-4*H ≤ u
  order : u ≤ v
  right : v ≤ X+4*H

def smallFactors (X : ℕ) (δ : ℝ) (k : ℕ) (F : ℕ → ℂ) :=
  log (X:ℝ) * ‖multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ (k+1) F‖

def SmallComparison : Prop :=
  ∀ {δ e B ε : ℝ} {K k : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → k < K →
    0 < e → e ≤ 0.001 → 1 ≤ B → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      smallFactors X δ k (compareTest X H u v B) ≤ ε

def SmallOscillation : Prop :=
  ∀ {δ e T ε : ℝ} {K k : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → k < K →
    0 < e → e ≤ 0.001 → 1 ≤ T → 0 < ε →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → ∃ A : ℝ, 1 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
      |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
      smallFactors X δ k (short X H u v ((p:ℝ)/q) β) ≤ ε

end Transfer
end Erdos470.Elementary
end
