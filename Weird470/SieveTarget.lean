module

public import Weird470.Elementary

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

structure Weights (z L R : ℕ) (A : ℝ) (c v : ℕ → ℝ) : Prop where
  upper : ∀ n, rho z n ≤ divisorSum R c n
  error : ∀ n, divisorSum R c n - rho z n ≤ divisorSum R v n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  err_mass : (∑ d ∈ Icc 1 R, |v d|) ≤ R
  mean : average R c ≤ 8/log ((z:ℝ)+1)
  err_mean : average R v ≤ 4*exp (-A*L)/log ((z:ℝ)+1)

def HasWeights : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ {z L R : ℕ},
    2 ≤ z → L₀ ≤ L → z^(20*L) ≤ R → ∃ c v, Weights z L R A c v

end Erdos470.Elementary
end
