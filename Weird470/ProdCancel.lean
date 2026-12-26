module

public import Weird470.ProdSmall
public import Weird470.HLarge

/-!
# From rough cancellation to both small-factor estimates
-/

@[expose] public section

namespace Erdos470.Elementary.Transfer

/-- The qualitative cancellation hypothesis from (12), restricted to
the fixed periods and endpoints used in the proof. -/
def PeriodicRoughCancellation : Prop :=
  ∀ {q : ℕ} {δ a b : ℝ} {ξ : ℕ → ℂ}, 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    Twist q ξ → HasRoughCancellation δ a b ξ

theorem allProdLarge_of_periodic (h : PeriodicRoughCancellation) : AllProdLarge := by
  intro q δ a b ξ hq hδ ha hab hb hξ
  exact hasProdLarge_of_cancellation hδ ha hab.le hξ.bound (h hq hδ ha hab hb hξ)

theorem smallFactors_of_periodic (h : PeriodicRoughCancellation) :
    SmallComparison ∧ SmallOscillation :=
  ⟨smallComparison (allProdLarge_of_periodic h), smallOscillation (allProdLarge_of_periodic h)⟩

end Erdos470.Elementary.Transfer
