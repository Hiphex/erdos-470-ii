import WeightCosts

/-!
# Weighted Type II cancellation from finitely many rational chirp tests

For every fixed error tolerance the normalized estimate costs one
logarithm for the dyadic subdivision. Removing the normalizations
from both coefficients gives the rough-number bound εH/log X.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

theorem weighted_estimate {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) : WeightedEstimate C ε := by
  let W := max ((10:ℝ)^60) (max (C+1) (10/ε))
  have hw : 10^60 ≤ W := le_max_left _ _
  have hc : C+1 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have htol : 10/ε ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  have hw1 : 1 ≤ W := by linarith only [hw]
  have hp := zero_lt_one.trans_le hw1
  let T := ⌈W^2000⌉₊
  have ht : W^2000 ≤ T := Nat.le_ceil _
  have ht1 : 1 ≤ T := by exact_mod_cast (one_le_pow₀ hw1).trans ht
  refine ⟨T,ht1,?_⟩
  intro X H U R c g L hr hmaj hg hl waves
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by have := hr.x; omega : 1 < X)
  have hel : 10 * ((H:ℝ)/W^2) * Real.log X ≤ ε*H*Real.log X := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos hx).le
    have he : 10 ≤ ε*W^2 := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (htol.trans (le_self_pow₀ hw1 (by norm_num)))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg H)).trans_eq (by ring)
  apply WeightedBilinear.mono _ hel
  apply weighted_of_blocks_log hr.x hg.sep.le (by positivity)
  intro M hM hs a b ha hb
  let N := 64*H+1
  have : NeZero N := ⟨by unfold N; omega⟩
  obtain ⟨A,B,ℓ,s⟩ := make_weight_scale hr hw ht hC hc hg.diff_nonneg hl hM hs
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  exact (weighted_block hC hmaj hg waves (s.ready (N := N) rfl) ha hb).trans
    (s.fourth_cost (N := N) rfl)

theorem rough_estimate {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) : RoughEstimate C ε :=
  (weighted_estimate hC hε).rough

#print axioms weighted_estimate
#print axioms rough_estimate

end Erdos470.Elementary
end
