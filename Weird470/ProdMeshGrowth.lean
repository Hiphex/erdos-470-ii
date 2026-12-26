module

public import Weird470.ProdEndpoint

/-!
# Mesh and bandwidth limits

The mesh spacing resolves the test and the extra 0.005 in the exponent
of the bandwidth absorbs all logarithmic losses.
-/

@[expose] public section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {δ C M b ε : ℝ}

theorem ProdSlow.mesh_log : ProdSlow (fun X => log (meshSize X)) := by
  apply ((ProdSlow.const (log 3)).add ProdSlow.logarithm).mono
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have h₁ : meshSize X ≤ 3*(X:ℝ) := by unfold meshSize; linarith
  rw [abs_of_nonneg (Real.log_nonneg (meshSize_ge_one X))]
  apply (Real.log_le_log (meshSize_pos X) h₁).trans
  rw [Real.log_mul (by norm_num) hx₀.ne']
  exact le_abs_self _

theorem prod_radius_eventually (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 0 < gridRadius X δ ∧ gridRadius X δ ≤ X ∧
      gridScale X δ / gridRadius X δ ≤ 6 * (X:ℝ)^(-(0.34:ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, (prod_scale_atTop hδ).eventually
    (eventually_ge_atTop 6), ProdSlow.grid_card_eventually_le hδ] with X hX hQ hG
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have ht : 1 ≤ (X:ℝ)^(0.34:ℝ) := Real.one_le_rpow hx (by norm_num)
  have h₁ : gridScale X δ * (X:ℝ)^(0.34:ℝ) / 3 < (gridRadius X δ:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h₂ : 6 ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) := by nlinarith
  have hL : 0 < (gridRadius X δ:ℝ) := by linarith
  have hL' : (prodGrid X δ).card ≤ X := by exact_mod_cast hG
  rw [prodGrid_card] at hL'
  refine ⟨Nat.cast_pos.mp hL, by omega, ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ hL (by positivity)]
  linarith

theorem prod_mesh_eventually (hδ : 0 < δ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ 0 < gridScale X δ ∧ 4*C ≤ gridScale X δ ∧
      0 < gridRadius X δ ∧ gridRadius X δ ≤ X ∧ meshStep X δ * (X:ℝ)^(0.335:ℝ) ≤ ε := by
  filter_upwards [eventually_ge_atTop 1, (prod_scale_atTop hδ).eventually
      (eventually_ge_atTop (max 1 (4*C))), prod_radius_eventually hδ,
      (ProdSlow.scale δ).neg_power_bound (show (0:ℝ) < 0.665 by norm_num) he]
      with X hX hQ hL h
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hQ' : 0 < gridScale X δ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hQ)
  have hd : (X:ℝ) ≤ meshSize X := by unfold meshSize; linarith
  refine ⟨hX, hQ', (le_max_right _ _).trans hQ, hL.1, hL.2.1, ?_⟩
  calc
    _ ≤ gridScale X δ / X * (X:ℝ)^(0.335:ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hQ'.le hx hd) (by positivity)
    _ = gridScale X δ * (X:ℝ)^(-(0.665:ℝ)) := by
      rw [show -(0.665:ℝ) = (0.335:ℝ)-1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
      ring
    _ ≤ _ := h

theorem prodMoment_eventually (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, prodMoment X δ ≤
      72 * (1 + log (meshSize X)) * (X:ℝ)^(-(0.34:ℝ)) := by
  filter_upwards [prod_radius_eventually hδ] with X hL
  have hl := Real.log_nonneg (meshSize_ge_one X)
  unfold prodMoment
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL.2.2 (by norm_num : (0:ℝ) ≤ 12))
    (by positivity)).trans_eq (by ring)

theorem prod_mesh_error_eventually (hδ : 0 < δ) (hM : 0 ≤ M)
    (C : ℝ) (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      log (X:ℝ) * M * (Y * ((4 * exp C / X + 12 * prodMoment X δ) *
        (1 + b * log (X:ℝ)))) ≤ ε := by
  have hs : ProdSlow (fun X => log (X:ℝ) * M *
      (4 * exp C + 864 * (1 + log (meshSize X))) * (1 + b * log (X:ℝ))) := by
    open ProdSlow in
    exact ((logarithm.mul (const M)).mul ((const (4*exp C)).add
      ((const 864).mul ((const 1).add mesh_log)))).mul ((const 1).add ((const b).mul logarithm))
  filter_upwards [prodMoment_eventually hδ, eventually_ge_atTop 1,
    hs.neg_power_bound (show (0:ℝ) < 0.005 by norm_num) he] with X hm hX h
  intro Y hy hY
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx
  have hD := Real.log_nonneg (meshSize_ge_one X)
  have hy₀ : 0 ≤ Y := by linarith
  have hinv : (X:ℝ)⁻¹ ≤ (X:ℝ)^(-(0.34:ℝ)) := by
    simpa only [Real.rpow_neg hx₀.le, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show -(1:ℝ) ≤ -(0.34:ℝ) by norm_num)
  have h₁ : 4 * exp C / X + 12 * prodMoment X δ ≤
      (4 * exp C + 864 * (1 + log (meshSize X))) * (X:ℝ)^(-(0.34:ℝ)) := by
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * exp C)]
  apply le_trans _ h
  rw [show -(0.005:ℝ) = 0.335 + -(0.34:ℝ) by norm_num, Real.rpow_add hx₀]
  apply le_trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ 1 + b * log (X:ℝ) by positivity)) hy₀) (by positivity))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)).trans_eq (by ring)

end Erdos470.Elementary
end
