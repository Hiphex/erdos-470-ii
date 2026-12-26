module

public import Weird470.ProdGrid
public import Weird470.ProdGram

/-!
# Sampled second moment

The geometric sum over the full frequency grid is bounded separately for
each unequal pair. Summing its majorant costs two harmonic sums.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def samplePoly (X : ℕ) (δ b c : ℝ) (α : ℕ → ℂ) (θ : ℝ) (j : ℤ) : ℂ :=
  ∑ n ∈ band X b c, α n * phase (gridArg X δ θ j * log (n:ℝ))

private def gridCorr (X : ℕ) (δ θ : ℝ) (n k : ℕ) : ℂ :=
  ∑ j ∈ prodGrid X δ, phase (gridArg X δ θ j * (log (n:ℝ) - log (k:ℝ)))

variable {X n k : ℕ} {δ b c θ M : ℝ} {α : ℕ → ℂ}

private theorem mean_sq_expand (X : ℕ) (δ b c θ : ℝ) (α : ℕ → ℂ) :
    ((∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2 : ℝ):ℂ) =
      ∑ n ∈ band X b c, ∑ k ∈ band X b c, (α n * conj (α k)) * gridCorr X δ θ n k := by
  have h := weighted_gram_expand (band X b c) (prodGrid X δ)
    (fun n j => phase (gridArg X δ θ j * log (n:ℝ))) α (fun _ => 1)
  simpa only [one_mul, Complex.ofReal_one, samplePoly, gridCorr, mul_sub, phase_sub] using h

private theorem log_gap_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (((n-k:ℕ):ℝ) / n) ≤ log (n:ℝ) - log (k:ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have h := Real.log_le_sub_one_of_pos (div_pos hk' hn')
  rw [Real.log_div hk'.ne' hn'.ne'] at h
  rw [Nat.cast_sub hkn.le, sub_div, div_self hn'.ne']
  linarith

private theorem gridCorr_off_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) (hkn : k < n) :
    ‖gridCorr X δ θ n k‖ ≤ gridScale X δ * (n:ℝ) * ((n-k:ℕ):ℝ)⁻¹ := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast prod_band_pos hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hdiff : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have h₁ := log_gap_bound (prod_band_pos hk) hkn
  have h₂ := (div_pos hdiff hn').trans_le h₁
  have h₃ : |log (n:ℝ) - log (k:ℝ)| ≤ gridScale X δ / 2 := by
    rw [abs_of_pos h₂]
    have hl : 0 ≤ log (k:ℝ) := Real.log_nonneg (by exact_mod_cast prod_band_pos hk)
    exact (sub_le_self _ hl).trans ((prod_band_log_le hX hn).trans hc)
  apply (prod_geometric_sum X hQ θ (abs_pos.mpr h₂.ne') h₃).trans
  rw [abs_of_pos h₂, ← div_eq_mul_inv, div_le_div_iff₀ h₂ hdiff]
  have := (div_le_iff₀ hn').mp h₁
  exact (mul_le_mul_of_nonneg_left this hQ.le).trans_eq (by ring)

private theorem gridCorr_swap (X : ℕ) (δ θ : ℝ) (n k : ℕ) :
    ‖gridCorr X δ θ n k‖ = ‖gridCorr X δ θ k n‖ := by
  rw [← Complex.norm_conj (gridCorr X δ θ n k)]
  unfold gridCorr
  simp_rw [map_sum, ← phase_neg, ← mul_neg, neg_sub]

private theorem poly_off_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) (hkn : k < n) :
    ‖α n‖ * ‖α k‖ * ‖gridCorr X δ θ n k‖ ≤
      M^2 * gridScale X δ * ((k:ℝ)⁻¹ * ((n-k:ℕ):ℝ)⁻¹) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have h₁ := mul_le_mul (hα n hn) (hα k hk) (norm_nonneg _) (by positivity)
  refine (mul_le_mul h₁ (gridCorr_off_le hX hQ hc hn hk hkn) (norm_nonneg _)
      (by positivity)).trans_eq ?_
  field_simp

private theorem poly_diag_le (hX : 0 < X) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hn : n ∈ band X b c) :
    ‖α n‖ * ‖α n‖ * ‖gridCorr X δ θ n n‖ ≤
      M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h₁ := inv_anti₀ (Real.rpow_pos_of_pos hx b) (prod_mem_band_iff.mp hn).1.le
  have h₂ := (hα n hn).trans (mul_le_mul_of_nonneg_left h₁ hM)
  have h₃ : ‖gridCorr X δ θ n n‖ = ((prodGrid X δ).card:ℝ) := by
    simp [gridCorr]
  rw [h₃]
  have h₄ := mul_le_mul h₂ (hα n hn) (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring)

private theorem poly_pair_le (hX : 0 < X) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hn : n ∈ band X b c) (hk : k ∈ band X b c) :
    ‖(α n * conj (α k)) * gridCorr X δ θ n k‖ ≤
      (if n=k then M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ else 0) +
      M^2 * gridScale X δ *
        ((k:ℝ)⁻¹ * ((n-k:ℕ):ℝ)⁻¹ + (n:ℝ)⁻¹ * ((k-n:ℕ):ℝ)⁻¹) := by
  rw [norm_mul, norm_mul, Complex.norm_conj]
  rcases lt_trichotomy k n with h|h|h
  · rw [ite_eq_right h.ne', Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, inv_zero,
      mul_zero, add_zero, zero_add]
    exact poly_off_le hX hQ hc hM hα hn hk h
  · subst k
    simpa using poly_diag_le (θ:=θ) (δ:=δ) hX hM hα hn
  · rw [ite_eq_right h.ne, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, inv_zero,
      mul_zero, zero_add, zero_add, mul_comm ‖α n‖, gridCorr_swap]
    exact poly_off_le hX hQ hc hM hα hk hn h

private theorem sum_off_le (hX : 1 ≤ (X:ℝ)) (hc : 0 ≤ c) :
    (∑ n ∈ band X b c, ∑ k ∈ band X b c,
       (n:ℝ)⁻¹ * ((k-n:ℕ):ℝ)⁻¹) ≤ (1 + c * log (X:ℝ))^2 := by
  have hl := Real.log_nonneg hX
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ band X b c, (n:ℝ)⁻¹ * (1 + c * log (X:ℝ)) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (prod_band_inv_sub hX hc n)
        (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (prod_band_harmonic hX hc) (by positivity)

/-- A second moment with the grid size left explicit. -/
theorem prod_mean_sq_card (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (θ : ℝ) :
    (∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2) ≤
      M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * (1 + c * log (X:ℝ)) +
      M^2 * gridScale X δ * (2 * (1 + c * log (X:ℝ))^2) := by
  have hX' : 0 < X := by exact_mod_cast hX
  have hn : 0 ≤ ∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real, mean_sq_expand]
  apply (norm_sum_le_of_le _ (fun n hn => norm_sum_le_of_le _
    (fun k hk => poly_pair_le (θ:=θ) hX' hQ hc hM hα hn hk))).trans
  simp_rw [sum_add_distrib, sum_ite_eq]
  apply add_le_add
  · have hdiag :
        (∑ n ∈ band X b c, if n ∈ band X b c then M^2 *
          ((prodGrid X δ).card / (X:ℝ)^b) * (n:ℝ)⁻¹ else 0) =
        M^2 * ((prodGrid X δ).card / (X:ℝ)^b) * ∑ n ∈ band X b c, (n:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ hn => ite_eq_left hn
    rw [hdiag]
    exact mul_le_mul_of_nonneg_left (prod_band_harmonic hX hc') (by positivity)
  · simp_rw [← Finset.mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_comm, two_mul]
    exact add_le_add (sum_off_le hX hc') (sum_off_le hX hc')

private theorem square_bound_aux {Q T N H G : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hN : 0 < N) (hH : 1 ≤ H)
    (hG : G ≤ Q*T + 1) (M : ℝ) :
    M^2 * (G/N) * H + M^2 * Q * (2 * H^2) ≤
      (2 * M^2 * Q * H^2) * (1 + T/N) := by
  have hH₀ : 0 ≤ H := by linarith
  have hQ₀ : 0 ≤ Q := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hg : G ≤ 2*Q*T := by nlinarith
  have hh : H ≤ H^2 := by nlinarith
  calc
    _ ≤ M^2 * ((2*Q*T)/N) * H^2 + M^2 * Q * (2 * H^2) := by
      apply add_le_add_left
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hN.le)
        (sq_nonneg _)) hh hH₀ (by positivity)
    _ = _ := by ring

/-- The first bound of (14), with a specified logarithmic factor. -/
theorem prod_level_first (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c) (hM : 0 ≤ M)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) {E : Finset ℤ}
    (hE : E ⊆ prodGrid X δ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    (E.card:ℝ)*V^2 ≤
      (2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2) *
      (1 + (X:ℝ)^(0.34:ℝ) / (X:ℝ)^b) := by
  have hQ' : 0 < gridScale X δ := by linarith
  have hx : 0 < (X:ℝ) := by linarith
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg hX
  calc
    _ = ∑ _ ∈ E, V^2 := by simp
    _ ≤ ∑ j ∈ E, ‖samplePoly X δ b c α θ j‖^2 :=
      sum_le_sum fun j hj => pow_le_pow_left₀ hV (hv j hj) _
    _ ≤ ∑ j ∈ prodGrid X δ, ‖samplePoly X δ b c α θ j‖^2 :=
      sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (prod_mean_sq_card hX hQ' hc hc' hM hα θ).trans
      (square_bound_aux hQ (Real.one_le_rpow hX (by norm_num)) (by positivity)
        (le_add_of_nonneg_right (by positivity)) (prodGrid_size hQ') M)

end Erdos470.Elementary
end
