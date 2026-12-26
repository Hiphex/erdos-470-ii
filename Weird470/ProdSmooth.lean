module

public import Weird470.ProdMeshGrowth

/-!
# Smoothing and expansion of the product sum

The bounded multiplicity of the product is used only in the error estimate.
The expansion itself is an exact finite identity.
-/

@[expose] public section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X : ℕ} {δ C Y d e θ M ε : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

theorem boxSum_band_eq (hk : 0 < k) (hX : 0 < X) (θ : ℝ) (test : ℝ → ℝ) :
    boxSum X δ a b ξ θ test =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (log (X:ℝ) : ℂ) * (boxCoeff X δ a b ξ n / n) * phase (θ * log (n:ℝ)) *
          (test (log ((n:ℝ)/X)) : ℂ) := by
  let F (n : ℕ) := (log (X:ℝ) : ℂ) / n * phase (θ * log (n:ℝ)) *
    (test (log ((n:ℝ)/X)) : ℂ)
  trans ∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)
  · apply sum_congr rfl
    intro v _
    unfold F
    dsimp
    ring
  · rw [sum_prodBox hk hX]
    exact sum_congr rfl fun _ _ => by unfold F; ring

theorem boxSum_norm_diff (hk : 0 < k) (hX : 0 < X)
    (hcoeff : ∀ n ∈ band X (∑ i, a i) (∑ i, b i), ‖boxCoeff X δ a b ξ n‖ ≤ M)
    (θ : ℝ) (F G : ℝ → ℝ) :
    ‖boxSum X δ a b ξ θ F - boxSum X δ a b ξ θ G‖ ≤
      log (X:ℝ) * M * ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (n:ℝ)⁻¹ * |F (log ((n:ℝ)/X)) - G (log ((n:ℝ)/X))| := by
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  rw [boxSum_band_eq hk hX, boxSum_band_eq hk hX, ← sum_sub_distrib, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, norm_div,
    norm_phase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_one, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcoeff _ hn) hl) (by positivity)) (abs_nonneg _)

private theorem prodBox_upper (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, b i ≤ 0.4) : (∑ i, b i) ≤ (10 / δ) / 4 := by
  have hsum : (∑ i, b i) ≤ (k:ℝ)*0.4 := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hb i)
  apply hsum.trans
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
  linarith

theorem prodBox_log_support (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, b i ≤ 0.4) (hX : 0 < X) (a : Fin k → ℝ)
    (n : ℕ) (hn : n ∈ band X (∑ i, a i) (∑ i, b i)) :
    |log ((n:ℝ)/X)| ≤ gridScale X δ / 4 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hw : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hw' : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast prod_band_pos hn)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hδ' : 1 ≤ (10/δ)/4 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hδ' hw
  have h₂ := mul_le_mul_of_nonneg_right (prodBox_upper hK hδ hb) hw
  have h₃ := prod_band_log_le hX hn
  rw [Real.log_div hn'.ne' hx.ne', gridScale]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A uniform error estimate for any oscillation, including the broad test at Y=1. -/
theorem boxSum_smooth_error (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (a : Fin k → ℝ) (hb₀ : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 0.4)
    (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y d e θ : ℝ, 1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSum X δ a b ξ θ (sharpTest Y d e) -
        boxSum X δ a b ξ θ (smoothTest X δ Y d e)‖ ≤ ε := by
  obtain ⟨M,hM,hcoeff⟩ := boxCoeff_bound hδ a b hξ
  have hM' : 0 ≤ M := by linarith
  have hb' : 0 ≤ ∑ i, b i := sum_nonneg fun _ _ => hb₀ _
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp C)),
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1), prod_radius_eventually hδ,
    prod_mesh_error_eventually hδ hM' C hb' he] with X hX hx hQ hL h
  have hx' : 0 < X := by omega
  have hw : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx')
  intro Y d e θ hY hY' hd hde he'
  apply (boxSum_norm_diff hk hx' (hcoeff X hX) θ _ _).trans
  exact (mul_le_mul_of_nonneg_left
    (smooth_error_sum (by linarith : 0 < gridScale X δ) hL.1 hL.2.1 hx hY hd hde he' hb'
      (prodBox_log_support hk hK hδ hb hx' a))
    (mul_nonneg hw hM')).trans (h Y hY hY')

/-- The finite sum on the frequency side of the box transform. -/
def boxSpectrum (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (H : ℤ → ℂ) : ℂ :=
  ∑ j ∈ prodGrid X δ,
    ((δ/10:ℝ) : ℂ) * (triWeight (gridRadius X δ) j : ℂ) * H j *
      phase (-(gridFreq X δ j) * log (X:ℝ)) * ∏ i, gridPoly X δ (a i) (b i) (ξ i) θ j

private theorem boxSpectrum_at_freq (hk : 0 < k) (hX : 1 < X) (hδ : 0 < δ) (θ : ℝ)
    (H : ℤ → ℂ) (j : ℤ) :
    (∑ n ∈ band X (∑ i, a i) (∑ i, b i),
      (log (X:ℝ) : ℂ) * (boxCoeff X δ a b ξ n / n) * phase (θ * log (n:ℝ)) *
      ((triWeight (gridRadius X δ) j : ℂ) * H j / (gridScale X δ : ℂ) *
        phase (gridFreq X δ j * log ((n:ℝ)/X)))) =
      ((δ/10:ℝ) : ℂ) * (triWeight (gridRadius X δ) j : ℂ) * H j *
      phase (-(gridFreq X δ j) * log (X:ℝ)) * ∏ i, gridPoly X δ (a i) (b i) (ξ i) θ j := by
  have hx : 0 < X := by omega
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hX
  have hlog : 0 < log (X:ℝ) := Real.log_pos hx'
  have hscale : (log (X:ℝ):ℂ) / (gridScale X δ : ℂ) = ((δ/10:ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    unfold gridScale
    field_simp
  unfold gridPoly
  rw [prod_harmonic_eq hk hx, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have hv : gridFreq X δ j * log ((n:ℝ)/X) =
      -(gridFreq X δ j) * log (X:ℝ) + gridFreq X δ j * log (n:ℝ) := by
    rw [Real.log_div hn'.ne' (by positivity)]
    ring
  have hu : gridArg X δ θ j * log (n:ℝ) =
      θ * log (n:ℝ) + gridFreq X δ j * log (n:ℝ) := by
    rw [gridArg, add_mul]
    rfl
  rw [hv, phase_add, hu, phase_add, ← hscale]
  ring

theorem boxSum_spectral (hk : 0 < k) (hX : 1 < X) (hδ : 0 < δ)
    (Y d e θ : ℝ) :
    boxSum X δ a b ξ θ (smoothTest X δ Y d e) =
      boxSpectrum X δ a b ξ θ (sharpFreq X δ Y d e) := by
  have hw : 0 < log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hQ : 0 < gridScale X δ := by unfold gridScale; positivity
  rw [boxSum_band_eq hk (by omega : 0 < X)]
  simp_rw [smoothTest_eq hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => boxSpectrum_at_freq hk hX hδ θ _ j

theorem boxSpectrum_sub (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (H K : ℤ → ℂ) (c : ℂ) :
    boxSpectrum X δ a b ξ θ H - c * boxSpectrum X δ a b ξ θ K =
      boxSpectrum X δ a b ξ θ (fun j => H j - c * K j) := by
  unfold boxSpectrum
  rw [Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Erdos470.Elementary
end
