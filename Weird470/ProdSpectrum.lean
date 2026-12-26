module

public import Weird470.ProdSmooth

/-!
# Frequency selection

A coefficient bound everywhere and a stronger bound near the translated
origin are sufficient by the two halves of the sampled mean estimate.
-/

@[expose] public section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X : ℕ} {δ t C M η ε θ ρ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private theorem spectrum_norm_le (hδ : 0 < δ) (hL : 0 < gridRadius X δ)
    (hη : 0 < η) (hM : 0 < M)
    (h₁ : (∑ j ∈ prodGrid X δ, ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖) ≤ C)
    (h₂ : (∑ j ∈ prodGrid X δ with t ≤ |gridArg X δ θ j|,
       ∏ i, ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖) ≤ ρ) (H : ℤ → ℂ)
    (hH : ∀ j ∈ prodGrid X δ, ‖H j‖ ≤ M)
    (hH' : ∀ j ∈ prodGrid X δ, |gridArg X δ θ j| < t → ‖H j‖ ≤ η) :
    ‖boxSpectrum X δ a b ξ θ H‖ ≤ (δ/10) * (η*C + M*ρ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hη.le)
      (mul_le_mul_of_nonneg_left h₂ hM.le)) (by positivity))
  rw [sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro j hj
  simp only [norm_mul, norm_phase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (triWeight_nonneg _ _), abs_of_pos (show 0 < δ / 10 by positivity),
    mul_one, norm_prod]
  have hw : δ / 10 * triWeight (gridRadius X δ) j ≤ δ / 10 :=
    mul_le_of_le_one_right (by positivity) (triWeight_le_one hL j)
  by_cases h : t ≤ |gridArg X δ θ j|
  · rw [ite_eq_left h]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hw (hH j hj) (norm_nonneg _) (by positivity)) (by positivity)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · rw [ite_eq_right h, mul_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hw (hH' j hj (not_le.mp h)) (norm_nonneg _) (by positivity)) (by positivity)

/-- A fixed bound on the transforms and smallness near the translated
origin imply a small spectral sum, uniformly in the translation. -/
theorem boxSpectrum_criterion (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hM : 0 < M) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ᶠ X : ℕ in atTop,
      ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2/2 → ∀ H : ℤ → ℂ,
      (∀ j ∈ prodGrid X δ, ‖H j‖ ≤ M) →
      (∀ j ∈ prodGrid X δ, |gridArg X δ θ j| < t → ‖H j‖ ≤ η) →
        ‖boxSpectrum X δ a b ξ θ H‖ ≤ ε := by
  obtain ⟨⟨C,hC,h₁⟩,h₂⟩ := hmean
  let η := ε / 2 / ((δ/10) * C)
  let ρ := ε / 2 / ((δ/10) * M)
  have hη : 0 < η := by unfold η; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨η,hη,?_⟩
  intro t ht
  filter_upwards [h₁, h₂ t ρ ht hρ, prod_radius_eventually hδ] with X h₁' h₂' hL
  intro θ hθ H hH hH'
  apply (spectrum_norm_le hδ hL.1 hη hM (h₁' θ hθ) (h₂' θ hθ) H hH hH').trans_eq
  unfold η ρ
  field_simp
  ring

private theorem gridFreq_decay_input {Y : ℝ} (hη : 0 < η) (hY : 1 ≤ Y)
    (hθ : (1+1/η) * Y ≤ |θ|) {j : ℤ} (hj : |gridArg X δ θ j| < 1) :
    0 < |gridFreq X δ j| ∧ Y / |gridFreq X δ j| ≤ η := by
  have h₁ : |θ| ≤ |gridArg X δ θ j| + |gridFreq X δ j| := by
    simpa only [gridArg, gridFreq, add_sub_cancel_right] using
      abs_sub (gridArg X δ θ j) (gridFreq X δ j)
  have h₂ : Y / η ≤ |gridFreq X δ j| := by
    rw [add_mul, one_mul, one_div, inv_mul_eq_div] at hθ
    linarith
  have hv : 0 < |gridFreq X δ j| := (div_pos (by linarith) hη).trans_le h₂
  exact ⟨hv, (div_le_iff₀ hv).mpr ((div_le_iff₀ hη).mp h₂ |>.trans_eq (mul_comm _ _))⟩

theorem boxSpectrum_shift (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hC : 0 < C) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ Y d e θ : ℝ,
      1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) → -C ≤ d → d ≤ e → e ≤ C →
      A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2/2 →
      ‖boxSpectrum X δ a b ξ θ (sharpFreq X δ Y d e)‖ ≤ ε := by
  obtain ⟨η,hη,h⟩ := boxSpectrum_criterion hδ hmean (by positivity : 0 < 2*C+1) he
  refine ⟨1 + 1/η, by positivity, ?_⟩
  filter_upwards [h 1 one_pos, prod_mesh_eventually hδ C (by norm_num : (0:ℝ) < 1)]
    with X h' hmesh
  obtain ⟨hX,hQ,hCQ,_,hL,hstep⟩ := hmesh
  intro Y d e θ hY hY' hd hde he' hθ hθ'
  have hstep' := (mul_le_mul_of_nonneg_left hY' (meshStep_pos hQ).le).trans hstep
  apply h' θ hθ' _ (fun j _ => sharpFreq_bound hX hQ hCQ hY hd hde he' hstep' j)
  intro j hj hj'
  obtain ⟨hpos,hle⟩ := gridFreq_decay_input hη hY hθ hj'
  exact (sharpFreq_decay hX hQ hCQ hY hd he' hL hj hpos).trans hle

theorem prod_compare_ratio {B d e : ℝ} (hB : 0 < B)
    (hd : -C ≤ d) (hde : d ≤ e) (he : e ≤ C) :
    ‖(((e-d)/B:ℝ):ℂ)‖ ≤ 2*C/B := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr hde) hB.le)]
  exact div_le_div_of_nonneg_right (by linarith) hB.le

private theorem norm_sub_scaled {H K c : ℂ} {M R : ℝ}
    (hH : ‖H‖ ≤ M) (hK : ‖K‖ ≤ M) (hc : ‖c‖ ≤ R) :
    ‖H - c*K‖ ≤ (1+R)*M := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul]
  exact add_le_add hH (mul_le_mul hc hK (norm_nonneg _) ((norm_nonneg _).trans hc))

private theorem sharpFreq_close {D Y d e α : ℝ} (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hD : 4*D ≤ gridScale X δ) (hD' : 0 < D)
    (hY : 1 ≤ Y) (hd : -D ≤ d) (hde : d ≤ e) (he : e ≤ D)
    (hstep : meshStep X δ * Y ≤ min 1 α) (j : ℤ)
    (hj : |gridArg X δ 0 j| < α / ((2*D+1) * (2*π*D))) :
    ‖sharpFreq X δ Y d e j - ((e-d:ℝ):ℂ)‖ ≤ 2*α := by
  have hv : |gridFreq X δ j| < α / ((2*D+1) * (2*π*D)) := by
    simpa only [gridFreq, gridArg, zero_add] using hj
  have h₁ := (lt_div_iff₀ (by positivity)).mp hv
  apply (sharpFreq_near hX hQ hD hY hd hde he (le_min_iff.mp hstep).1 j).trans
  linarith [(le_min_iff.mp hstep).2]

theorem boxSpectrum_compare {B : ℝ} (hδ : 0 < δ) (hmean : HasProdMean δ a b ξ)
    (hC : 0 < C) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y d e : ℝ,
      1 ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) → -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSpectrum X δ a b ξ 0 (sharpFreq X δ Y d e) -
        (((e-d)/B:ℝ):ℂ) * boxSpectrum X δ a b ξ 0 (sharpFreq X δ 1 0 B)‖ ≤ ε := by
  let D := C+B
  let R := 2*C/B
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨η,hη,h⟩ := boxSpectrum_criterion hδ hmean
    (by positivity : 0 < (1+R)*(2*D+1)) he
  let α := η/2 / (1+R)
  have hα : 0 < α := by unfold α; positivity
  let t := α / ((2*D+1)*(2*π*D))
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [h t ht, prod_mesh_eventually hδ D (lt_min one_pos hα)]
    with X h' hmesh
  obtain ⟨hX,hQ,hDQ,_,_,hstep⟩ := hmesh
  intro Y d e hY hY' hd hde he'
  have hd' : -D ≤ d := by unfold D; linarith
  have he'' : e ≤ D := by unfold D; linarith
  have h₀ : -D ≤ 0 := by linarith
  have h₁ : B ≤ D := by unfold D; linarith
  have hstep' := (mul_le_mul_of_nonneg_left hY' (meshStep_pos hQ).le).trans hstep
  have hstep₀ := (mul_le_mul_of_nonneg_left hY (meshStep_pos hQ).le).trans hstep'
  have hratio := prod_compare_ratio hB hd hde he'
  rw [boxSpectrum_sub]
  apply h' 0 (by rw [abs_zero]; positivity)
  · intro j _
    exact norm_sub_scaled
      (sharpFreq_bound hX hQ hDQ hY hd' hde he'' (le_min_iff.mp hstep').1 j)
      (sharpFreq_bound hX hQ hDQ le_rfl h₀ hB.le h₁ (le_min_iff.mp hstep₀).1 j)
      hratio
  · intro j _ hj
    have h₂ := sharpFreq_close hX hQ hDQ hD hY hd' hde he'' hstep' j hj
    have h₃ := sharpFreq_close hX hQ hDQ hD le_rfl h₀ hB.le h₁ hstep₀ j hj
    rw [sub_zero] at h₃
    have hc : (((e-d)/B:ℝ):ℂ) * (B:ℂ) = ((e-d:ℝ):ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hB.ne']
    have herr := norm_sub_scaled h₂ h₃ hratio
    rw [mul_sub _ _ (B:ℂ), hc, sub_sub_sub_cancel_right] at herr
    exact herr.trans_eq (by change (1+R)*(2*α) = η; unfold α; field_simp)

end Erdos470.Elementary
end
