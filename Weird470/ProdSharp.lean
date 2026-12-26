module

public import Weird470.ProdSpectrum

/-!
# Sharp logarithmic windows for rough product boxes

This gives the finite replacement for the Mellin inversion step.
-/

@[expose] public section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private theorem prod_transfer_error {S S' T T' c : ℂ} {R u E : ℝ}
    (hc : ‖c‖ ≤ R)
    (h₁ : ‖S - S'‖ ≤ u) (h₂ : ‖T - T'‖ ≤ u)
    (h₃ : ‖S' - c*T'‖ ≤ E) :
    ‖S - c*T‖ ≤ (1+R)*u + E := by
  have h : S - c*T = (S - S' - c*(T-T')) + (S' - c*T') := by ring
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add _ h₃
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, one_mul]
  exact add_le_add h₁ (mul_le_mul hc h₂ (norm_nonneg _) ((norm_nonneg _).trans hc))

/-- The finite Fourier step conditional only on the sampled mean bound. -/
theorem hasSharpBox_of_mean (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2)
    (hδ : 0 < δ) (hb₀ : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 0.4)
    (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) (hmean : HasProdMean δ a b ξ) :
    HasSharpBox δ a b ξ := by
  constructor
  · intro C ε hC he
    obtain ⟨A,hA,hshift⟩ := boxSpectrum_shift hδ hmean hC (half_pos he)
    refine ⟨A,hA,?_⟩
    filter_upwards [eventually_ge_atTop 2, hshift,
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ C (half_pos he)] with X hX hs hsm
    intro Y d e θ hY hY' hd hde he' hθ hθ'
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hy : 1 ≤ Y := (Real.one_le_rpow hx (by norm_num)).trans hY
    have h₁ := hsm Y d e θ hy hY' hd hde he'
    rw [boxSum_spectral hk hX hδ] at h₁
    have h₂ := hs Y d e θ hy hY' hd hde he' hθ hθ'
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))
  · intro C B ε hC hB he
    let u := ε/2 / (1 + 2*C/B)
    have hu : 0 < u := by unfold u; positivity
    filter_upwards [eventually_ge_atTop 2, boxSpectrum_compare hδ hmean hC hB (half_pos he),
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ C hu,
      boxSum_smooth_error hk hK hδ a hb₀ hb hξ B hu] with X hX hcmp hsm hbr
    intro Y d e hY hY' hd hde he'
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hy : 1 ≤ Y := (Real.one_le_rpow hx (by norm_num)).trans hY
    have h₁ := hsm Y d e 0 hy hY' hd hde he'
    have h₂ := hbr 1 0 B 0 le_rfl (Real.one_le_rpow hx (by norm_num))
      (neg_nonpos.mpr hB.le) hB.le le_rfl
    rw [boxSum_spectral hk hX hδ] at h₁ h₂
    have h₃ := hcmp Y d e hy hY' hd hde he'
    apply (prod_transfer_error (prod_compare_ratio hB hd hde he') h₁ h₂ h₃).trans_eq
    unfold u
    rw [mul_div_cancel₀ _ (by positivity), add_halves]

/-- The sharp window theorem from the one-factor estimates of §4. -/
theorem hasSharpBox (hk : 3 ≤ k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 0.4)
    (hA : 0.998 ≤ ∑ i, a i) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1)
    (hKer : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    (hLarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) : HasSharpBox δ a b ξ :=
  hasSharpBox_of_mean (by omega) hK hδ (fun i => hδ.le.trans ((ha i).trans (hab i).le))
    hb hξ (hasProdMean hk hδ ha hab hb hA hξ hKer hLarge)

end Erdos470.Elementary
end
