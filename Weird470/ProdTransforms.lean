module

public import Weird470.ProdMesh

/-!
# Sharp interval transforms on the mesh

The count of mesh points has an error of at most one. Near zero this
and the phase increment control the transform. Away from zero use the
geometric sum bound directly.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {δ Y d e C : ℝ} {i j : ℤ}

theorem endpoint_scale_bound {r : ℝ} (hY : 1 ≤ Y) (h₁ : -C ≤ r) (h₂ : r ≤ C) :
    |r / Y| ≤ C := by
  have hp : 0 < Y := by linarith
  rw [abs_div, abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hY).trans (abs_le.mpr ⟨h₁,h₂⟩)

private theorem mesh_support_bound {x : ℝ} (hY : 1 ≤ Y) (hd : -C ≤ d)
    (he : e ≤ C) (hx : d / Y < x ∧ x ≤ e / Y) : |x| ≤ C := by
  have hp : 0 < Y := by linarith
  have hde : d ≤ e := (div_le_div_iff_of_pos_right hp).mp (hx.1.le.trans hx.2)
  have hd' := abs_le.mp (endpoint_scale_bound hY hd (hde.trans he))
  have he' := abs_le.mp (endpoint_scale_bound hY (hd.trans hde) he)
  exact abs_le.mpr ⟨hd'.1.trans hx.1.le, hx.2.trans he'.2⟩

private theorem mem_logMesh_of_support (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C)
    (hi : d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y) : i ∈ logMesh X := by
  have h := mesh_support_bound hY hd he hi
  rw [abs_mul, abs_of_pos (meshStep_pos hQ), meshStep, div_mul_eq_mul_div,
    div_le_iff₀ (meshSize_pos X)] at h
  have h₁ := mul_le_mul_of_nonneg_right hC (meshSize_pos X).le
  have h₂ : |(i:ℝ)| ≤ meshSize X / 4 := by
    apply (mul_le_mul_iff_of_pos_left hQ).mp
    linarith
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have h₃ : |(i:ℝ)| ≤ X := h₂.trans (by unfold meshSize; linarith)
  exact mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp h₃).1, by exact_mod_cast (abs_le.mp h₃).2⟩

theorem meshSupport_eq (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C) :
    meshSupport X δ Y d e =
      Ioc ⌊d / (meshStep X δ * Y)⌋ ⌊e / (meshStep X δ * Y)⌋ := by
  have hp := meshStep_pos hQ
  have hy : 0 < Y := by linarith
  ext i
  rw [meshSupport, mem_filter, mem_Ioc, Int.floor_lt, Int.le_floor,
    div_lt_iff₀ (mul_pos hp hy), le_div_iff₀ (mul_pos hp hy)]
  have h : d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y ↔
      d < (i:ℝ) * (meshStep X δ * Y) ∧ (i:ℝ) * (meshStep X δ * Y) ≤ e := by
    rw [div_lt_iff₀ hy, le_div_iff₀ hy, mul_comm (meshStep X δ) (i:ℝ), mul_assoc]
  exact ⟨fun hh => h.mp hh.2, fun hh =>
    ⟨mem_logMesh_of_support hX hQ hC hY hd he (h.mpr hh), h.mpr hh⟩⟩

private theorem interval_count_error {A d e : ℝ} (hA : 0 < A) (hde : d ≤ e) :
    |A * ((Ioc ⌊d/A⌋ ⌊e/A⌋).card:ℝ) - (e-d)| ≤ A := by
  have hf : ⌊d/A⌋ ≤ ⌊e/A⌋ := Int.floor_mono (div_le_div_of_nonneg_right hde hA.le)
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  have hd₁ := (le_div_iff₀ hA).mp (Int.floor_le (d/A))
  have hd₂ := (div_lt_iff₀ hA).mp (Int.lt_floor_add_one (d/A))
  have he₁ := (le_div_iff₀ hA).mp (Int.floor_le (e/A))
  have he₂ := (div_lt_iff₀ hA).mp (Int.lt_floor_add_one (e/A))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem meshSupport_count_error (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) :
    |meshStep X δ * Y * (meshSupport X δ Y d e).card - (e-d)| ≤ meshStep X δ * Y := by
  rw [meshSupport_eq hX hQ hC hY hd he]
  exact interval_count_error (mul_pos (meshStep_pos hQ) (by linarith)) hde

theorem meshSupport_count_le (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) :
    meshStep X δ * Y * (meshSupport X δ Y d e).card ≤ 2*C+1 := by
  have h := abs_le.mp (meshSupport_count_error hX hQ hC hY hd hde he)
  linarith

theorem sharpFreq_bound (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) (j : ℤ) :
    ‖sharpFreq X δ Y d e j‖ ≤ 2*C+1 := by
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  rw [sharpFreq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  apply le_trans _ (meshSupport_count_le hX hQ hC hY hd hde he hstep)
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (norm_sum_le _ _).trans (by simp)

theorem sharpFreq_decay (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (he : e ≤ C)
    (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ) (hj' : 0 < |gridFreq X δ j|) :
    ‖sharpFreq X δ Y d e j‖ ≤ Y / |gridFreq X δ j| := by
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  have hD := meshSize_pos X
  have hj₀ : (j:ℝ) ≠ 0 := by
    intro h
    simp [gridFreq,h] at hj'
  have hj₁ : 0 < |-(j:ℝ) / meshSize X| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hj₀) hD.ne')
  have hI (m n : ℤ) : Ioc m n = Icc (m+1) n := by
    ext i
    rw [mem_Ioc, mem_Icc]
    omega
  rw [sharpFreq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    meshSupport_eq hX hQ hC hY hd he, hI]
  apply (mul_le_mul_of_nonneg_left (prod_geometric_le _ _ hj₁ (grid_index_abs hL hj)) hp.le).trans_eq
  rw [gridFreq, meshStep, abs_div, abs_neg, abs_of_pos hD, abs_div, abs_of_pos hQ]
  field_simp

private theorem weighted_constant_error {ι : Type} (S : Finset ι) (F : ι → ℂ)
    {A B E : ℝ} (hA : 0 ≤ A) (hf : ∀ i ∈ S, ‖F i - 1‖ ≤ E) :
    ‖(A:ℂ) * (∑ i ∈ S, F i) - (B:ℂ)‖ ≤ A * S.card * E + |A * S.card - B| := by
  have hid : (A:ℂ) * (∑ i ∈ S, F i) - (B:ℂ) =
      (A:ℂ) * (∑ i ∈ S, (F i - 1)) + ((A * S.card - B:ℝ):ℂ) := by
    rw [sum_sub_distrib]
    simp
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
    Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hA
  exact (norm_sum_le_of_le S hf).trans_eq (by simp)

theorem sharpFreq_near (hX : 1 ≤ X) (hQ : 0 < gridScale X δ)
    (hC : 4*C ≤ gridScale X δ) (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e)
    (he : e ≤ C) (hstep : meshStep X δ * Y ≤ 1) (j : ℤ) :
    ‖sharpFreq X δ Y d e j - ((e-d:ℝ):ℂ)‖ ≤
      (2*C+1) * (2*π * C * |gridFreq X δ j|) + meshStep X δ * Y := by
  have hc : 0 ≤ C := by linarith
  have hp : 0 < meshStep X δ * Y := mul_pos (meshStep_pos hQ) (by linarith)
  unfold sharpFreq
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_right (meshSupport_count_le hX hQ hC hY hd hde he hstep)
      (by positivity : 0 ≤ 2*π * C * |gridFreq X δ j|))
    (meshSupport_count_error hX hQ hC hY hd hde he))
  apply weighted_constant_error _ _ hp.le
  intro i hi
  have hx := mesh_support_bound hY hd he (mem_filter.mp hi).2
  have heq : (i:ℝ) * (-(j:ℝ) / meshSize X) = -(meshStep X δ * i * gridFreq X δ j) := by
    unfold meshStep gridFreq
    field_simp
  apply (norm_phase_sub_one_le _).trans
  rw [heq, abs_neg, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (abs_nonneg _)

end Erdos470.Elementary
end
