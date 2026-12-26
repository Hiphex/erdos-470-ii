module

public import Weird470.ProdMesh

/-!
# A first moment for a translated Fejér kernel

The translated mesh need not contain the origin. A reciprocal-distance
sum, estimated by the rank lemma, avoids any alignment requirement.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {ι : Type} {S : Finset ι} {X L : ℕ} {δ x t : ℝ} {i : ℤ}

private theorem dist_levelCount (f : ι → ℤ) (hf : Function.Injective f)
    (S : Finset ι) (u : ℝ) (i : ι) :
    (levelCount S (fun j => -|(f j:ℝ)-u|) i : ℝ) ≤ 2 * (1 + |(f i:ℝ)-u|) := by
  let d := |(f i:ℝ)-u|
  have hd : 0 ≤ d := abs_nonneg _
  let lo := ⌊u-d⌋
  let hi := ⌊u+d⌋
  have hlo : lo ≤ hi := Int.floor_mono (by linarith : u-d ≤ u+d)
  have hcard : levelCount S (fun j => -|(f j:ℝ)-u|) i ≤ (Icc lo hi).card := by
    apply card_le_card_of_injOn f _ (hf.injOn)
    intro j hj
    have hj' : |(f j:ℝ)-u| ≤ d := neg_le_neg_iff.mp (mem_filter.mp hj).2
    have hj₁ := abs_le.mp hj'
    rw [Finset.mem_coe, mem_Icc]
    constructor
    · have h : (lo:ℝ) ≤ (f j:ℝ) := by
        apply (Int.floor_le _).trans
        linarith
      exact_mod_cast h
    · exact Int.le_floor.mpr (by linarith)
  apply (Nat.cast_le.mpr hcard).trans
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  have h₁ : (hi:ℝ) ≤ u+d := Int.floor_le _
  have h₂ : u-d < (lo:ℝ)+1 := Int.lt_floor_add_one _
  change _ ≤ 2 * (1 + d)
  linarith

theorem sum_inv_dist_le (f : ι → ℤ) (hf : Function.Injective f)
    (S : Finset ι) (u : ℝ) :
    (∑ i ∈ S, (1 + |(f i:ℝ) - u|)⁻¹) ≤ 2 * (1 + log (S.card:ℝ)) := by
  let g i := -|(f i:ℝ)-u|
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inv_levelCount S g) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have h : 0 < (levelCount S g i : ℝ) := by exact_mod_cast levelCount_pos S g hi
  rw [← div_eq_mul_inv, le_div_iff₀ h, inv_mul_le_iff₀ (by positivity), mul_comm _ (2:ℝ)]
  exact dist_levelCount f hf S u i

private theorem phase_extended_bound (ht : |t| ≤ 3/4) : |t| ≤ ‖phase t-1‖ := by
  have ht' := abs_le.mp ht
  by_cases h : |t| ≤ 1/2
  · exact le_trans (by linarith [abs_nonneg t]) (le_norm_phase_sub_one h)
  have h₁ : phase 1 = 1 := by simpa using prod_phase_int 1
  have h₂ : phase (-1) = 1 := by simpa using prod_phase_int (-1)
  rcases le_total t 0 with hs | hs
  · rw [abs_of_nonpos hs] at h ⊢
    have hh : |t+1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₃ := le_norm_phase_sub_one hh
    rw [phase_add, h₁, mul_one, abs_of_nonneg (by linarith : 0 ≤ t+1)] at h₃
    linarith
  · rw [abs_of_nonneg hs] at h ⊢
    have hh : |t + -1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₃ := le_norm_phase_sub_one hh
    rw [phase_add, h₂, mul_one, abs_of_nonpos (by linarith : t + -1 ≤ 0)] at h₃
    linarith

private theorem geometric_range_le (L : ℕ) (ht : |t| ≤ 3/4) :
    ‖∑ l ∈ range L, phase ((l:ℝ)*t)‖ * |t| ≤ 2 := by
  have hid : (∑ l ∈ range L, phase ((l:ℝ)*t)) * (phase t - 1) =
      phase ((L:ℝ)*t) - phase (((0:ℕ):ℝ) * t) := by
    rw [Finset.sum_mul]
    convert sum_range_sub (fun n : ℕ => phase ((n:ℝ) * t)) L using 1
    apply sum_congr rfl
    intro n _
    rw [mul_sub, mul_one, ← phase_add]
    congr 2
    push_cast
    ring
  apply (mul_le_mul_of_nonneg_left (phase_extended_bound ht) (norm_nonneg _)).trans
  rw [← norm_mul, hid]
  exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem moment_algebra {z t L D Q : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hQ : 0 < Q)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (h₁ : z ≤ L) (h₂ : z * t ≤ 2) :
    z^2 / (L * D) * (Q*t) ≤ 6 * Q / L * (1+D*t)⁻¹ := by
  have hD : 0 < D := hL.trans_le hLD
  have h₃ : z^2 * t * (1+D*t) ≤ 6*D := by
    have ha := mul_le_mul h₂ h₁ hz (by norm_num : (0:ℝ) ≤ 2)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz ht) h₂ 2) hD.le
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  field_simp
  linarith

private theorem mesh_phase_abs (hQ : 0 < gridScale X δ) (hx : |x| ≤ gridScale X δ / 4)
    (hi : i ∈ logMesh X) : |x / gridScale X δ - (i:ℝ) / meshSize X| ≤ 3/4 := by
  have hx' : |x / gridScale X δ| ≤ 1/4 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    linarith
  have hi' : |(i:ℝ) / meshSize X| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (meshSize_pos X), div_le_iff₀ (meshSize_pos X), meshSize]
    linarith [logMesh_abs hi]
  exact (abs_sub _ _).trans (by linarith)

private theorem fejerMass_moment_pt (hQ : 0 < gridScale X δ)
    (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hx : |x| ≤ gridScale X δ / 4) (hi : i ∈ logMesh X) :
    fejerMass X δ x i * |x - meshStep X δ * i| ≤
      6 * gridScale X δ / gridRadius X δ *
      (1 + |(i:ℝ) - meshSize X * (x/gridScale X δ)|)⁻¹ := by
  let t := x / gridScale X δ - (i:ℝ) / meshSize X
  have hD := meshSize_pos X
  have h₁ : |x - meshStep X δ * i| = gridScale X δ * |t| := by
    rw [← abs_of_pos hQ, ← abs_mul]
    congr 1
    unfold t meshStep
    field_simp
  have h₂ : |(i:ℝ) - meshSize X * (x/gridScale X δ)| = meshSize X * |t| := by
    conv_rhs => lhs; rw [← abs_of_pos hD]
    rw [← abs_mul, abs_sub_comm]
    congr 1
    unfold t
    rw [mul_sub, mul_div_cancel₀ _ hD.ne']
  have h₃ : (gridRadius X δ:ℝ) ≤ meshSize X := by
    have h₄ : (gridRadius X δ:ℝ) ≤ X := by exact_mod_cast hL'
    unfold meshSize
    linarith [show 0 ≤ (X:ℝ) by positivity]
  rw [h₁,h₂]
  unfold fejerMass fejerShape
  apply moment_algebra (by positivity) h₃ hQ (norm_nonneg _) (abs_nonneg _) _
    (geometric_range_le _ (mesh_phase_abs hQ hx hi))
  exact (norm_sum_le _ _).trans (by simp)

def prodMoment (X : ℕ) (δ : ℝ) : ℝ :=
  12 * gridScale X δ / gridRadius X δ * (1 + log (meshSize X))

theorem prodMoment_nonneg (hQ : 0 < gridScale X δ) : 0 ≤ prodMoment X δ := by
  have h := Real.log_nonneg (meshSize_ge_one X)
  unfold prodMoment
  positivity

/-- First absolute moment around any point in the middle half-period. -/
theorem fejerMass_first_moment (hQ : 0 < gridScale X δ)
    (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hx : |x| ≤ gridScale X δ / 4) :
    (∑ i ∈ logMesh X, fejerMass X δ x i * |x - meshStep X δ * i|) ≤ prodMoment X δ := by
  apply (sum_le_sum (fun i hi => fejerMass_moment_pt hQ hL hL' hx hi)).trans
  rw [← Finset.mul_sum]
  have h := sum_inv_dist_le (fun i => i) Function.injective_id (logMesh X)
    (meshSize X * (x/gridScale X δ))
  rw [logMesh_card] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by unfold prodMoment; ring)

end Erdos470.Elementary
end
