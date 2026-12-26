module

public import Weird470.ProdMoment
public import Weird470.ProdTransforms

/-!
# Endpoint errors in a sharp logarithmic interval

The first moment controls the mass crossing either endpoint. On summing
over the product integer, a second reciprocal-distance estimate handles
the singularity at that endpoint, including a possible exact hit.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

def endpointMass (X : ℕ) (δ x r : ℝ) : ℝ :=
  ∑ i ∈ (logMesh X).filter (fun i : ℤ => |x-r| ≤ |x-meshStep X δ * i|), fejerMass X δ x i

variable {X : ℕ} {δ x d e Y r C : ℝ}

theorem endpointMass_nonneg (X : ℕ) (δ x r : ℝ) : 0 ≤ endpointMass X δ x r :=
  sum_nonneg fun _ _ => fejerMass_nonneg _ _ _ _

theorem endpointMass_le_one (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (x r : ℝ) : endpointMass X δ x r ≤ 1 := by
  apply le_trans _ (fejerMass_total hL hL' x).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => fejerMass_nonneg _ _ _ _)

theorem endpointMass_moment (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hx : |x| ≤ gridScale X δ / 4) (r : ℝ) :
    endpointMass X δ x r * |x-r| ≤ prodMoment X δ := by
  apply le_trans _ (fejerMass_first_moment hQ hL hL' hx)
  rw [endpointMass, Finset.sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : ℤ => |x-r| ≤ |x-meshStep X δ * i|) (logMesh X))
    (fun _ _ _ => mul_nonneg (fejerMass_nonneg _ _ _ _) (abs_nonneg _)))
  exact sum_le_sum fun _ hi =>
    mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (fejerMass_nonneg _ _ _ _)

private theorem endpoint_pt {x y a b K : ℝ} (hK : 0 ≤ K) :
    |(if a < x ∧ x ≤ b then K else 0) - (if a < y ∧ y ≤ b then K else 0)| ≤
      (if |x-a| ≤ |x-y| then K else 0) + (if |x-b| ≤ |x-y| then K else 0) := by
  have h₁ : 0 ≤ (if |x-a| ≤ |x-y| then K else 0) := by split <;> linarith
  have h₂ : 0 ≤ (if |x-b| ≤ |x-y| then K else 0) := by split <;> linarith
  by_cases hx : a < x ∧ x ≤ b
  · rw [ite_eq_left hx]
    by_cases hy : a < y ∧ y ≤ b
    · rw [ite_eq_left hy, sub_self, abs_zero]
      exact add_nonneg h₁ h₂
    rw [ite_eq_right hy, sub_zero, abs_of_nonneg hK]
    rcases le_or_gt y a with h|h
    · have heq : |x-a| ≤ |x-y| :=
        (abs_of_nonneg (sub_nonneg.mpr hx.1.le)).le.trans
          (le_trans (by linarith : x-a ≤ x-y) (le_abs_self _))
      rw [ite_eq_left heq]
      exact le_add_of_nonneg_right h₂
    · have hy' : b < y := not_le.mp (fun he => hy ⟨h,he⟩)
      have heq : |x-b| ≤ |x-y| :=
        (abs_of_nonpos (sub_nonpos.mpr hx.2)).le.trans
          (le_trans (by linarith : -(x-b) ≤ -(x-y)) (neg_le_abs _))
      rw [ite_eq_left heq]
      exact le_add_of_nonneg_left h₁
  · rw [ite_eq_right hx]
    by_cases hy : a < y ∧ y ≤ b
    · rw [ite_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hK]
      rcases le_or_gt x a with h|h
      · have heq : |x-a| ≤ |x-y| :=
          (abs_of_nonpos (sub_nonpos.mpr h)).le.trans
            (le_trans (by linarith [hy.1] : -(x-a) ≤ -(x-y)) (neg_le_abs _))
        rw [ite_eq_left heq]
        exact le_add_of_nonneg_right h₂
      · have hx' : b < x := not_le.mp (fun he => hx ⟨h,he⟩)
        have heq : |x-b| ≤ |x-y| :=
          (abs_of_nonneg (sub_nonneg.mpr hx'.le)).le.trans
            (le_trans (by linarith [hy.2] : x-b ≤ x-y) (le_abs_self _))
        rw [ite_eq_left heq]
        exact le_add_of_nonneg_left h₁
    · rw [ite_eq_right hy, sub_self, abs_zero]
      exact add_nonneg h₁ h₂

theorem smooth_error_pt (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X)
    (hY : 0 ≤ Y) (d e x : ℝ) :
    |sharpTest Y d e x - smoothTest X δ Y d e x| ≤
      Y * (endpointMass X δ x (d/Y) + endpointMass X δ x (e/Y)) := by
  let K := fejerMass X δ x
  let A (i : ℤ) := if d/Y < x ∧ x ≤ e/Y then K i else 0
  let B (i : ℤ) := if d/Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e/Y then K i else 0
  have h₁ : sharpTest Y d e x = Y * ∑ i ∈ logMesh X, A i := by
    unfold sharpTest A K
    split
    · simp only [fejerMass_total hL hL', mul_one]
    · simp
  have h₂ : smoothTest X δ Y d e x = Y * ∑ i ∈ logMesh X, B i := by
    rw [smoothTest, meshSupport, sum_filter]
  rw [h₁,h₂, ← mul_sub, abs_mul, abs_of_nonneg hY, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hY
  rw [endpointMass, endpointMass, sum_filter, sum_filter, ← sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => endpoint_pt (fejerMass_nonneg _ _ _ _))

private theorem gap_log_le {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    |n-a| ≤ (n + |n-a|) * |log n - log a| := by
  rcases le_total a n with h|h
  · have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hn)
    rw [Real.log_div ha.ne' hn.ne'] at h₁
    have h₂ := (le_div_iff₀ hn).mp (show log a - log n + 1 ≤ a / n by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h))]
    linarith
  · have h₁ := Real.log_le_sub_one_of_pos (div_pos hn ha)
    rw [Real.log_div hn.ne' ha.ne'] at h₁
    have h₂ := (le_div_iff₀ ha).mp (show log n - log a + 1 ≤ n / a by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hn h))]
    linarith

private theorem endpoint_algebra {n a P A E : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hP : 0 ≤ P) (hP' : P ≤ 1) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hA' : A ≤ 1) (haA : 1 ≤ a*A)
    (h : P * |log n - log a| ≤ E) :
    n⁻¹ * P ≤ (A + 2*E) * (1 + |n-a|)⁻¹ + 2*E * n⁻¹ := by
  have h₁ : P * |n-a| ≤ (n + |n-a|) * E := by
    apply (mul_le_mul_of_nonneg_left (gap_log_le ha hn) hP).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h₂ : P ≤ n*A + P * |n-a| := by
    have hgap : a ≤ n + |n-a| := by linarith [neg_le_abs (n-a)]
    calc
      P ≤ P * (a*A) := le_mul_of_one_le_right hP haA
      _ ≤ P * ((n + |n-a|)*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hgap hA) hP
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hP' (mul_nonneg hn.le hA),
        mul_le_mul_of_nonneg_left hA' (mul_nonneg hP (abs_nonneg (n-a)))]
  field_simp
  linarith

theorem endpointMass_bound (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X) (hr : |r| ≤ C)
    {n : ℕ} (hn : 0 < n) (hx : |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (n:ℝ)⁻¹ * endpointMass X δ (log ((n:ℝ)/X)) r ≤
      (exp C / X + 2 * prodMoment X δ) * (1 + |(n:ℝ) - X * exp r|)⁻¹ +
      2 * prodMoment X δ * (n:ℝ)⁻¹ := by
  have hx₀ : 0 < (X:ℝ) := (exp_pos C).trans_le hX
  have hn₀ : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ (X:ℝ) * exp r * (exp C / X) := by
    rw [show (X:ℝ) * exp r * (exp C / X) = exp r * exp C by field_simp, ← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp hr).1])
  apply endpoint_algebra hn₀ (by positivity) (endpointMass_nonneg _ _ _ _)
    (endpointMass_le_one hL hL' _ _) (prodMoment_nonneg hQ) (by positivity)
    ((div_le_one hx₀).mpr hX) h₁
  have hlog : log (n:ℝ) - log ((X:ℝ)*exp r) = log ((n:ℝ)/X) - r := by
    rw [Real.log_mul hx₀.ne' (exp_pos _).ne', Real.log_div hn₀.ne' hx₀.ne', Real.log_exp]
    ring
  rw [hlog]
  exact endpointMass_moment hQ hL hL' hx r

variable {a b : ℝ}

theorem prod_band_log_card (hX : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) :
    log ((band X a b).card:ℝ) ≤ b * log (X:ℝ) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  rcases Nat.eq_zero_or_pos (band X a b).card with h|h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hb (Real.log_nonneg hX)
  have h₁ : (band X a b).card ≤ ⌊(X:ℝ)^b⌋₊ := by
    rw [band, Nat.card_Ioc]
    exact Nat.sub_le _ _
  exact (Real.log_le_log (by positivity) ((Nat.cast_le.mpr h₁).trans
    (Nat.floor_le (by positivity)))).trans_eq (Real.log_rpow hX₀ _)

theorem sum_endpointMass (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X) (hc : 0 ≤ C) (hr : |r| ≤ C)
    (hb : 0 ≤ b) (hx : ∀ n ∈ band X a b, |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹ * endpointMass X δ (log ((n:ℝ)/X)) r) ≤
      (2 * exp C / X + 6 * prodMoment X δ) * (1 + b * log (X:ℝ)) := by
  have hx₀ : 1 ≤ (X:ℝ) := (Real.one_le_exp_iff.mpr hc).trans hX
  have hM := prodMoment_nonneg hQ
  have h := sum_inv_dist_le (fun n : ℕ => (n:ℤ)) Nat.cast_injective (band X a b)
    ((X:ℝ) * exp r)
  simp only [Int.cast_natCast] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (prod_band_log_card hx₀ hb)) (by norm_num))
  apply (sum_le_sum (fun n hn =>
    endpointMass_bound hQ hL hL' hX hr (prod_band_pos hn) (hx n hn))).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left h' (by positivity))
    (mul_le_mul_of_nonneg_left (prod_band_harmonic hx₀ hb) (by positivity))).trans_eq (by ring)

/-- Harmonic cost of replacing the sharp interval by its finite mean. -/
theorem smooth_error_sum (hQ : 0 < gridScale X δ) (hL : 0 < gridRadius X δ)
    (hL' : gridRadius X δ ≤ X) (hX : exp C ≤ X)
    (hY : 1 ≤ Y) (hd : -C ≤ d) (hde : d ≤ e) (he : e ≤ C)
    (hb : 0 ≤ b) (hx : ∀ n ∈ band X a b, |log ((n:ℝ)/X)| ≤ gridScale X δ / 4) :
    (∑ n ∈ band X a b, (n:ℝ)⁻¹ *
      |sharpTest Y d e (log ((n:ℝ)/X)) - smoothTest X δ Y d e (log ((n:ℝ)/X))|) ≤
      Y * ((4 * exp C / X + 12 * prodMoment X δ) * (1 + b * log (X:ℝ))) := by
  have hc : 0 ≤ C := by linarith
  have hy : 0 ≤ Y := by linarith
  have h₁ := sum_endpointMass hQ hL hL' hX hc (endpoint_scale_bound hY hd (hde.trans he)) hb hx
  have h₂ := sum_endpointMass hQ hL hL' hX hc (endpoint_scale_bound hY (hd.trans hde) he) hb hx
  apply (sum_le_sum (fun n (_ : n ∈ band X a b) =>
    mul_le_mul_of_nonneg_left (smooth_error_pt hL hL' hy d e (log ((n:ℝ)/X)))
      (show 0 ≤ (n:ℝ)⁻¹ by positivity))).trans
  simp_rw [mul_left_comm _ Y, mul_add]
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hy
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Erdos470.Elementary
end
