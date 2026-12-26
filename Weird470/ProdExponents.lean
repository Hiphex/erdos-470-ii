module

public import Weird470.ProdSegments

/-!
# Compressing the two inequalities into a single rank bound

For grid ranks at least X^(1/4), use the second moment. Below this
cutoff use the estimate on short segments. Both ranges have a small
strict margin at b = 1/5.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

private theorem ratio_rpow_le {x s r t : ℝ} (hx : 1 ≤ x)
    (h : s ^ r ≤ (x ^ (0.25:ℝ)) ^ r) (he : (0.25:ℝ)*r + t ≤ 0) :
    s ^ r * x ^ t ≤ 1 := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ (x ^ (0.25:ℝ)) ^ r * x ^ t := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x ^ ((0.25:ℝ)*r+t) := by rw [Real.rpow_add hx', Real.rpow_mul hx'.le]
    _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hx he).trans_eq (Real.rpow_zero _)

private theorem factor_power {s : ℝ} (hs : 1 ≤ s) (B V : ℝ) (m : ℕ) :
    (s ^ B * V)^m = s ^ (B*(m:ℝ) - 1) * (s * V^m) := by
  have hs' : 0 < s := by linarith
  rw [mul_pow, Real.rpow_sub hs', Real.rpow_mul_natCast hs'.le, Real.rpow_one]
  field_simp

private theorem rank_large {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 0 ≤ P) (h : x^(0.25:ℝ) ≤ s)
    (h₂ : s * V^2 ≤ P * (1 + x^(0.34:ℝ)/x^b)) :
    (s ^ ((1.01:ℝ)*b) * V)^2 ≤ 2*P := by
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by linarith
  let r : ℝ := 1.01*b*2 - 1
  have hr : r ≤ 0 := by unfold r; linarith
  have he : (0.25:ℝ)*r + (0.34 - b) ≤ 0 := by unfold r; linarith
  have h₁ : s^r ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hs hr).trans_eq (Real.rpow_zero _)
  have h₃ := ratio_rpow_le hx (Real.rpow_le_rpow_of_nonpos (by positivity) h hr) he
  rw [Real.rpow_sub hx'] at h₃
  rw [factor_power hs]
  push_cast
  change s ^ r * _ ≤ _
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hP]

private theorem rank_small {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 0 ≤ P) (h : s ≤ x^(0.25:ℝ))
    (h₆ : s * V^6 ≤ P * (V^4 + x^(0.34:ℝ)/(x^b)^2)) :
    (s ^ ((1.01:ℝ)*b) * V)^6 ≤ P * ((s ^ ((1.01:ℝ)*b) * V)^4 + 1) := by
  have hx' : 0 < x := by linarith
  have hs' : 0 < s := by linarith
  let r : ℝ := 1.01*b*6 - 1
  have hr : 0 ≤ r := by unfold r; linarith
  have he : (0.25:ℝ)*r + (0.34 - b*2) ≤ 0 := by unfold r; linarith
  have h₁ : s^r * V^4 ≤ (s ^ ((1.01:ℝ)*b) * V)^4 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hs'.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hs (by unfold r; push_cast; linarith)) (by positivity)
  have h₃ := ratio_rpow_le hx (Real.rpow_le_rpow hs'.le h hr) he
  rw [Real.rpow_sub hx', show b * 2 = b * ((2:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast hx'.le] at h₃
  rw [factor_power hs _ _ 6]
  push_cast
  change s ^ r * _ ≤ _
  apply (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hP

private theorem prod_rank_power {x s b V P : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (hP : 1 ≤ P)
    (h₂ : s * V^2 ≤ P * (1 + x^(0.34:ℝ)/x^b))
    (h₆ : s * V^6 ≤ P * (V^4 + x^(0.34:ℝ)/(x^b)^2)) :
    s ^ ((1.01:ℝ)*b) * V ≤ 2*P := by
  have hp : 0 ≤ P := by linarith
  let y := s ^ ((1.01:ℝ)*b) * V
  change y ≤ _
  by_cases hy : y ≤ 1
  · linarith
  have hy₁ := not_le.mp hy
  have hy₂ : y ≤ y^2 := by nlinarith
  rcases le_total (x^(0.25:ℝ)) s with h | h
  · exact hy₂.trans (rank_large hx hs hb hb' hp h h₂)
  · have hh : y^6 ≤ P * (y^4 + 1) := rank_small hx hs hb hb' hp h h₆
    have h₄ : 1 ≤ y^4 := one_le_pow₀ hy₁.le
    apply hy₂.trans
    apply (mul_le_mul_iff_of_pos_right (show 0 < y^4 by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_left h₄ hp]

/-- Remove the raising of one polynomial to the m-th power. -/
theorem prod_rank_le {m : ℕ} {x s a t P : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hs : 1 ≤ s)
    (hb : 0.2 ≤ m*a) (hb' : m*a ≤ 0.4) (hP : 1 ≤ P)
    (h₂ : s * (t^m)^2 ≤ P * (1 + x^(0.34:ℝ)/x^((m:ℝ)*a)))
    (h₆ : s * (t^m)^6 ≤ P * ((t^m)^4 + x^(0.34:ℝ)/(x^((m:ℝ)*a))^2)) :
    s ^ ((1.01:ℝ)*a) * t ≤ 2*P := by
  have h := prod_rank_power hx hs hb hb' hP h₂ h₆
  have hs₀ : 0 ≤ s := by linarith
  rw [show (1.01:ℝ) * (m*a) = 1.01*a*m by ring, Real.rpow_mul_natCast hs₀, ← mul_pow] at h
  by_cases ht : s ^ ((1.01:ℝ)*a) * t ≤ 1
  · linarith
  · exact (le_self_pow₀ (not_le.mp ht).le hm.ne').trans h

end Erdos470.Elementary
end
