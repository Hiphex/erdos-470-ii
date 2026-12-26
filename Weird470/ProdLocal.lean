module

public import Weird470.ProdWindows
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometry of the short interval

Transfer from additive coordinates to a sharp interval in log(n/X).
-/

@[expose] public section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

def windowY (X H : ℕ) : ℝ := (X:ℝ) / H
def logEnd (X H t : ℕ) : ℝ := windowY X H * log ((t:ℝ)/X)

structure ShortWindow (X H u v : ℕ) (e : ℝ) : Prop extends LocalRange X H u v e where
  xlarge : 2 ≤ X
  hpos : 0 < (H:ℝ)
  small : 8 * (H:ℝ) ≤ X
  ylo : (X:ℝ)^((1:ℝ)/3) ≤ windowY X H
  yhi : windowY X H ≤ (X:ℝ)^(0.335:ℝ)
  tiny : (H:ℝ) / X ≤ (X:ℝ)^(-(3*e))
  cubic : (H:ℝ)^3 / (X:ℝ)^2 ≤ (X:ℝ)^(-(3*e))

variable {X H u v n : ℕ} {e : ℝ}

theorem eventually_shortWindow (he : 0 < e) (he' : e ≤ 0.001) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v, LocalRange X H u v e → ShortWindow X H u v e := by
  filter_upwards [eventually_ge_atTop 2, (prod_nat_rpow_atTop
    (show (0:ℝ) < 1/3 by norm_num)).eventually (eventually_ge_atTop 8)] with X hX hx
  intro H u v h
  have hx₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := (Real.rpow_pos_of_pos hx₀ _).trans_le h.lower
  have hy₁ : (X:ℝ)^((1:ℝ)/3) ≤ windowY X H := by
    rw [windowY, le_div_iff₀ hh]
    apply (mul_le_mul_of_nonneg_left h.upper (by positivity)).trans
    rw [← Real.rpow_add hx₀]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith : (1:ℝ)/3 + (2/3-e) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hy₂ : windowY X H ≤ (X:ℝ)^(0.335:ℝ) := by
    rw [windowY, div_le_iff₀ hh]
    apply le_trans _ (mul_le_mul_of_nonneg_left h.lower (by positivity))
    rw [← Real.rpow_add hx₀]
    norm_num
  have hs : 8 * (H:ℝ) ≤ X := (le_div_iff₀ hh).mp (hx.trans hy₁)
  refine ⟨h,hX,hh,hs,hy₁,hy₂,?_,?_⟩
  · apply (div_le_div_of_nonneg_right h.upper hx₀.le).trans
    rw [show (X:ℝ)^((2:ℝ)/3-e) / X = (X:ℝ)^((2:ℝ)/3-e-1) by
      rw [Real.rpow_sub hx₀ ((2:ℝ)/3-e) 1, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  · apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.le h.upper 3) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_sub hx₀]
    congr 1
    push_cast
    ring

private theorem local_log_aux {z : ℝ} (hz : |z| ≤ 1/2) (m : ℕ) :
    |(∑ i ∈ range m, z ^ (i+1) / ((i:ℝ)+1)) + log (1-z)| ≤ 2 * |z|^(m+1) := by
  apply (Real.abs_log_sub_add_sum_range_le (by linarith : |z| < 1) m).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|z|)]
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ |z|^(m+1) by positivity)]

private theorem local_log0 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z)| ≤ 2 * |z| := by
  simpa using local_log_aux (z:=-z) (by rwa [abs_neg]) 0

private theorem local_log1 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z) - z| ≤ 2 * |z|^2 := by
  have h := local_log_aux (z:=-z) (by rwa [abs_neg]) 1
  simpa [sub_eq_add_neg,add_comm] using h

theorem local_log2 {z : ℝ} (hz : |z| ≤ 1/2) :
    |log (1+z) - z + z^2/2| ≤ 2 * |z|^3 := by
  have h := local_log_aux (z:=-z) (by rwa [abs_neg]) 2
  norm_num [sum_range_succ] at h
  exact (by congr 1; ring : |log (1+z) - z + z^2/2| = |-z + z^2/2 + log (1+z)|).le.trans h

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

theorem xone : 1 ≤ (X:ℝ) := by
  have := h.xlarge
  exact_mod_cast (show 1 ≤ X by omega)

theorem xpos : 0 < (X:ℝ) := zero_lt_one.trans_le h.xone

theorem ypositive : 0 < windowY X H := div_pos h.xpos h.hpos

theorem xposNat : 0 < X := Nat.cast_pos.mp h.xpos

theorem hposNat : 0 < H := Nat.cast_pos.mp h.hpos

theorem endpoints (hn : n ∈ Icc u v) : |(n:ℝ)-X| ≤ 4*H := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have h₁ : X ≤ n + 4*H := by have := h.left; omega
  have h₂ : n ≤ X + 4*H := hr.trans h.right
  have h₁' : (X:ℝ) ≤ n + 4*H := by exact_mod_cast h₁
  have h₂' : (n:ℝ) ≤ X + 4*H := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem point_lower (hn : n ∈ Icc u v) : (X:ℝ)/2 ≤ n := by
  linarith [(abs_le.mp (h.endpoints hn)).1,h.small]

theorem point_pos (hn : n ∈ Icc u v) : 0 < (n:ℝ) :=
  (half_pos h.xpos).trans_le (h.point_lower hn)

theorem width : (v:ℝ) - u ≤ 8*H := by
  have h₁ := abs_le.mp (h.endpoints (left_mem_Icc.mpr h.order))
  have h₂ := abs_le.mp (h.endpoints (right_mem_Icc.mpr h.order))
  linarith

theorem count : ((Ioc u v).card:ℝ) ≤ 8*H := by
  rw [Nat.card_Ioc, Nat.cast_sub h.order]
  exact h.width

theorem normalized (hn : n ∈ Icc u v) : |((n:ℝ)-X)/X| ≤ 4*H/X := by
  rw [abs_div, abs_of_pos h.xpos]
  exact div_le_div_of_nonneg_right (h.endpoints hn) h.xpos.le

theorem half_bound (hn : n ∈ Icc u v) : |((n:ℝ)-X)/X| ≤ 1/2 := by
  apply (h.normalized hn).trans
  rw [div_le_iff₀ h.xpos]
  linarith [h.small]

theorem logEnd_abs (hn : n ∈ Icc u v) : |logEnd X H n| ≤ 8 := by
  have hx := h.xpos
  have hh := h.hpos
  have h₁ := local_log0 (h.half_bound hn)
  rw [show 1 + ((n:ℝ)-X)/X = (n:ℝ)/X by field_simp; ring] at h₁
  rw [logEnd, abs_mul, abs_of_pos h.ypositive]
  exact (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left (h.normalized hn) (by norm_num))) h.ypositive.le).trans_eq
      (by unfold windowY; field_simp; ring)

theorem logEnd_left : -8 ≤ logEnd X H u :=
  (abs_le.mp (h.logEnd_abs (left_mem_Icc.mpr h.order))).1

theorem logEnd_right : logEnd X H v ≤ 8 :=
  (abs_le.mp (h.logEnd_abs (right_mem_Icc.mpr h.order))).2

theorem logEnd_le : logEnd X H u ≤ logEnd X H v := by
  apply mul_le_mul_of_nonneg_left _ h.ypositive.le
  exact Real.log_le_log (div_pos (h.point_pos (left_mem_Icc.mpr h.order)) h.xpos)
    (div_le_div_of_nonneg_right (by exact_mod_cast h.order) h.xpos.le)

theorem logEnd_close (hn : n ∈ Icc u v) :
    |logEnd X H n - ((n:ℝ) - X) / H| ≤ 32 * (H:ℝ)/X := by
  have hx := h.xpos
  have hh := h.hpos
  have h₁ := local_log1 (h.half_bound hn)
  rw [show 1 + ((n:ℝ)-X)/X = (n:ℝ)/X by field_simp; ring] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.normalized hn) 2
  rw [logEnd, show ((n:ℝ)-X)/H = windowY X H * (((n:ℝ)-X)/X) by
    unfold windowY; field_simp, ← mul_sub, abs_mul, abs_of_pos h.ypositive]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    h.ypositive.le).trans_eq (by unfold windowY; field_simp; ring)

theorem logEnd_width :
    |((v:ℝ)-u)/H - (logEnd X H v - logEnd X H u)| ≤ 64 * (H:ℝ)/X := by
  have h₁ := abs_le.mp (h.logEnd_close (left_mem_Icc.mpr h.order))
  have h₂ := abs_le.mp (h.logEnd_close (right_mem_Icc.mpr h.order))
  simp only [sub_div,mul_div_assoc] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ShortWindow
end Erdos470.Elementary.Transfer
end
