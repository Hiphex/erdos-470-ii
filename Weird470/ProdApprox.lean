module

public import Weird470.ProdPhase

/-!
# Replacing the short test

The sharp support is exact in logarithmic coordinates. The only pointwise
losses come from the phase and the factor X/n.
-/

@[expose] public section

open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def idealShort (X H u v : ℕ) (c β : ℝ) (n : ℕ) :=
  shortRotation X c β * idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
    (shortFreq X c β) (fun m => phase (c*m)) n

variable {X H u v n : ℕ} {e T c β B : ℝ}

theorem idealBroad_eq (hX : 0 < X) (B : ℝ) :
    idealTest X 1 0 B 0 (fun _ => 1) = broad X B := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [idealTest,broad]
  have hx : 0 < (X:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hiff : 0 / (1:ℝ) < log ((n:ℝ)/X) ∧ log ((n:ℝ)/X) ≤ B/1 ↔
      n ∈ Ioc X ⌊exp B * (X:ℝ)⌋₊ := by
    rw [zero_div, div_one, Real.log_pos_iff (div_pos hn' hx).le,
      Real.log_le_iff_le_exp (div_pos hn' hx), one_lt_div hx, div_le_iff₀ hx,
      mem_Ioc, Nat.le_floor_iff (by positivity)]
    exact and_congr Nat.cast_lt Iff.rfl
  simp only [idealTest, sharpTest, hiff, broad]
  split <;> simp

theorem idealShort_zero (X H u v : ℕ) :
    idealShort X H u v 0 0 = idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
      0 (fun _ => 1) := by
  funext n
  simp [idealShort,shortRotation,shortFreq,idealTest]

theorem idealShort_norm (X H u v k : ℕ) (δ c β : ℝ) :
    ‖smallTuple X δ k (idealShort X H u v c β)‖ =
      ‖smallTuple X δ k (idealTest X (windowY X H) (logEnd X H u) (logEnd X H v)
        (shortFreq X c β) (fun n => phase (c*n)))‖ := by
  unfold idealShort
  rw [smallTuple_mul, norm_mul, shortRotation, norm_phase, one_mul]

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

theorem logEnd_iff (hn : 0 < n) :
    (logEnd X H u / windowY X H < log ((n:ℝ)/X) ∧
      log ((n:ℝ)/X) ≤ logEnd X H v / windowY X H) ↔ n ∈ Ioc u v := by
  have hu := h.point_pos (left_mem_Icc.mpr h.order)
  have hv := h.point_pos (right_mem_Icc.mpr h.order)
  have hn' : 0 < (n:ℝ) := by positivity
  have hy := h.ypositive
  rw [logEnd, logEnd, mul_div_cancel_left₀ _ hy.ne', mul_div_cancel_left₀ _ hy.ne',
    Real.log_lt_log_iff (div_pos hu h.xpos) (div_pos hn' h.xpos),
    Real.log_le_log_iff (div_pos hn' h.xpos) (div_pos hv h.xpos),
    div_lt_div_iff_of_pos_right h.xpos, div_le_div_iff_of_pos_right h.xpos, mem_Ioc]
  exact and_congr Nat.cast_lt Nat.cast_le

theorem idealShort_eq (n : ℕ) (c β : ℝ) :
    idealShort X H u v c β n =
      if n ∈ Ioc u v then logPhase X c β n * (((X:ℝ)/n:ℝ):ℂ) / H else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [idealShort,idealTest]
  have hp := Nat.pos_of_ne_zero hn
  simp only [idealShort,idealTest,sharpTest,h.logEnd_iff hp]
  split
  · rw [logPhase_eq h.xposNat hp]
    unfold windowY
    push_cast
    ring
  · simp

theorem short_error (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (c : ℝ) (n : ℕ) :
    ‖short X H u v c β n - idealShort X H u v c β n‖ ≤
      (phaseCost T c + 8) * (X:ℝ)^(-(3*e)) / H := by
  have hpc := phaseCost_nonneg hT c
  rw [short,h.idealShort_eq]
  split
  · rename_i hn
    rw [← sub_div, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ h.hpos.le
    have h₁ : ‖logPhase X c β n - logPhase X c β n * (((X:ℝ)/n:ℝ):ℂ)‖ ≤
        8*(X:ℝ)^(-(3*e)) := by
      calc
        _ = ‖logPhase X c β n * ((1 - (X:ℝ)/n : ℝ):ℂ)‖ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
        _ ≤ _ := by
          rw [norm_mul, logPhase, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact h.weight_error hn
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (logPhase X c β n) _).trans
      (add_le_add (h.phase_error hT hβ hn c) h₁)
  · rw [sub_zero,norm_zero]
    positivity

theorem short_exact_outside (hn : n ∉ Ioc u v) (c β : ℝ) :
    short X H u v c β n - idealShort X H u v c β n = 0 := by
  rw [short,h.idealShort_eq,ite_eq_right hn,ite_eq_right hn,sub_zero]

end ShortWindow
end Erdos470.Elementary.Transfer
end
