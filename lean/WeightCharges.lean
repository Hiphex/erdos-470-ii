import WeightScales

/-!
# Deterministic costs for the enlarged cells

Write Y = R²ℓ. The enlarged comparison has cell length and Fourier
degree Y. Restoring the true degree and residue periods costs at most
R⁶, and the four divisor coefficients and weight size cost R⁸ more.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

private lemma amp : C ≤ R*(192:ℝ) :=
  (h.CW.trans h.WR').trans (le_mul_of_one_le_right h.Rp.le (by norm_num))

private lemma lip : L ≤ R*q :=
  h.Lup.trans (mul_le_mul_of_nonneg_right (h.CW.trans h.WR') h.cut.qpos.le)

private lemma charge {n : ℕ} (hn : n ≤ 14) :
    (R:ℝ)^n * (10^40 * ((H:ℝ)*J/(R:ℝ)^25)) ≤ H*J/d := by
  have hr := h.Rp
  have hd := h.dp
  have hy := h.cut.yp
  have hj := h.cut.Jp
  have he : (10:ℝ)^40 ≤ R := le_trans (by linarith only [h.large]) h.WR'
  have hdR : d ≤ (R:ℝ) := by
    rw [h.de]
    exact (pow_le_pow_right₀ h.W1 (by norm_num)).trans h.WR
  have hu : (R:ℝ)^n * 10^40 * d ≤ (R:ℝ)^25 := by
    calc
      _ ≤ (R:ℝ)^14 * R * R := by
        have := pow_le_pow_right₀ h.R1 hn
        gcongr
      _ = (R:ℝ)^16 := by ring
      _ ≤ _ := pow_le_pow_right₀ h.R1 (by norm_num)
  field_simp
  linarith only [hu]

theorem shift : shiftError M A B (R*C) ≤ H*J/d := by
  calc
    _ ≤ shiftError M A B ((R:ℝ)^2*192) := by
      have he := mul_le_mul_of_nonneg_left h.amp h.Rp.le
      rw [← mul_assoc,← sq] at he
      have := h.Cp
      unfold shiftError
      gcongr
    _ = (R:ℝ)^8 * shiftError M A B 192 := by unfold shiftError; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.cut.toCellScale.shift_cost
      (by positivity : 0 ≤ (R:ℝ)^8)).trans (h.charge (by decide))

theorem slab : (R:ℝ)^4 * slabLoss X H M A B C L ≤ H*J/d := by
  have h0 := h.Cp
  have h1 := h.Lpos
  have h2 := h.cut.qpos
  have h3 := h.amp
  have h4 := h.lip
  have hlog := logScale_pos X
  calc
    _ ≤ (R:ℝ)^4 * slabLoss X H M A B (R*192) (R*q) := by
      unfold slabLoss variation
      gcongr
    _ = (R:ℝ)^8 * slabLoss X H M A B 192 q := by unfold slabLoss variation; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.cut.toCellScale.slab_cost
      (by positivity : 0 ≤ (R:ℝ)^8)).trans (h.charge (by decide))

private lemma scale_modes :
    (R:ℝ)^2 * (1/(ℓ:ℝ) + 10000*(R:ℝ)^2 * logScale X / ℓ) ≤
      (R:ℝ)^6 * (1/(↑(R^2*ℓ):ℝ) + 10000*logScale X / (↑(R^2*ℓ):ℝ)) := by
  have hr := h.Rp
  have hl : 0 < (ℓ:ℝ) := by exact_mod_cast h.length
  have hlog := logScale_pos X
  rw [Nat.cast_mul,Nat.cast_pow]
  field_simp
  nlinarith only [one_le_pow₀ (n := 2) h.R1]

private lemma scale_residue :
    (A:ℝ)*B*(R:ℝ)^4 * resCellLoss X H M A B R ℓ ℓ C L ≤
      (R:ℝ)^14 * cellLoss X H M A B (R^2*ℓ) (R^2*ℓ) 192 q := by
  have h0 := h.Cp
  have h1 := h.Lpos
  have h2 := h.cut.qpos
  have h3 := h.amp
  have h4 := h.lip
  have hlog := logScale_pos X
  let Y := R^2*ℓ
  have hdrift : 0 ≤ drift X M A B (R^2*ℓ) := by unfold drift; positivity
  have hr := h.Rp
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast h.length
  let P := (↑Y:ℝ)*partialCost H M B 192 + M*resRowCost X H M A B Y 192 q
  let Q := 4*(M:ℝ)*((B:ℝ)+1)*variation 192 q * (M * logScale X)
  have hp : 0 ≤ P := by unfold P partialCost resRowCost variation Y; positivity
  have hq : 0 ≤ Q := by unfold Q variation; positivity
  calc
    _ ≤ (A:ℝ)*B*R^4 * resCellLoss X H M A B R ℓ ℓ (R*192) (R*q) := by
      unfold resCellLoss partialCost resRowCost variation
      gcongr
    _ = (A:ℝ)*B*R^8 * (P + Q *
        ((R:ℝ)^2 * (1/(ℓ:ℝ) + 10000*(R:ℝ)^2*logScale X / ℓ))) := by
      unfold resCellLoss P Q partialCost resRowCost variation Y
      rw [Nat.cast_mul,Nat.cast_pow]
      ring
    _ ≤ (A:ℝ)*B*R^8 * (R^6*P + Q *
        ((R:ℝ)^6 * (1/(Y:ℝ) + 10000*logScale X / Y))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left hp (one_le_pow₀ h.R1)) (mul_le_mul_of_nonneg_left h.scale_modes hq))
        (by positivity)
    _ = _ := by
      unfold cellLoss P Q partialCost resRowCost Y
      ring

theorem cells_cost :
    (A:ℝ)*B*(R:ℝ)^4 * resCellLoss X H M A B R ℓ ℓ C L ≤ H*J/d :=
  h.scale_residue.trans ((mul_le_mul_of_nonneg_left h.cut.toCellScale.cell_cost
    (by positivity : 0 ≤ (R:ℝ)^14)).trans (h.charge (by decide)))

#print axioms shift
#print axioms slab
#print axioms cells_cost

end Erdos470.Elementary.WeightScale
end
