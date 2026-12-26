module

public import Weird470.WeightScales

/-!
# Fixed rational Fourier tests for the weighted estimate

The majorant level may increase with X. Only W, independent of X,
sets the denominator and numerator cutoffs and linear band multiplier.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}
  (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

theorem rad : PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ 24*(d^4)^6/J := by
  unfold PrimeReduction.Cyclic.radius
  rw [← pow_mul, show 2*3=6 by norm_num]
  exact div_le_div_of_nonneg_left (by positivity) h.cut.Jp h.cut.area_low

theorem rad_le : PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ 24 := by
  apply h.rad.trans
  rw [div_le_iff₀ h.cut.Jp, h.DW, ← pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.W1 (by norm_num : 100*6 ≤ 1000)).trans
    (h.aW.trans h.cut.aJ)) (by norm_num)

private lemma cutA : 2*(d^4)^2 ≤ A := by
  have hw := h.Wp
  apply le_trans _ (h.aW.trans h.cut.Aside)
  rw [h.DW, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith only [h.large])
    (by positivity : 0 ≤ W^(100*2))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutB : 12*((d^4)^2)^3 ≤ B := by
  have hw := h.Wp
  apply le_trans _ (h.bW.trans h.cut.Bside)
  rw [h.DW, ← pow_mul, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right (show 12 ≤ W by linarith only [h.large])
    (by positivity : 0 ≤ W^(100*2*3))).trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h.W1 (by norm_num))

private lemma cutDenom : 2*(d^4)^2 ≤ (⌊W^201⌋₊:ℝ) := by
  have he : W^201 = (d^4)^2 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 2) (one_le_pow₀ (n := 4) h.d1)
  nlinarith only [Nat.lt_floor_add_one (W^201), he, hd,
    mul_le_mul_of_nonneg_left h.large (sq_nonneg (d^4))]

private lemma cutNum : 2*(d^4)^2*(d^4)^2 + PrimeReduction.Cyclic.radius A B ((d^4)^2) ≤ (⌊W^401⌋₊:ℝ) := by
  have he : W^401 = (d^4)^4 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 4) (one_le_pow₀ (n := 4) h.d1)
  linarith only [Nat.lt_floor_add_one (W^401), he, hd, h.rad_le,
    mul_le_mul_of_nonneg_left h.large (by positivity : 0 ≤ (d^4)^4)]

private lemma cutOffset {u : ZMod N} (hhi : (N:ℝ) ≤ 65*H) (hu : u ∈ wideRows N H (d^2)) :
    PrimeReduction.Cyclic.radius A B ((d^4)^2) * (N*(u.val:ℝ)/X) + 1/2 ≤ (⌊W^602⌋₊:ℝ) := by
  have hJ := h.cut.Jp
  have hx := h.cut.xp
  have hn : N*(u.val:ℝ)/X ≤ 130*J := by
    have hu' : (u.val:ℝ) ≤ 2*H := by exact_mod_cast (mem_gridRows.mp (wideRows_sub hu)).2
    calc
      _ ≤ 65*H*(2*H)/(X:ℝ) := by gcongr
      _ = _ := by rw [h.cut.Jy, ← h.cut.qx]; field_simp; ring
  apply le_trans (add_le_add (mul_le_mul h.rad hn (by positivity) (by positivity)) (le_refl _))
  rw [show 24*(d^4)^6/J*(130*J) = 3120*(d^4)^6 by field_simp; ring]
  have he : W^601 = (d^4)^6 * W := by rw [h.DW, ← pow_mul, ← pow_succ]
  have hd := one_le_pow₀ (n := 6) (one_le_pow₀ (n := 4) h.d1)
  linarith only [Nat.lt_floor_add_one (W^602), he, hd,
    pow_le_pow_right₀ h.W1 (by norm_num : 601 ≤ 602),
    mul_le_mul_of_nonneg_left h.large (by positivity : 0 ≤ (d^4)^6)]

private lemma cutAngle {u : ZMod N} (hlo : (H:ℝ) ≤ N) (hu : u ∈ wideRows N H (d^2)) :
    J*(d^4) * X ≤ (d^4)^2 * (N*(u.val:ℝ)) := by
  have hd := h.dp
  have hu' : (H:ℝ)/d^4 ≤ u.val := by
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h.d1 (by decide : 2 ≤ 4))).trans (mem_filter.mp hu).2
  calc
    _ = (d^4)^2 * (H*(H/(d^4))) := by rw [h.cut.Jy, ← h.cut.qx]; field_simp
    _ ≤ _ := by gcongr



omit [NeZero N] in
private lemma cutVariation (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    L + C * (2*Real.pi * (((⌊W^401⌋₊:ℝ)/X)*N)) ≤
      (4*(J*W^2000)/N)*(1/W^1000) := by
  have hw := h.Wp
  have hx := h.cut.xp
  have hy := h.cut.yp
  have hn := hy.trans_le hlo
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hp := Real.pi_pos
  have hC := h.CW
  have hC0 := h.Cp
  have hu : 65*(W + W*2*4*65*W^401) ≤ 4*W^1000 := by
    have he : W^403 = W^402 * W := by rw [← pow_succ]
    have hm : 10^6 ≤ W := by linarith only [h.large]
    have h₁ := le_self_pow₀ h.W1 (by norm_num : 402 ≠ 0)
    have h₂ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ W^402)
    have h₃ := pow_le_pow_right₀ h.W1 (by norm_num : 403 ≤ 1000)
    rw [he] at h₃
    rw [show W*2*4*65*W^401 = 520*W^402 by ring]
    linarith only [h₁,h₂,h₃,show 0 ≤ W^402 by positivity]
  calc
    _ ≤ W*q + W*(2*4*(W^401/X*(65*H))) := by
      have := Nat.floor_le (by positivity : 0 ≤ W^401)
      have := h.Lup.trans (mul_le_mul_of_nonneg_right hC hq.le)
      have := Real.pi_lt_four.le
      gcongr
    _ = (65*(W + W*2*4*65*W^401))*(q/65) := by rw [← h.cut.qx]; field_simp
    _ ≤ 4*W^1000*(q/65) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (4*(J*W^2000)/(65*H))*(1/W^1000) := by rw [h.cut.Jy]; field_simp
    _ ≤ _ := by gcongr

theorem admissible (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    Admissible (bandParams W (d^4) J) X A B (wideRows N H (d^2)) C L (1/W^1000) := by
  have hw := h.Wp
  have hJ := h.cut.Jp
  have hd := h.dp
  exact ⟨one_le_pow₀ (one_le_pow₀ (n := 4) h.d1),h.cutA,h.cutB,h.cutDenom,h.cutNum,
    mul_pos hJ (pow_pos hd _),fun _ hu => h.cutAngle hlo hu,fun _ hu => h.cutOffset hhi hu,
    mul_pos hJ (pow_pos hw _),h.cutVariation hlo hhi⟩


end Erdos470.Elementary.WeightScale
end
