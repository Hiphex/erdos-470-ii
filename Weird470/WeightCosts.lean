module

public import Weird470.WeightReady
public import Weird470.WeightCharges

/-!
# Bounds for the weighted Fourier costs

The retained rows are cut off at H/d². The geometric-sum alternative
uses threshold d⁴, so the reciprocal mass of retained rows is harmless.
The contribution from shorter rows has size proportional to 1/d.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary.WeightScale
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ T : ℕ} {q J a b d W C L : ℝ}

private lemma exp_constant : Real.exp (4*Real.pi) ≤ 10^8 := by
  calc
    _ ≤ Real.exp ((16:ℕ)*1) := by
      rw [Real.exp_le_exp]
      push_cast
      linarith [Real.pi_lt_four]
    _ = Real.exp 1 ^ 16 := Real.exp_nat_mul 1 16
    _ ≤ 3^16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

private lemma strip_width (hW : 1 ≤ W) (hd : d = W^25) :
    ((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (1/W^1000)^2 ≤ 9/d^3 := by
  have hw := zero_lt_one.trans_le hW
  have hu (n : ℕ) : 2*(⌊W^n⌋₊:ℝ)+1 ≤ 3*W^n := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ W^n), one_le_pow₀ (n := n) hW]
  calc
    _ ≤ (W^201*(3*W^401)) * (3*W^602) * (1/W^1000)^2 := by
      have := Nat.floor_le (by positivity : 0 ≤ W^201)
      have := hu 401
      have := hu 602
      gcongr
    _ = 9 / W^796 := by field_simp; ring
    _ ≤ _ := by
      rw [hd,← pow_mul]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hW (by norm_num : 25*3 ≤ 796))

variable (h : WeightScale X H M A B R ℓ T q J a b d W C L)
include h

private lemma relative : q ≤ 1/d^8 := by
  apply h.cut.relative.trans
  rw [h.de,← pow_mul,← pow_mul]
  have := h.Wp
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (((pow_le_pow_right₀ h.W1 (by norm_num)).trans h.WR).trans
      (le_self_pow₀ h.R1 (by norm_num)))

omit [NeZero N] in
private lemma row_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    wRowLoss N (64*W^2*q*d^2) C L (J*d^4) ≤ 10^6 * (W^6*q/d) := by
  have hq := h.cut.qpos
  have hd := h.dp
  have hJ := h.cut.Jp
  have hy := h.cut.yp
  have hn := hy.trans_le hlo
  have hL := h.Lpos
  have hC := h.Cp
  have hw := h.Wp
  have hc := h.CW
  have ht : (2*C*L)/(4*(J*d^4)/N) ≤ 65*W^2/d^2 := by
    rw [div_div_eq_mul_div]
    calc
      _ ≤ 2*W*(W*q)*(65*H)/(4*(J*d^4)) := by
        have := h.Lup.trans (mul_le_mul_of_nonneg_right hc hq.le)
        gcongr
      _ = (2*65/4)*W^2/d^4 := by rw [h.cut.Jy]; field_simp
      _ ≤ _ := by
        have := pow_le_pow_right₀ h.d1 (by norm_num : 2 ≤ 4)
        gcongr
        norm_num
  have hr : J*d^4/(N:ℝ) ≤ 1/d^4 := by
    calc
      _ ≤ J*d^4/(H:ℝ) := by gcongr
      _ = q*d^4 := by rw [h.cut.Jy]; field_simp
      _ ≤ (1/d^8)*d^4 := mul_le_mul_of_nonneg_right h.relative (by positivity)
      _ = _ := by field_simp
  have hp := Real.pi_pos
  unfold wRowLoss
  calc
    _ ≤ 64*W^2*q*d^2*(65*W^2/d^2)^2 + 64*W^2*q*d^2*(2*4*(1/d^4))*W^4 := by
      have := Real.pi_lt_four.le
      gcongr
    _ = (64*65^2+64*2*4)*(W^6*q/d^2) := by field_simp
    _ ≤ _ := by
      have := le_self_pow₀ h.d1 (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

private lemma grid_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    wGridLoss (wideRows N H (d^2)) (64*W^2*J/d) (64*W^2*q*d^2) C L (J*d^4) ≤
      10^7 * (W^6*J/d) := by
  have hd := h.dp
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hc := h.Cp
  have hw := h.Wp
  rw [wGridLoss]
  calc
    _ ≤ (64*W^2*J/d)*W^4 + 2*H * (10^6 * (W^6*q/d)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h.CW _) (by positivity))
        ((mul_le_mul_of_nonneg_left (h.row_cost hlo hhi) (by positivity)).trans
          (mul_le_mul_of_nonneg_right wideRows_card (by positivity)))
    _ = (64+2*10^6)*(W^6*J/d) := by rw [h.cut.Jy]; ring
    _ ≤ _ := by gcongr; norm_num

private lemma background :
    (3*(C+1)*A*B/d^4) * (∑ u ∈ wideRows N H (d^2), (u.val:ℝ)⁻¹) * C^4 ≤
      10^3 * (W^6*J/d) := by
  have hd := h.dp
  have hJ := h.cut.Jp
  have hc := h.Cp
  have hw := h.Wp
  rw [mul_assoc (3*(C+1))]
  calc
    _ ≤ (3*W^2*(64*J)/d^4)*(2*d^2)*W^4 := by
      have := h.Cup.trans (le_self_pow₀ h.W1 (by norm_num : 2 ≠ 0))
      have := h.cut.area
      have := wide_reciprocal (N := N) h.cut.yp hd
      have := h.CW
      gcongr
    _ = (3*64*2)*(W^6*J/d^2) := by field_simp
    _ ≤ _ := by
      have := le_self_pow₀ h.d1 (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

omit [NeZero N] in
private lemma strip_cost (hhi : (N:ℝ) ≤ 65*H) :
    64*W^2*q*d^2 * (((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (Real.exp (4*Real.pi) * ((1/W^1000)^2 * (N * C^2)))) ≤ 10^19*(W^6*J/d) := by
  have hq := h.cut.qpos
  have hJ := h.cut.Jp
  have hd := h.dp
  have he := Real.exp_pos (4*Real.pi)
  have hw := h.Wp
  have hc := h.Cp
  calc
    _ = 64*W^2*q*d^2 * ((((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
          (1/W^1000)^2) * (Real.exp (4*Real.pi) * (N * C^2))) := by ring
    _ ≤ 64*W^2*q*d^2 * (9/d^3 * (10^8 * (65*H * W^4))) := by
      have := strip_width h.W1 h.de
      have := exp_constant
      have := (pow_le_pow_left₀ hc.le h.CW 2).trans (pow_le_pow_right₀ h.W1 (by norm_num : 2 ≤ 4))
      gcongr
    _ = (64*9*10^8*65)*(W^6*J/d) := by rw [h.cut.Jy]; field_simp
    _ ≤ _ := by gcongr; norm_num

theorem hyper_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    N * wHyperLoss (bandParams W (d^4) J) (wideRows N H (d^2)) A B (d^4)
      (C+1) (64*W^2*J/d) (64*W^2*q*d^2) C L (1/W^1000) ≤
        10^30 * (W^6*H*J/d) := by
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  apply (mul_le_mul_of_nonneg_left (add_le_add (h.grid_cost hlo hhi)
    (add_le_add (h.background (N := N)) (h.strip_cost hhi))) (Nat.cast_nonneg N)).trans
  calc
    _ ≤ 65*H * (10^7*(W^6*J/d) + (10^3*(W^6*J/d) + 10^19*(W^6*J/d))) := by gcongr
    _ = (65*(10^7 + (10^3 + 10^19))) * (W^6*H*J/d) := by ring
    _ ≤ _ := by gcongr; norm_num


theorem total_cost (hN : N = 64*H+1) :
    weightedCost (bandParams W (d^4) J) N X H M A B R ℓ ℓ C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) ≤ 10^40 * (W^6*H*J/d) := by
  obtain ⟨hlo,hhi⟩ := h.cut.group_size hN
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  have he : H*J/d ≤ W^6*H*J/d := by
    have hh : (H:ℝ) ≤ W^6*H := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.W1)
    gcongr
  unfold weightedCost
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (h.cells_cost.trans he) (h.slab.trans he)) (h.hyper_cost hlo hhi))
    (by norm_num : (0:ℝ) ≤ 4)) (h.shift.trans he)).trans
  have : 0 ≤ W^6*H*J/d := by positivity
  linarith only [this]

theorem fourth_cost (hN : N = 64*H+1) :
    72 * C^4 * X * H * weightedCost (bandParams W (d^4) J) N X H M A B R ℓ ℓ C L (d^4) d
      (64*W^2*J/d) (64*W^2*q*d^2) (1/W^1000) ≤ ((H:ℝ)/W^2)^4 := by
  have hJ := h.cut.Jp
  have hd := h.dp
  have hw := h.Wp
  have hc := h.Cp
  have hx := h.cut.xp
  have hy := h.cut.yp
  apply (mul_le_mul_of_nonneg_left (h.total_cost hN)
    (show 0 ≤ 72*C^4*X*H by positivity)).trans
  calc
    _ ≤ 72*W^4*X*H*(10^40*(W^6*H*J/d)) := by have := h.CW; gcongr
    _ = (72*10^40 / W^7)*((H:ℝ)/W^2)^4 := by
      rw [h.de,h.cut.Jy,← h.cut.qx]
      have := h.cut.qpos
      field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_left (by positivity)
      rw [div_le_one (by positivity)]
      exact (show 72*10^40 ≤ W by linarith only [h.large]).trans
        (le_self_pow₀ h.W1 (by norm_num))



end Erdos470.Elementary.WeightScale
end
