import LatticeCells

/-!
# Dimensionless parameters for the finite block costs

Use q = H/X, J = H²/X, a = M q and b = H/M, so a b = J.
The scale d absorbs logarithms and R bounds the cell length in units
of a. All estimates in this file are finite inequalities.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

structure CellScale (X H M A B ℓ K : ℕ) (q J a b d R L : ℝ) : Prop where
  x : 1 ≤ (X:ℝ)
  y : 1 ≤ (H:ℝ)
  m : 1 ≤ (M:ℝ)
  dm : d^2 ≤ (M:ℝ)
  qpos : 0 < q
  qx : q*X = H
  Jy : J = H*q
  am : a = M*q
  bm : b*M = H
  Jab : J = a*b
  dlarge : 1 ≤ d
  Rlarge : 1 ≤ R
  alarge : d^2 ≤ a
  blarge : d^2 ≤ b
  small : q*J*R^2*d^6 ≤ 1
  log : logScale X ≤ d
  Aup : (A:ℝ) ≤ 8*a
  Bup : (B:ℝ) ≤ 8*b
  ℓup : (ℓ:ℝ) ≤ a*R
  ℓlow : a*d^4 ≤ (ℓ:ℝ)
  Klow : a*d^4 ≤ (K:ℝ)
  Lip : 0 ≤ L
  Lupper : L ≤ 10^6*q

namespace CellScale

variable {X H M A B ℓ K : ℕ} {q J a b d R L : ℝ}
  (h : CellScale X H M A B ℓ K q J a b d R L)

include h

theorem xp : 0 < (X:ℝ) := zero_lt_one.trans_le h.x
theorem yp : 0 < (H:ℝ) := zero_lt_one.trans_le h.y
theorem mp : 0 < (M:ℝ) := zero_lt_one.trans_le h.m
theorem dp : 0 < d := zero_lt_one.trans_le h.dlarge
theorem Rp : 0 < R := zero_lt_one.trans_le h.Rlarge

theorem a1 : 1 ≤ a := (one_le_pow₀ h.dlarge).trans h.alarge
theorem b1 : 1 ≤ b := (one_le_pow₀ h.dlarge).trans h.blarge
theorem ap : 0 < a := zero_lt_one.trans_le h.a1
theorem bp : 0 < b := zero_lt_one.trans_le h.b1
theorem J1 : 1 ≤ J := by rw [h.Jab]; exact one_le_mul_of_one_le_of_one_le h.a1 h.b1
theorem Jp : 0 < J := zero_lt_one.trans_le h.J1

theorem aJ : a ≤ J := by rw [h.Jab]; exact le_mul_of_one_le_right h.ap.le h.b1
theorem bJ : b ≤ J := by rw [h.Jab]; exact le_mul_of_one_le_left h.bp.le h.a1

theorem power : q*J*R^2 ≤ 1/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.dlarge (by norm_num : 2 ≤ 6))
    (mul_nonneg (mul_nonneg h.qpos.le h.Jp.le) (sq_nonneg R))).trans h.small

theorem density : q*J ≤ 1/d^2 :=
  (le_mul_of_one_le_right (mul_nonneg h.qpos.le h.Jp.le)
    (one_le_pow₀ h.Rlarge : 1 ≤ R^2)).trans h.power

theorem relative : q ≤ 1/d^2 :=
  (le_mul_of_one_le_right h.qpos.le h.J1).trans h.density

theorem radius : q*R ≤ 1/d^2 := by
  have hq := h.qpos
  have hJ := h.Jp
  have hR := h.Rp
  exact (mul_le_mul (le_mul_of_one_le_right hq.le h.J1)
    (le_self_pow₀ h.Rlarge (by norm_num : 2 ≠ 0)) hR.le (by positivity)).trans h.power

theorem height : 2*(H:ℝ)+1 ≤ 3*H := by linarith only [h.y]
theorem A1 : (A:ℝ)+1 ≤ 9*a := by linarith only [h.Aup,h.a1]
theorem B1 : (B:ℝ)+1 ≤ 9*b := by linarith only [h.Bup,h.b1]

theorem area : (A:ℝ)*B ≤ 64*J := by
  have := h.ap
  exact (mul_le_mul h.Aup h.Bup (by positivity) (by positivity)).trans_eq (by rw [h.Jab]; ring)

theorem var : variation 192 L ≤ 10^14*q := by
  unfold variation
  linarith only [h.Lupper,h.qpos]

theorem var0 : 0 ≤ variation 192 L := by
  have := h.Lip
  unfold variation
  positivity

theorem ax : a*X/(M:ℝ)^2 = b := by
  have ht := h.mp
  rw [h.am, mul_assoc, h.qx, ← h.bm]
  field_simp

theorem ay : a ≤ J/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity), h.Jab]
  exact mul_le_mul_of_nonneg_left h.blarge h.ap.le

theorem by_le : b ≤ J/d^2 := by
  have hd := h.dp
  rw [le_div_iff₀ (by positivity), h.Jab, mul_comm]
  exact mul_le_mul_of_nonneg_right h.alarge h.bp.le

theorem Jratio : J ≤ H*(1/d^2) := by
  rw [h.Jy]
  exact mul_le_mul_of_nonneg_left h.relative h.yp.le

theorem Jlength : J*R ≤ H*(1/d^2) := by
  rw [h.Jy, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.radius h.yp.le

theorem d_inv : 1/d^2 ≤ 1/d := by
  exact one_div_le_one_div_of_le h.dp (le_self_pow₀ h.dlarge (by norm_num))

theorem shift_cost : shiftError M A B 192 ≤ 10^40*(H*J/d) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hJ := h.Jp
  have hAB : (A:ℝ)+B+2 ≤ 9*a+9*b := by linarith only [h.A1,h.B1]
  have hJ2 : J^2 ≤ (H:ℝ)*J/d^2 := by
    rw [sq, mul_comm (H:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_one_div] using h.Jratio) hJ.le
  unfold shiftError
  calc
    _ ≤ 9*b * 192^4 * (M*(9*a+9*b) + 4*(8*a)^2*(8*b)) := by
      have := h.Aup
      have := h.Bup
      have := h.B1
      gcongr
    _ = 9 * 192^4 * (9*H*a + 9*H*b + 2048*J^2) := by
      rw [← h.bm, h.Jab]
      ring
    _ ≤ 9 * 192^4 * (9*H*(J/d^2) + 9*H*(J/d^2) + 2048*(H*J/d^2)) := by
      have := h.ay
      have := h.by_le
      gcongr
    _ = (9 * 192^4 * (9+9+2048)) * ((H:ℝ)*J/d^2) := by ring
    _ ≤ _ := by
      have he : d ≤ d^2 := le_self_pow₀ h.dlarge (by norm_num)
      gcongr
      norm_num



theorem slab_cost : slabLoss X H M A B 192 L ≤ 10^40*(H*J/d) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hJ := h.Jp
  have hq := h.qpos
  have hx := h.xp
  have hm := h.mp
  have hV := h.var0
  have hd' := h.dlarge
  have hlog := logScale_pos X
  have hu : (A:ℝ)*X/(M:ℝ)^2+B ≤ 16*b := by
    have ht := h.Aup
    apply le_trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ht (Nat.cast_nonneg _)) (sq_nonneg _)) h.Bup)
    rw [mul_assoc, mul_div_assoc, h.ax]
    exact le_of_eq (by ring)
  have hw : 6 * variation 192 L * (A*(X:ℝ)/(M:ℝ)^2+B) + 192^4/M ≤
      (96*10^14 + 192^4) * (1/d^2) := by
    have hq' : q*b ≤ 1/d^2 := (mul_le_mul_of_nonneg_left h.bJ hq.le).trans h.density
    calc
      _ ≤ 6 * (10^14*q) * (16*b) + 192^4/d^2 := by
        have := h.var
        have := h.dm
        gcongr
      _ = 96*10^14*(q*b) + 192^4*(1/d^2) := by ring
      _ ≤ _ := by rw [add_mul]; gcongr
  have he : b*((M:ℝ)^2/X) = a := by
    rw [sq, ← mul_div_assoc, ← mul_assoc, h.bm, ← h.qx, h.am]
    field_simp
  unfold slabLoss
  calc
    _ ≤ 64*J * (3*H*((96*10^14 + 192^4) * (1/d^2))) +
        8*b*(3*H)*192^4*(2*(M:ℝ)^2/X)*d := by
      have := h.area
      have := h.Bup
      have := h.height
      have := h.log
      gcongr
    _ = (64*3*(96*10^14 + 192^4)) * (H*J/d^2) + (48*192^4) * H * a * d := by
      nth_rw 1 [← he]
      ring
    _ ≤ (64*3*(96*10^14 + 192^4)) * (H*J/d) + (48*192^4) * H * (J/d^2) * d := by
      have := h.ay
      have := le_self_pow₀ h.dlarge (by norm_num : 2 ≠ 0)
      gcongr
    _ = (64*3*(96*10^14 + 192^4) + 48*192^4) * (H*J/d) := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem drift_max : drift X M A B ℓ ≤ 171*J*R^2 := by
  have ha := h.ap
  have hb := h.bp
  have hr := h.Rp
  have h₁ : (ℓ:ℝ)+A ≤ 9*a*R := by
    linarith only [h.ℓup,h.Aup,le_mul_of_one_le_right ha.le h.Rlarge]
  have h₂ : 2+(B:ℝ)+(ℓ:ℝ)*X/(M:ℝ)^2+B ≤ 19*b*R := by
    have ht : (ℓ:ℝ)*X/(M:ℝ)^2 ≤ b*R := by
      have := h.ℓup
      calc
        _ ≤ a*R*X/(M:ℝ)^2 := by gcongr
        _ = _ := by rw [← h.ax]; ring
    linarith only [h.b1, h.Bup, ht, le_mul_of_one_le_right hb.le h.Rlarge]
  unfold drift
  rw [mul_comm (B:ℝ), ← mul_add]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by rw [h.Jab]; ring)

theorem var_drift : variation 192 L * drift X M A B ℓ ≤ 171*10^14*(1/d^2) := by
  have hq := h.qpos
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  have hJ := h.Jp
  have hr := h.Rp
  apply (mul_le_mul h.var h.drift_max hD (by positivity)).trans
  rw [show 10^14*q*(171*J*R^2) = 171*10^14*(q*J*R^2) by ring]
  exact mul_le_mul_of_nonneg_left h.power (by positivity)



private lemma partial_cost :
    ℓ * (((B:ℝ)+1)*192^4 + (2*(H:ℝ)+1)*192^4/M) ≤
      12*192^4 * (H/d^2) := by
  have ha := h.ap
  have hb := h.bp
  have hr := h.Rp
  have hm := h.mp
  calc
    _ ≤ a*R * (9*b*192^4 + 3*H*192^4/M) := by
      have := h.ℓup
      have := h.B1
      have := h.height
      gcongr
    _ = 12*192^4 * (J*R) := by rw [← h.bm, h.Jab]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [mul_one_div] using h.Jlength) (by positivity)

private lemma moving_cost :
    M * (2*((B:ℝ)+1)*variation 192 L*drift X M A B ℓ +
      (2*(H:ℝ)+1)*(variation 192 L*drift X M A B ℓ/M + 192^4*ℓ/(M:ℝ)^2)) ≤
      (21*171*10^14 + 3*192^4) * (H/d^2) := by
  have hb := h.bp
  have hd := h.dp
  have hm := h.mp
  have hv := h.var0
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  have he : (ℓ:ℝ)/M ≤ 1/d^2 := by
    apply le_trans _ h.radius
    rw [div_le_iff₀ hm]
    exact h.ℓup.trans_eq (by rw [h.am]; ring)
  let v := variation 192 L * drift X M A B ℓ
  have hv' : 0 ≤ v := mul_nonneg hv hD
  have hw : v ≤ 171*10^14*(1/d^2) := h.var_drift
  calc
    _ = 2*((B:ℝ)+1)*M*v + (2*(H:ℝ)+1)*(v + 192^4*((ℓ:ℝ)/M)) := by
      unfold v
      field_simp
    _ ≤ 2*(9*b)*M*(171*10^14*(1/d^2)) +
        3*H*(171*10^14*(1/d^2) + 192^4*(1/d^2)) := by
      have := h.height
      have := h.B1
      gcongr
    _ = _ := by rw [← h.bm]; ring

private lemma band_cost :
    M * (4*(M:ℝ)*((B:ℝ)+1)*variation 192 L * logScale X *
      ((1:ℝ)/K + 10000*logScale X/ℓ)) ≤ 36*10^14*10001*(H/d^2) := by
  have ha := h.ap
  have hb := h.bp
  have hd := h.dp
  have hm := h.mp
  have hq := h.qpos
  have hv := h.var0
  have hlog := logScale_pos X
  have hu : (1:ℝ)/K + 10000*logScale X/ℓ ≤ 10001/(a*d^3) := by
    calc
      _ ≤ 1/(a*d^4) + 10000*d/(a*d^4) := by
        have := h.Klow
        have := h.ℓlow
        have := h.log
        gcongr
      _ ≤ _ := by field_simp; linarith only [h.dlarge]
  calc
    _ ≤ M * (4*(M:ℝ)*(9*b)*(10^14*q)*d*(10001/(a*d^3))) := by
      have := h.B1
      have := h.var
      have := h.log
      gcongr
    _ = _ := by rw [h.am, ← h.bm]; field_simp; norm_num

theorem cell_cost : cellLoss X H M A B ℓ K 192 L ≤ 10^40*(H*J/d) := by
  have hd := h.dp
  have hJ := h.Jp
  have hv := h.var0
  have hlog := logScale_pos X
  have hD : 0 ≤ drift X M A B ℓ := by unfold drift; positivity
  unfold cellLoss
  apply (mul_le_mul h.area
    (add_le_add (add_le_add h.partial_cost h.moving_cost) h.band_cost)
    (by positivity) (by positivity)).trans
  calc
    _ = 64 * (12*192^4 + (21*171*10^14 + 3*192^4) + 36*10^14*10001) * (H*J/d^2) := by ring
    _ ≤ _ := by
      have := le_self_pow₀ h.dlarge (by norm_num : 2 ≠ 0)
      gcongr
      norm_num

#print axioms shift_cost
#print axioms slab_cost
#print axioms cell_cost

end CellScale
end PrimeReduction.Lattice
end
