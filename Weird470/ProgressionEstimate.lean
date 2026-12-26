module

public import Weird470.ProgressionFinite
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Progressions for the triangular smoothing test

The square of the discrepancy multiplied by B⁴ costs
10⁷ X^1.9 H logScale(X)^6. The assumed lower bounds for B and H
leave a power of X to absorb all logarithms.
-/

@[expose] public section

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A B : ℕ} {ε : ℝ}

private lemma logs_small (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    10^7 * (logScale X)^8 ≤ ε^2 * (X:ℝ)^(0.08:ℝ) := by
  let δ := min 1 (ε^2/(10^7*5^8))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<0.01)).bound hδ),
    ht.eventually (eventually_ge_atTop 3)] with X h hx
  change (3:ℝ) ≤ X at hx
  have hx' : 1 < (X:ℝ) := by linarith
  have hl : 1 ≤ log (X:ℝ) :=
    (by linarith only [log_three_gt_d9] : (1:ℝ) ≤ log 3).trans (log_le_log (by norm_num) hx)
  have hl' : logScale X ≤ 5 * log (X:ℝ) := by
    have he := log_le_log (by positivity : 0 < 2*(X:ℝ)+2)
      (by linarith : 2*(X:ℝ)+2 ≤ 4*X)
    rw [log_mul (by norm_num) (by positivity)] at he
    unfold logScale
    linarith only [hl,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  change ‖log (X:ℝ)‖ ≤ δ*‖(X:ℝ)^(0.01:ℝ)‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (log_pos hx'),abs_of_pos (by positivity)] at h
  have hpow : δ^8 ≤ δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 8)
  have hδ' : 10^7 * (5*δ)^8 ≤ ε^2 := by
    rw [mul_pow,← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hpow.trans (min_le_right _ _))
  have hlog := logScale_pos X
  calc
    _ ≤ 10^7 * (5 * (δ*(X:ℝ)^(0.01:ℝ)))^8 := by
      have := hl'.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤5))
      gcongr
    _ = 10^7 * (5*δ)^8 * (X:ℝ)^(0.08:ℝ) := by
      rw [← mul_assoc (5:ℝ),mul_pow (5*δ),← rpow_mul_natCast (by positivity),
        show (0.01:ℝ)*(↑(8:ℕ):ℝ) = 0.08 by norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ' (by positivity)

private lemma sample_simplify (hx : 1 < (X:ℝ)) (hq : (Q:ℝ) ≤ (X:ℝ)^(0.38:ℝ))
    (hh : (X:ℝ)^(0.665:ℝ) ≤ H) (hH : (H:ℝ) ≤ (X:ℝ)^(2/3:ℝ)) :
    (2*logScale X)^2 * sampleBudget X H Q ≤
      10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 := by
  have hl := logScale_ge X
  have hl' := logScale_pos X
  have hp := (one_le_rpow hx.le (by norm_num : (0:ℝ)≤0.665)).trans hh
  have hh' : (H:ℝ) ≤ ((X:ℝ)^(0.38:ℝ))^2 := by
    rw [← rpow_mul_natCast (by positivity)]
    exact hH.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  have hs : 4*(H:ℝ)+1 + 2*(Q:ℝ)^2*logScale X ≤
      7*((X:ℝ)^(0.38:ℝ))^2*logScale X := by
    have ha := hh'.trans (le_mul_of_one_le_right (sq_nonneg _) hl)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2) hl'.le
    linarith only [hp,ha,hb]
  have hz : 4*(H:ℝ)+1 ≤ 5*H := by linarith only [hp]
  have he : ((X:ℝ)^(0.38:ℝ))^5 = (X:ℝ)^(1.9:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  unfold sampleBudget
  calc
    _ ≤ (2*logScale X)^2 * ((((X:ℝ)^(0.38:ℝ))^3*(logScale X)^3) *
        ((5*H*192^2) * (7*((X:ℝ)^(0.38:ℝ))^2*logScale X))) := by gcongr
    _ = (4*5*192^2*7) * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 := by rw [← he]; ring
    _ ≤ _ := by gcongr; norm_num

private lemma sample_target (hε : 0 < ε) (hx : 1 < (X:ℝ))
    (hl : 10^7 * (logScale X)^8 ≤ ε^2 * (X:ℝ)^(0.08:ℝ))
    (hh : (X:ℝ)^(0.665:ℝ) ≤ H) (hb : (X:ℝ)^(0.33:ℝ) ≤ B) :
    10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 ≤
      ((B:ℝ)^2 * (ε*H/log (X:ℝ)))^2 := by
  have hlog := log_pos hx
  have hls : log (X:ℝ) ≤ logScale X := by
    unfold logScale
    exact (log_le_log (by positivity) (by linarith : (X:ℝ) ≤ 2*X+2)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hpow : (X:ℝ)^(1.9:ℝ) * (X:ℝ)^(0.08:ℝ) ≤ (B:ℝ)^4 * H := by
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 4) hh
      (by positivity) (by positivity))
    rw [← rpow_mul_natCast (by positivity),← rpow_add (by positivity),← rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < log (X:ℝ)^2 by positivity)
  calc
    _ ≤ 10^7 * (X:ℝ)^(1.9:ℝ) * H * (logScale X)^6 * (logScale X)^2 := by gcongr
    _ = (X:ℝ)^(1.9:ℝ) * H * (10^7 * (logScale X)^8) := by ring
    _ ≤ (X:ℝ)^(1.9:ℝ) * H * (ε^2 * (X:ℝ)^(0.08:ℝ)) := by gcongr
    _ = ((X:ℝ)^(1.9:ℝ) * (X:ℝ)^(0.08:ℝ)) * (ε^2 * H) := by ring
    _ ≤ (B:ℝ)^4 * H * (ε^2 * H) := by gcongr
    _ = _ := by field_simp


theorem progression_estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B : ℕ,
      Scale X H A → (X:ℝ)^(0.665:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(2/3:ℝ) →
      (X:ℝ)^(0.33:ℝ) ≤ B → 0 < B → 2*B ≤ A+2 → A+1 ≤ 3*B →
      let g := test X H A (triangle B)
      ∑ q ∈ Icc 1 ⌊(X:ℝ)^(0.38:ℝ)⌋₊, (q.divisors.card:ℝ) *
        |(∑ n ∈ outer X H with q ∣ n, g n) - (∑ n ∈ outer X H, g n)/q| ≤
          ε*H/log (X:ℝ) := by
  filter_upwards [logs_small hε] with X hl
  intro H A B hs hh hH hB hb ha ha'
  let Q := ⌊(X:ℝ)^(0.38:ℝ)⌋₊
  have hx := hs.pos
  have hq : (Q:ℝ) ≤ (X:ℝ)^(0.38:ℝ) := Nat.floor_le (by positivity)
  have hQ : Q ≤ 2*X+2 := by
    have he := hq.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.38:ℝ) ≤ 1))
    rw [rpow_one,Nat.cast_le] at he
    omega
  have hlog := log_pos hx
  have he := (progression_finite hs hb ha ha' hQ).trans ((sample_simplify hx hq hh hH).trans
    (sample_target hε hx hl hh hB))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (B:ℝ)^2)
  exact le_of_sq_le_sq he (by positivity)


end Erdos470.Elementary
end
