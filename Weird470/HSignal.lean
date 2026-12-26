module

public import Weird470.HPeriod

/-!
# Harmonic phase variation and a discrete primitive

For low frequencies the phase difference is approximated to second order
in the logarithmic increment. The errors are bounded by a telescoping series.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b n : ℕ} {u N T : ℝ}

theorem log_increment {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ x⁻¹ := by
  have hp : 0 < x+1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hx hp)
  have hu := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hx.ne' hp.ne', show x / (x+1) = 1 - (x+1)⁻¹ by field_simp; ring] at hl
  rw [log_div hp.ne' hx.ne', add_div,div_self hx.ne',one_div] at hu
  exact ⟨by linarith, by linarith⟩

theorem log_increment_nat (hn : 0 < n) :
    ((n+1:ℕ):ℝ)⁻¹ ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) ∧
    log ((n+1:ℕ):ℝ) - log (n:ℝ) ≤ (n:ℝ)⁻¹ := by
  rw [Nat.cast_add, Nat.cast_one]
  exact log_increment (Nat.cast_pos.mpr hn)

theorem reciprocal_drop (hn : 0 < n) :
    (n:ℝ)⁻¹ * ((n+1:ℕ):ℝ)⁻¹ = (n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹ := by
  rw [Nat.cast_add, Nat.cast_one]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem reciprocal_ico_bound (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Ico a b, (n:ℝ)⁻¹) ≤ log (b:ℝ) - log (a:ℝ) + (a:ℝ)⁻¹ := by
  let f := fun n : ℕ => log (n:ℝ) - (n:ℝ)⁻¹
  have h (n : ℕ) (hn : n ∈ Ico a b) : (n:ℝ)⁻¹ ≤ f (n+1) - f n := by
    unfold f
    linarith [(log_increment_nat (ha.trans_le (mem_Ico.mp hn).1)).1]
  have hs := sum_le_sum h
  rw [sum_Ico_sub f hab] at hs
  unfold f at hs
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) b)]

theorem reciprocal_block_bound (hn : 0 < N) (ht : N ≤ T) :
    (∑ n ∈ block N T, (n:ℝ)⁻¹) ≤ log T - log N + 2/N := by
  have ha := hn.trans (lt_cut N)
  have hu := hn.trans_le ht
  have h₁ := log_le_log hn (lt_cut N).le
  have h₂ := log_le_log (hu.trans (lt_cut T)) (cut_le hu.le)
  have h₃ := (inv_le_inv₀ ha hn).mpr (lt_cut N).le
  have h₄ := (inv_le_inv₀ hu hn).mpr ht
  refine (reciprocal_ico_bound (Nat.cast_pos.mp ha) (cut_mono ht)).trans ?_
  rw [div_eq_mul_inv]
  linarith [(log_increment hu).2]

theorem phase_lip (x y : ℝ) : ‖phase x - phase y‖ ≤ 8 * |x-y| := by
  rw [show phase x - phase y = (phase (x-y) - 1) * phase y by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel],norm_mul,norm_phase,mul_one]
  exact (norm_phase_sub_one_le _).trans
    (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _))


theorem signal_variation (u : ℝ) (hn : 0 < n) :
    ‖signal u n - signal u (n+1)‖ ≤
      (1+8*|u|) * (n:ℝ)⁻¹ - (1+8*|u|) * ((n+1:ℕ):ℝ)⁻¹ := by
  let x := u*log (n:ℝ)
  let y := u*log ((n+1:ℕ):ℝ)
  have hd := log_increment_nat hn
  have h₀ : 0 ≤ log ((n+1:ℕ):ℝ) - log (n:ℝ) := (by positivity : 0 ≤ ((n+1:ℕ):ℝ)⁻¹).trans hd.1
  have hp : ‖phase x - phase y‖ ≤ 8 * (|u| * (n:ℝ)⁻¹) := by
    refine (phase_lip x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [abs_sub_comm]
    unfold x y
    rw [← mul_sub, abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _)
  rw [show signal u n - signal u (n+1) =
      phase x * ((n:ℂ)⁻¹ - ((n+1:ℕ):ℂ)⁻¹) + (phase x - phase y) * ((n+1:ℕ):ℂ)⁻¹ by
    unfold signal x y
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_phase, one_mul, reciprocal_step hn, norm_mul, norm_inv,Complex.norm_natCast]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (by positivity))).trans_eq ?_
  linear_combination 8*|u| * reciprocal_drop hn

theorem signal_abel (u : ℝ) (z : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hn : 0 < N) (ht : N ≤ T)
    (hz : ∀ j ∈ Icc (cut N) (cut T), ‖∑ i ∈ Ico (cut N) j, z i‖ ≤ A) :
    ‖∑ n ∈ block N T, z n * signal u n‖ ≤ A * (1+8*|u|) / N := by
  have hu := hn.trans (lt_cut N)
  have ha : 0 < cut N := Nat.cast_pos.mp hu
  refine (abel_bound z (signal u) (fun n => (1+8*|u|)*(n:ℝ)⁻¹)
    (cut_mono ht) hA hz ?_ ?_).trans ?_
  · rw [norm_signal]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact fun n h => signal_variation u (ha.trans_le (mem_Ico.mp h).1)
  · rw [← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hn (lt_cut N).le

theorem sieve_abel {q R : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} (hq : 0 < q) (hξ : Twist q ξ)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖sieveSum N T R c ξ u - sieveMean q R c ξ * ∑ n ∈ block N T, signal u n‖ ≤
      10*(q:ℝ)*R * (1+8*|u|)/N := by
  have ha : 1 ≤ cut N := Nat.cast_pos.mp (hn.trans (lt_cut N))
  have h := signal_abel u (fun n => (divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)
    (show 0 ≤ 10*(q:ℝ)*R by positivity) hn ht (fun j hj =>
      sieve_discrepancy_nat hq hξ hm ha (mem_Icc.mp hj).1)
  rw [sieveSum,mul_sum,← sum_sub_distrib]
  simpa only [sub_mul,mul_assoc] using h


private theorem exp_defect {A : ℂ} {d r s : ℝ}
    (hd : 0 ≤ d) (hr : d ≤ r) (hs : s ≤ d) (h₁ : ‖A‖ * r ≤ 1)
    (h₂ : r^2 ≤ 2*(r-s)) :
    ‖A * (r:ℂ) - (Complex.exp (A*(d:ℂ)) - 1)‖ ≤ 3*(1+‖A‖)^2*(r-s) := by
  have hp := hd.trans hr
  have hh : ‖A*(d:ℂ)‖ ≤ ‖A‖ * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have he := (Complex.norm_exp_sub_one_sub_id_le (hh.trans h₁)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  rw [mul_pow] at he
  have h₃ := he.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have hu : ‖A * (r:ℂ) - A * (d:ℂ)‖ ≤ ‖A‖*(r-s) := by
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hs) (norm_nonneg _)
  have h := (norm_sub_le _ _).trans (add_le_add hu h₃)
  rw [sub_sub_sub_cancel_right] at h
  refine h.trans ?_
  rw [← mul_assoc (‖A‖^2), ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A]) (sub_nonneg.mpr (hs.trans hr))

private def logFreq (u : ℝ) : ℂ := 2*(π:ℂ)*Complex.I*(u:ℂ)

private theorem logFreq_bound (u : ℝ) : |u| ≤ ‖logFreq u‖ ∧ ‖logFreq u‖ ≤ 8*|u| := by
  simp only [logFreq, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos pi_pos]
  constructor
  · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [two_le_pi])
  · exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

private theorem log_phase_exp (u x : ℝ) :
    phase (u*x) = Complex.exp (logFreq u * (x:ℂ)) := by
  simp only [phase, Complex.ofReal_mul, logFreq, mul_assoc]

private theorem phase_defect (hn : 0 < n) (hu : ‖logFreq u‖ ≤ (n:ℝ)) :
    ‖logFreq u * signal u n -
      (phase (u * log ((n+1:ℕ):ℝ)) - phase (u * log (n:ℝ)))‖ ≤
      3*(1+‖logFreq u‖)^2 * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  let d := log ((n+1:ℕ):ℝ) - log (n:ℝ)
  have he : phase (u * log ((n+1:ℕ):ℝ)) =
      Complex.exp (logFreq u * (d:ℂ)) * phase (u * log (n:ℝ)) := by
    rw [← log_phase_exp, ← phase_add, ← mul_add, sub_add_cancel]
  obtain ⟨hl,hr⟩ := log_increment_nat hn
  have hh := exp_defect (A := logFreq u) (d := d) (by
    exact (show 0 ≤ ((n+1:ℕ):ℝ)⁻¹ by positivity).trans hl) hr hl
    (by rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]; exact hu)
    (by
      rw [← reciprocal_drop hn,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith)
  rw [he,signal,show logFreq u * (phase (u*log (n:ℝ)) / n) -
      (Complex.exp (logFreq u * (d:ℂ)) * phase (u * log (n:ℝ)) - phase (u*log (n:ℝ))) =
      (logFreq u * (((n:ℝ)⁻¹):ℂ) - (Complex.exp (logFreq u*(d:ℂ)) - 1)) *
        phase (u*log (n:ℝ)) by push_cast; ring,
    norm_mul,norm_phase,mul_one]
  simpa only [Complex.ofReal_inv] using hh


theorem signal_modulated (hn : 1 ≤ N) (ht : N ≤ T) (hu : (1+8*|u|)^2 ≤ N) :
    |u| * ‖∑ n ∈ block N T, signal u n‖ ≤ 5 := by
  let a := cut N
  let b := cut T
  let L := logFreq u
  let F (n : ℕ) := phase (u*log (n:ℝ))
  have ha : 0 < (a:ℝ) := by unfold a; linarith [lt_cut N]
  have hab : a ≤ b := cut_mono ht
  have hL : (1+‖L‖)^2 ≤ (a:ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (logFreq_bound u).2) 2).trans (hu.trans (lt_cut N).le)
  have h₁ : ‖L‖ ≤ (a:ℝ) := by nlinarith [norm_nonneg L]
  have hd : ‖∑ n ∈ Ico a b, (L * signal u n - (F (n+1) - F n))‖ ≤
      ∑ n ∈ Ico a b, 3*(1+‖L‖)^2 * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
    apply norm_sum_le_of_le
    intro n h
    exact phase_defect ((Nat.cast_pos.mp ha).trans_le (mem_Ico.mp h).1)
      (h₁.trans (Nat.cast_le.mpr (mem_Ico.mp h).1))
  have hs := sum_Ico_sub (fun i => -(i:ℝ)⁻¹) hab
  simp only [neg_sub_neg] at hs
  rw [sum_sub_distrib, ← mul_sum, sum_Ico_sub F hab, ← mul_sum, hs] at hd
  have h₃ : ‖L * ∑ n ∈ Ico a b, signal u n‖ ≤ 5 := by
    have h₄ : 3*(1+‖L‖)^2 * ((a:ℝ)⁻¹ - (b:ℝ)⁻¹) ≤ 3 := by
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ ha]
      linarith
    have h₅ := norm_sub_le (F b) (F a)
    simp only [F,norm_phase] at h₅
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (hd.trans h₄) h₅).trans_eq (by norm_num))
  rw [norm_mul] at h₃
  exact (mul_le_mul_of_nonneg_right (logFreq_bound u).1 (norm_nonneg _)).trans h₃

theorem signal_trivial (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖∑ n ∈ block N T, signal u n‖ ≤ log T - log N + 2/N := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_signal] using (show (∑ n ∈ block N T, ‖signal u n‖) ≤ log T - log N + 2/N by
    simpa only [norm_signal] using reciprocal_block_bound hn ht)

end Erdos470.Elementary
end
