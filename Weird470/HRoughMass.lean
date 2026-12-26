module

public import Weird470.HLoss

/-!
# Harmonic mass and the log-squared weight
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X q z : ℕ} {a b δ h ε C t u K : ℝ} {ξ : ℕ → ℂ}

theorem rough_prefix_le_one (z : ℕ) :
    (∑ n ∈ Icc 1 z, rho z n / n) ≤ 1 := by
  by_cases hz : 1 ≤ z
  · rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩)]
    · simpa only [Nat.cast_one,div_one] using rho_le_one z 1
    intro n hn hne
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rw [rho_zero_small (by omega : 1 < n) hu,zero_div]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hz),sum_empty]; exact zero_le_one

def roughCost (K b δ : ℝ) : ℝ := 2 + K*b/δ

theorem rough_cost_pos (hK : 0 ≤ K) (hb : 0 ≤ b) (hd : 0 < δ) :
    0 < roughCost K b δ := by unfold roughCost; positivity

theorem rough_prefix_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ δ b : ℝ, 0 < δ → δ ≤ b →
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤
      roughCost K b δ := by
  obtain ⟨K,hK,h⟩ := harmonic_upper
  have hK' : 0 < K := by linarith
  refine ⟨K,hK,?_⟩
  intro δ b hd hb
  have hu := harmonic_upper_mass hd hb (by positivity : 0 ≤ K/δ)
  filter_upwards [h δ δ hd le_rfl,hu,neg_power_eventually (by positivity : 0 < δ/3) zero_lt_one,
      eventually_ge_atTop 1] with X h hu hsmall hx
  obtain ⟨R,c,hc⟩ := h
  rw [← band_prefix X δ b _ (by exact_mod_cast hx) hb]
  have h₁ (n : ℕ) (_ : n ∈ band X δ b) :
      rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ divisorSum R c n / n :=
    div_le_div_of_nonneg_right (hc.upper n) (Nat.cast_nonneg _)
  have h₂ := (sum_le_sum h₁).trans (hu _ _ _ hc)
  refine (add_le_add (rough_prefix_le_one _) h₂).trans ?_
  unfold roughCost
  rw [mul_sub,div_mul_cancel₀ _ hd.ne',div_mul_eq_mul_div]
  linarith

theorem rough_prefix_norm (hξ : Twist q ξ) (z n : ℕ) (u : ℝ) :
    ‖siftTwist z ξ n * signal u n‖ ≤ rho z n / n := by
  rw [norm_mul,siftTwist,norm_mul,norm_signal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (rho_nonneg _ _) (hξ.bound _))
    (by positivity)

theorem weightedRough_low (hx : 1 < (X:ℝ)) (_hh : 0 ≤ h) (hξ : Twist q ξ)
    (hb : b ≤ h) (a u : ℝ)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^h⌋₊, rho z n / n) ≤ K) :
    ‖weightedRough X z a b ξ u‖ ≤ h^2 * K := by
  have h₁ := sum_le_sum_of_subset_of_nonneg (band_subset_prefix (x := a) hx.le hb)
    (fun n _ _ => div_nonneg (rho_nonneg z n) (Nat.cast_nonneg (α := ℝ) n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.trans hm) (sq_nonneg h))
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro n hn
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logIndex_nonneg _ _)]
  exact mul_le_mul (pow_le_pow_left₀ (logIndex_nonneg X n)
    ((mem_log_band hx hn).2.2.trans hb) 2) (rough_prefix_norm hξ z n u)
    (norm_nonneg _) (sq_nonneg _)


theorem logIndex_cut (hx : 1 < (X:ℝ)) (a : ℝ) :
    a < logIndex X (cut ((X:ℝ)^a)) := by
  have hp : 0 < (X:ℝ) := by linarith
  rw [logIndex,lt_div_iff₀ (log_pos hx),← log_rpow hp]
  exact log_lt_log (by positivity) (lt_cut _)

theorem logIndex_succ (X : ℕ) {i : ℕ} (hi : 0 < i) :
    logIndex X i ≤ logIndex X (i+1) :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hi)
    (Nat.cast_le.mpr (Nat.le_succ _))) (log_nat_nonnegative _)

theorem band_partial (hx : 1 < (X:ℝ)) (hab : a ≤ b) {j : ℕ}
    (hj : j ∈ Icc (cut ((X:ℝ)^a)) (cut ((X:ℝ)^b))) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Ico (cut ((X:ℝ)^a)) j = band X a y := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  rcases hl.eq_or_lt with he|hl
  · exact ⟨a,le_rfl,hab,by rw [← he,band_eq_block]; rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk : k ∈ band X a b := by
    rw [band_eq_block,block,mem_Ico]
    omega
  obtain ⟨hk',hl',hu'⟩ := mem_log_band hx hk
  refine ⟨logIndex X k,hl'.le,hu',?_⟩
  have hp : 0 < (X:ℝ) := by linarith
  have hpow : (X:ℝ)^logIndex X k = k := by
    rw [rpow_def_of_pos hp,logIndex,mul_div_cancel₀ _ (log_pos hx).ne',
      exp_log (Nat.cast_pos.mpr hk')]
  simp only [band_eq_block,hpow,block,cut,Nat.floor_natCast]

theorem abel_band (f : ℕ → ℂ) (w T : ℕ → ℝ) (hx : 1 < (X:ℝ)) (hab : a ≤ b)
    (hK : 0 ≤ K) (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖∑ n ∈ band X a y, f n‖ ≤ K)
    (hb : |w (cut ((X:ℝ)^b))| ≤ T (cut ((X:ℝ)^b)))
    (hw : ∀ n ∈ band X a b, |w n - w (n+1)| ≤ T n - T (n+1)) :
    ‖∑ n ∈ band X a b, f n * w n‖ ≤ K * T (cut ((X:ℝ)^a)) := by
  rw [band_eq_block]
  apply abel_bound f (fun n => (w n:ℂ)) T (cut_mono (rpow_le_rpow_of_exponent_le hx.le hab)) hK
  · intro j hj
    obtain ⟨y,hy,hy',he⟩ := band_partial hx hab hj
    rw [he]
    exact hf y hy hy'
  · rwa [Complex.norm_real,Real.norm_eq_abs]
  · intro n hn
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hw n (by rwa [band_eq_block])

theorem harmonic_signal (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) :
    harmonic X z a b ξ u = ∑ n ∈ band X a b, siftTwist z ξ n * signal u n := by
  simp only [harmonic,siftTwist,signal,mul_div_assoc]


theorem weightedRough_abel (hx : 1 < (X:ℝ)) (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖harmonic X z a y ξ u‖ ≤ K) :
    ‖weightedRough X z a b ξ u‖ ≤ 2*b^2*K := by
  let w (n : ℕ) := min (b^2) ((logIndex X n)^2)
  let T (n : ℕ) := 2*b^2 - w n
  have he : weightedRough X z a b ξ u =
      ∑ n ∈ band X a b, (siftTwist z ξ n * signal u n) * w n := by
    refine sum_congr rfl (fun n hn => ?_)
    have h₁ : w n = (logIndex X n)^2 :=
      min_eq_right (pow_le_pow_left₀ (logIndex_nonneg X n) (mem_log_band hx hn).2.2 2)
    rw [h₁,Complex.ofReal_pow,mul_comm]
  rw [he,mul_comm _ K]
  have hn (n : ℕ) : 0 ≤ w n := le_min (sq_nonneg _) (sq_nonneg _)
  have hb (n : ℕ) : |w n| ≤ T n := by
    rw [abs_of_nonneg (hn n)]
    unfold T
    linarith only [show w n ≤ b^2 from min_le_left _ _]
  have hw (n : ℕ) (h : n ∈ band X a b) : |w n - w (n+1)| ≤ T n - T (n+1) := by
    have h' : w n ≤ w (n+1) := min_le_min le_rfl
      (pow_le_pow_left₀ (logIndex_nonneg _ _) (logIndex_succ _ (positive_band h)) 2)
    rw [abs_of_nonpos (sub_nonpos.mpr h')]
    unfold T
    linarith
  refine (abel_band _ w T hx hab hK ?_ (hb _) hw).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (hn _)) hK)
  intro y hy hy'
  rw [← harmonic_signal]
  exact hf y hy hy'

theorem harmonic_abel (hx : 1 < (X:ℝ)) (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : ∀ y : ℝ, a ≤ y → y ≤ b → ‖logRough X z a y ξ u‖ ≤ K) :
    ‖harmonic X z a b ξ u‖ ≤ K/a := by
  let w (n : ℕ) := (logIndex X n)⁻¹
  let f (n : ℕ) := (logIndex X n:ℂ) * (siftTwist z ξ n * signal u n)
  have he : harmonic X z a b ξ u = ∑ n ∈ band X a b, f n * w n := by
    rw [harmonic_signal]
    refine sum_congr rfl (fun n hn => ?_)
    have hn' : 0 < logIndex X n := ha.trans (mem_log_band hx hn).2.1
    have h : (logIndex X n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn'.ne'
    unfold f w
    rw [Complex.ofReal_inv,mul_comm (logIndex X n:ℂ),mul_inv_cancel_right₀ h]
  rw [he,div_eq_mul_inv]
  have hb (n : ℕ) : |w n| ≤ w n := (abs_of_nonneg (inv_nonneg.mpr (logIndex_nonneg _ _))).le
  have hw (n : ℕ) (h : n ∈ band X a b) : |w n - w (n+1)| ≤ w n - w (n+1) := by
    have hn : 0 < logIndex X n := ha.trans (mem_log_band hx h).2.1
    have hs := logIndex_succ X (positive_band h)
    exact (abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (hn.trans_le hs) hn).mpr hs))).le
  refine (abel_band f w w hx hab hK hf (hb _) hw).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (ha.trans (logIndex_cut hx a)) ha).mpr (logIndex_cut hx a).le) hK

end Erdos470.Elementary
end
