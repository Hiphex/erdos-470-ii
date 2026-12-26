module

public import Weird470.HTwist

/-!
# Summation by parts and harmonic weights
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b : ℕ} {A : ℝ}

/-- Variation majorant formulation of summation by parts. -/
theorem abel_bound (z w : ℕ → ℂ) (T : ℕ → ℝ) (hab : a ≤ b) (hA : 0 ≤ A)
    (hz : ∀ j ∈ Icc a b, ‖∑ i ∈ Ico a j, z i‖ ≤ A)
    (hb : ‖w b‖ ≤ T b)
    (hw : ∀ i ∈ Ico a b, ‖w i - w (i+1)‖ ≤ T i - T (i+1)) :
    ‖∑ i ∈ Ico a b, z i * w i‖ ≤ A * T a := by
  let S (j : ℕ) := ∑ i ∈ Ico a j, z i
  have he : (∑ i ∈ Ico a b, z i * w i) = S b * w b +
      ∑ i ∈ Ico a b, S (i+1) * (w i - w (i+1)) := by
    have h := sum_Ico_sub (fun i => S i * w i) hab
    rw [show S a = 0 by simp [S],zero_mul,sub_zero] at h
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have hS : S (i+1) = S i + z i := sum_Ico_succ_top (mem_Ico.mp hi).1 z
    rw [hS]
    ring
  rw [he]
  have hu : ‖S b * w b‖ ≤ A * T b := by
    rw [norm_mul]
    exact mul_le_mul (hz _ (mem_Icc.mpr ⟨hab,le_rfl⟩)) hb (norm_nonneg _) hA
  have hv : ‖∑ i ∈ Ico a b, S (i+1) * (w i - w (i+1))‖ ≤
      ∑ i ∈ Ico a b, A * (T i - T (i+1)) := by
    refine norm_sum_le_of_le _ (fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_mul (hz _ (mem_Icc.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)))
      (hw _ hi) (norm_nonneg _) hA
  refine (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq ?_)
  have ht := sum_Ico_sub (fun i => -T i) hab
  simp only [neg_sub_neg] at ht
  rw [← mul_sum,ht]
  ring

theorem reciprocal_step {i : ℕ} (hi : 0 < i) :
    ‖(i:ℂ)⁻¹ - ((i+1:ℕ):ℂ)⁻¹‖ = (i:ℝ)⁻¹ - ((i+1:ℕ):ℝ)⁻¹ := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have hq : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ _
  have hr := (inv_le_inv₀ (hp.trans_le hq) hp).mpr hq
  rw [← abs_of_nonneg (sub_nonneg.mpr hr), ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

theorem abel_reciprocal (z : ℕ → ℂ) (hab : a ≤ b) (ha : 0 < a) (hA : 0 ≤ A)
    (hz : ∀ j ∈ Icc a b, ‖∑ i ∈ Ico a j, z i‖ ≤ A) :
    ‖∑ i ∈ Ico a b, z i / i‖ ≤ A / a := by
  simp only [div_eq_mul_inv]
  exact abel_bound z (fun i => (i:ℂ)⁻¹) (fun i => (i:ℝ)⁻¹) hab hA hz
    (by rw [norm_inv, Complex.norm_natCast]) (fun i hi =>
      (reciprocal_step (ha.trans_le (mem_Ico.mp hi).1)).le)


theorem LogSaved.twist_block {X q : ℕ} {N T v κ : ℝ} (h : LogSaved X N v κ)
    (hq : 0 < q) {ξ : ℕ → ℂ} (hξ : Twist q ξ) (hX : 1 ≤ X)
    (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N) :
    ‖∑ n ∈ block N T, ξ n * phase (v * log (n:ℝ)) / n‖ ≤ q / (X:ℝ)^κ := by
  have hn : 0 < N := by linarith
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hcut := hn.trans (lt_cut N)
  have hbound (j : ℕ) (hj : j ∈ Icc (cut N) (cut T)) :
      ‖∑ n ∈ Ico (cut N) j, ξ n * phase (v * log (n:ℝ))‖ ≤ q * (N / (X:ℝ)^κ) :=
    h.twist hq hξ (lt_cut N).le
      ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (by linarith [cut_le (hn.le.trans hT)]))
  exact (abel_reciprocal _ (cut_mono hT) (Nat.cast_pos.mp hcut) (by positivity) hbound).trans
    ((div_le_div_of_nonneg_left (by positivity) hn (lt_cut N).le).trans_eq (by field_simp))

theorem log_harmonic_saved {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop, ∀ N T v : ℝ, (X:ℝ)^a ≤ N → N ≤ T →
      (X:ℝ)^b ≤ |v| → |v| ≤ (X:ℝ)^C → ∀ q : ℕ, 0 < q → ∀ ξ : ℕ → ℂ, Twist q ξ →
      ‖∑ n ∈ block N T, ξ n * phase (v * log (n:ℝ)) / n‖ ≤
        (1 + log T/log 2) * (q / (X:ℝ)^κ) := by
  obtain ⟨κ,hκ,h⟩ := log_saved ha hb C
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X h hX
  intro N T v hN hT hv hv' q hq ξ hξ
  have hn := (one_le_rpow (show (1:ℝ) ≤ X by exact_mod_cast hX) ha.le).trans hN
  simpa only [mul_zero,zero_div,add_zero] using dyadic_sum_log
    (F := fun n => ξ n * phase (v * log (n:ℝ)) / n)
    (B := q/(X:ℝ)^κ) (C := 0) (by positivity) le_rfl hn hT (by
      intro D L hd hl _ hu
      rw [zero_div,add_zero]
      exact (h _ _ (hN.trans hd) hv hv').twist_block hq hξ hX (hn.trans hd) hl hu)

end Erdos470.Elementary
end
