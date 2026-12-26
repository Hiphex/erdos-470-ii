module

public import Weird470.HDyadic

/-!
# Kernel for the second large value estimate

For small frequencies relative to the block we use one monotone arc.
For larger frequencies the second derivative estimate suffices.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {N T v : ℝ}

private theorem kernel_rise (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) :
    Rise (block N T) (inc (fun i => -v * log (i:ℝ)))
      ((√v / (3*N))^2) (2*v/N) := by
  have hp : 0 < N := by linarith
  rw [div_pow, sq_sqrt hv.le, show 2*v/N = v/N^2*(3*N-N) by field_simp; ring]
  exact (db_neg_log v N (3*N) hv.le hp).rise (lt_cut N).le
    (by linarith [cut_le (hp.le.trans hT)]) (by positivity) (by positivity)

private theorem kernel_arc (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : v ≤ N/2) :
    Arc (block N T) (residue (fun i => -v * log (i:ℝ)) 0) (v/(3*N)) := by
  have hp : 0 < N := by linarith
  have hq : 0 < v/(3*N) := by positivity
  have hm (i : ℕ) (hi : i ∈ block N T) :
      -(v/N) ≤ residue (fun i => -v * log (i:ℝ)) 0 i ∧
      residue (fun i => -v * log (i:ℝ)) 0 i ≤ -(v/(3*N)) := by
    obtain ⟨hl, hu⟩ := (mem_block hp.le (hp.le.trans hT)).mp hi
    have hs := (db_neg_log_first v N (3*N) hv.le hp).slope hl.le
      (show (i:ℝ)+1 ≤ 3*N by linarith) (by linarith)
    simpa only [residue, inc, Int.cast_zero, sub_zero, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_left, mul_one] using hs
  constructor
  · intro i hi
    obtain ⟨hl, hu⟩ := hm i hi
    rw [abs_of_neg (hu.trans_lt (neg_neg_of_pos hq))]
    exact ⟨by linarith,by linarith [show v/N ≤ 1/2 from (div_le_iff₀ hp).mpr (by linarith)]⟩
  · intro i hi j hj
    exact mul_pos_of_neg_of_neg
      ((hm _ hi).2.trans_lt (neg_neg_of_pos hq)) ((hm _ hj).2.trans_lt (neg_neg_of_pos hq))
  · intro i hi j hj hij
    exact sub_le_sub ((kernel_rise hN hT hT' hv).mono (by positivity) _ hi _ hj hij) le_rfl

private theorem kernel_lo (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : v ≤ N/2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤ 21/v := by
  have hp : 0 < N := by linarith
  have h := arc_coarse (by positivity) (by positivity) (by positivity)
    (reciprocal_block_amp hp hT) (kernel_arc hN hT hT' hv hv')
  have h₁ := dyadic_card hN hT hT'
  refine h.trans ?_
  unfold block at h₁
  field_simp
  linarith

private theorem kernel_hi (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 < v) (hv' : N/2 ≤ v) (hv'' : v ≤ N^2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤ 306*√v/N := by
  have hp : 0 < N := by linarith
  have hq : 0 < √v := sqrt_pos.mpr hv
  have hr : √v / (3*N) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt hv.le]
  have h := second_simple (by positivity) hr (by positivity) (by positivity) (by positivity)
    (reciprocal_block_amp hp hT) (kernel_rise hN hT hT' hv) (dyadic_card hN hT hT')
  refine h.trans ?_
  field_simp
  nlinarith [sq_sqrt hv.le]


private theorem kernel_block (hN : 1 ≤ N) (hT : N ≤ T) (hT' : T ≤ 2*N)
    (hv : 0 ≤ v) (hv' : v ≤ N^2) :
    ‖∑ i ∈ block N T, (i:ℂ)⁻¹ * phase (-v * log (i:ℝ))‖ ≤
      42 / (1+v) + 306*√v/N := by
  have hp : 0 < N := by linarith
  by_cases h : v ≤ 1
  · refine (dyadic_trivial hN hT hT' _).trans ?_
    exact (show (3:ℝ) ≤ 42/(1+v) from (le_div_iff₀ (by positivity)).mpr (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))
  have hv₀ : 0 < v := by linarith
  rcases le_total v (N/2) with hl | hu
  · refine (kernel_lo hN hT hT' hv₀ hl).trans ?_
    exact (show 21/v ≤ 42/(1+v) from (div_le_div_iff₀ hv₀ (by positivity)).mpr
      (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · exact (kernel_hi hN hT hT' hv₀ hu hv').trans (le_add_of_nonneg_left (by positivity))

theorem kernel_real (hN : 1 ≤ N) (hT : N ≤ T) (hv : |v| ≤ N^2) :
    ‖∑ n ∈ block N T, phase (v * log (n:ℝ)) / n‖ ≤
      (1 + log T / log 2) * (42 / (1+|v|)) + 2 * (306 * √|v|) / N := by
  have he : ‖∑ n ∈ block N T, phase (v * log (n:ℝ)) / n‖ =
      ‖∑ n ∈ block N T, (n:ℂ)⁻¹ * phase (-|v| * log (n:ℝ))‖ := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h, ← Complex.norm_conj (∑ n ∈ block N T, _ / _), map_sum]
      apply congrArg (fun z : ℂ => ‖z‖)
      apply sum_congr rfl
      intro n _
      rw [neg_mul, phase_neg, map_div₀, map_natCast, div_eq_mul_inv, mul_comm]
    · rw [abs_of_nonpos h, neg_neg]
      apply congrArg (fun z : ℂ => ‖z‖)
      apply sum_congr rfl
      intro n _
      rw [div_eq_mul_inv, mul_comm]
  rw [he]
  refine dyadic_sum_log (by positivity) (by positivity) hN hT ?_
  intro D L hd hl _ hl'
  exact kernel_block (hN.trans hd) hl hl' (abs_nonneg _)
    (hv.trans (pow_le_pow_left₀ (by linarith) hd _))

theorem hasProdKernel {b c : ℝ} (hb : 0.2 ≤ b) (hc : b ≤ c) : HasProdKernel b c := by
  let A := 1 + c/log 2
  have hA : 0 < A := by
    have hc₀ : 0 < c := by linarith
    unfold A
    positivity
  refine ⟨42*A + 612, by positivity, ?_⟩
  have hl : ∀ᶠ X : ℕ in atTop, 1 ≤ log (X:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hl,eventually_ge_atTop 1] with X hX hX₁
  intro u hu
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX₁
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hN := one_le_rpow hx (by linarith : 0 ≤ b)
  have hT := rpow_le_rpow_of_exponent_le hx hc
  have hv : |u| ≤ ((X:ℝ)^b)^2 := hu.trans (by
    rw [← rpow_natCast, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num; linarith))
  rw [prodKernel, band_eq_block]
  refine (kernel_real hN hT hv).trans ?_
  rw [log_rpow hx₀]
  have h₁ : 1 + c*log (X:ℝ)/log 2 ≤ A * log X := by
    unfold A
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    exact add_le_add hX le_rfl
  have h₂ : 0 ≤ log (X:ℝ)/(1+|u|) := div_nonneg (by linarith) (by positivity)
  have h₃ : 0 ≤ √|u|/(X:ℝ)^b := by positivity
  calc
    _ ≤ A * log (X:ℝ) * (42/(1+|u|)) + 2 * (306 * √|u|) / (X:ℝ)^b :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) le_rfl
    _ = 42*A * (log (X:ℝ)/(1+|u|)) + 612 * (√|u|/(X:ℝ)^b) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hA.le h₃]

end Erdos470.Elementary
end
