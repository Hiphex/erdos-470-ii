module

public import Weird470.ProgressionSpacing

/-!
# Finite divisor-weighted progression discrepancy

Pair the reflected frequencies, apply the triangular kernel bound and
sum by positive numerator. Bessel and the divisor second moment then
bound each numerator separately.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice Erdos470.Smoothing

variable {Q X H A B j q : ℕ}

def progressionError (s : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) :=
  |(∑ n ∈ s with q ∣ n, g n) - (∑ n ∈ s, g n)/q|

def divisorDiscrepancy (s : Finset ℕ) (g : ℕ → ℝ) (Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ) * progressionError s g q

private lemma positive_waves (s : Finset ℕ) (g : ℕ → ℝ) (hq : 1 ≤ q) :
    q * progressionError s g q ≤ ∑ j ∈ Ico 1 q, ‖wave s g (samplePoint j q)‖ := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : ∑ j ∈ Ico 1 q, wave s g (samplePoint j q) =
      ((q * (∑ n ∈ s with q ∣ n, g n) - ∑ n ∈ s, g n : ℝ):ℂ) := by
    have h := progression_fourier s g hq
    rw [← sum_range_add_sum_Ico _ hq,sum_range_one,Nat.cast_zero,zero_div] at h
    have hz : wave s g 0 = ((∑ n ∈ s, g n:ℝ):ℂ) := by simp [wave,phase]
    rw [hz] at h
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,← h,add_sub_cancel_left]
    rfl
  have h := norm_sum_le (Ico 1 q) (fun j => wave s g (samplePoint j q))
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  rw [progressionError, ← abs_of_pos hp, ← abs_mul, mul_sub, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  exact h

private lemma paired_waves (s : Finset ℕ) (g : ℕ → ℝ) (hq : q ∈ Icc 1 Q) :
    q * progressionError s g q ≤
      2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, ‖wave s g (samplePoint j q)‖ := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hq
  apply (positive_waves s g hp).trans
  rw [← sum_filter_add_sum_filter_not (Ico 1 q) (fun j => 2*j ≤ q),two_mul]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro j hj
    simp only [mem_filter,mem_Ico,mem_Icc] at hj ⊢
    omega
  · let T := (Ico 1 q).filter (fun j => ¬2*j ≤ q)
    have he (j : ℕ) (hj : j ∈ T) :
        ‖wave s g (samplePoint j q)‖ = ‖wave s g (samplePoint (q-j) q)‖ := by
      have hjq := (mem_Ico.mp (mem_filter.mp hj).1).2
      have hpos : 0 < (q:ℝ) := by exact_mod_cast hp
      rw [samplePoint,samplePoint,Nat.cast_sub hjq.le,sub_div,div_self hpos.ne',
        wave_reflect,Complex.norm_conj]
    rw [sum_congr (s₁ := T) rfl he]
    apply sum_injective_nat (f := fun i => ‖wave s g (samplePoint i q)‖)
      (fun j => q-j) _ _ (fun _ _ => norm_nonneg _)
    · intro j hj
      simp only [T,mem_filter,mem_Ico,mem_Icc] at hj ⊢
      omega
    · intro i hi k hk hik
      simp only [T,mem_coe,mem_filter,mem_Ico] at hi hk
      dsimp at hik
      omega

private lemma sample_smoothed (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (hj : 1 ≤ j) (hq : q ∈ sampleDenoms Q j) :
    (B:ℝ)^2 * ‖wave (outer X H) (test X H A (triangle B)) (samplePoint j q)‖ ≤
      q * ((j:ℝ)⁻¹ * (q * ‖wave (centers X H) (fluct X H A (triangle B))
        (samplePoint j q)‖)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hj'
  have ht : |-samplePoint j q| ≤ 1/2 := by
    rw [abs_neg,abs_of_nonneg (sample_bound hq).1]
    exact (sample_bound hq).2
  let Y := ‖wave (range (A+1)) (triangle B) (-samplePoint j q)‖
  have hy : (B:ℝ)^2 * Y ≤ (q:ℝ)^2/j := by
    have hh := triangle_decay ha hb ht
    rw [neg_sq] at hh
    change Y * (j/(q:ℝ))^2 ≤ 1/(B:ℝ)^2 at hh
    have ht' : (B:ℝ)^2 * Y ≤ (q:ℝ)^2/(j:ℝ)^2 := by
      field_simp at hh ⊢
      exact hh
    exact ht'.trans (div_le_div_of_nonneg_left (by positivity) hj₀
      (le_self_pow₀ hj' (by norm_num)))
  rw [test_wave hs,norm_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (by ring)

private lemma one_modulus (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (hq : q ∈ Icc 1 Q) :
    (B:ℝ)^2 * progressionError (outer X H) (test X H A (triangle B)) q ≤
      2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, (j:ℝ)⁻¹ *
        (q * ‖wave (centers X H) (fluct X H A (triangle B)) (samplePoint j q)‖) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  apply le_of_mul_le_mul_left _ hq'
  rw [mul_left_comm (q:ℝ) ((B:ℝ)^2)]
  apply (mul_le_mul_of_nonneg_left (paired_waves _ _ hq) (sq_nonneg _)).trans
  rw [mul_left_comm (q:ℝ) 2, mul_left_comm ((B:ℝ)^2) 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact sample_smoothed hs hb ha (mem_Icc.mp (mem_filter.mp hj).1).1
    (mem_filter.mpr ⟨hq,(mem_filter.mp hj).2⟩ : q ∈ sampleDenoms Q j)


def sampleBudget (X H Q : ℕ) :=
  ((Q:ℝ)^3*(logScale X)^3) *
  (((4*(H:ℝ)+1)*192^2) * ((4*(H:ℝ)+1) + 2*(Q:ℝ)^2*logScale X))

theorem sampleBudget_nonneg (X H Q : ℕ) : 0 ≤ sampleBudget X H Q := by
  have := logScale_pos X
  unfold sampleBudget
  positivity

private lemma sample_column (hs : Scale X H A) (hQ : Q ≤ 2*X+2) {k : ℕ → ℝ}
    (hk : Kernel A k) (hj : 1 ≤ j) :
    ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ) * q *
      ‖wave (centers X H) (fluct X H A k) (samplePoint j q)‖ ≤
        Real.sqrt (sampleBudget X H Q) := by
  have ht : ∑ q ∈ sampleDenoms Q j, ((q.divisors.card:ℝ) * q)^2 ≤
      (Q:ℝ)^3*(logScale X)^3 := by
    calc
      _ ≤ ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ)^2 * Q^2 := by
        refine sum_le_sum fun q hq => ?_
        have := (mem_Icc.mp (mem_filter.mp hq).1).2
        rw [mul_pow]
        gcongr
      _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 * Q^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (divisor_square_sum hQ) (sq_nonneg _)).trans_eq
          (by ring)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sampleBudget_nonneg _ _ _),sampleBudget]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have := logScale_pos X
  exact mul_le_mul ht (sample_energy hj hQ hs hk) (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

theorem progression_finite (hs : Scale X H A) (hb : 0 < B)
    (ha : 2*B ≤ A+2) (ha' : A+1 ≤ 3*B) (hQ : Q ≤ 2*X+2) :
    ((B:ℝ)^2 * divisorDiscrepancy (outer X H) (test X H A (triangle B)) Q)^2 ≤
      (2*logScale X)^2 * sampleBudget X H Q := by
  let F (j q : ℕ) := ‖wave (centers X H) (fluct X H A (triangle B)) (samplePoint j q)‖
  have hk := triangle_kernel hb ha ha'
  have hz : 0 ≤ divisorDiscrepancy (outer X H) (test X H A (triangle B)) Q :=
    sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  rw [← Real.sq_sqrt (sampleBudget_nonneg X H Q),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold divisorDiscrepancy
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ) *
        (2 * ∑ j ∈ Icc 1 Q with 2*j ≤ q, (j:ℝ)⁻¹ * (q * F j q)) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (one_modulus hs hb ha hq) (by positivity)
    _ = 2 * ∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹ *
        ∑ q ∈ sampleDenoms Q j, (q.divisors.card:ℝ) * q * F j q := by
      simp only [sampleDenoms,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
      split <;> ring
    _ ≤ 2 * ∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹ * Real.sqrt (sampleBudget X H Q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (sample_column hs hQ hk (mem_Icc.mp hj).1)
        (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_reciprocals hQ)
        (by norm_num)) (Real.sqrt_nonneg _)


end Erdos470.Elementary
end
