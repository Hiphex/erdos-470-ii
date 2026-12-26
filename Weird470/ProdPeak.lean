module

public import Weird470.HTwist

/-!
# A finite peak polynomial on the closed unit disk

The Fejér polynomial has diagonal contribution at most 1/K. A quadratic
estimate in the degree controls the loss in terms of 1 minus the real part,
including for twists with modulus smaller than one.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def peak (K : ℕ) (z : ℂ) : ℝ := ‖∑ i ∈ range K, z^i‖^2 / (K:ℝ)^2

variable {z : ℂ} {K : ℕ}

theorem peak_nonneg (K : ℕ) (z : ℂ) : 0 ≤ peak K z := by unfold peak; positivity

private theorem peak_pow_norm (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖z^m-1‖ ≤ (m:ℝ)*‖z-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, show z^m*z-1 = (z^m-1)*z + (z-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih) le_rfl

private theorem peak_norm_sq (hz : ‖z‖ ≤ 1) : ‖z-1‖^2 ≤ 2*(1-z.re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp only [map_one, mul_one]
  nlinarith [norm_nonneg z]

private theorem peak_pow_re (hz : ‖z‖ ≤ 1) (m : ℕ) :
    1 - (z^m).re ≤ (m:ℝ)^2 * (1-z.re) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcross : -((z^m-1)*(z-1)).re ≤ 2*m*(1-z.re) := by
      apply (neg_le_abs _).trans
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (peak_pow_norm hz m) (norm_nonneg _)).trans
      linarith [mul_le_mul_of_nonneg_left (peak_norm_sq hz) (show 0 ≤ (m:ℝ) by positivity)]
    rw [pow_succ, Nat.cast_succ]
    have hid : (z^m*z).re = (z^m).re + z.re - 1 + ((z^m-1)*(z-1)).re := by
      rw [show z^m*z = z^m + z - 1 + (z^m-1)*(z-1) by ring]
      simp only [Complex.add_re,Complex.sub_re,Complex.one_re]
    linarith

theorem peak_lower (hK : 0 < K) (hz : ‖z‖ ≤ 1) :
    1 - 2*(K:ℝ)^2 * (1-z.re) ≤ peak K z := by
  have hk : 0 < (K:ℝ) := by positivity
  have hr : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
  have h : (K:ℝ)*(1 - (K:ℝ)^2 * (1-z.re)) ≤ (∑ i ∈ range K, z^i).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _ ∈ range K, (1 - (K:ℝ)^2 * (1-z.re)) := by
        rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have h' := (peak_pow_re hz i).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (mem_range.mp hi).le) 2) hr)
        linarith
  have h₁ := mul_le_mul_of_nonneg_left (h.trans (Complex.re_le_norm _)) hk.le
  rw [peak, le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (‖∑ i ∈ range K, z^i‖ - (K:ℝ))]

private theorem peak_re_expansion {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) (K : ℕ) :
    (∑ n ∈ S, w n * ‖∑ i ∈ range K, f n^i‖^2) =
      ∑ i ∈ range K, ∑ j ∈ range K,
        (∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))).re := by
  have h n : w n * ‖∑ i ∈ range K, f n^i‖^2 =
      ((w n:ℂ) * ((∑ i ∈ range K, f n^i) * conj (∑ j ∈ range K, f n^j))).re := by
    rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h, map_sum, sum_mul_sum, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem peak_sum_upper {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) {ε : ℝ}
    (hK : 0 < K) (he : 0 ≤ ε) (hw : ∀ n ∈ S, 0 ≤ w n) (hf : ∀ n ∈ S, ‖f n‖ ≤ 1)
    (hcorr : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      ‖∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))‖ ≤ ε) :
    (∑ n ∈ S, w n * peak K (f n)) ≤ (∑ n ∈ S, w n) / K + ε := by
  have hk : 0 < (K:ℝ) := by positivity
  have hpt (i : ℕ) (hi : i ∈ range K) (j : ℕ) (hj : j ∈ range K) :
      (∑ n ∈ S, (w n:ℂ) * (f n^i * conj (f n^j))).re ≤
        (if i = j then ∑ n ∈ S, w n else 0) + ε := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,Complex.re_sum]
      apply le_add_of_le_of_nonneg _ he
      apply sum_le_sum
      intro n hn
      rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq,norm_pow]
      exact mul_le_of_le_one_right (hw n hn)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hf n hn)))
    · rw [ite_eq_right hij,zero_add]
      exact (Complex.re_le_norm _).trans (hcorr i hi j hj hij)
  simp_rw [peak, ← mul_div_assoc]
  rw [← Finset.sum_div, peak_re_expansion, div_le_iff₀ (by positivity)]
  apply (sum_le_sum (fun i hi => sum_le_sum (hpt i hi))).trans_eq
  have hrow (i : ℕ) (hi : i ∈ range K) :
      (∑ j ∈ range K, ((if i = j then ∑ n ∈ S, w n else 0) + ε)) =
      (∑ n ∈ S, w n) + K * ε := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi,sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl hrow,sum_const,card_range,nsmul_eq_mul]
  field_simp

private theorem peak_rotate (s : ℂ) : ∃ α : ℂ, ‖α‖ ≤ 1 ∧ α*s = (‖s‖:ℂ) := by
  by_cases hs : s = 0
  · exact ⟨0,by simp,by simp [hs]⟩
  have h₁ := norm_ne_zero_iff.mpr hs
  have h₂ : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  refine ⟨conj s / ‖s‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self h₁]
  · rw [div_mul_eq_mul_div, mul_comm (conj s), Complex.mul_conj',
      div_eq_iff h₂, pow_two]

theorem peak_norm_le {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) {U : ℝ}
    (hK : 0 < K) (hw : ∀ n ∈ S, 0 ≤ w n) (hf : ∀ n ∈ S, ‖f n‖ ≤ 1)
    (hpeak : ∀ α : ℂ, ‖α‖ ≤ 1 → (∑ n ∈ S, w n * peak K (α*f n)) ≤ U) :
    2*(K:ℝ)^2 * ‖∑ n ∈ S, (w n:ℂ) * f n‖ ≤
      (2*(K:ℝ)^2-1) * (∑ n ∈ S, w n) + U := by
  obtain ⟨α,hα,hrot⟩ := peak_rotate (∑ n ∈ S, (w n:ℂ) * f n)
  have hid : ‖∑ n ∈ S, (w n:ℂ) * f n‖ = ∑ n ∈ S, w n * (α*f n).re := by
    rw [← Complex.ofReal_re ‖_‖, ← hrot, Finset.mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hid]
  apply le_trans _ (add_le_add le_rfl (hpeak α hα))
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hz : ‖α * f n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans (hf n hn)
  linarith [mul_le_mul_of_nonneg_left (peak_lower hK hz) (hw n hn)]

end Erdos470.Elementary
end
