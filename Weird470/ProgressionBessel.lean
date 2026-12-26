module

public import Weird470.KernelWave

/-!
# Finite Bessel inequality by absolute Gram row sums

The frequency map is arbitrary. No separation is assumed in this part.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic Erdos470.Smoothing

variable {s t : Finset ℕ} {x : ℕ → ℝ} {D : ℝ}

def waveGram (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ‖∑ n ∈ t, phase ((x i-x j)*n)‖

theorem waveGram_nonneg (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    0 ≤ waveGram t x i j := norm_nonneg _

theorem waveGram_symm (t : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) :
    waveGram t x i j = waveGram t x j i := by
  simp only [waveGram,← neg_sub (x j) (x i),neg_mul,phase_neg,← map_sum,Complex.norm_conj]

private lemma wave_schur (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (c : ℕ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * waveGram t x i j ≤
    (∑ i ∈ s, ‖c i‖^2) * D := by
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, ‖c i‖^2 * waveGram t x i j ≤ (∑ i ∈ s, ‖c i‖^2) * D := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, ‖c j‖^2 * waveGram t x i j ≤ (∑ i ∈ s, ‖c i‖^2) * D := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h₁
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [waveGram_symm t x i j]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [two_mul ((∑ i ∈ s, ‖c i‖^2)*D)]
  apply le_trans _ (add_le_add h₁ h₂)
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (‖c i‖-‖c j‖)])
    (waveGram_nonneg _ _ _ _)

private def synth (s : Finset ℕ) (x : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ s, c i * phase (x i*n)

private lemma synth_sq (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (c : ℕ → ℂ) :
    (∑ n ∈ t, ‖synth s x c n‖^2) ≤ (∑ i ∈ s, ‖c i‖^2)*D := by
  have he : ((∑ n ∈ t, ‖synth s x c n‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * ∑ n ∈ t, phase ((x i-x j)*n) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,synth,map_sum,
      sum_mul_sum,map_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [sub_mul,phase_sub]
    ring
  have hm := norm_sum_le (s := s) (fun i => ∑ j ∈ s, c i * conj (c j) *
    ∑ n ∈ t, phase ((x i-x j)*n))
  rw [← he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hm
  apply hm.trans
  apply le_trans _ (wave_schur hg c)
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,waveGram,le_refl]

theorem wave_bessel (hD : 0 ≤ D) (hg : ∀ i ∈ s, ∑ j ∈ s, waveGram t x i j ≤ D)
    (f : ℕ → ℝ) :
    (∑ i ∈ s, ‖wave t f (x i)‖^2) ≤ (∑ n ∈ t, (f n)^2) * D := by
  let c (i : ℕ) := conj (wave t f (x i))
  let B := ∑ i ∈ s, ‖wave t f (x i)‖^2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  rcases hB.eq_or_lt with hB0|hB0
  · change B ≤ _
    rw [← hB0]
    exact mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hD
  have hpair : (B:ℂ) = ∑ n ∈ t, (f n:ℂ) * synth s x c n := by
    simp only [B,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,synth,mul_sum]
    rw [sum_comm (s := t)]
    refine sum_congr rfl fun i _ => ?_
    change wave t f (x i) * c i = _
    conv_lhs => rw [wave,sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have habs : B ≤ ∑ n ∈ t, |f n| * ‖synth s x c n‖ := by
    have h := norm_sum_le t (fun n => (f n:ℂ) * synth s x c n)
    rw [← hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB] at h
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using h
  have hc : (∑ n ∈ t, ‖synth s x c n‖^2) ≤ B*D := by
    simpa only [c,Complex.norm_conj,B] using synth_sq hg c
  apply le_of_mul_le_mul_right _ hB0
  change B * B ≤ _
  rw [← sq, mul_right_comm, mul_assoc]
  apply (pow_le_pow_left₀ hB habs 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ => sq_nonneg _)


end Erdos470.Elementary
end
