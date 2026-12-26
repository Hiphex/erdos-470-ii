module

public import Weird470.ProdLocal
public import Weird470.ShortNormTarget
public import Weird470.Mertens
public import Weird470.HSignal

/-!
# Normalizing the broad interval

Mertens' bounded cumulative error controls the broad prime sum uniformly
after division by its fixed logarithmic width.
-/

@[expose] public section

open Finset Real Filter
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X N : ℕ} {B C : ℝ}

private def weightedPrimes (u v : ℕ) :=
  ∑ p ∈ Ioc u v with p.Prime, log (p:ℝ)/p

private def broadCount (X N : ℕ) :=
  log (X:ℝ) * ∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p

private theorem weightedPrimes_split (h : X ≤ N) :
    (∑ p ∈ Icc 1 X with p.Prime, log (p:ℝ)/p) + weightedPrimes X N =
    ∑ p ∈ Icc 1 N with p.Prime, log (p:ℝ)/p := by
  have hdis : Disjoint ((Icc 1 X).filter Nat.Prime) ((Ioc X N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Icc.mp (mem_filter.mp h₁).1).2
  have hunion : ((Icc 1 X).filter Nat.Prime ∪ (Ioc X N).filter Nat.Prime) =
      (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    grind
  rw [weightedPrimes, ← sum_union hdis,hunion]

private theorem weightedPrimes_approx
    (hm : ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C)
    (hX : 1 ≤ X) (h : X ≤ N) :
    |weightedPrimes X N - (log (N:ℝ) - log (X:ℝ))| ≤ 2*C := by
  have h₁ := abs_le.mp (hm X hX)
  have h₂ := abs_le.mp (hm N (hX.trans h))
  have h₃ := weightedPrimes_split h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem broad_log_width (hX : 1 ≤ X) (h : X ≤ N)
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) :
    B-1 ≤ log (N:ℝ) - log (X:ℝ) ∧ log (N:ℝ) - log (X:ℝ) ≤ B := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hX.trans h
  have hn' : 0 < (N:ℝ) := by linarith
  have heq : log (exp B * (X:ℝ)) = B + log (X:ℝ) := by
    rw [Real.log_mul (exp_pos _).ne' hx.ne', Real.log_exp]
  have h₁ : (N:ℝ) ≤ exp B * X := by rw [hN]; exact Nat.floor_le (by positivity)
  have h₂ : exp B * X < (N:ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have h₃ := Real.log_le_sub_one_of_pos (div_pos (show 0 < exp B * X by positivity) hn')
  rw [Real.log_div (by positivity) hn'.ne', heq] at h₃
  have h₄ : exp B * X / N ≤ 2 := (div_le_iff₀ hn').mpr (by linarith)
  exact ⟨by linarith,by linarith [Real.log_le_log hn' h₁]⟩

private theorem broadCount_bounds (hX : 1 ≤ X)
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) :
    broadCount X N ≤ weightedPrimes X N ∧
      weightedPrimes X N ≤ (log (X:ℝ)+B) * ∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hpt (p : ℕ) (hp : p ∈ (Ioc X N).filter Nat.Prime) :
      log (X:ℝ) ≤ log (p:ℝ) ∧ log (p:ℝ) ≤ log (X:ℝ)+B := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have h₃ : (p:ℝ) ≤ exp B * X := (Nat.cast_le.mpr h₂).trans
      (by rw [hN]; exact Nat.floor_le (by positivity))
    have hp' : 0 < (p:ℝ) := hx.trans_le (Nat.cast_le.mpr h₁.le)
    have h₄ := Real.log_le_log hp' h₃
    rw [Real.log_mul (exp_pos _).ne' hx.ne', Real.log_exp, add_comm] at h₄
    exact ⟨Real.log_le_log hx (Nat.cast_le.mpr h₁.le), h₄⟩
  unfold weightedPrimes broadCount
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hpt p hp).1 (by positivity)
  · apply sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hpt p hp).2 (by positivity)

private theorem broadCount_close (hC : 1 ≤ C)
    (hm : ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C)
    (hX : 1 ≤ X) (hB : 1 ≤ B) (hw : B * (B+2*C) ≤ log (X:ℝ))
    (hN : N = ⌊exp B * (X:ℝ)⌋₊) : |broadCount X N - B| ≤ 2*C+2 := by
  have hB₀ : 0 < B := by linarith
  have h : X ≤ N := by
    rw [hN]
    exact Nat.le_floor (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr hB₀.le))
  have h₁ := abs_le.mp (weightedPrimes_approx hm hX h)
  have h₂ := broad_log_width hX h hN
  obtain ⟨h₃,h₄⟩ := broadCount_bounds hX hN
  have hp : broadCount X N ≤ B+2*C := by linarith
  have hw₀ : 0 < log (X:ℝ) := by nlinarith
  have h₅ : B * (∑ p ∈ Ioc X N with p.Prime, (1:ℝ)/p) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left hw₀).mp
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hp hB₀.le).trans hw
  rw [add_mul] at h₄
  unfold broadCount at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem against_broad (hX : exp B ≤ (X:ℝ)) :
    against X (broad X B) = (broadCount X ⌊exp B * (X:ℝ)⌋₊ : ℂ) := by
  let N := ⌊exp B * (X:ℝ)⌋₊
  have hn : N ≤ X^2 := by
    have h : (N:ℝ) ≤ (X:ℝ)^2 := (Nat.floor_le (by positivity)).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hX (by positivity))
    exact_mod_cast h
  have hset : ((sample X).filter Nat.Prime).filter (fun n => n ∈ Ioc X N) =
      (Ioc X N).filter Nat.Prime := by
    ext n
    simp only [sample,mem_filter,mem_Ioc]
    grind
  rw [against, broadCount, Complex.ofReal_mul, Complex.ofReal_sum]
  unfold broad
  rw [← sum_filter, hset]
  congr 1
  exact sum_congr rfl fun _ _ => by push_cast; rfl

/-- The absolute error in the unnormalized broad prime sum stays bounded
by one constant for every fixed width B. -/
theorem broad_prime_error :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ᶠ X : ℕ in atTop,
      ‖against X (broad X B) - (B:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,hm⟩ := mertens
  refine ⟨2*C+2, by linarith, ?_⟩
  intro B hB
  filter_upwards [eventually_ge_atTop 1,
    prod_nat_log_atTop.eventually (eventually_ge_atTop (B*(B+2*C))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp B))] with X hX hw hx
  rw [against_broad hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact broadCount_close hC hm hX hB hw rfl

end Erdos470.Elementary.Transfer
end
